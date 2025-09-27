use std::{io, thread};
use std::time::{Instant, Duration};
use num_cpus;
use std::sync::{Arc, Mutex, atomic::{AtomicBool, Ordering}, mpsc};


type Celda = u8; // Celda con valores de 0..9, donde 0 = vacio.
const N: usize = 9;
const ALL_MASK: u16 = 0x3FE; // Fijar bits del 1..9.

#[derive(Clone)]
struct Tablero { //Estructura del tablero.
    tablero: [[Celda; N]; N],
    fila_mask: [u16; N], // bits de los digitos ya utilizados en la fila.
    col_mask: [u16; N], // bits de los digitos ya utilizados en la columna.
    caja_mask: [u16; N], // bits de digitos ya utilizados en la caja de 3x3.
}

impl Tablero {
    fn empty() -> Self { //Crear tabla vacia (tabla llena de 0).
        Tablero {
            tablero: [[0u8; N]; N],
            fila_mask: [0u16; N],
            col_mask: [0u16; N],
            caja_mask: [0u16; N],
        }
    }

    fn box_index(i: usize, j: usize) -> usize { // indice de la caja.
        (i / 3) * 3 + (j / 3)
    }

    fn from_strs(lines: &[&str]) -> Self { // funcion para pasar caracteres a numeros y ponerlos en el tablero.
        let mut t = Tablero::empty();
        for (i, &line) in lines.iter().enumerate().take(N) {
            let chars: Vec<char> = line.chars().filter(|c| !c.is_whitespace()).collect();
            for j in 0..N {
                if let Some(&c) = chars.get(j) {
                    if c != '.' && c != '0' {
                        let d = c.to_digit(10).unwrap() as u8;
                        t.set_cell(i, j, d).expect("Tablero incial invalido.");
                    }
                }
            }
        }
        t
    }

    fn is_complete(&self) -> bool { // verifica que la tabla haya sido llenada.
        for i in 0..N {
            for j in 0..N {
                if self.tablero[i][j] == 0 { return false; }
            }
        }
        true
    }

    #[inline]
    fn used_mask(&self, i: usize, j: usize) -> u16 { // combina las restricciones de las celdas.
        self.fila_mask[i] | self.col_mask[j] | self.caja_mask[Self::box_index(i,j)]
    }

    #[inline]
    fn candidates_mask(&self, i: usize, j: usize) -> u16 { // verifica los digitos permitidos en las celdas.
        if self.tablero[i][j] != 0 { return 0; }
        ALL_MASK & !self.used_mask(i,j)
    }

    // se coloca un digito del 1 al 9 en la celda y retorna error si ya se uso un digito.
    fn set_cell(&mut self, i: usize, j: usize, celda: Celda) -> Result<(), ()> {
        if celda == 0 { return Err(()); }
        let bit = 1u16 << celda;
        if (self.used_mask(i,j) & bit) != 0 {
            return Err(());
        }
        self.tablero[i][j] = celda;
        self.fila_mask[i] |= bit;
        self.col_mask[j] |= bit;
        let bi = Self::box_index(i,j);
        self.caja_mask[bi] |= bit;
        Ok(())
    }

    // limpieza de los bits en las mascaras y lo reemplaza con un 0.
    fn clear_cell(&mut self, i: usize, j: usize, celda: Celda) {
        let bit = !(1u16 << celda);
        self.tablero[i][j] = 0;
        self.fila_mask[i] &= bit;
        self.col_mask[j] &= bit;
        let bi = Self::box_index(i,j);
        self.caja_mask[bi] &= bit;
    }

    // Ciclo que recorre las celdas vacias para encontrar candidatos y retorna error si alguna celda no tiene candidatos.
    fn propagate_singles(&mut self) -> Result<bool, ()> {
        let mut changed = false;
        loop {
            let mut found_single = false;
            for i in 0..N {
                for j in 0..N {
                    if self.tablero[i][j] == 0 {
                        let cm = self.candidates_mask(i,j);
                        if cm == 0 { return Err(()); } // contradiction
                        if cm.count_ones() == 1 {
                            // extrae el digito
                            let d = cm.trailing_zeros() as u8; // los bits empiezan en la posicion d.
                            self.set_cell(i,j,d)?;
                            found_single = true;
                            changed = true;
                        }
                    }
                }
            }
            if !found_single { break; }
        }
        Ok(changed)
    }

    // Ciclo que recorre las celdas vacias para encontrar aquella con la menor cantidad de candidatos. Retorna (i,j,mask) o nada si esta llena.
    fn select_mrv(&self) -> Option<(usize, usize, u16)> {
        let mut best: Option<(usize, usize, u16, u32)> = None; // (i,j,mask,contador)
        for i in 0..N {
            for j in 0..N {
                if self.tablero[i][j] == 0 {
                    let cm = self.candidates_mask(i,j);
                    let cnt = cm.count_ones();
                    if cnt == 0 { return None; }
                    if let Some((_,_,_,bestcnt)) = best {
                        if cnt < bestcnt {
                            best = Some((i,j,cm,cnt));
                        }
                    } else {
                        best = Some((i,j,cm,cnt));
                    }
                    if cnt == 1 { // mejor caso posible
                        return best.map(|(a,b,c,_)| (a,b,c));
                    }
                }
            }
        }
        best.map(|(a,b,c,_)| (a,b,c))
    }

    // Clonar el tablero y trabajar en el clon para encontrar la solucion y devolverla al original
    fn resolver_secuencial(&self, limite_pasos: Option<usize>, pasos: &mut usize) -> Option<Tablero> {
        let mut b = self.clone();
        // initial propagation
        if let Err(_) = b.propagate_singles() { return None; }

        // recursion explicita
        fn dfs(b: &mut Tablero, pasos: &mut usize, limite: Option<usize>) -> Option<Tablero> {
            if let Some(lim) = limite {
                if *pasos >= lim { return None; }
            }
            if b.is_complete() { return Some(b.clone()); }
            // eleccion del MRV
            let sel = b.select_mrv();
            let (i,j,mut mask) = match sel {
                Some(t) => t,
                None => return Some(b.clone()),
            };
            // iterar bits en mascara
            while mask != 0 {
                let lsb = mask & (!(mask - 1));
                let d = lsb.trailing_zeros() as u8;
                mask &= !lsb;
                *pasos += 1;
                if b.set_cell(i,j,d).is_err() {
                    continue;
                }
                // propagar
                if b.propagate_singles().is_ok() {
                    if let Some(sol) = dfs(b, pasos, limite) {
                        return Some(sol);
                    }
                }
                // devolverse
                b.clear_cell(i,j,d);
            }
            None
        }

        dfs(&mut b, pasos, limite_pasos)
    }

    // generacion de parciales (hasta p) al realizar p elecciones de valores minimos
    fn generar_parciales(&self, p: usize, out: &mut Vec<Tablero>) {
        // empezar con el tablero inicial despues de propagar y luego se expanden los nodos al elegir valores minimos en las celdas
        let mut queue = Vec::new();
        let mut root = self.clone();
        if root.propagate_singles().is_err() {
            return;
        }
        queue.push(root);
        for _depth in 0..p {
            if queue.is_empty() { break; }
            let mut next = Vec::new();
            for node in queue.drain(..) {
                if node.is_complete() {
                    next.push(node);
                    continue;
                }
                if let Some((i,j,mut mask)) = node.select_mrv() {
                    // para cada candidato, clona el nodo, assigna, propaga y pasa al siguiente
                    while mask != 0 {
                        let lsb = mask & (!(mask - 1));
                        let d = lsb.trailing_zeros() as u8;
                        mask &= !lsb;
                        let mut child = node.clone();
                        if child.set_cell(i,j,d).is_ok() {
                            if child.propagate_singles().is_ok() {
                                next.push(child);
                            }
                        }
                    }
                } else {

                }
                // termina temprano si se generaron muchos parciales
                if next.len() > 10000 { break; }
            }
            if next.is_empty() { break; }
            // limitar el tamaño del queue para evitar usos grandes de memoria
            if next.len() > 10000 {
                next.truncate(10000);
            }
            queue = next;
        }
        if queue.is_empty() {
            out.push(self.clone());
        } else {
            out.extend(queue.into_iter());
        }
    }

    // muestra el formato
    fn mostrar_formato(&self) -> String {
        let mut s = String::new();
        for i in 0..N {
            for j in 0..N {
                if self.tablero[i][j] == 0 {
                    s.push('.');
                } else {
                    let ch = char::from_digit(self.tablero[i][j] as u32, 10).unwrap();
                    s.push(ch);
                }
                if j == 2 || j == 5 { s.push(' '); }
            }
            s.push('\n');
            if i == 2 || i == 5 { s.push('\n'); }
        }
        s
    }
}

// ciclo de trabajo de los hilos
fn bucle(stack: Arc<Mutex<Vec<Tablero>>>, found: Arc<AtomicBool>, sender: mpsc::Sender<Tablero>) {
    while !found.load(Ordering::Relaxed) {
        let trabajo = {
            let mut s = stack.lock().unwrap();
            s.pop()
        };
        if let Some(tablero_parcial) = trabajo {
            let mut pasos = 0usize;
            if let Some(sol) = tablero_parcial.resolver_secuencial(None, &mut pasos) {
                if sol.is_complete() {
                    let ya = found.swap(true, Ordering::SeqCst);
                    if !ya {
                        let _ = sender.send(sol);
                    }
                    break;
                }
            }
        } else {
            break;
        }
    }
}

// ejecuta en posicion k entregada
fn ejecutar_en_k(inicial: &Tablero, k: usize, p: usize) -> Option<(Tablero, Duration)> {
    // quick try single-threaded first
    {
        let mut pasos = 0usize;
        if let Some(sol) = inicial.resolver_secuencial(None, &mut pasos) {
            if sol.is_complete() {
                return Some((sol, Duration::from_secs(0)));
            }
        }
    }

    // genera parciales
    let mut parciales = Vec::<Tablero>::new();
    inicial.generar_parciales(p, &mut parciales);
    if parciales.is_empty() {
        parciales.push(inicial.clone());
    }

    let stack = Arc::new(Mutex::new(parciales));
    let found = Arc::new(AtomicBool::new(false));
    let (tx, rx) = mpsc::channel();

    let start = Instant::now();
    let mut handles = Vec::new();
    for _ in 0..k {
        let st = Arc::clone(&stack);
        let f = Arc::clone(&found);
        let s = tx.clone();
        let handle = thread::spawn(move || {
            bucle(st, f, s);
        });
        handles.push(handle);
    }
    drop(tx);
    let sol_opt = rx.recv().ok();
    for h in handles {
        let _ = h.join();
    }
    let elapsed = start.elapsed();
    sol_opt.map(|b| (b, elapsed))
}

// mide el tiempo para poder comparar el rendimiento de los hilos
fn medir_tiempo(inicial: &Tablero, max_k: usize, p: usize, repeticiones: usize) {
    println!("Mediciones: cores detectados = {}, probando k=1..{}", num_cpus::get(), max_k);
    let mut resultados = Vec::new();
    for k in 1..=max_k {
        let mut tiempos = Vec::new();
        for _r in 0..repeticiones {
            let t0 = Instant::now();
            let res = ejecutar_en_k(inicial, k, p);
            let t = t0.elapsed();
            match res {
                Some((_sol, _elapsed_solver)) => {
                    tiempos.push(t.as_secs_f64());
                }
                None => {
                    tiempos.push(t.as_secs_f64());
                }
            }
        }
        let avg: f64 = tiempos.iter().sum::<f64>() / tiempos.len() as f64;
        println!("k = {:2}, promedio sobre {} runs = {:.6} s", k, repeticiones, avg);
        resultados.push((k, avg));
    }

    let t1 = resultados[0].1;
    println!("\nResumen: (speedup = T1 / Tk, eficiencia = speedup / k)\n");
    println!("{:>4} {:>12} {:>10} {:>12}", "k", "Tiempo(s)", "Speedup", "Eficiencia");
    for (k, t) in &resultados {
        let speedup = t1 / *t;
        let eficiencia = speedup / (*k as f64);
        println!("{:>4} {:>12.6} {:>10.4} {:>12.4}", k, t, speedup, eficiencia);
    }
}

fn main() {
    let ejemplo = [
        ". . . . . . 2 . .",
        ". 8 . . . 7 . 9 .",
        "6 . 2 . . . 5 . .",
        ". 7 . . 6 . . . .",
        ". . . 9 . 1 . . .",
        ". . . . 2 . . 4 .",
        ". . 5 . . . 6 . 3",
        ". 9 . 4 . . . 7 .",
        ". . 6 . . . . . .",
    ];
    let tablero = Tablero::from_strs(&ejemplo);

    println!("Tablero inicial:\n{}", tablero.mostrar_formato());

    // optimizado para 2 nucleos
    let cores = num_cpus::get();
    let max_k = std::cmp::min(cores + 1, 2); // limite de 2 nucleos
    let p = 6usize; // profundidad inicial de particionado
    let repeticiones = 3usize;

    medir_tiempo(&tablero, max_k, p, repeticiones);

    println!("Presiona ENTER para salir...");
    let mut buffer = String::new();
    let _ = io::stdin().read_line(&mut buffer);
}
