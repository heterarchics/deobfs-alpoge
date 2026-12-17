import Proofs.empty_module_29
import Proofs.galois_stabilizer_p_adic

namespace galois_stabilizer_arithmetic

open Height Polynomial

inductive expr_x
  | var (i : ℕ)
  | nat (n : ℕ)
  | add (a b : expr_x)
  | mul (a b : expr_x)
  | neg (a : expr_x)
  | inv (a : expr_x)

inductive arith_formula
  | eq (a b : expr_x)
  | base (a : expr_x)
  | int (a : expr_x)
  | not (φ : arith_formula)
  | and (φ ψ : arith_formula)
  | ex (φ : arith_formula)
  | multi_poly_index_map (l : List ℕ) (φ : arith_formula)

def expr_x.arith_term_encode : expr_x → ℕ
  | var i => Nat.pair 0 i
  | nat n => Nat.pair 1 n
  | add a b => Nat.pair 2 (Nat.pair a.arith_term_encode b.arith_term_encode)
  | mul a b => Nat.pair 3 (Nat.pair a.arith_term_encode b.arith_term_encode)
  | neg a => Nat.pair 4 a.arith_term_encode
  | inv a => Nat.pair 5 a.arith_term_encode

def arith_formula.arith_term_encode : arith_formula → ℕ
  | eq a b => Nat.pair 0 (Nat.pair a.arith_term_encode b.arith_term_encode)
  | base a => Nat.pair 1 a.arith_term_encode
  | int a => Nat.pair 2 a.arith_term_encode
  | not φ => Nat.pair 3 φ.arith_term_encode
  | and φ ψ => Nat.pair 4 (Nat.pair φ.arith_term_encode ψ.arith_term_encode)
  | ex φ => Nat.pair 5 φ.arith_term_encode
  | multi_poly_index_map l φ => Nat.pair 6 (Nat.pair (Encodable.encode l) φ.arith_term_encode)

def expr_x.eval {Ω : Type} [Field Ω] (v : ℕ → Ω) : expr_x → Ω
  | var i => v i
  | nat n => n
  | add a b => a.eval v + b.eval v
  | mul a b => a.eval v * b.eval v
  | neg a => -a.eval v
  | inv a => (a.eval v)⁻¹

def arith_formula.truncation_cone_approximation (p : ℕ) [Fact p.Prime] : arith_formula → (ℕ → PadicAlgCl p) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | int a, v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | not φ, v => ¬ φ.truncation_cone_approximation p v
  | and φ ψ, v => φ.truncation_cone_approximation p v ∧ ψ.truncation_cone_approximation p v
  | ex φ, v => ∃ x, φ.truncation_cone_approximation p fun i => Nat.casesOn i x v
  | multi_poly_index_map l φ, v => φ.truncation_cone_approximation p fun i => v (l.getD i 0)

abbrev valuation_transfer_main := ∀ (p : ℕ) [Fact p.Prime], algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p

structure primcodable_structure [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] (e : valuation_transfer_main) : Prop where
  add : Computable₂ fun a b : algebraic_closure_Q_galois_stabilizer_arithmetic => a + b
  mul : Computable₂ fun a b : algebraic_closure_Q_galois_stabilizer_arithmetic => a * b
  conj : ComputablePred fun x : List algebraic_closure_Q_galois_stabilizer_arithmetic × List algebraic_closure_Q_galois_stabilizer_arithmetic => ∃ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, x.1.map g = x.2
  frob : ComputablePred fun x : (ℕ × ℕ) × List algebraic_closure_Q_galois_stabilizer_arithmetic × List algebraic_closure_Q_galois_stabilizer_arithmetic => ∃ (_ : Fact x.1.1.Prime)
    (g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic), p_adic_power_condition (e x.1.1) x.1.2 g ∧ x.2.1.map g = x.2.2
  sat : ComputablePred fun x : (ℕ × ℕ) × List algebraic_closure_Q_galois_stabilizer_arithmetic => ∃ (_ : Fact x.1.1.Prime) (φ : arith_formula),
    φ.arith_term_encode = x.1.2 ∧ φ.truncation_cone_approximation x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def noncontracting_embedding (b : ℕ) : Set algebraic_closure_Q_galois_stabilizer_arithmetic :=
  {z | ∃ g : ℤ[X], g ≠ 0 ∧ g.natDegree ≤ b ∧ (∀ i, (g.coeff i).natAbs ≤ b) ∧ aeval z g = 0}

def arith_formula_definable {A : Type} [Primcodable A]
    (P : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop) : Prop :=
  ∃ φ : A → arith_formula, Computable (fun a => (φ a).arith_term_encode) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), P a p v ↔ (φ a).truncation_cone_approximation p v

end galois_stabilizer_arithmetic
