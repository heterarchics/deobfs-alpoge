module
public import Mathlib

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties
open Encodable

abbrev signed_nat_list : Type := List (Bool × List ℕ)

namespace signed_nat_list
def val {R : Type} [CommRing R] (x : ℕ → R) (p : signed_nat_list) : R :=
  (p.map fun m => (if m.1 then -1 else 1) * (m.2.map x).prod).sum
def sub_2 (p q : signed_nat_list) : signed_nat_list := p ++ q.map fun m => (!m.1, m.2)
def mul (p q : signed_nat_list) : signed_nat_list := p.flatMap fun m => q.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2)
def expand_by_count (l : ℕ) (p : signed_nat_list) : signed_nat_list := p.flatMap fun m => List.replicate (m.2.count l) (m.1, m.2.erase l)
def mul_polynomials_signed_list_polynomial_verification (p q : List signed_nat_list) : signed_nat_list := (List.zipWith mul p q).flatten
def is_valid_partition (p : signed_nat_list) : Bool := p.all fun m =>
  p.countP (fun m' => m'.1 && m'.2.isPerm m.2) == p.countP fun m' => !m'.1 && m'.2.isPerm m.2
def bounded_by_signed_list_polynomial_verification (a : ℕ) (L : List ℕ) (p : signed_nat_list) : Bool := p.all fun m => m.2.all fun i => i < a || L.contains i
def is_witness (a : ℕ) (p : signed_nat_list) : Bool := p.bounded_by_signed_list_polynomial_verification a [] && !p.is_valid_partition
def pad_with_N (N : ℕ) (w : List signed_nat_list) : signed_nat_list := (false, List.replicate w.length N) ::
  w.zipIdx.flatMap fun c => c.1.map fun m => (m.1, m.2.filter (· < N) ++ List.replicate c.2 N)
end signed_nat_list

abbrev config_clause_construction : Type := List ℕ × List ℕ × List signed_nat_list × List (List signed_nat_list) × List (ℕ × ℕ × ℕ)

namespace config_clause_construction
variable (C : config_clause_construction)
def all_elements : List ℕ := C.1 ++ C.2.1
def config_valid_config_clause_construction (a N : ℕ) : Bool := C.1.length + a == N && C.2.2.1.length == C.2.1.length &&
  C.2.2.2.1.length == C.2.1.length && C.2.2.2.2.length == N + 1 && C.all_elements.all (fun i => N < i && C.all_elements.count i == 1) &&
  C.2.2.1.all (signed_nat_list.bounded_by_signed_list_polynomial_verification a C.all_elements) && C.2.2.2.1.all (fun c => c.all (signed_nat_list.bounded_by_signed_list_polynomial_verification a C.all_elements)) &&
  C.2.2.2.2.all fun t => C.all_elements.contains t.1 && C.all_elements.contains t.2.1 && C.all_elements.contains t.2.2
def clauses_list : List signed_nat_list := C.all_elements.map (fun i => [(false, [i, i + 1]), (true, [])]) ++ C.2.2.1 ++
  (C.2.2.1.zipIdx.flatMap fun r => C.2.2.2.1.zipIdx.map fun c =>
    (signed_nat_list.mul_polynomials_signed_list_polynomial_verification (C.2.1.map fun l => r.1.expand_by_count l) c.1).sub_2 (if r.2 = c.2 then [(false, [])] else [])) ++
  C.2.2.2.2.zipIdx.map fun t => [(false, [t.1.2.1, t.2]), (true, [t.1.1]), (false, [t.1.2.2])]
end config_clause_construction

abbrev problem_type : Type := signed_nat_list × List (signed_nat_list × signed_nat_list) × List config_clause_construction × List (signed_nat_list × signed_nat_list) × List (signed_nat_list × List signed_nat_list)

namespace problem_type
variable (P : problem_type)
def equations (N : ℕ) : List signed_nat_list := P.1 :: P.2.1.zipIdx.map fun d => (d.1.1.mul [(false, [N + 1 + d.2])]).sub_2 d.1.2
def sections_list : List (List ℕ) := (P.2.2.1.map fun C => C.all_elements.map (· + 1)).sections
def clauses_list : List signed_nat_list := P.2.2.1.flatMap config_clause_construction.clauses_list ++ P.2.2.2.1.map fun c => c.1.sub_2 c.2
def check (a N : ℕ) : Bool := P.1.bounded_by_signed_list_polynomial_verification (N + 1) [] && P.2.1.all (fun d => d.1.is_witness N && d.2.bounded_by_signed_list_polynomial_verification (N + 1) []) &&
  P.2.2.1.all (·.config_valid_config_clause_construction a N) && P.2.2.2.1.length == P.sections_list.length &&
  (P.2.2.2.1.zip P.sections_list).all (fun c => c.1.1.is_witness a && c.1.2.bounded_by_signed_list_polynomial_verification a c.2 && c.1.2.all fun m => m.2.any (a ≤ ·)) &&
  P.2.2.2.2.length == P.clauses_list.length && (P.2.2.2.2.zip P.clauses_list).all fun q =>
    q.1.1.is_witness N && ((q.1.1.mul q.2).sub_2 (signed_nat_list.mul_polynomials_signed_list_polynomial_verification q.1.2 (P.equations N))).is_valid_partition
end problem_type

def check_candidate (i : ℕ × ℕ × List signed_nat_list) (c : List problem_type) : Bool :=
  ((signed_nat_list.pad_with_N (i.1 + i.2.1) i.2.2).sub_2 (c.foldr (fun P q => P.1.mul q) [(false, [])])).is_valid_partition &&
    c.all (·.check i.1 (i.1 + i.2.1))
def check_decode_match (i c : ℕ) : Bool :=
  (decode i : Option (ℕ × ℕ × List signed_nat_list)).all fun i => (decode₂ (List problem_type) c).any (check_candidate i)
def total_search_exists : Prop := ∀ i, ∃ c, check_decode_match i c = true
def bounded_min_witness_sum (h : total_search_exists) (g : ℕ) : ℕ := ∑ i ∈ Finset.range (g + 1), Nat.find (h i)

def eval_ring_homomorphism_properties : Prop := ∀ p q : signed_nat_list, let ev := signed_nat_list.val (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ)
  ev (p ++ q) = ev p + ev q ∧ ev (p.sub_2 q) = ev p - ev q ∧ ev (p.mul q) = ev p * ev q ∧
    (∀ l, ev (p.expand_by_count l) = MvPolynomial.pderiv l (ev p)) ∧ (p.is_valid_partition = true ↔ ev p = 0) ∧
    (∀ (R : Type) [CommRing R] (x : ℕ → R), p.val x = MvPolynomial.aeval x (ev p)) ∧
    ∀ f : MvPolynomial ℕ ℤ, ∃ r : signed_nat_list, ev r = f ∧ r.length = ∑ m ∈ f.support, (f.coeff m).natAbs ∧
      ∀ m ∈ r, (m.2 : Multiset ℕ).toFinsupp ∈ f.support
def search_is_primitive_recursive_kahler_differential_scheme_theory_2 : Prop := Primrec₂ check_decode_match
def bounded_sum_computable_kahler_differential_scheme_theory_2 : Prop := search_is_primitive_recursive_kahler_differential_scheme_theory_2 → ∀ h, Computable (bounded_min_witness_sum h)

end bounded_height_framework.V.extended_scheme_height_properties
