import Proofs.parametrized_structure_bundle

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable
open scoped Classical

def countable_compactness_principle : Prop := ∀ E : ℕ → List signed_nat_list, (∀ N, ∃ x, ∀ i ≤ N, satisfiable_by_interleave (E i) x) → ∃ x, ∀ i, satisfiable_by_interleave (E i) x

structure model_theory_axioms : Prop where
  embed (ι k : Type) [Countable ι] [Field k] [CharZero k] (x : ι → k) : ∃ x' : ι → ℂ, equivalent_characters x x'
  shadow (E : List signed_nat_list) (x x' : ℕ → ℂ) : equivalent_characters x x' → satisfiable_by_interleave E x → satisfiable_by_interleave E x'
  witness (E : List signed_nat_list) (x : ℕ → ℂ) : satisfiable_by_interleave E x → ∃ y, (∀ c ∈ E, c.val (matrix_patch x y) = 0) ∧
    ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y i)
  free (x x' : ℕ → ℂ) (t t' : ℂ) : equivalent_characters x x' → Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t →
    Transcendental (IntermediateField.adjoin ℚ (Set.range x')) t' → equivalent_characters (cons_nat t x) (cons_nat t' x')
  relation (x : ℕ → ℂ) (t : ℂ) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) t ↔
    ∃ p : signed_nat_list, p.val (cons_nat t x) = 0 ∧ ∃ t', p.val (cons_nat t' x) ≠ 0
  avoid (ι : Type) [Countable ι] (x : ι → ℂ) (Z : Set ℂ) : Z.Countable →
    ∃ t ∉ Z, Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t

def local_nonvanishing_witness : Prop := ∀ (E : List signed_nat_list) (x : ℕ → ℂ), ¬satisfiable_by_interleave E x → ∃ (A : List signed_nat_list) (d : signed_nat_list),
  (∀ c ∈ A, c.val x = 0) ∧ d.val x ≠ 0 ∧ ∀ x', (∀ c ∈ A, c.val x' = 0) → d.val x' ≠ 0 → ¬satisfiable_by_interleave E x'

def theta_map_rational_linear : Prop := ∀ (E : List signed_nat_list) (x : ℕ → ℂ), satisfiable_by_interleave E x → ∃ (A w r : List signed_nat_list) (d : signed_nat_list) (n : ℕ),
  (∀ c ∈ A, c.val x = 0) ∧ d.val x ≠ 0 ∧ ∀ x' : ℕ → ℂ, (∀ c ∈ A, c.val x' = 0) → d.val x' ≠ 0 → ∀ θ : ℂ,
    d.val x' * θ ^ (n + 1) + ((List.range (n + 1)).map fun i => (w.getD i []).val x' * θ ^ i).sum = 0 →
      ∀ c ∈ E, c.val (matrix_patch x' fun i => (r.getD i []).val (cons_nat θ x') / d.val x') = 0

def computable_negation_closure : Prop := ∀ (α : Type) [Primcodable α] (R : α → (ℕ → ℂ) → Prop), arithmetically_definable_computable_polynomial_axioms_and_schanuel R →
  arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => ¬R a x

def computable_fin_encoding : Prop := ∀ (α : Type) [Primcodable α] (S : α × ℕ → (ℕ → ℂ) → Prop), arithmetically_definable_computable_polynomial_axioms_and_schanuel S →
  (∀ a x, ∃ c, S (a, c) x) → ∃ N : α → ℕ, Computable N ∧ ∀ a x, ∃ c ≤ N a, S (a, c) x

def main_theorems_and_valuation_conditions : Prop := ∃ W : ℕ → ℕ, admissible_growth W ∧ ∀ (E : List signed_nat_list) (x : ℕ → ℂ), ∃ p : signed_nat_list, encode p ≤ W (encode E) ∧
  (∃ t, p.val (cons_nat t x) ≠ 0) ∧ ((∀ t, satisfiable_by_interleave E (cons_nat t x) → p.val (cons_nat t x) = 0) ∨
    ∀ t, ¬satisfiable_by_interleave E (cons_nat t x) → p.val (cons_nat t x) = 0)

structure encoding_axioms : Prop where
  ratio_map (E : List signed_nat_list) : E.length ≤ encode E ∧ ∀ c ∈ E, encode c ≤ encode E
  code (c : signed_nat_list) : c.length ≤ encode c ∧ ∀ m ∈ c, m.2.length ≤ encode c ∧ ∀ i ∈ m.2, i < encode c
  list : ∃ G : ℕ → ℕ, admissible_growth G ∧ ∀ (β : Type) [Primcodable β] (l : List β) (b : ℕ), l.length ≤ b →
    (∀ a ∈ l, encode a ≤ b) → encode l ≤ G b
  prog (α β : Type) [Primcodable α] [Primcodable β] (f : α → β) : Computable f →
    ∃ G : ℕ → ℕ, admissible_growth G ∧ ∀ a b, encode a ≤ b → encode (f a) ≤ G b
  of_target (E : List signed_nat_list) (x x' : ℕ → ℂ) : (∀ i < encode E, x i = x' i) → satisfiable_by_interleave E x → satisfiable_by_interleave E x'
  mv_poly_size (V : Type) (c : signed_nat_list) (v : ℕ → Option V) : mv_poly_size (c.val fun i => (v i).elim 0 (X : V → MvPolynomial V ℤ)) ≤
    2 * encode c

structure computable_complexity_class (G : ℕ → ℕ) : Prop where
  pure (V : Type) (p : Prop) (b : ℕ) : bounded_complexity_transcendence_main_implications (G b) fun _ : V → ℂ => p
  zero (V : Type) (p : MvPolynomial V ℤ) (b : ℕ) : mv_poly_size p ≤ b → bounded_complexity_transcendence_main_implications (G b) fun y : V → ℂ => aeval y p = 0
  not (V : Type) (R : (V → ℂ) → Prop) (b : ℕ) : bounded_complexity_transcendence_main_implications b R → bounded_complexity_transcendence_main_implications (G b) fun y => ¬R y
  all (V J : Type) [Finite J] (R : J → (V → ℂ) → Prop) (b : ℕ) : Nat.card J ≤ b → (∀ j, bounded_complexity_transcendence_main_implications b (R j)) →
    bounded_complexity_transcendence_main_implications (G b) fun y => ∀ j, R j y
  ex (V W : Type) (R : (V ⊕ W → ℂ) → Prop) (b : ℕ) : bounded_complexity_transcendence_main_implications b R → bounded_complexity_transcendence_main_implications (G b) fun y => ∃ a, R (Sum.elim y a)
  order (V : Type) (R : (V → ℂ) → Prop) (e : V → ℕ) (b : ℕ) : bounded_complexity_transcendence_main_implications b R → (∀ v, e v ≤ b) →
    ∃ E : List signed_nat_list, encode E ≤ G b ∧ ∀ x : ℕ → ℂ, R (x ∘ e) ↔ satisfiable_by_interleave E x

def complexity_class_exists : Prop := ∃ G : ℕ → ℕ, admissible_growth G ∧ computable_complexity_class G

structure forcing_relation_axioms : Prop where
  pure {Γ : reduction_problem_data} (p : Γ.P → Prop) : norm_decomposition Γ fun π _ => p π
  not {Γ R} : norm_decomposition Γ R → norm_decomposition Γ fun π x => ¬R π x
  and {Γ R S} : norm_decomposition Γ R → norm_decomposition Γ S → norm_decomposition Γ fun π x => R π x ∧ S π x
  or {Γ R S} : norm_decomposition Γ R → norm_decomposition Γ S → norm_decomposition Γ fun π x => R π x ∨ S π x
  imp {Γ R S} : norm_decomposition Γ R → norm_decomposition Γ S → norm_decomposition Γ fun π x => R π x → S π x
  iff {Γ R S} : norm_decomposition Γ R → norm_decomposition Γ S → norm_decomposition Γ fun π x => R π x ↔ S π x
  h_defs_field {Γ : reduction_problem_data} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop} : uniform_measure_bound J → (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ)
    (j : ∀ π, J (ρ.par π)), norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → norm_decomposition Γ fun π x => ∀ j, R π x j
  h_def_8 {Γ : reduction_problem_data} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop} : uniform_measure_bound J → (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ)
    (j : ∀ π, J (ρ.par π)), norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → norm_decomposition Γ fun π x => ∃ j, R π x j
  chain_tails_transfer {Γ : reduction_problem_data} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} : admissible_growth n → (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ)
    (j : Γ'.P → ℕ), admissible_growth j → norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → norm_decomposition Γ fun π x => ∀ j ≤ n π, R π x j
  bracket_action_comp {Γ : reduction_problem_data} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} : admissible_growth n → (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ)
    (j : Γ'.P → ℕ), admissible_growth j → norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → norm_decomposition Γ fun π x => ∃ j ≤ n π, R π x j
  h_congr_step {Γ : reduction_problem_data} {Y W r h} {R : ∀ π x, Y π x → Prop} : (norm_decomposition (Γ.color_count W) fun π x => ∃ a, r π x.1 a x.2) →
    (norm_decomposition (Γ.ext Y W r h) fun π x => R π x.1 x.2) → norm_decomposition Γ fun π x => ∃ a, R π x a
  base_change_property {Γ : reduction_problem_data} {Y W r h} {R : ∀ π x, Y π x → Prop} {R' : ∀ π, Γ.X π → (W π → ℂ) → Prop} :
    (norm_decomposition (Γ.color_count W) fun π x => R' π x.1 x.2) → (∀ π x a y, r π x a y → (R π x a ↔ R' π x y)) →
      norm_decomposition (Γ.ext Y W r h) fun π x => R π x.1 x.2
  h_congr_2 {Γ : reduction_problem_data} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} : (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ)
    (a : ∀ π, Γ'.X π → W (ρ.par π) → ℂ), is_section_with_fiber Γ' (fun π => W (ρ.par π)) a →
      norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → norm_decomposition Γ fun π x => ∃ a, R π x a
  h_wide_submodule {Γ : reduction_problem_data} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} : (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ)
    (a : ∀ π, Γ'.X π → W (ρ.par π) → ℂ), is_section_with_fiber Γ' (fun π => W (ρ.par π)) a →
      norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → norm_decomposition Γ fun π x => ∀ a, R π x a
  h_zero_result {Γ : reduction_problem_data} {R : ∀ π, Γ.X π → ℂ → Prop} : (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), is_section_transcendence_main_implications Γ' a →
    norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → norm_decomposition Γ fun π x => ∃ a, R π x a
  h_congr {Γ : reduction_problem_data} {R : ∀ π, Γ.X π → ℂ → Prop} : (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), is_section_transcendence_main_implications Γ' a →
    norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → norm_decomposition Γ fun π x => ∀ a, R π x a
  given {Γ : reduction_problem_data} {R} {S : ∀ π x, R π x → Prop} : norm_decomposition Γ R → (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ)
    (h : ∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)), norm_decomposition Γ' fun π x => S (ρ.par π) (ρ.pt x) (h π x)) →
      norm_decomposition Γ fun π x => ∃ h, S π x h
  h_greedy_fix {Γ : reduction_problem_data} {R S : ∀ π, Γ.X π → Prop} : norm_decomposition Γ R → (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ),
    (∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)) → norm_decomposition Γ' fun π x => S (ρ.par π) (ρ.pt x)) → norm_decomposition Γ fun π x => R π x ∧ S π x
  var {Γ : reduction_problem_data} (W : Γ.P → Type) : is_section_with_fiber (Γ.color_count W) W fun _ x => x.2
  zero {Γ : reduction_problem_data} {W : Γ.P → Type} (p : ∀ π, MvPolynomial (W π) ℤ) : (admissible_growth fun π => mv_poly_size (p π)) →
    norm_decomposition (Γ.color_count W) fun π x => aeval x.2 (p π) = 0
  subst {Γ : reduction_problem_data} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} {a} :
    (norm_decomposition (Γ.color_count W) fun π x => R π x.1 x.2) → is_section_with_fiber Γ W a → norm_decomposition Γ fun π x => R π x (a π x)
  T_r_determine_point {P : Type} [has_nat_size P] {V : P → Type} {R} : bundle_section_predicate V R → ∀ π y y', equivalent_characters y y' → R π y → R π y'

structure definable_complex_functions_axioms : Prop where
  graph {Γ : reduction_problem_data} {φ : ∀ π, Γ.X π → ℂ} : (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), is_section_transcendence_main_implications Γ' a →
    norm_decomposition Γ' fun π x => a π x = φ (ρ.par π) (ρ.pt x)) → is_section_transcendence_main_implications Γ φ
  eq {Γ φ ψ} : is_section_transcendence_main_implications Γ φ → is_section_transcendence_main_implications Γ ψ → norm_decomposition Γ fun π x => φ π x = ψ π x
  ne {Γ φ ψ} : is_section_transcendence_main_implications Γ φ → is_section_transcendence_main_implications Γ ψ → norm_decomposition Γ fun π x => φ π x ≠ ψ π x
  zero {Γ} : is_section_transcendence_main_implications Γ fun _ _ => 0
  one {Γ} : is_section_transcendence_main_implications Γ fun _ _ => 1
  nat {Γ : reduction_problem_data} {n : Γ.P → ℕ} : admissible_growth n → is_section_transcendence_main_implications Γ fun π _ => n π
  int {Γ : reduction_problem_data} {n : Γ.P → ℤ} : admissible_growth n → is_section_transcendence_main_implications Γ fun π _ => n π
  add {Γ φ ψ} : is_section_transcendence_main_implications Γ φ → is_section_transcendence_main_implications Γ ψ → is_section_transcendence_main_implications Γ fun π x => φ π x + ψ π x
  sub {Γ φ ψ} : is_section_transcendence_main_implications Γ φ → is_section_transcendence_main_implications Γ ψ → is_section_transcendence_main_implications Γ fun π x => φ π x - ψ π x
  neg {Γ φ} : is_section_transcendence_main_implications Γ φ → is_section_transcendence_main_implications Γ fun π x => -φ π x
  mul {Γ φ ψ} : is_section_transcendence_main_implications Γ φ → is_section_transcendence_main_implications Γ ψ → is_section_transcendence_main_implications Γ fun π x => φ π x * ψ π x
  inv {Γ φ} : is_section_transcendence_main_implications Γ φ → is_section_transcendence_main_implications Γ fun π x => (φ π x)⁻¹
  div {Γ φ ψ} : is_section_transcendence_main_implications Γ φ → is_section_transcendence_main_implications Γ ψ → is_section_transcendence_main_implications Γ fun π x => φ π x / ψ π x
  pow {Γ : reduction_problem_data} {φ} {n : Γ.P → ℕ} : is_section_transcendence_main_implications Γ φ → admissible_growth n → is_section_transcendence_main_implications Γ fun π x => φ π x ^ n π
  ite {Γ R φ ψ} [∀ π x, Decidable (R π x)] : norm_decomposition Γ R → is_section_transcendence_main_implications Γ φ → is_section_transcendence_main_implications Γ ψ →
    is_section_transcendence_main_implications Γ fun π x => if R π x then φ π x else ψ π x
  sum {Γ : reduction_problem_data} {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} : (admissible_growth fun π => (s π).card) →
    (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      is_section_transcendence_main_implications Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) → is_section_transcendence_main_implications Γ fun π x => ∑ j ∈ s π, φ π x j
  prod {Γ : reduction_problem_data} {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} : (admissible_growth fun π => (s π).card) →
    (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      is_section_transcendence_main_implications Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) → is_section_transcendence_main_implications Γ fun π x => ∏ j ∈ s π, φ π x j
  det {Γ : reduction_problem_data} {n : Γ.P → ℕ} {M : ∀ π, Γ.X π → Matrix (Fin (n π)) (Fin (n π)) ℂ} : admissible_growth n →
    (is_section_with_fiber Γ (fun π => Fin (n π) × Fin (n π)) fun π x j => M π x j.1 j.2) → is_section_transcendence_main_implications Γ fun π x => (M π x).det
  aeval {Γ : reduction_problem_data} {W : Γ.P → Type} {a} (p : ∀ π, MvPolynomial (W π) ℤ) : (admissible_growth fun π => mv_poly_size (p π)) → is_section_with_fiber Γ W a →
    is_section_transcendence_main_implications Γ fun π x => aeval (a π x) (p π)
  elim {Γ : reduction_problem_data} {W W' : Γ.P → Type} {a a'} : is_section_with_fiber Γ W a → is_section_with_fiber Γ W' a' →
    is_section_with_fiber Γ (fun π => W π ⊕ W' π) fun π x => Sum.elim (a π x) (a' π x)
  indep {Γ : reduction_problem_data} {I J : Γ.P → Type} {a : ∀ π, Γ.X π → I π → J π → ℂ} : uniform_measure_bound I → uniform_measure_bound J →
    (is_section_with_fiber Γ (fun π => I π × J π) fun π x j => a π x j.1 j.2) → norm_decomposition Γ fun π x => LinearIndependent ℂ (a π x)

def uniform_finite_solution_bound : Prop := ∀ (Γ : reduction_problem_data) (R : ∀ π, Γ.X π → ℂ → Prop), (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ)
  (a : ∀ π, Γ'.X π → ℂ), is_section_transcendence_main_implications Γ' a → norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → ∃ c : Γ.P → ℕ, admissible_growth c ∧
    ∀ π x, {t | R π x t}.Countable → {t | R π x t}.Finite ∧ {t | R π x t}.ncard ≤ c π

def braid_monodromy_data : Prop := ∀ (P : Type) [has_nat_size P] (V κ : P → Type) (a : ∀ π, κ π → V π) (R : ∀ π, (V π → ℂ) → Prop), uniform_measure_bound κ →
  bundle_section_predicate V R → ∃ c : P → ℕ, admissible_growth c ∧ ∀ π (y : V π → ℂ) (v : V π), R π y →
    {t | ∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t}.Countable → ∃ p : MvPolynomial (Option (κ π)) ℤ, mv_poly_size p ≤ c π ∧
      aeval (fun o : Option (κ π) => o.elim (y v) (y ∘ a π)) p = 0 ∧
        ∃ t, aeval (fun o : Option (κ π) => o.elim t (y ∘ a π)) p ≠ 0

def main_implication_chain_transcendence_main_implications : Prop := hypotheses → model_theory_axioms → countable_compactness_principle
def master_bundle_implies_model_theory_axioms : Prop := hypotheses → model_theory_axioms
def second_implication_transcendence_main_implications : Prop := hypotheses → model_theory_axioms → countable_compactness_principle → local_nonvanishing_witness
def prop_c_alias_implication : Prop := hypotheses → model_theory_axioms → local_nonvanishing_witness → theta_map_rational_linear
def mv_poly_degree_monotonicity : Prop := hypotheses → countable_compactness_principle → local_nonvanishing_witness → theta_map_rational_linear → computable_negation_closure
def iterate_sequence_computability : Prop := hypotheses → countable_compactness_principle → computable_negation_closure → computable_fin_encoding
def implication_height_properties : Prop := hypotheses → encoding_axioms
def arith_definability_transfer : Prop := hypotheses → model_theory_axioms → encoding_axioms → countable_compactness_principle → computable_negation_closure → computable_fin_encoding → main_theorems_and_valuation_conditions
def implication_chain_e_transcendence_main_implications : Prop := hypotheses → encoding_axioms → computable_negation_closure → complexity_class_exists
def implication_chain_f_transcendence_main_implications_2 : Prop := model_theory_axioms → encoding_axioms → complexity_class_exists → forcing_relation_axioms
def implication_chain_g_transcendence_main_implications_2 : Prop := hypotheses → forcing_relation_axioms → definable_complex_functions_axioms
def prop_imp_chain_h_transcendence_main_implications : Prop := hypotheses → encoding_axioms → main_theorems_and_valuation_conditions → complexity_class_exists → forcing_relation_axioms → uniform_finite_solution_bound
def braid_monodromy_implication_chain : Prop := hypotheses → encoding_axioms → main_theorems_and_valuation_conditions → complexity_class_exists → forcing_relation_axioms → definable_complex_functions_axioms → braid_monodromy_data

end bounded_height_framework.algebraic_independence_bounding
