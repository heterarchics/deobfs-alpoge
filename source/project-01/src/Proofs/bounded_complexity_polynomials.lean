import Proofs.tower_bound_hilbert_function
import Proofs.normalized_log_height
import Proofs.number_field_height_data
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace hilbert_function_degree_bounds.C
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.option_elimination_reduction
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (weighted_sum_sieve_parameters_and_approximation)
open Fintype (card)
noncomputable section

abbrev algebraic_dependence_evaluation (γ : Type) : Type 1 := ∀ (Ω : Type) [Field Ω], (γ → Ω) → Prop
abbrev tangent_space_structure (γ τ : Type) : Type 1 := ∀ (Ω : Type) [Field Ω], (γ → Ω) → MvPolynomial τ Ω
def invariant_under_equivalence {γ : Type} (g : ℕ) (P : algebraic_dependence_evaluation γ) : Prop := ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ g ∧ (∀ i, bounded_height_number_field_conditions g (Y i)) ∧ ∀ (Ω : Type) [Field Ω] (c : γ → Ω), P Ω c ↔ fiber_nonempty_noether_lemma_and_nullstellensatz Y c
def place_type_measure_minkowski_constructions {γ τ : Type} (g : ℕ) (p : tangent_space_structure γ τ) : Prop := ∃ R : MvPolynomial (τ ⊕ γ) ℤ, bounded_height_number_field_conditions g R ∧
  ∀ (Ω : Type) [Field Ω] (c : γ → Ω), p Ω c = aeval (Sum.elim X fun j => C (c j)) R
def main_result_6_2 {Ω : Type} [Field Ω] {N e : ℕ} (c : (Fin (N + 1) → Fin (e + 1)) → Ω) : MvPolynomial (Fin (N + 1)) Ω :=
  ∑ μ, c μ • height_chain_conjectures.extended_model Ω N e μ

structure bounded_complexity_polynomial_closure : Prop where
  mono : ∀ {γ τ g g'} {p : tangent_space_structure γ τ}, g ≤ g' → place_type_measure_minkowski_constructions g p → place_type_measure_minkowski_constructions g' p
  var : ∀ {γ τ} (t : τ), place_type_measure_minkowski_constructions (γ := γ) 1 fun _ _ _ => X t
  par : ∀ {γ τ} (j : γ), place_type_measure_minkowski_constructions (τ := τ) 1 fun _ _ c => C (c j)
  one : ∀ {γ τ}, place_type_measure_minkowski_constructions (γ := γ) (τ := τ) 0 fun _ _ _ => 1
  sub : ∀ {γ τ g} {p q : tangent_space_structure γ τ}, place_type_measure_minkowski_constructions g p → place_type_measure_minkowski_constructions g q → place_type_measure_minkowski_constructions (g + 1) fun Ω _ c => p Ω c - q Ω c
  mul : ∀ {γ τ g g'} {p q : tangent_space_structure γ τ}, place_type_measure_minkowski_constructions g p → place_type_measure_minkowski_constructions g' q → place_type_measure_minkowski_constructions (g + g') fun Ω _ c => p Ω c * q Ω c
  pow : ∀ {γ τ g} {p : tangent_space_structure γ τ} (k : ℕ), place_type_measure_minkowski_constructions g p → place_type_measure_minkowski_constructions (k * g) fun Ω _ c => p Ω c ^ k
  sum : ∀ {γ τ ι : Type} [Fintype ι] {g} {p : ι → tangent_space_structure γ τ}, (∀ i, place_type_measure_minkowski_constructions g (p i)) → place_type_measure_minkowski_constructions (g + card ι) fun Ω _ c => ∑ i, p i Ω c
  det : ∀ {γ τ ι : Type} [Fintype ι] [DecidableEq ι] {g} {p : ι → ι → tangent_space_structure γ τ}, (∀ i j, place_type_measure_minkowski_constructions g (p i j)) →
    place_type_measure_minkowski_constructions (card ι * (g + card ι)) fun Ω _ c => (Matrix.of fun i j => p i j Ω c).det
  bind : ∀ {γ τ τ' g g'} {p : tangent_space_structure γ τ} {q : τ → tangent_space_structure γ τ'}, place_type_measure_minkowski_constructions g p → (∀ t, place_type_measure_minkowski_constructions g' (q t)) →
    place_type_measure_minkowski_constructions (g * (g' + 2)) fun Ω _ c => bind₁ (fun t => q t Ω c) (p Ω c)
  main_result_6_2 : ∀ {γ N e} (j : (Fin (N + 1) → Fin (e + 1)) → γ), place_type_measure_minkowski_constructions ((e + 2) ^ (N + 2)) fun _ _ c => main_result_6_2 (c ∘ j)
structure bounded_complexity_predicate_closure : Prop where
  mono : ∀ {γ g g'} {P : algebraic_dependence_evaluation γ}, g ≤ g' → invariant_under_equivalence g P → invariant_under_equivalence g' P
  iff : ∀ {γ g} {P Q : algebraic_dependence_evaluation γ}, (∀ (Ω : Type) [Field Ω] c, P Ω c ↔ Q Ω c) → invariant_under_equivalence g P → invariant_under_equivalence g Q
  zero : ∀ {γ τ g} {p : tangent_space_structure γ τ}, place_type_measure_minkowski_constructions g p → invariant_under_equivalence g fun Ω _ c => p Ω c = 0
  ne : ∀ {γ τ : Type} [Fintype τ] {g} {p : tangent_space_structure γ τ}, place_type_measure_minkowski_constructions g p → invariant_under_equivalence (g + card τ + 2) fun Ω _ c => ∃ x, eval x (p Ω c) ≠ 0
  and : ∀ {γ g g'} {P Q : algebraic_dependence_evaluation γ}, invariant_under_equivalence g P → invariant_under_equivalence g' Q → invariant_under_equivalence (g + g') fun Ω _ c => P Ω c ∧ Q Ω c
  all : ∀ {γ ι : Type} [Fintype ι] {g} {P : ι → algebraic_dependence_evaluation γ}, (∀ i, invariant_under_equivalence g (P i)) → invariant_under_equivalence (card ι * g) fun Ω _ c => ∀ i, P i Ω c
  ex : ∀ {γ ι : Type} [Fintype ι] {g} {P : algebraic_dependence_evaluation (γ ⊕ ι)}, invariant_under_equivalence g P → invariant_under_equivalence (g + card ι) fun Ω _ c => ∃ y, P Ω (Sum.elim c y)
  multi_poly_index_map : ∀ {γ γ' g} {P : algebraic_dependence_evaluation γ} (j : γ → γ'), invariant_under_equivalence g P → invariant_under_equivalence g fun Ω _ c => P Ω (c ∘ j)
def lattice_pair_bound : Prop := ∀ (γ : Type) [Fintype γ] (g : ℕ) (P : algebraic_dependence_evaluation (Option γ)) (c : γ → dual_algebraic_closure_Q) (H : ℝ), card γ ≤ g → invariant_under_equivalence g P → 1 ≤ H →
  (∀ j, weighted_sum_sieve_parameters_and_approximation ![1, c j] ≤ H) → (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra dual_algebraic_closure_Q Ω] (a : Ω),
    P Ω (fun o => o.elim a fun j => algebraMap dual_algebraic_closure_Q Ω (c j)) → IsAlgebraic dual_algebraic_closure_Q a) →
  ∃ s : Finset dual_algebraic_closure_Q, s.card ≤ T 6 g ∧ (∀ a ∈ s, weighted_sum_sieve_parameters_and_approximation ![1, a] ≤ (T 6 g : ℕ) * H) ∧ ∀ a, P dual_algebraic_closure_Q (fun o => o.elim a c) → a ∈ s
def list_extension_existence : Prop := ∀ (γ ι : Type) [Fintype γ] [Fintype ι] (g : ℕ) (P : algebraic_dependence_evaluation (γ ⊕ ι)) (E : algebraic_dependence_evaluation (ι ⊕ ι)) (c : γ → dual_algebraic_closure_Q) (H : ℝ),
  card γ + card ι ≤ g → invariant_under_equivalence g P → invariant_under_equivalence g E → 1 ≤ H → (∀ j, weighted_sum_sieve_parameters_and_approximation ![1, c j] ≤ H) →
  (∀ (Ω : Type) [Field Ω], Equivalence fun x y => E Ω (Sum.elim x y)) →
  (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra dual_algebraic_closure_Q Ω] (x : ι → Ω), P Ω (Sum.elim (algebraMap dual_algebraic_closure_Q Ω ∘ c) x) →
    ∃ y : ι → dual_algebraic_closure_Q, E Ω (Sum.elim x (algebraMap dual_algebraic_closure_Q Ω ∘ y))) →
  ∀ x, P dual_algebraic_closure_Q (Sum.elim c x) → ∃ y, E dual_algebraic_closure_Q (Sum.elim x y) ∧ ∀ i, weighted_sum_sieve_parameters_and_approximation ![1, y i] ≤ (T 20 g : ℕ) * H
def number_field_extension_bound_polynomial_degree_height_tower : Prop := ∀ (γ ι K : Type) [Fintype γ] [Fintype ι] [Field K] [NumberField K] (g : ℕ) (P : algebraic_dependence_evaluation (γ ⊕ ι)) (c : γ → K)
  (σ : K →+* dual_algebraic_closure_Q) (x : ι → dual_algebraic_closure_Q), card ι ≤ g → invariant_under_equivalence g P → P dual_algebraic_closure_Q (Sum.elim (σ ∘ c) x) → ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra K E) (y : ι → E), Module.finrank K E ≤ T 8 g ∧ P E (Sum.elim (algebraMap K E ∘ c) y)

end
end hilbert_function_degree_bounds.C
