import Proofs.countable_compactness_encoding
import Proofs.valuation_height_axioms
import Proofs.valuation_reduced_basis

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable Module reduced_basis_valuation
open scoped Classical

section
variable {k : Type} [Field k]

def step_case (N : ℕ) (y : k) (z : ℕ → k) : Prop := ∃ M ≤ N, ∃ q : signed_nat_list, encode q ≤ N ∧ (M + 1 : ℕ) * y = q.val (cons_nat y⁻¹ z)

variable (r : ℕ) (x : ℕ → k)

def step_indicator_diff_orthogonal_pair_lattice_steps (i : ℕ) : k := if i < 2 * r then x i else 0

def consistency_structure : Prop := (∃ i < r, x (2 * i) ≠ 0) ∧ ∃ i < r, x (2 * i + 1) ≠ 0

def nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 (m n N : ℕ) : Prop := ∃ f ≠ (0 : k), ∀ i < r, ∀ j ≤ 2 * r, ∀ l < r, x (2 * i) * cons_nat 1 x j = 0 ∨
  step_case N (f * x (2 * l + 1) ^ (m * n + 1) / (x (2 * i) ^ (m * n) * cons_nat 1 x j ^ n)) fun u =>
    if u % 2 = 0 then step_indicator_diff_orthogonal_pair_lattice_steps r x u / x (2 * i) else cons_nat 1 (step_indicator_diff_orthogonal_pair_lattice_steps r x) (u / 2) / cons_nat 1 x j

def diophantine_approximation_condition_transcendence_main_implications (n N : ℕ) (γ : ℕ → k) (τ : k) : Prop := ∃ f ≠ (0 : k), ∀ l < r, ∀ i < r, ∀ e ≤ 1, x (2 * l + 1) = 0 ∨
  step_case N (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n) fun u =>
    if u % 2 = 0 then γ (u / 2) else step_indicator_diff_orthogonal_pair_lattice_steps r x u / x (2 * l + 1)

end

def logarithmic_supremum (L : Type) {Ω ι : Type} [Field L] [Field Ω] [Algebra L Ω] (τ : Ω) (a : ι → Ω) : ℝ :=
  step_mean fun b : ring_hom_data L τ => Real.log (⨆ i, (b.1 (a i) : ℝ))

def Proj (E : List signed_nat_list) (r : ℕ) (x : ℕ → ℂ) : Prop := ∃ y : ℕ → ℂ, satisfiable_by_interleave E fun i => if i < 2 * r then x i else y i

def existence_with_nonvanishing (E : List signed_nat_list) (r n N : ℕ) : Prop := ∃ (γ : ℕ → ℂ) (p : signed_nat_list), encode p ≤ N ∧
  (∃ τ, p.val (cons_nat τ γ) ≠ 0) ∧ ∀ τ, p.val (cons_nat τ γ) ≠ 0 → ∃ x, Proj E r x ∧ consistency_structure r x ∧ diophantine_approximation_condition_transcendence_main_implications r x n N γ τ

def implies_for_all_valuation_extensions (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (τ : Ω), transcendental_extension_setup L τ → p L Ω τ

structure integral_dependence_axioms : Prop where
  mono {k : Type} [Field k] {N N' : ℕ} {y : k} {z} : N ≤ N' → step_case N y z → step_case N' y z
  map {k k' : Type} [Field k] [Field k'] (σ : k →+* k') {N : ℕ} {y : k} {z} : step_case N (σ y) (σ ∘ z) ↔ step_case N y z
  ex {k : Type} [Field k] [CharZero k] (y : k) (z : ℕ → k) : IsIntegral (Algebra.adjoin ℚ (Set.range z)) y ↔
    ∃ N, step_case N y z
  le {k : Type} [Field k] {N : ℕ} {y : k} {z} (v : AbsoluteValue k ℝ) : step_case N y z → (∀ u, v (z u) ≤ 1) →
    v (N + 1).factorial * v y ≤ (N + 2).factorial ∧ (IsNonarchimedean v → v (N + 1).factorial * v y ≤ 1)

def main_dichotomy_transcendence_main_implications : Prop := ∀ (r m : ℕ) (x : ℕ → ℂ), consistency_structure r x → (∃ n N, nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 r x m n N) ∨ ¬implies_for_all_valuation_extensions fun L Ω _ _ _ τ =>
  ∀ x' : ℕ → Ω, equivalent_characters (step_indicator_diff_orthogonal_pair_lattice_steps r x) x' → logarithmic_supremum L τ (fun i : Fin r => x' (2 * i + 1)) ≤ logarithmic_supremum L τ fun i : Fin r => x' (2 * i)

def height_inequality_implies_approximation_transcendence_main_implications_2 : Prop := implies_for_all_valuation_extensions fun L Ω _ _ _ τ => ∀ (r : ℕ) (x : ℕ → Ω), consistency_structure r x →
  logarithmic_supremum L τ (fun i : Fin r => x (2 * i)) < logarithmic_supremum L τ (fun i : Fin r => x (2 * i + 1)) →
    ∃ (n N : ℕ) (γ : ℕ → L), diophantine_approximation_condition_transcendence_main_implications r x n N (fun i => algebraMap L Ω (γ i)) τ

def approximation_implies_height_inequality : Prop := implies_for_all_valuation_extensions fun L Ω _ _ _ τ => ∀ (r n N : ℕ) (x : ℕ → Ω) (γ : ℕ → L), consistency_structure r x →
  diophantine_approximation_condition_transcendence_main_implications r x n N (fun i => algebraMap L Ω (γ i)) τ →
    logarithmic_supremum L τ (fun i : Fin r => x (2 * i)) < logarithmic_supremum L τ fun i : Fin r => x (2 * i + 1)

def infinite_place_bounds : Prop := ∀ (γ : ℕ → ℂ) (τ : ℂ), Transcendental (IntermediateField.adjoin ℚ (Set.range γ)) τ →
  ∃ L : Subfield ℂ, transcendental_extension_setup L τ ∧ ∀ i, γ i ∈ L

structure closure_properties_package : Prop where
  proj : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (a : List signed_nat_list × ℕ) x => Proj a.1 a.2 x
  restrict_theta_to_j : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (r : ℕ) x => consistency_structure r x
  pos : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (a : ℕ × ℕ × ℕ × ℕ) x => nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 a.1 x a.2.1 a.2.2.1 a.2.2.2
  neg : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (a : List signed_nat_list × ℕ × ℕ × ℕ) z => ∃ x, Proj a.1 a.2.1 x ∧ consistency_structure a.2.1 x ∧
    diophantine_approximation_condition_transcendence_main_implications a.2.1 x a.2.2.1 a.2.2.2 (fun i => z (i + 1)) (z 0)
  h_arith_definable : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (a : List signed_nat_list × ℕ × ℕ × ℕ) _ => existence_with_nonvanishing a.1 a.2.1 a.2.2.1 a.2.2.2

def combined_dichotomy_with_projection : Prop := ∀ (E : List signed_nat_list) (r m : ℕ) (x : ℕ → ℂ), Proj E r x → consistency_structure r x →
  ∃ n N, nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 r x m n N ∨ existence_with_nonvanishing E r n N

def uniform_bound_existence_transcendence_main_implications_3 : Prop := ∃ W : ℕ → ℕ, admissible_growth W ∧ ∀ (E : List signed_nat_list) (r m : ℕ), (∀ (L : Subfield ℂ) (τ : ℂ), transcendental_extension_setup L τ →
  ∀ x, Proj E r x → consistency_structure r x → logarithmic_supremum L τ (fun i : Fin r => x (2 * i + 1)) ≤ logarithmic_supremum L τ fun i : Fin r => x (2 * i)) →
    ∀ x, Proj E r x → consistency_structure r x → ∃ n, nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 r x m n (W (encode E + r + m))

structure valuation_data_valuation_norm_height_bounds (V : Type) : Type 1 where
  k : Type
  [field : Field k]
  φ : V → k
  v : AbsoluteValue k ℝ

attribute [instance] valuation_data_valuation_norm_height_bounds.field

section
variable {P : Type} [has_nat_size P] (V : P → Type)

structure polynomial_data_structure (φ : ∀ π (τ : valuation_data_valuation_norm_height_bounds (V π)), τ.k) : Prop where
  map : ∀ π (τ τ' : valuation_data_valuation_norm_height_bounds (V π)) (σ : τ.k →+* τ'.k), τ'.φ = σ ∘ τ.φ → φ π τ' = σ (φ π τ)
  cutoff_function_def : is_section_transcendence_main_implications ((reduction_problem_data.lift_to_extended_index P).color_count V) fun π x => φ π ⟨ℂ, x.2, .trivial⟩

def indexed_compatible_family (I : P → Type) (φ : ∀ π (τ : valuation_data_valuation_norm_height_bounds (V π)), I π → τ.k) : Prop :=
  uniform_measure_bound I ∧ polynomial_data_structure (fun p : Σ π, I π => V p.1) fun p τ => φ p.1 τ p.2

def grid_index_type (f : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ) : Prop := ∃ I J S T, indexed_compatible_family V I S ∧ indexed_compatible_family V J T ∧ ∀ π τ, T π τ ≠ 0 ∧
  f π τ = (⨆ i, τ.v (S π τ i)) / ⨆ j, τ.v (T π τ j)

def is_log_ratio_of_suprema (f : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ) : Prop := ∃ I J S T, ∃ n : P → ℕ, admissible_growth n ∧ indexed_compatible_family V I S ∧ indexed_compatible_family V J T ∧ ∀ π τ,
  S π τ ≠ 0 ∧ T π τ ≠ 0 ∧ (n π + 1) * f π τ = Real.log (⨆ i, τ.v (S π τ i)) - Real.log (⨆ j, τ.v (T π τ j))

def thin_condition {V κ : Type} (a : κ → V) (R : (V → ℂ) → Prop) : Prop := ∀ c, {y | R y ∧ y ∘ a = c}.Countable

end

def uniformly_satisfies {P : Type} [has_nat_size P] (J : P → Type) (p : ∀ (P' : Type) [has_nat_size P'] (ρ : P' → P), (∀ π, J (ρ π)) → Prop) :
    Prop := ∀ (P' : Type) [has_nat_size P'] (ρ : P' → P), admissible_growth ρ → ∀ j, p P' ρ j

structure measurable_function_class : Prop where
  pull {P P' : Type} [has_nat_size P] [has_nat_size P'] {V : P → Type} {φ} {ρ : P' → P} : polynomial_data_structure V φ → admissible_growth ρ →
    polynomial_data_structure (fun π => V (ρ π)) fun π => φ (ρ π)
  atom {P : Type} [has_nat_size P] {V : P → Type} (a : ∀ π, V π) : polynomial_data_structure V fun π τ => τ.φ (a π)
  nat {P : Type} [has_nat_size P] {V : P → Type} {n : P → ℕ} : admissible_growth n → polynomial_data_structure V fun π _ => n π
  zero {P : Type} [has_nat_size P] {V : P → Type} : polynomial_data_structure V fun _ _ => 0
  one {P : Type} [has_nat_size P] {V : P → Type} : polynomial_data_structure V fun _ _ => 1
  add {P : Type} [has_nat_size P] {V : P → Type} {f g} : polynomial_data_structure V f → polynomial_data_structure V g → polynomial_data_structure V fun π τ => f π τ + g π τ
  sub {P : Type} [has_nat_size P] {V : P → Type} {f g} : polynomial_data_structure V f → polynomial_data_structure V g → polynomial_data_structure V fun π τ => f π τ - g π τ
  mul {P : Type} [has_nat_size P] {V : P → Type} {f g} : polynomial_data_structure V f → polynomial_data_structure V g → polynomial_data_structure V fun π τ => f π τ * g π τ
  div {P : Type} [has_nat_size P] {V : P → Type} {f g} : polynomial_data_structure V f → polynomial_data_structure V g → polynomial_data_structure V fun π τ => f π τ / g π τ
  pow {P : Type} [has_nat_size P] {V : P → Type} {f} {n : P → ℕ} : polynomial_data_structure V f → admissible_growth n → polynomial_data_structure V fun π τ => f π τ ^ n π
  cases {P : Type} [has_nat_size P] {V : P → Type} {f : ∀ π (τ : valuation_data_valuation_norm_height_bounds (V π)), τ.k} (p : P → Prop) :
    (polynomial_data_structure (fun π : {π // p π} => V π.1) fun π => f π.1) → (polynomial_data_structure (fun π : {π // ¬p π} => V π.1) fun π => f π.1) → polynomial_data_structure V f
  elim {P : Type} [has_nat_size P] {V I J : P → Type} {f : ∀ π (τ : valuation_data_valuation_norm_height_bounds (V π)), I π ⊕ J π → τ.k} (j : ∀ π, I π ⊕ J π) :
    (uniformly_satisfies I fun _ _ ρ i => polynomial_data_structure (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inl (i π))) →
    (uniformly_satisfies J fun _ _ ρ i => polynomial_data_structure (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inr (i π))) → polynomial_data_structure V fun π τ => f π τ (j π)
  ite {P : Type} [has_nat_size P] {V I : P → Type} {S f g} : indexed_compatible_family V I S → polynomial_data_structure V f → polynomial_data_structure V g →
    polynomial_data_structure V fun π τ => if S π τ = 0 then f π τ else g π τ
  prod {P : Type} [has_nat_size P] {V I : P → Type} [∀ π, Fintype (I π)] {S} : indexed_compatible_family V I S → polynomial_data_structure V fun π τ => ∏ i, S π τ i
  det {P : Type} [has_nat_size P] {V : P → Type} {n : P → ℕ} {M : ∀ π (τ : valuation_data_valuation_norm_height_bounds (V π)), Matrix (Fin (n π)) (Fin (n π)) τ.k} :
    admissible_growth n → (uniformly_satisfies (fun π => Fin (n π) × Fin (n π)) fun _ _ ρ j =>
      polynomial_data_structure (fun π => V (ρ π)) fun π τ => M (ρ π) τ (j π).1 (j π).2) → polynomial_data_structure V fun π τ => (M π τ).det

structure ratio_suprema_closure : Prop where
  pull {P P' : Type} [has_nat_size P] [has_nat_size P'] {V : P → Type} {f} {ρ : P' → P} : grid_index_type V f → admissible_growth ρ →
    grid_index_type (fun π => V (ρ π)) fun π => f (ρ π)
  atom {P : Type} [has_nat_size P] {V : P → Type} {f} : polynomial_data_structure V f → grid_index_type V fun π τ => τ.v (f π τ)
  zero {P : Type} [has_nat_size P] {V : P → Type} : grid_index_type V fun _ _ => 0
  one {P : Type} [has_nat_size P] {V : P → Type} : grid_index_type V fun _ _ => 1
  mul {P : Type} [has_nat_size P] {V : P → Type} {f g} : grid_index_type V f → grid_index_type V g → grid_index_type V fun π τ => f π τ * g π τ
  inv {P : Type} [has_nat_size P] {V : P → Type} {f} : grid_index_type V f → grid_index_type V fun π τ => (f π τ)⁻¹
  pow {P : Type} [has_nat_size P] {V : P → Type} {f} {n : P → ℕ} : grid_index_type V f → admissible_growth n → grid_index_type V fun π τ => f π τ ^ n π
  max {P : Type} [has_nat_size P] {V : P → Type} {f g} : grid_index_type V f → grid_index_type V g → grid_index_type V fun π τ => max (f π τ) (g π τ)
  elim {P : Type} [has_nat_size P] {V I J : P → Type} {f : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → I π ⊕ J π → ℝ} (j : ∀ π, I π ⊕ J π) :
    (uniformly_satisfies I fun _ _ ρ i => grid_index_type (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inl (i π))) →
    (uniformly_satisfies J fun _ _ ρ i => grid_index_type (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inr (i π))) → grid_index_type V fun π τ => f π τ (j π)
  many {P : Type} [has_nat_size P] {V I : P → Type} {f : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → I π → ℝ} : uniform_measure_bound I →
    (uniformly_satisfies I fun _ _ ρ i => grid_index_type (fun π => V (ρ π)) fun π τ => f (ρ π) τ (i π)) → (grid_index_type V fun π τ => ⨆ i, f π τ i) ∧
      (grid_index_type V fun π τ => ⨅ i, f π τ i) ∧ ∀ s : ∀ π, Finset (I π), grid_index_type V fun π τ => ∏ i ∈ s π, f π τ i

structure log_ratio_closure : Prop where
  pull {P P' : Type} [has_nat_size P] [has_nat_size P'] {V : P → Type} {f} {ρ : P' → P} : is_log_ratio_of_suprema V f → admissible_growth ρ →
    is_log_ratio_of_suprema (fun π => V (ρ π)) fun π => f (ρ π)
  log {P : Type} [has_nat_size P] {V : P → Type} {f} : grid_index_type V f → is_log_ratio_of_suprema V fun π τ => Real.log (f π τ)
  zero {P : Type} [has_nat_size P] {V : P → Type} : is_log_ratio_of_suprema V fun _ _ => 0
  add {P : Type} [has_nat_size P] {V : P → Type} {f g} : is_log_ratio_of_suprema V f → is_log_ratio_of_suprema V g → is_log_ratio_of_suprema V fun π τ => f π τ + g π τ
  sub {P : Type} [has_nat_size P] {V : P → Type} {f g} : is_log_ratio_of_suprema V f → is_log_ratio_of_suprema V g → is_log_ratio_of_suprema V fun π τ => f π τ - g π τ
  neg {P : Type} [has_nat_size P] {V : P → Type} {f} : is_log_ratio_of_suprema V f → is_log_ratio_of_suprema V fun π τ => -f π τ
  smul {P : Type} [has_nat_size P] {V : P → Type} {f} {c : P → ℝ} (n : P → ℕ) : is_log_ratio_of_suprema V f → admissible_growth c → admissible_growth n →
    (∀ π, n π ≠ 0 ∧ ∃ a : ℤ, n π * c π = a) → is_log_ratio_of_suprema V fun π τ => c π * f π τ
  max {P : Type} [has_nat_size P] {V : P → Type} {f g} : is_log_ratio_of_suprema V f → is_log_ratio_of_suprema V g → is_log_ratio_of_suprema V fun π τ => max (f π τ) (g π τ)
  min {P : Type} [has_nat_size P] {V : P → Type} {f g} : is_log_ratio_of_suprema V f → is_log_ratio_of_suprema V g → is_log_ratio_of_suprema V fun π τ => min (f π τ) (g π τ)
  inf {P : Type} [has_nat_size P] {V I : P → Type} {f : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → I π → ℝ} : uniform_measure_bound I →
    (uniformly_satisfies I fun _ _ ρ i => is_log_ratio_of_suprema (fun π => V (ρ π)) fun π τ => f (ρ π) τ (i π)) → is_log_ratio_of_suprema V fun π τ => ⨅ i, f π τ i

def main_conjecture_1_prop : Prop := hypotheses → encoding_axioms → integral_dependence_axioms
def main_conjecture_2_prop : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → integral_dependence_axioms → height_inequality_implies_approximation_transcendence_main_implications_2
def main_conjecture_3_prop : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → integral_dependence_axioms → approximation_implies_height_inequality
def flat_prop_bounded_approx_implies_main_existence : Prop := infinite_place_bounds
def main_conjecture_5_implication : Prop := hypotheses → computable_negation_closure → closure_properties_package
def main_conjecture_6_implication : Prop := hypotheses → model_theory_axioms → main_theorems_and_valuation_conditions → integral_dependence_axioms → main_dichotomy_transcendence_main_implications → height_inequality_implies_approximation_transcendence_main_implications_2 → closure_properties_package → combined_dichotomy_with_projection
def main_conjecture_7_implication : Prop := hypotheses → model_theory_axioms → encoding_axioms → computable_negation_closure → computable_fin_encoding → integral_dependence_axioms → approximation_implies_height_inequality → infinite_place_bounds → closure_properties_package →
  combined_dichotomy_with_projection → uniform_bound_existence_transcendence_main_implications_3
def statement_d_alias : Prop := forcing_relation_axioms → definable_complex_functions_axioms → measurable_function_class
def statement_e_implies_f : Prop := measurable_function_class → ratio_suprema_closure
def statement_e_implies_f_implies_g_valuation_norm_height_bounds : Prop := measurable_function_class → ratio_suprema_closure → log_ratio_closure

end bounded_height_framework.algebraic_independence_bounding
