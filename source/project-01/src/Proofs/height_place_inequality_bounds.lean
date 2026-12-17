import Proofs.matrix_lattice_reduction

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial NumberField Module bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure number_field_data
open bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.field_jacobian_criterion_main
open bounded_height_framework_2.One (matrix_reduction_existence_hensel_lift_main_2_2)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

def matrix_nonvanishing_property : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (x : Fin s ⊕ Fin 0 → F)
  (V : Matrix (Fin s) (Fin s ⊕ Fin 0) F) (X : ℝ), 0 < s → 0 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) → small_linear_combination_exists x V X

def tower_growth_bounds_2 : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → height_discriminant_bounds → height_bound_from_witness (step_three 0 1) →
  ∀ (F : Type) [Field F] [NumberField F] (k s r g : ℕ) (𝓛 : system_data (Fin s) r) (c : 𝓛.γ → F)
    (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → k ≤ g → s + r ≤ g → tale_point_data 𝓛 c x V A →
    (∀ a l, bounded_rational_expression ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
    (step_three 0 2 g : ℝ) * (conductor_sum c + height_bound_constant_def F) ≤ J → ¬ small_linear_combination_exists x V (J / k) →
    ∃ l, J ≤ step_three 0 2 g * ht (x l)

def place_height_inequality : Prop := ∀ (F ι φ : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infinite_place_coefficient_data : InfinitePlace F → monomial_kind ι)
  (κ₁ : FinitePlace F → monomial_kind ι) (S : Finset (FinitePlace F)) (sh : φ → monomial_kind ι)
  (a : InfinitePlace F → φ) (b : FinitePlace F → φ) (l₁ : ι) (e t : ℕ), (∀ l, x l ≠ 0) →
  auxiliary_height_condition_witt_vector_valuation_filtration_3 K D W x J u infinite_place_coefficient_data κ₁ S → (∀ w, sh (a w) = infinite_place_coefficient_data w) → (∀ w, sh (b w) = κ₁ w) →
  finrank ℚ F * t * ht (x l₁) ≤
    logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => x l₁ ^ (if 0 ≤ (sh f).e l₁ then e + t else e)) a b

def log_absolute_value_height_bound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infinite_place_coefficient_data : InfinitePlace F → monomial_kind ι)
  (κ₁ : FinitePlace F → monomial_kind ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  auxiliary_height_condition_witt_vector_valuation_filtration_3 K D W x J u infinite_place_coefficient_data κ₁ S →
  -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) ≤ 2 * finrank ℚ F * ∑ l, ht (x l)

def growth_hierarchy_and_bounded_poly_closure_conjunction : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → polynomial_l1_norm_height → height_discriminant_bounds →
  height_bound_from_witness (step_three 0 1) → matrix_reduction_existence_hensel_lift_main_2_2 → irreducible_decomposition → covering_family_exists → main_constructive_bound (step_three 0 2)

end bounded_height_framework_2.witt_vector_valuation_filtration
