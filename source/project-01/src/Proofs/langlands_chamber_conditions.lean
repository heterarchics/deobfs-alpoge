import Proofs.combinatorial_weight_reduction

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial NumberField Module bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure number_field_data
open bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.field_jacobian_criterion_main
open bounded_height_framework_2.One (lead matrix_reduction_existence_hensel_lift_main_2_2)
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

section Hyp
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} {φ : Type}

def auxiliary_conditions_def (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (k θ g : ℕ) (𝓛 : system_data (Fin s) r) (c : 𝓛.γ → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (Fin s ⊕ Fin r) F)
    (S : Finset (FinitePlace F)) : Prop :=
  0 < k ∧ 0 < s ∧ 0 < r ∧ s + r ≤ d.K ∧ d.D + 1 ≤ d.T ∧ d.T ≤ d.W ∧ (d.K + 1) ^ d.K ≤ d.W ∧
  r * d.T + 3 ≤ θ + d.y ∧
  20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) ≤ d.T ∧
  d.W ≤ g ∧ 𝓛.size_bound_class g ∧ tale_point_data 𝓛 c d.x V A ∧ (step_three 0 2 g : ℝ) * (conductor_sum c + height_bound_constant_def F) ≤ d.J ∧
  ∑ l, ht (d.x l) ≤ d.K * d.J ∧ ¬ small_linear_combination_exists d.x V (d.J / k) ∧
  (∀ a l, bounded_rational_expression ((g + 1) ^ 3) (Sum.elim c d.x) (V a l)) ∧
  auxiliary_height_condition_witt_vector_valuation_filtration_3 d.K d.D d.W d.x d.J d.u d.infinite_place_coefficient_data d.κ₁ S ∧
  reduction_data_condition d.x V (fun w => place_transition_matrix (d.κ₁ w) (d.u false)) d.ν d.L ∧ (∀ a, d.J / k < d.L a) ∧
  d.t = step_three 0 2 g

def chamber_conditions_def (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (g : ℕ) (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ) : Prop :=
  (∀ f, (ch.shape f).monomial_kind_bounded d.W) ∧
  (∀ κ, κ.monomial_kind_bounded d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ ∧ ch.order (ch.cls κ τ) = τ) ∧
  (∀ j : Fin (s + 1), ((d.extend_derivations_to_adjoin (ch.π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0) ∧
  d.J ≤ step_three 0 2 g * ht (d.x ch.l₁)

def archimedean_log_sum (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (S : Finset (FinitePlace F)) : ℝ :=
  -(∑ w ∈ S with (d.κ₁ w).kind = 1, Real.log (w (d.u false)))

def data_bundle_witt_vector_valuation_filtration_3.modified_energy_functional (d : data_bundle_witt_vector_valuation_filtration_3 F s r) [Fintype φ] (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ) (j : Fin (s + 1)) :
    ℝ :=
  -(∑ w : InfinitePlace F, w.mult * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_infinite_place ch w) j).2 i i)) +
    ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_finite_place ch w) j).2 i i)))
end Hyp

def conditional_property_wrapper_witt_vector_valuation_filtration_3 (P : ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ],
    data_bundle_witt_vector_valuation_filtration_3 F s r → ℕ → ℕ → ℕ → combinatorial_data_witt_vector_valuation_filtration_3 s r φ → Finset (FinitePlace F) → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ] (d : data_bundle_witt_vector_valuation_filtration_3 F s r)
    (k θ g : ℕ) (𝓛 : system_data (Fin s) r) (c : 𝓛.γ → F) V A (S : Finset (FinitePlace F))
    (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ), auxiliary_conditions_def d k θ g 𝓛 c V A S → chamber_conditions_def d g ch → P F s r φ d k θ g ch S

def nonsingular_submatrix_existence : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (d : data_bundle_witt_vector_valuation_filtration_3 F s r)
  (V : Matrix (Fin s) (Fin s ⊕ Fin r) F), (∀ l, d.x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ d.ν = scaled_matrix_by_vector d.x V * C) →
  ∃ π : ℕ → Fin (s + r) → Fin s ⊕ Fin r,
    ∀ j : Fin (s + 1), ((d.extend_derivations_to_adjoin (π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0

def property_from_hypotheses_a : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → height_bound_from_witness (step_three 0 1) → conditional_property_wrapper_witt_vector_valuation_filtration_3
  fun _ _ _ _ _ _ _ d _ θ g ch _ => (d.build_chain_data ch).parameter_constraints_germ_weight_and_complexity_bounds d.W d.T θ (step_three 0 2 g)

def lu_decomposition : Prop := irreducible_decomposition → conditional_property_wrapper_witt_vector_valuation_filtration_3
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.build_chain_data ch).tendsto_cubic_bound (d.eval_variable_type ch e) d.D d.W d.T e d.t

def nonzero_property_from_hypotheses : Prop := irreducible_decomposition → conditional_property_wrapper_witt_vector_valuation_filtration_3
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.build_chain_data ch).lifting_hypotheses (d.eval_variable_type ch e) (· ≠ 0)

def bounded_property_from_hypotheses : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → height_bound_from_witness (step_three 0 1) → irreducible_decomposition → conditional_property_wrapper_witt_vector_valuation_filtration_3
  fun _ _ _ _ _ _ _ d _ _ g ch _ => ∀ e,
    (d.build_chain_data ch).elimination_full_membership (d.eval_variable_type ch e) (ht · ≤ step_three 0 2 g * d.J)

def subst_eval_pderiv_lemmas : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ]
  (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (k θ g : ℕ) (𝓛 : system_data (Fin s) r) (c : 𝓛.γ → F) V A
  (S : Finset (FinitePlace F)) (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ), auxiliary_conditions_def d k θ g 𝓛 c V A S →
  chamber_conditions_def d g ch → ∀ e i, kernel_eval_hom (fun i => subst c (𝓛.ρ i)) (d.eval_variable_type ch e) i = 0

def infinite_place_bound_witt_vector_valuation_filtration_3 : Prop := matrix_reduction_existence_hensel_lift_main_2_2 → irreducible_decomposition → conditional_property_wrapper_witt_vector_valuation_filtration_3
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : InfinitePlace F) i,
    w ((d.build_chain_data ch).indicator_map (d.eval_variable_type ch e) j (d.classify_infinite_place ch w) i) ≤ 1

def nonarchimedean_valuation_matrix_bound : Prop := matrix_reduction_existence_hensel_lift_main_2_2 → irreducible_decomposition → conditional_property_wrapper_witt_vector_valuation_filtration_3
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : FinitePlace F) i,
    w ((d.build_chain_data ch).indicator_map (d.eval_variable_type ch e) j (d.classify_finite_place ch w) i) ≤ 1

def relative_height_bound_gaussian_theta_transformations : Prop := matrix_reduction_existence_hensel_lift_main_2_2 → irreducible_decomposition → conditional_property_wrapper_witt_vector_valuation_filtration_3
  fun F _ _ s r _ _ d _ _ _ ch S => ∀ j : Fin (s + 1), archimedean_log_sum d S +
    finrank ℚ F * (∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.log_threshold -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * height_bound_constant_def F)) ≤ d.modified_energy_functional ch j

def parameter_inequality_witt_vector_valuation_filtration_3 : Prop := conditional_property_wrapper_witt_vector_valuation_filtration_3 fun F _ _ s r _ _ d _ _ _ _ _ => ∀ j : Fin (s + 1),
  d.first ≤ j.val → ∀ R Γ : ℝ, 0 ≤ R → R ≤ 2 * d.K * d.J →
  R + ∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.log_threshold -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * height_bound_constant_def F) ≤ Γ →
  d.J ≤ (d.T - 2 * d.codimension_irreducible_component_dimension_3 j - 1 : ℕ) * Γ - (d.D + 1) * R - 10 * (d.K + 1) ^ 2 * d.J -
    d.shifted_n j * d.log_threshold

def degree_bound_from_heights : Prop := matrix_reduction_existence_hensel_lift_main_2_2 → irreducible_decomposition → relative_height_bound_gaussian_theta_transformations → parameter_inequality_witt_vector_valuation_filtration_3 → log_absolute_value_height_bound →
  conditional_property_wrapper_witt_vector_valuation_filtration_3 fun F _ _ s _ _ _ d _ _ _ ch _ => ∀ e (j : Fin (s + 1)), d.first ≤ j.val →
    finrank ℚ F * d.J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 ((d.eval_variable_type ch e).β (some j)) (d.classify_infinite_place ch) (d.classify_finite_place ch)

def degree_bound_from_hypothesis : Prop := place_height_inequality → conditional_property_wrapper_witt_vector_valuation_filtration_3 fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e,
  finrank ℚ F * d.J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 ((d.eval_variable_type ch e).β none) (d.classify_infinite_place ch) (d.classify_finite_place ch)

def weight_and_valuation_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k s r W T y g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), 0 < k → 0 < s → s + r ≤ K → T ≤ W → (K + 1) ^ K ≤ W →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  (step_three 0 2 g : ℝ) * (conductor_sum c + height_bound_constant_def F) ≤ J → k ≤ g ∧ s + r ≤ g ∧ 0 ≤ J

end bounded_height_framework_2.witt_vector_valuation_filtration
