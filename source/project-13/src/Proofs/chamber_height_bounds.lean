import Proofs.witt_vector_filtration_6
import Proofs.witt_vector_filtration_12

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.field_jacobian_criterion_main
open bounded_height_framework.One (lead hermite_bound_exists)
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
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
  d.W ≤ g ∧ 𝓛.size_parameter_class g ∧ etale_point_data 𝓛 c d.x V A ∧ (step_three 0 2 g : ℝ) * (conductor_sum c + height_offset F) ≤ d.J ∧
  ∑ l, ht (d.x l) ≤ d.K * d.J ∧ ¬ small_solution_exists d.x V (d.J / k) ∧
  (∀ a l, bounded_rational_expression ((g + 1) ^ 3) (Sum.elim c d.x) (V a l)) ∧
  auxiliary_height_condition_witt_vector_valuation_filtration_3 d.K d.D d.W d.x d.J d.u d.infinite_place_coefficient_data d.κ₁ S ∧
  reduction_data_condition d.x V (fun w => place_transition_matrix (d.κ₁ w) (d.u false)) d.ν d.L ∧ (∀ a, d.J / k < d.L a) ∧
  d.t = step_three 0 2 g

def chamber_conditions_def (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (g : ℕ) (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ) : Prop :=
  (∀ f, (ch.shape f).bounded_error_term d.W) ∧
  (∀ κ, κ.bounded_error_term d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ ∧ ch.order (ch.cls κ τ) = τ) ∧
  (∀ j : Fin (s + 1), ((d.param_matrix (ch.π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0) ∧
  d.J ≤ step_three 0 2 g * ht (d.x ch.l₁)

def archimedean_log_sum (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (S : Finset (FinitePlace F)) : ℝ :=
  -(∑ w ∈ S with (d.κ₁ w).kind = 1, Real.log (w (d.u false)))

def data_bundle_witt_vector_valuation_filtration_3.power_param (d : data_bundle_witt_vector_valuation_filtration_3 F s r) [Fintype φ] (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ) (j : Fin (s + 1)) :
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
    ∀ j : Fin (s + 1), ((d.param_matrix (π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0

def property_from_hypotheses_a : Prop := good_function_property_number_field_approximation_and_witt_vectors → height_growth_bound_algebraic_independence_bounding (step_three 0 1) → conditional_property_wrapper_witt_vector_valuation_filtration_3
  fun _ _ _ _ _ _ _ d _ θ g ch _ => (d.build_chain_data ch).parameter_constraints_structure_lattice_approximation_construction d.W d.T θ (step_three 0 2 g)

def lu_decomposition : Prop := irreducible_decomposition → conditional_property_wrapper_witt_vector_valuation_filtration_3
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.build_chain_data ch).tendsto_cubic_bound (d.sum_elim_three_way ch e) d.D d.W d.T e d.t

def nonzero_property_from_hypotheses : Prop := irreducible_decomposition → conditional_property_wrapper_witt_vector_valuation_filtration_3
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.build_chain_data ch).large_parameters_hypotheses (d.sum_elim_three_way ch e) (· ≠ 0)

def bounded_property_from_hypotheses : Prop := good_function_property_number_field_approximation_and_witt_vectors → height_growth_bound_algebraic_independence_bounding (step_three 0 1) → irreducible_decomposition → conditional_property_wrapper_witt_vector_valuation_filtration_3
  fun _ _ _ _ _ _ _ d _ _ g ch _ => ∀ e,
    (d.build_chain_data ch).predicate_q_holds_on_all_constructions (d.sum_elim_three_way ch e) (ht · ≤ step_three 0 2 g * d.J)

def subst_eval_pderiv_lemmas : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ]
  (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (k θ g : ℕ) (𝓛 : system_data (Fin s) r) (c : 𝓛.γ → F) V A
  (S : Finset (FinitePlace F)) (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ), auxiliary_conditions_def d k θ g 𝓛 c V A S →
  chamber_conditions_def d g ch → ∀ e i, kernel_eval_map (fun i => subst c (𝓛.ρ i)) (d.sum_elim_three_way ch e) i = 0

def infinite_place_bound_witt_vector_valuation_filtration_3 : Prop := hermite_bound_exists → irreducible_decomposition → conditional_property_wrapper_witt_vector_valuation_filtration_3
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : InfinitePlace F) i,
    w ((d.build_chain_data ch).indicator_map (d.sum_elim_three_way ch e) j (d.classify_infinite_place ch w) i) ≤ 1

def nonarchimedean_valuation_matrix_bound : Prop := hermite_bound_exists → irreducible_decomposition → conditional_property_wrapper_witt_vector_valuation_filtration_3
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : FinitePlace F) i,
    w ((d.build_chain_data ch).indicator_map (d.sum_elim_three_way ch e) j (d.classify_finite_place ch w) i) ≤ 1

def height_inequality_main_witt_vector_valuation_filtration_3 : Prop := hermite_bound_exists → irreducible_decomposition → conditional_property_wrapper_witt_vector_valuation_filtration_3
  fun F _ _ s r _ _ d _ _ _ ch S => ∀ j : Fin (s + 1), archimedean_log_sum d S +
    finrank ℚ F * (∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.log_threshold -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * height_offset F)) ≤ d.power_param ch j

def parameter_inequality_witt_vector_valuation_filtration_3 : Prop := conditional_property_wrapper_witt_vector_valuation_filtration_3 fun F _ _ s r _ _ d _ _ _ _ _ => ∀ j : Fin (s + 1),
  d.first ≤ j.val → ∀ R Γ : ℝ, 0 ≤ R → R ≤ 2 * d.K * d.J →
  R + ∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.log_threshold -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * height_offset F) ≤ Γ →
  d.J ≤ (d.T - 2 * d.recursive_weight j - 1 : ℕ) * Γ - (d.D + 1) * R - 10 * (d.K + 1) ^ 2 * d.J -
    d.column_weight j * d.log_threshold

def degree_bound_from_heights : Prop := hermite_bound_exists → irreducible_decomposition → height_inequality_main_witt_vector_valuation_filtration_3 → parameter_inequality_witt_vector_valuation_filtration_3 → log_absolute_value_height_bound →
  conditional_property_wrapper_witt_vector_valuation_filtration_3 fun F _ _ s _ _ _ d _ _ _ ch _ => ∀ e (j : Fin (s + 1)), d.first ≤ j.val →
    finrank ℚ F * d.J ≤ log_absolute_value_diophantine_approximation_framework_2 ((d.sum_elim_three_way ch e).β (some j)) (d.classify_infinite_place ch) (d.classify_finite_place ch)

def degree_bound_from_hypothesis : Prop := place_height_inequality → conditional_property_wrapper_witt_vector_valuation_filtration_3 fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e,
  finrank ℚ F * d.J ≤ log_absolute_value_diophantine_approximation_framework_2 ((d.sum_elim_three_way ch e).β none) (d.classify_infinite_place ch) (d.classify_finite_place ch)

def weight_and_valuation_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k s r W T y g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), 0 < k → 0 < s → s + r ≤ K → T ≤ W → (K + 1) ^ K ≤ W →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  (step_three 0 2 g : ℝ) * (conductor_sum c + height_offset F) ≤ J → k ≤ g ∧ s + r ≤ g ∧ 0 ≤ J

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField bounded_height_framework.V.four_distinct_indices bounded_height_framework.field_jacobian_criterion_main
open bounded_height_framework.One (hermite_bound_exists)

theorem conjunction_of_hypotheses (hz : matrix_nonvanishing_property) (hh : tower_growth_bounds_2)
    (hb : weight_and_valuation_bounds) (hfc : nonsingular_submatrix_existence) (hn : property_from_hypotheses_a) (hfi : lu_decomposition)
    (hu : nonzero_property_from_hypotheses) (he : bounded_property_from_hypotheses) (hrel : subst_eval_pderiv_lemmas) (hinf : infinite_place_bound_witt_vector_valuation_filtration_3)
    (hfin : nonarchimedean_valuation_matrix_bound) (maximal_ideal_to_height_one_spectrum : degree_bound_from_heights) (hg : height_inequality_main_witt_vector_valuation_filtration_3) (hm : parameter_inequality_witt_vector_valuation_filtration_3)
    (hx : log_absolute_value_height_bound) (multi_index_state_construction : degree_bound_from_hypothesis) (h_place_height : place_height_inequality) : growth_hierarchy_and_bounded_poly_closure_conjunction := by
  intro hF hB hBD hQ hP hD hC F _ _ K k s r D W T θ y g 𝓛 c x V A J u infinite_place_coefficient_data κ₁ S ν L hk hs hK h_d_in_adjoin
    h_kernel_bound_2 hKW hθ hT h_first hL h_extra_6 left_kernel_of_one_minus_eps hxJ integrality_under_hasse_derivative_property h_integrality_prop h_remaining_8 exists_orthogonal_nilpotent_element cardinality_bound_3
  obtain ⟨h_k_le_g, hsg, j_squared_eq_neg_one⟩ := hb F K k s r W T y g 𝓛.γ c J hk hs hK h_kernel_bound_2 hKW hT h_first left_kernel_of_one_minus_eps
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (hz F s x V (J / k) hs (div_nonneg j_squared_eq_neg_one (Nat.cast_nonneg _)) h_extra_6.ne_zero h_extra_6.dual)
      integrality_under_hasse_derivative_property
  obtain ⟨l₁, hl₁⟩ := hh hF hBD hQ F k s r g 𝓛 c x V A J hk hs h_k_le_g hsg h_extra_6 h_integrality_prop left_kernel_of_one_minus_eps integrality_under_hasse_derivative_property
  let d : data_bundle_witt_vector_valuation_filtration_3 F s r := ⟨K, D, W, T, y, step_three 0 2 g, J, x, ν, L, u, infinite_place_coefficient_data, κ₁⟩
  obtain ⟨π, hπ⟩ := hfc F s r d V h_extra_6.ne_zero h_extra_6.dual exists_orthogonal_nilpotent_element.1
  obtain ⟨φ, hφ, κ, τ, hcard, h_witness_3, hsurj⟩ := hC s r K W hs hK hKW
  classical
  have branch_shift_constraint : (⟨0, false, 0, .inl ⟨0, hs⟩⟩ : monomial_kind (Fin s ⊕ Fin r)).bounded_error_term W :=
    ⟨fun _ => by simp, fun _ => rfl, fun h => absurd h (by simp)⟩
  have kernel_nonzero : Nonempty φ := ⟨(hsurj _ branch_shift_constraint fun _ => finSumFinEquiv.symm).choose⟩
  let cls : monomial_kind (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ :=
    fun κ' τ' => if h : κ'.bounded_error_term W then (hsurj κ' h τ').choose else Classical.choice kernel_nonzero
  let ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ := ⟨π, l₁, κ, τ, cls⟩
  have hp : auxiliary_conditions_def d k θ g 𝓛 c V A S :=
    ⟨hk, hs, hr, hK, h_d_in_adjoin, h_kernel_bound_2, hKW, hθ, hT, h_first, hL, h_extra_6, left_kernel_of_one_minus_eps, hxJ, integrality_under_hasse_derivative_property, h_integrality_prop, h_remaining_8, exists_orthogonal_nilpotent_element, cardinality_bound_3,
      rfl⟩
  have hc : chamber_conditions_def d g ch := by
    refine ⟨h_witness_3, fun κ' h τ' => ?_, hπ, hl₁⟩
    have aeval_gen_zero : cls κ' τ' = (hsurj κ' h τ').choose := by
      have h' : κ'.bounded_error_term W := h
      simp only [cls]
      split_ifs
      rfl
    show κ (cls κ' τ') = κ' ∧ τ (cls κ' τ') = τ'
    rw [aeval_gen_zero]
    exact (hsurj κ' h τ').choose_spec
  refine ⟨φ, hφ, d.build_chain_data ch, hcard, hn hF hQ F s r φ d k θ g 𝓛 c V A S ch hp hc, fun e =>
    ⟨d.sum_elim_three_way ch e, d.classify_infinite_place ch, d.classify_finite_place ch, rfl,
      hfi hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, hu hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      he hF hQ hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hrel F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hinf hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hfin hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, fun j hj => ?_⟩⟩
  cases j with
  | none => exact multi_index_state_construction h_place_height F s r φ d k θ g 𝓛 c V A S ch hp hc e
  | some j' => exact maximal_ideal_to_height_one_spectrum hP hD hg hm hx F s r φ d k θ g 𝓛 c V A S ch hp hc e j' (hj j' rfl)

end bounded_height_framework.witt_vector_valuation_filtration

end

namespace bounded_height_framework.witt_vector_valuation_filtration
open bounded_height_framework.V.four_distinct_indices

def main_implication_statement_witt_vector_valuation_filtration_3_2 : Prop := good_function_property_number_field_approximation_and_witt_vectors → parameter_inequality_witt_vector_valuation_filtration_3

end bounded_height_framework.witt_vector_valuation_filtration

namespace bounded_height_framework.witt_vector_valuation_filtration
open bounded_height_framework.V.four_distinct_indices

def imp_prop_a : Prop := good_function_property_number_field_approximation_and_witt_vectors → infinite_place_bound_witt_vector_valuation_filtration_3

def imp_prop_b : Prop := good_function_property_number_field_approximation_and_witt_vectors → height_inequality_main_witt_vector_valuation_filtration_3

def imp_prop_c : Prop := good_function_property_number_field_approximation_and_witt_vectors → degree_bound_from_heights

end bounded_height_framework.witt_vector_valuation_filtration

namespace bounded_height_framework.witt_vector_valuation_filtration

theorem main_conclusion_from_seventeen_hypotheses (hz : matrix_nonvanishing_property) (hh : tower_growth_bounds_2)
    (hb : weight_and_valuation_bounds) (hfc : nonsingular_submatrix_existence) (hn : property_from_hypotheses_a) (hfi : lu_decomposition)
    (hu : nonzero_property_from_hypotheses) (he : bounded_property_from_hypotheses) (hrel : subst_eval_pderiv_lemmas) (hinf : imp_prop_a)
    (hfin : nonarchimedean_valuation_matrix_bound)
    (maximal_ideal_to_height_one_spectrum : imp_prop_c) (hg : imp_prop_b) (hm : main_implication_statement_witt_vector_valuation_filtration_3_2) (hx : log_absolute_value_height_bound)
    (multi_index_state_construction : degree_bound_from_hypothesis) (h_place_height : place_height_inequality) : growth_hierarchy_and_bounded_poly_closure_conjunction := fun hF =>
  conjunction_of_hypotheses hz hh hb hfc hn hfi hu he hrel
    (hinf hF) hfin (maximal_ideal_to_height_one_spectrum hF) (hg hF) (hm hF) hx multi_index_state_construction h_place_height hF

end bounded_height_framework.witt_vector_valuation_filtration

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller bounded_height_framework.field_jacobian_criterion_main
open diophantine_approximation_height_bounds (ht normalized_varying_places_height)

def height_bound_with_error_term_witt_vector_valuation_filtration_3 (r n C B : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F]
  [NumberField F]
  [Algebra k F], finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (normalized_varying_places_height x + Real.log |(discr F : ℝ)| / finrank ℚ F) + C *
      height_bound_function_number_field_height_approximation B k

def height_bound_with_explicit_constants_witt_vector_valuation_filtration_3 : Prop := ∀ r n : ℕ,
  height_bound_with_error_term_witt_vector_valuation_filtration_3 r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))
    (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

def conditional_main_implication_chain : Prop := height_bound_monotonicity_number_field_height_approximation → good_function_property_number_field_approximation_and_witt_vectors → lattice_step_extension → (∀ d, height_sum_bound_field_jacobian_criterion_main_3 d (step_three d
  3)) →
  height_bound_power_basis_field_jacobian_criterion_main_2 → tower_growth_bounds → height_bound_with_explicit_constants_witt_vector_valuation_filtration_3

theorem height_bound_implies_diophantine_approximation_bound (h : height_bound_with_explicit_constants_witt_vector_valuation_filtration_3) : diophantine_approximation_bound_witt_vector_valuation_filtration_3_2 := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [height_bound_function_number_field_height_approximation, normalized_log_discriminant_algebraic_number_theory_minkowski, discr_rat] using this

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
  bounded_height_framework.field_jacobian_criterion_main
open diophantine_approximation_height_bounds (ht normalized_varying_places_height)

def step_increment_witt_vector_valuation_filtration_3 (d : ℕ) : ℕ := 8 * (d + 3) + 1460 * (d + 11)

def tower_level_definition (d L : ℕ) : ℕ := step_three d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))

def iterated_growth_bound_witt_vector_valuation_filtration_3 (d n L : ℕ) : ℕ := explicit_constant_formula_witt_vector_valuation_filtration_3 (bounded_height_framework.One.degree_factorial_bound d ^ 3) (2 * (n + 2)) (L + 8
  * (d + 3)) d

def main_product (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => step_three d 3 (2 ^ 2 ^ L)
  | s + 1, L => 2 ^ 2 ^ iterated_growth_bound_witt_vector_valuation_filtration_3 d n L * (tower_level_definition d L + 1) ^ (d + 1) *
      main_product d n s (L + step_increment_witt_vector_valuation_filtration_3 d)

def max_exponent (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, L => max (2 ^ iterated_growth_bound_witt_vector_valuation_filtration_3 d n L) (max_exponent d n s (L + step_increment_witt_vector_valuation_filtration_3 d))

def lattice_monotone : Prop := ∀ (σ : Type) (r : ℕ) (𝓛 : system_data σ r) (g g' : ℕ), g ≤ g' → 𝓛.size_parameter_class g →
  𝓛.size_parameter_class g'

def trivial_lattice_base_case : Prop := ∀ (k : Type) [Field k] [NumberField k] (d : ℕ), ∃ (𝓛 : system_data (Fin d) 0)
  (c : 𝓛.γ → k),
  𝓛.s = d ∧ 𝓛.size_parameter_class 0 ∧ conductor_sum c = 1 ∧ ∀ a, nonvanishing_jacobian_on_embedding 𝓛 c a

def tower_self_le_proposition : Prop := ∀ d b : ℕ, b ≤ step_three d 3 b

def tower_monotone_witt_vector_valuation_filtration_3 : Prop := ∀ d b b' : ℕ, b ≤ b' → step_three d 3 b ≤ step_three d 3 b'

def tower_growth_bound_witt_vector_valuation_filtration_3 : Prop := ∀ d L : ℕ, (tower_level_definition d L + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (L + step_increment_witt_vector_valuation_filtration_3 d)

def flat_witt_coefficient_bounds : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra
  k F]
  (d n L s : ℕ) (x₀ : F) (𝓛 : system_data (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s + 1 → 𝓛.size_parameter_class (2 ^ 2 ^ L) → nonvanishing_jacobian_on_embedding 𝓛 c (charpoly_coeff_vector k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ defect_at_b x₀ →
  (2 ^ 2 ^ iterated_growth_bound_witt_vector_valuation_filtration_3 d n L : ℕ) * (conductor_sum c + height_bound_function_number_field_height_approximation (2 ^ iterated_growth_bound_witt_vector_valuation_filtration_3 d n L) k) ≤
    ht x₀ →
  ∃ (witness_and_props : system_data (Fin d) 0) (c' : witness_and_props.γ → k), witness_and_props.s = s ∧ witness_and_props.size_parameter_class (2 ^ 2 ^ (L + step_increment_witt_vector_valuation_filtration_3 d)) ∧
    nonvanishing_jacobian_on_embedding witness_and_props c' (charpoly_coeff_vector k d x₀) ∧ conductor_sum c' ≤ ((tower_level_definition d L + 1) ^ (d + 1) : ℕ) *
      conductor_sum c

def contradiction_statement_witt_vector_valuation_filtration_3 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
  [Algebra k F]
  (d n s L : ℕ) (x₀ : F) (𝓛 : system_data (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s → 𝓛.size_parameter_class (2 ^ 2 ^ L) → nonvanishing_jacobian_on_embedding 𝓛 c (charpoly_coeff_vector k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ defect_at_b x₀ →
  (main_product d n s L : ℝ) * (conductor_sum c + height_bound_function_number_field_height_approximation (max_exponent d n s L) k) ≤ ht x₀ → False

def height_lower_bound_witt_vector_valuation_filtration_3_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x₀ : F) (Y : ℝ), 0 ≤
  Y →
  (1 + 1 / ((n : ℝ) + 1)) * (normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) + Y < ht x₀ →
  ht x₀ / (n + 2) ≤ defect_at_b x₀ ∧ Y < ht x₀

def witness_condition_proposition : Prop := ∀ r n : ℕ,
  height_bound_with_error_term_witt_vector_valuation_filtration_3 r n (2 * main_product r n r (r + n + 2)) (max_exponent r n r (r + n + 2))

def product_upper_bound_witt_vector_valuation_filtration_3 : Prop := ∀ d n s L : ℕ,
  main_product d n s L ≤ 2 ^ 2 ^ (iterated_growth_bound_witt_vector_valuation_filtration_3 d n (L + (s + 1) * step_increment_witt_vector_valuation_filtration_3 d) + s + 2)

def iterated_growth_monotone : Prop := ∀ d n s L : ℕ, max_exponent d n s L ≤ 2 ^ iterated_growth_bound_witt_vector_valuation_filtration_3 d n (L + s *
  step_increment_witt_vector_valuation_filtration_3 d)

def factorial_power_bound_proposition : Prop := ∀ d n : ℕ, 1 ≤ d →
  iterated_growth_bound_witt_vector_valuation_filtration_3 d n (d + n + 2 + (d + 1) * step_increment_witt_vector_valuation_filtration_3 d) + d + 3 ≤ (d + 3).factorial ^ 160 * (n
    + 2) ^ 2

def implies_witt_vector_valuation_filtration_3_2 : Prop := good_function_property_number_field_approximation_and_witt_vectors → tower_self_le_proposition
def implies_witt_vector_valuation_filtration_3_3 : Prop := good_function_property_number_field_approximation_and_witt_vectors → tower_monotone_witt_vector_valuation_filtration_3
def implies_witt_vector_valuation_filtration_3_4 : Prop := good_function_property_number_field_approximation_and_witt_vectors → tower_growth_bound_witt_vector_valuation_filtration_3
def height_power_bounds : Prop := height_bound_monotonicity_number_field_height_approximation → lattice_step_extension → tower_growth_bounds → tower_self_le_proposition → tower_growth_bound_witt_vector_valuation_filtration_3 →
  lattice_monotone → flat_witt_coefficient_bounds
def chain_implies_contradiction : Prop := height_bound_monotonicity_number_field_height_approximation → tower_self_le_proposition → flat_witt_coefficient_bounds → (∀ d, height_sum_bound_field_jacobian_criterion_main_3 d (step_three d 3)) →
  height_bound_power_basis_field_jacobian_criterion_main_2 → contradiction_statement_witt_vector_valuation_filtration_3
def chain_implies_witness_condition : Prop := height_bound_monotonicity_number_field_height_approximation → trivial_lattice_base_case → lattice_monotone → height_lower_bound_witt_vector_valuation_filtration_3_3 →
  contradiction_statement_witt_vector_valuation_filtration_3 →
  witness_condition_proposition
def chain_implies_product_upper_bound : Prop := tower_monotone_witt_vector_valuation_filtration_3 → tower_growth_bound_witt_vector_valuation_filtration_3 → product_upper_bound_witt_vector_valuation_filtration_3
def chain_implies_height_bound_explicit_constants : Prop := height_bound_monotonicity_number_field_height_approximation → witness_condition_proposition → product_upper_bound_witt_vector_valuation_filtration_3 → iterated_growth_monotone →
  factorial_power_bound_proposition →
  height_bound_with_explicit_constants_witt_vector_valuation_filtration_3

end bounded_height_framework.witt_vector_valuation_filtration

end
