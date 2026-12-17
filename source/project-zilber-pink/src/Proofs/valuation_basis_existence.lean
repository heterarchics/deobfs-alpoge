module
public import Proofs.interpolation_swap_structure
public import Proofs.lipschitz_cone_evaluation
public import Proofs.residual_pairing_preservation
public import Proofs.field_pair_relation
public import Proofs.galois_approximation_isometry
public import Proofs.equidistribution_independence
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.independent_family_props
public import Proofs.independent_rename_partition
public import Proofs.entropy_dependence_restriction
public import Proofs.kernel_equivariance_local
public import Proofs.uniform_random_variable_equiv
public import Proofs.row_update_invariants
public import Proofs.witt_vector_rat_approx

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_structure.valuation_decomposition_basis

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dependent_sum_preserves_relation {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Ξ h_dense_subspace : W.M.F} (h_stabilizer_15 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (u i)) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (span_of_finset_pairwise s u) := by
  apply step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.zeta_triple_ordering_one h_stabilizer_15
  have h₁ := pairing_finset_sum Ξ s u
  have h₂ := pairing_finset_sum h_dense_subspace s u
  have h₀ : ∑ i ∈ s, (fin_sum_inclusion Ξ (u i) + fin_sum_inclusion h_dense_subspace (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hermitian_trace_form_symmetric Ξ, hermitian_trace_form_symmetric h_dense_subspace]; exact step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.theta_proportionality h_stabilizer_15 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [hermitian_trace_form_symmetric (span_of_finset_pairwise s u) Ξ, hermitian_trace_form_symmetric (span_of_finset_pairwise s u) h_dense_subspace]
  linarith

theorem dependent_sum_additive {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Ξ h_dense_subspace : W.M.F} (h_stabilizer_15 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (u i)) :
    fin_sum_inclusion Ξ (span_of_finset_pairwise s u) = ∑ i ∈ s, fin_sum_inclusion Ξ (u i) := by
  have h₁ := pairing_finset_sum Ξ s u
  have h₂ := pairing_finset_sum h_dense_subspace s u
  have h₀ : ∑ i ∈ s, (fin_sum_inclusion Ξ (u i) + fin_sum_inclusion h_dense_subspace (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hermitian_trace_form_symmetric Ξ, hermitian_trace_form_symmetric h_dense_subspace]; exact step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.theta_proportionality h_stabilizer_15 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  have hb : fin_sum_inclusion (span_of_finset_pairwise s u) Ξ + fin_sum_inclusion (span_of_finset_pairwise s u) h_dense_subspace = 0 := step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.theta_proportionality h_stabilizer_15 (dependent_sum_preserves_relation h_stabilizer_15 s h)
  rw [hermitian_trace_form_symmetric (span_of_finset_pairwise s u) Ξ, hermitian_trace_form_symmetric (span_of_finset_pairwise s u) h_dense_subspace] at hb
  linarith

theorem valuation_decomposition_at_coordinate (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} {ν : Type} [Fintype ν] [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ}
    [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ} (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a o)
    {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} (hU : ∀ γ, proper_analytic_action_data (X γ)) (z : ν) {B : partition_block} (hB : B.Is (X z))
    (hoff : B.is_compatible_with (fun o (γ : {γ // γ ≠ z}) => X γ.1 o)) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.neg_2 w.W) (Λ.scaled_y0 X) ∧ fin_sum_inclusion (B.neg_2 w.W) (Λ.scaled_y0 X) = fin_sum_inclusion (B.neg_2 w.W) (Λ.part z (X z)) := by
  classical
  haveI : w.W.IsDense := w.is_dense_field_ext
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.top w.W) (B.neg_2 w.W) := field_pair_satisfies_condition w.tomasking_structure B
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ γ, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.neg_2 w.W) (Λ.part γ (X γ)) ∧
      (γ ≠ z → fin_sum_inclusion (B.neg_2 w.W) (Λ.part γ (X γ)) = 0) := by
    intro γ
    by_cases hγ : γ = z
    · subst hγ
      exact ⟨field_pair_implies_relation w.tomasking_structure B (modular_pair_constructions.is_implies_measurable hB (Λ.fix _ _ (hU _))), fun h => absurd rfl h⟩
    · have hfix : probabilistic_independence_bounds.stabilizer_of_coloring (fun o (γ' : {γ // γ ≠ z}) => X γ'.1 o) (Λ.part γ (X γ)) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun h ⟨γ, hγ⟩
      have hk := admissibility_of w.tomasking_structure B (Λ.valid_implies_well_formed _ _ (hU _)) (hfix.identity_lift_in_equivalence_class hoff)
      exact ⟨hk.1, fun _ => hk.2.2⟩
  have hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.neg_2 w.W) (Λ.scaled_y0 X) := dependent_sum_preserves_relation h_le_two_s_minus_t _ fun γ _ => (valuation_bound_estimate_discriminant_solution_decomposition γ).1
  refine ⟨hk, ?_⟩
  have hip := dependent_sum_additive (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.symm h_le_two_s_minus_t) Finset.univ (u := fun γ => Λ.part γ (X γ))
    fun γ _ => step_function_structure_entropy_decomposition_determinant.good_matrix_predicate.symm (valuation_bound_estimate_discriminant_solution_decomposition γ).1
  simp only [main_construction_data_additive_combinatorics_sieve.compatible_family_truncated_gauge_approximation.scaled_y0]
  rw [hip, Finset.sum_eq_single z (fun γ _ hγ => (valuation_bound_estimate_discriminant_solution_decomposition γ).2 hγ) (fun h => absurd (Finset.mem_univ z) h)]

theorem valuation_preserved_under_scaling (w : main_construction_data_additive_combinatorics_sieve L) (p : transcendental_witness L) {Γ : Type} {Z : saturation_set → Γ} {B : partition_block} (hB : B.Is Z) {y : w.W.M.F}
    (hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.neg_2 w.W) y) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (w.field_map p (B.top w.W)) (w.field_map p (B.neg_2 w.W)) (w.field_map p y) ∧
      fin_sum_inclusion (w.field_map p y) (w.field_map p (B.neg_2 w.W)) = fin_sum_inclusion y (B.neg_2 w.W) := by
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.top w.W) (B.neg_2 w.W) := field_pair_satisfies_condition w.tomasking_structure B
  have htop : gamma_condition w.W Z = B.top w.W := by
    simp only [gamma_condition, partition_block.top]
    rw [show Setoid.ker Z = B.projection_2 from hB]
  have hpu : field_surj_onto w.tomasking_structure (B.top w.W) := htop ▸ loc_implies_property (h := w.tomasking_structure) (partition_block.Is.unit_avoidance_subset hB)
  have hr := residual_preserves_pairing_of_scaled_components w.tomasking_structure p B 1
  simp only [one_smul] at hr
  refine ⟨(frobenius_map_preserves_structure w.tomasking_structure p hpu (element_of_type_B_satisfies_property B) h_le_two_s_minus_t h_le_two_s_minus_t hk hr).1, ?_⟩
  exact (frobenius_map_preserves_structure w.tomasking_structure p (element_of_type_B_satisfies_property B) hpu (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.symm h_le_two_s_minus_t) (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.symm h_le_two_s_minus_t) (step_function_structure_entropy_decomposition_determinant.good_matrix_predicate.symm hk)
    (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.symm hr)).2.1

theorem exists_basis_with_isolation {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ γ, Fintype (Γ γ)]
    {X : ∀ γ, saturation_set → Γ γ} (hX : proper_analytic_action_data (fun o γ => X γ o)) (z : ν) :
    ∃ B : partition_block, B.Is (X z) ∧ B.is_compatible_with (fun o (γ : {γ // γ ≠ z}) => X γ.1 o) := by
  have hu : proper_analytic_action_data (pair_height_add (X z) (fun o (γ : {γ // γ ≠ z}) => X γ.1 o)) :=
    independent_family_measure.equiv_preserves_valid_config hX (Equiv.piSplitAt z Γ)
  obtain ⟨h_gaussian_step, -, local_hyp⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hu
  exact proper_analytic_action_data.dep_surjective_index h_gaussian_step local_hyp

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_structure.valuation_decomposition_basis

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace swap_structure

variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation}
  {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : interpolation_data_structure K algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'} {sigma_or_identity : L ≃ₐ[ℚ] L} (shift_le_out : swap_structure I sigma_or_identity)

theorem main_existence_with_valuation_bounds_valuation_bounds_existence : ∃ B fast_growth_property sl3_matrix_instance : partition_block, (B.Is fun o => (shift_le_out.D.signed_divisors.X o, shift_le_out.D.signed_divisors.T₀ o, shift_le_out.D.Y o)) ∧ fast_growth_property.Is shift_le_out.D.signed_divisors.X ∧
    sl3_matrix_instance.Is shift_le_out.D.Y ∧
    -r_val ^ (-145 : ℤ) ≤ fin_sum_inclusion (w.field_map p shift_le_out.u') (w.field_map p (fast_growth_property.neg_2 w.W)) ∧
    -(shift_le_out.D.def_height_bounds_and_constructions_5 + r_val ^ (-145 : ℤ)) ≤ fin_sum_inclusion (w.field_map p (shift_le_out.ghost_component_from_witt shift_le_out.D.c₀)) (w.field_map p (sl3_matrix_instance.neg_2 w.W)) ∧
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (B.top w.W)) (w.field_map p (B.neg_2 w.W)) ∧
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (fast_growth_property.top w.W)) (w.field_map p (fast_growth_property.neg_2 w.W)) ∧
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (sl3_matrix_instance.top w.W)) (w.field_map p (sl3_matrix_instance.neg_2 w.W)) ∧
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (w.field_map p (sl3_matrix_instance.top w.W)) (w.field_map p (sl3_matrix_instance.neg_2 w.W)) (w.field_map p shift_le_out.u') ∧
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (w.field_map p (fast_growth_property.top w.W)) (w.field_map p (fast_growth_property.neg_2 w.W)) (w.field_map p (shift_le_out.ghost_component_from_witt shift_le_out.D.c₀)) := by
  classical
  obtain ⟨-, -, hX, hT₀, -, hUy, -, ha⟩ := shift_le_out.hD
  have hY : shift_le_out.D.Y = X y := hUy
  have hU : ∀ γ, proper_analytic_action_data (X γ) := (indep_pi_iff.1 I.equiv_extension_preserves_injectivity).1
  have analytic_approx_3 : (1 : ℝ) ≤ r_val := by linarith [K.h_lower_bound_17]
  have valuation_subring_integral : (0 : ℝ) ≤ r_val := by linarith
  obtain ⟨B, hB⟩ := proper_analytic_action_data.exists_basis_x I.equiv_extension_preserves_injectivity
  obtain ⟨fast_growth_property, hBX, h_galois_stab⟩ := valuation_decomposition_basis.exists_basis_with_isolation I.equiv_extension_preserves_injectivity x
  obtain ⟨sl3_matrix_instance, h_sl3_instance, h_isolation⟩ := valuation_decomposition_basis.exists_basis_with_isolation I.equiv_extension_preserves_injectivity y
  have hBt : B.Is fun o => (shift_le_out.D.signed_divisors.X o, shift_le_out.D.signed_divisors.T₀ o, shift_le_out.D.Y o) := by
    rw [hY, hX, hT₀]
    show Setoid.ker _ = B.projection_2
    rw [← show Setoid.ker (fun o γ => X γ o) = B.projection_2 from hB]
    ext o o'
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      have h1 : X x o = X x o' := congrArg (fun t => t.1) h
      have h2 : ∀ γ : composite_structure x y, X γ.1 o = X γ.1 o' := fun γ => congrFun (congrArg (fun t => t.2.1) h) γ
      have h3 : X y o = X y o' := congrArg (fun t => t.2.2) h
      funext γ
      by_cases hγx : γ = x
      · subst hγx; exact h1
      · by_cases gamma_fixes_y : γ = y
        · subst gamma_fixes_y; exact h3
        · exact h2 ⟨γ, hγx, gamma_fixes_y⟩
    · intro h
      rw [Prod.mk.injEq]
      refine ⟨congrFun h x, ?_⟩
      exact Prod.ext (funext fun γ => congrFun h γ.1) (congrFun h y)
  have hxr : x ∉ Set.range (Function.update pos α₀ y) := by
    rintro ⟨α, hα⟩
    by_cases h : α = α₀
    · subst h; rw [Function.update_self] at hα; exact I.hxy hα.symm
    · rw [Function.update_of_ne h] at hα
      exact h (I.curve_exponent_enumeration_injective (hα.trans I.pos_eq_x.symm))
  have hu' : shift_le_out.u' = shift_le_out.swap_field.scaled_y0 X := rfl
  obtain ⟨h_val_decomp_3, h_val_decomp_2⟩ := valuation_decomposition_basis.valuation_decomposition_at_coordinate w shift_le_out.swap_field hU x hBX h_galois_stab
  obtain ⟨h_val_decomp, -⟩ := valuation_decomposition_basis.valuation_decomposition_at_coordinate w shift_le_out.swap_field hU y h_sl3_instance h_isolation
  obtain ⟨valuation_decomp, -⟩ := valuation_decomposition_basis.valuation_decomposition_at_coordinate w Λ hU x hBX h_galois_stab
  obtain ⟨h_decomp_basis, valuation_coord_exists⟩ := valuation_decomposition_basis.valuation_decomposition_at_coordinate w Λ hU y h_sl3_instance h_isolation
  have h_sieve_tower_2 := valuation_decomposition_basis.valuation_preserved_under_scaling w p hBX h_val_decomp_3
  have h_val_decomp_5 := valuation_decomposition_basis.valuation_preserved_under_scaling w p h_sl3_instance h_val_decomp
  have h_sieve_tower := valuation_decomposition_basis.valuation_preserved_under_scaling w p hBX valuation_decomp
  have h_val_decomp_4 := valuation_decomposition_basis.valuation_preserved_under_scaling w p h_sl3_instance h_decomp_basis
  have h_le_two_s_minus_t : ∀ B' : partition_block, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (B'.top w.W)) (w.field_map p (B'.neg_2 w.W)) := fun B' => by
    have hr := residual_preserves_pairing_of_scaled_components w.tomasking_structure p B' 1
    simp only [one_smul] at hr
    exact hr
  have h_special_eigvec_2 : delta_mul_preserves_relation ≤ r_val ^ (-145 : ℤ) := by
    have h1 : (sc.T ^ 5)⁻¹ = r_val ^ (-150 : ℤ) := by
      rw [K.T_eq, ← pow_mul, zpow_neg]
      norm_cast
    have h2 : r_val ^ (-150 : ℤ) ≤ r_val ^ (-145 : ℤ) := zpow_le_zpow_right₀ analytic_approx_3 (by norm_num)
    linarith [I.delta_mul_bound]
  have h_red : p_adic_norm_formula (sl3_matrix_instance.top w.W) ^ 2 ≤ sc.T ^ 2 := by
    have htop : gamma_condition w.W (X y) = sl3_matrix_instance.top w.W := by
      simp only [gamma_condition, partition_block.top]
      rw [show Setoid.ker (X y) = sl3_matrix_instance.projection_2 from h_sl3_instance]
    rw [← htop, norm_sq_W_eq_H (W := w.W) (hU y).1, (hU y).H]
    have hcard : (Fintype.card (uniform_ball w.D (algebraic_closure_Q_in_C y)) : ℝ) = (algebraic_closure_Q_in_C y : ℝ) ^ Fintype.card w.D := by
      simp [uniform_ball, Fintype.card_fun, ZMod.card]
    rw [hcard, Real.log_pow]
    have hs := I.aux_height_data.2.2.2
    have h_div_le_self : r_val ≤ r_val ^ (30 * 2) := le_self_pow₀ analytic_approx_3 (by norm_num)
    rw [K.T_eq, ← pow_mul]
    linarith
  have map_witt_vector_eq : shift_le_out.D.def_height_bounds_and_constructions_5 = main_construction_data_additive_combinatorics_sieve.sum_local_weights sc a y := by
    simp only [field_construction_data_main_existence_theorem_3.def_height_bounds_and_constructions_5, main_construction_data_additive_combinatorics_sieve.sum_local_weights, ha]
    rfl
  have hx0 : shift_le_out.swap_field.part x (X x) = 0 := by rw [shift_le_out.field_galois_swap_zero x hxr]; rfl
  refine ⟨B, fast_growth_property, sl3_matrix_instance, hBt, hX ▸ hBX, hY ▸ h_sl3_instance, ?_, ?_, h_le_two_s_minus_t B, h_le_two_s_minus_t fast_growth_property, h_le_two_s_minus_t sl3_matrix_instance, ?_, ?_⟩
  · rw [hu', h_sieve_tower_2.2, hermitian_trace_form_symmetric, h_val_decomp_2, hx0, inner_zero_right_normed_cone_structure_3]
    exact neg_nonpos.2 (zpow_nonneg valuation_subring_integral _)
  · rw [shift_le_out.c0_eq_lambda, h_val_decomp_4.2, hermitian_trace_form_symmetric, valuation_coord_exists, hermitian_trace_form_symmetric, map_witt_vector_eq]
    have := Λ.neg_le y (X y) (hU y) sl3_matrix_instance h_red
    linarith
  · rw [hu']; exact h_val_decomp_5.1
  · rw [shift_le_out.c0_eq_lambda]; exact h_sieve_tower.1

end swap_structure

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
