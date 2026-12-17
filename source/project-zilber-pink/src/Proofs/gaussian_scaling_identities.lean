import Proofs.ultrametric_height_axioms
import Proofs.gaussian_transform_class
import Proofs.bilinear_form_approximation_2
import Proofs.automorphism_extension
import Proofs.theta_series_bilinear_form
import Proofs.torsion_zmod_classification
import Proofs.theta_norm_integrality

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open bilinear_form_shift_operator (alternating_bilinear_form_siegel_parabolic_covering norm_sq_of_bounded_degree evaluate_over_D apply_group_element_at_index structure_morphism_data section_retraction_structure hermitian_complex_structure Std four_theta_identity_degree_g unit_factor_two IsRat map_int_to_rat map_to_real_x commutant_of_J choice_admissibility truncated_composition_in_kernel)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}

theorem q_param_norm_formula (t : ℝ) : ‖bilinear_form_shift_operator.exp_decay_factor t‖ = 1 := by simp [bilinear_form_shift_operator.exp_decay_factor, norm_exp]
theorem ne_zero_graded_complex_eigenspace (t : ℝ) : bilinear_form_shift_operator.exp_decay_factor t ≠ 0 := exp_ne_zero _
theorem theta_zero_x : bilinear_form_shift_operator.exp_decay_factor 0 = 1 := by simp [bilinear_form_shift_operator.exp_decay_factor]
theorem gaussian_shift_composition (y z : ι → ℝ) (f : (ι → ℝ) → ℂ) : structure_morphism_data E y (structure_morphism_data E z f) = bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E z y / 2) • structure_morphism_data E (y + z) f :=
  (bilinear_form_shift_operator.index_type_main_holds ι E 0).1 y z f
omit [Fintype ι] [DecidableEq ι] in
theorem scaling_additive_bilinear_form_shift_operator (N : ℕ) (x y : ι → ℤ) : apply_group_element_at_index N (x + y) = apply_group_element_at_index N x + apply_group_element_at_index N y := funext fun i => by simp [apply_group_element_at_index, add_div]
omit [Fintype ι] [DecidableEq ι] in
theorem composition_action_on_element {N : ℕ} (h : 0 < N) (M : ℕ) (x : ι → ℤ) : apply_group_element_at_index (N * M) (N • x) = apply_group_element_at_index M x := funext fun i => by
  simp [apply_group_element_at_index, mul_div_mul_left _ _ (show (N : ℝ) ≠ 0 by positivity)]
omit [Fintype ι] [DecidableEq ι] in
theorem identity_coeff_at_index (x : ι → ℤ) : apply_group_element_at_index 1 x = evaluate_over_D x := funext fun i => by simp [apply_group_element_at_index, evaluate_over_D]
omit [Fintype ι] [DecidableEq ι] in
theorem scaling_N_times_N_is_identity {N : ℕ} (h : 0 < N) (x : ι → ℤ) : apply_group_element_at_index N (N • x) = evaluate_over_D x := by rw [← identity_coeff_at_index, ← composition_action_on_element h 1, mul_one]
omit [DecidableEq ι] in
theorem sigma_root_of_unity_scaling {N : ℕ} {σ : ℂ → ℂ} {u w c} (H : equivariance_condition_height_bounds_and_theta_series_approximation E θ N σ u w c) (a b : ι → ℤ) :
    σ (bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N a) (apply_group_element_at_index N b) / 2)) = bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N (u *ᵥ a)) (apply_group_element_at_index N (u *ᵥ b)) / 2) := by
  simpa only [theta_series_lie_algebra.exp_decay_factor, bilinear_form_shift_operator.exp_decay_factor, ofReal_div, ofReal_ofNat] using H.2 a b
omit [DecidableEq ι] in
theorem gaussian_linear_in_scalar (y : ι → ℝ) (s : ℂ) : structure_morphism_data E y (s • θ) = s • structure_morphism_data E y θ := funext fun p => mul_left_comm _ _ _
omit [DecidableEq ι] in
theorem gauss_sum_quadratic_form_identity (E : Matrix ι ι ℤ) (N : ℕ) (a b : ι → ℤ) :
    bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N a) (apply_group_element_at_index N b) / 2) = exp (2 * Real.pi * I / (2 * N ^ 2 : ℕ)) ^ (a ⬝ᵥ E *ᵥ b) := by
  have : alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N a) (apply_group_element_at_index N b) = (a ⬝ᵥ E *ᵥ b : ℤ) / N ^ 2 := by
    simp only [alternating_bilinear_form_siegel_parabolic_covering, apply_group_element_at_index, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← exp_int_mul, this, bilinear_form_shift_operator.exp_decay_factor]
  congr 1
  push_cast
  ring

omit [DecidableEq ι] in
theorem root_of_unity_congruence_mod_N {N : ℕ} (h : 0 < N) {a a' b b' : ι → ℤ} (ha : truncated_composition_in_kernel N a = truncated_composition_in_kernel N a') (hb : truncated_composition_in_kernel N b = truncated_composition_in_kernel N b') :
    bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N a) (apply_group_element_at_index N b) / 2) = bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N a') (apply_group_element_at_index N b') / 2) := by
  have z := isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)
  rw [gauss_sum_quadratic_form_identity, gauss_sum_quadratic_form_identity, ← div_eq_one_iff_eq (zpow_ne_zero _ (exp_ne_zero _)), ← zpow_sub₀ (exp_ne_zero _),
    z.zpow_eq_one_iff_dvd, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  have e : ∀ a : ι → ℤ, ∀ i, (a i : ZMod (2 * N ^ 2)) = truncated_composition_in_kernel N a i := fun _ _ => rfl
  simp only [dotProduct, mulVec, Int.cast_sum, Int.cast_mul, e, ha, hb]

theorem trace_identity_mod_N (T : section_retraction_structure E J θ) {N : ℕ} (h : 0 < N) (a l : ι → ℤ) :
    ∃ z : ℂ, z ^ (2 * N) = 1 ∧ structure_morphism_data E (apply_group_element_at_index N a) θ = z • structure_morphism_data E (apply_group_element_at_index N (a + N • l)) θ := by
  have p := bilinear_form_shift_operator.D.unit_circle_char_power_rule E one_pos h l a
  have e := gaussian_shift_composition (E := E) (apply_group_element_at_index N a) (evaluate_over_D l) θ
  rw [scaling_additive_bilinear_form_shift_operator, scaling_N_times_N_is_identity h]
  rw [one_mul, identity_coeff_at_index] at p
  obtain t | t := T.affine_transform l <;> rw [t] at e
  · exact ⟨_, p, e⟩
  · exact ⟨_, ((even_two_mul N).neg_pow _).trans p, by rw [neg_smul, ← e, ← neg_one_smul ℂ θ, gaussian_linear_in_scalar]; simp⟩

theorem gaussian_decomposition_root_of_unity (T : section_retraction_structure E J θ) {N : ℕ} (h : 0 < N) (a : ι → ℤ) :
    ∃ (z : ℂ) (c : ι → Fin N), z ^ (2 * N) = 1 ∧ ∀ p, structure_morphism_data E (apply_group_element_at_index N a) θ p = z * definable_x E θ N p c := by
  have : ∀ i, ∃ (c : Fin N) (m : ℤ), a i + N * m = (c : ℕ) := fun i => by
    have := Int.emod_nonneg (a i) (show (N : ℤ) ≠ 0 by omega)
    have := Int.emod_lt_of_pos (a i) (show (0 : ℤ) < N by omega)
    exact ⟨⟨(a i % N).toNat, by omega⟩, -(a i / N), by rw [Int.toNat_of_nonneg (by omega), Int.emod_def]; ring⟩
  choose c m hc using this
  obtain ⟨z, integer_matrix_one, e⟩ := trace_identity_mod_N T h a m
  exact ⟨z, c, integer_matrix_one, fun p => by rw [e, definable_x, ← funext hc]; rfl⟩

theorem gaussian_congruence_mod_N (T : section_retraction_structure E J θ) {N : ℕ} (h : 0 < N) {a a' : ι → ℤ} (ha : truncated_composition_in_kernel N a = truncated_composition_in_kernel N a') :
    structure_morphism_data E (apply_group_element_at_index N a) θ = structure_morphism_data E (apply_group_element_at_index N a') θ := by
  choose m hm using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun ha i)
  have e0 : structure_morphism_data E (evaluate_over_D (N • m)) (structure_morphism_data E (evaluate_over_D (N • m)) θ) = θ := by
    obtain t | t := T.affine_transform (N • m) <;> rw [t]
    exacts [t, by rw [← neg_one_smul ℂ θ, gaussian_linear_in_scalar, t]; simp]
  have e1 : evaluate_over_D (N • m) = apply_group_element_at_index N (N • N • m) := by rw [← identity_coeff_at_index, ← composition_action_on_element h, mul_one]
  have r : ∀ b, bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N (N • N • m + N • N • m)) (apply_group_element_at_index N b) / 2) = 1 := fun b => by
    rw [root_of_unity_congruence_mod_N h (a' := 0) (funext fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ⟨-m i, by simp; ring⟩) rfl,
      gauss_sum_quadratic_form_identity, zero_dotProduct, zpow_zero]
  have s : alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D (N • m)) (evaluate_over_D (N • m)) = 0 := by
    have : (E.map (Int.cast : ℤ → ℝ))ᵀ = -E.map Int.cast := by rw [← transpose_map, T.to_mvpolynomial.ad_L_anticommutes_with, Matrix.map_neg _ Int.cast_neg]
    rw [← add_self_eq_zero]
    nth_rw 1 [alternating_bilinear_form_siegel_parabolic_covering, dotProduct_mulVec, ← mulVec_transpose, this, neg_mulVec, dotProduct_comm, dotProduct_neg]
    exact neg_add_cancel _
  rw [gaussian_shift_composition, s, zero_div, theta_zero_x, one_smul, e1, ← scaling_additive_bilinear_form_shift_operator] at e0
  conv_lhs => rw [← e0, gaussian_shift_composition, r, one_smul, ← scaling_additive_bilinear_form_shift_operator]
  congr 2
  ext i
  have := hm i
  simp only [Pi.add_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul]
  push_cast at this
  linear_combination -this

theorem mul_char_zero_maps_roots_of_unity_to_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) {z : ℂ} {n : ℕ} (h : n ≠ 0)
    (hz : z ^ n = 1) : ν z = 1 :=
  (pow_eq_one_iff_of_nonneg zero_le h).1 ((map_pow _ _ _).symm.trans ((congrArg _ hz).trans (map_one _)))

theorem le_of_factored_as_root_of_unity_times {κ κ' : Type} [Fintype κ] [Fintype κ'] {x : κ → ℂ} {y : κ' → ℂ}
    (h : ∀ i, ∃ (z : ℂ) (n : ℕ) (j : κ'), n ≠ 0 ∧ z ^ n = 1 ∧ x i = z * y j) : Le 0 x y := fun Γ _ ν t _ => by
  rw [pow_zero, one_mul]
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨z, n, j, n0, integer_matrix_one, e⟩ := h i
  rw [e, map_mul, mul_char_zero_maps_roots_of_unity_to_one ν n0 integer_matrix_one, one_mul]
  exact Finset.le_sup (f := fun i => ν (y i)) (Finset.mem_univ j)

theorem nondegenerate_implies_nonzero_and_normalized {κ : Type} [Fintype κ] {x : κ → ℂ} (h : polynomial_data_structure x) : x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ vanishing_ideal_cone_geometry (s • x) := by
  obtain ⟨t, K, _, y, s, s0, y0_in_domain_X, e, -⟩ := h
  refine ⟨fun h => y0_in_domain_X (funext fun i => Subtype.ext ((mul_eq_zero.1 ((e i).symm.trans (congrFun h i))).resolve_left s0)),
    s⁻¹, inv_ne_zero s0, fun i => ?_⟩
  rw [Pi.smul_apply, e, smul_eq_mul, inv_mul_cancel_left₀ s0]
  exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (y i))

theorem galois_subgroup_degree_bound (k K : vector_field_and_frame_conditions) [NumberField k] [NumberField K] [IsGalois ℚ K] (le : k ≤ K) {A : Type} [Group A] [Finite A]
    (S : Submonoid ((K ≃ₐ[ℚ] K) × A)) (h : ∀ σ : K ≃ₐ[ℚ] K, (∀ x : K, x.1 ∈ k → σ x = x) → ∃ a, (σ, a) ∈ S) :
    ∃ G : Subgroup ((K ≃ₐ[ℚ] K) × A), (∀ γ ∈ G, γ ∈ S) ∧
      Module.finrank ℚ K ≤ Module.finrank ℚ k * Nat.card ((MonoidHom.fst _ _).comp G.subtype).range := by
  refine ⟨⟨S, fun {x} hx => Submonoid.powers_le.2 hx
    ((isOfFinOrder_of_finite x).mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers x)))⟩, fun _ h => h, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ (IntermediateField.restrict le) K,
    ← (IntermediateField.restrictAlgEquiv le).toLinearEquiv.finrank_eq, ← IsGalois.card_fixingSubgroup_eq_finrank]
  refine Nat.mul_le_mul_left _ (Subgroup.card_le_of_le fun σ hσ => ?_)
  obtain ⟨a, ha⟩ := h σ fun x hx => hσ ⟨x, (IntermediateField.mem_restrict le x).2 hx⟩
  exact ⟨⟨_, ha⟩, rfl⟩

end theta_series_lie_algebra.lie_algebra_height_and_submodule
