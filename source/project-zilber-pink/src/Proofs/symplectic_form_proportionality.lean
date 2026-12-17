import Mathlib
import Proofs.theta_series_modular
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex

variable {g : ℕ}

private lemma rational_common_denominator_symmetric_matrix_foundation {ι : Type} [Fintype ι] (y : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : ι → ℤ, ∀ i, y i = (z i : ℚ) / N := by
  have hp : 0 < ∏ j, (y j).den := Finset.prod_pos fun j _ => (y j).den_pos
  refine ⟨∏ j, (y j).den, hp, fun i => (y i).num * ((∏ j, (y j).den) / (y i).den : ℕ), fun i => ?_⟩
  obtain ⟨k, hk⟩ : (y i).den ∣ ∏ j, (y j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  rw [hk] at hp ⊢
  have transition_matrix_existence : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at hp)
  beta_reduce
  rw [Nat.mul_div_cancel_left k (y i).den_pos]
  push_cast
  rw [mul_div_mul_right _ _ transition_matrix_existence, Rat.num_div_den]

private lemma linear_form_scaling_identity (p_adic_main_theorem : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds) (implies_theta_analyticity_2 : theta_analyticity_and_derivative) (γ : multiplicative_submultiplicative g) (hγ : approx_mod_integer 4 γ.1 1) (τ : triplet_structure g)
    (hτ : τ ∈ symm_implies g) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y : topologically_generates g → ℚ,
      base_scale_factor τ (fun i => (y i : ℂ)) = κ * base_scale_factor (multiplicative_action_instance γ.1 τ) (coord_is_special ℂ γ *ᵥ fun i => (y i : ℂ)) := by
  obtain ⟨κ, hκ, complex_sign_to_zmod2⟩ := ((p_adic_main_theorem g).2 γ τ hτ (Or.inl hγ)).val
  refine ⟨κ, hκ, fun y => ?_⟩
  obtain ⟨N, hN, z, hz⟩ := rational_common_denominator_symmetric_matrix_foundation y
  have h := complex_sign_to_zmod2 N (2 * N ^ 2) (by positivity) dvd_rfl z
  rw [RingEquiv.refl_apply, (implies_theta_analyticity_2 g).1, (implies_theta_analyticity_2 g).1] at h
  convert h using 3
  · simp [hz]
  · funext i
    simp [hz, coord_is_special, mulVec, dotProduct, Finset.sum_div, mul_div_assoc, add_div]

private lemma analyticity_of_sym_eval (implies_theta_analyticity_2 : theta_analyticity_and_derivative) {v : upper_triangle_function g} (boolean_component_weight : v ∈ transcendence_flatness_framework g) (y : topologically_generates g → ℂ) :
    AnalyticAt ℂ (base_scale_factor (sym v)) y :=
  ((implies_theta_analyticity_2 g).2 v boolean_component_weight y).1.comp (analyticAt_const.prod analyticAt_id)

private lemma symplectic_form_preserved_by_gamma (γ : multiplicative_submultiplicative g) :
    coord_is_special ℂ γ * Matrix.J (Fin g) ℂ * (coord_is_special ℂ γ)ᵀ = Matrix.J (Fin g) ℂ := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff.1 γ.2)
  simp only [Matrix.map_mul, Matrix.transpose_map] at h
  have left_kernel_of_one_minus_eps : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℂ) = Matrix.J (Fin g) ℂ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply, apply_ite]
  rw [left_kernel_of_one_minus_eps] at h
  exact h

private lemma equivariant_map_scales_evaluation (implies_theta_analyticity_2 : theta_analyticity_and_derivative) (γ : multiplicative_submultiplicative g) {v v' : upper_triangle_function g} (boolean_component_weight : v ∈ transcendence_flatness_framework g) (hv' : v' ∈ transcendence_flatness_framework g)
    (j : triplet_structure g) (hP : coord_is_special ℂ γ * fromRows (sym v) (1 : triplet_structure g) = fromRows (sym v') (1 : triplet_structure g) * j)
    (κ : ℂ) (h_log_height_bound_2 : ∀ y, base_scale_factor (sym v) y = κ * base_scale_factor (sym v') (coord_is_special ℂ γ *ᵥ y)) (y : topologically_generates g → ℂ) :
    j *ᵥ tau_shifted_sum (sym v) y = κ • tau_shifted_sum (sym v') (coord_is_special ℂ γ *ᵥ y) := by
  set A := coord_is_special ℂ γ with hA
  set is_special_element_def := Matrix.J (Fin g) ℂ with height_sum_bound_6
  let L : (topologically_generates g → ℂ) →L[ℂ] (topologically_generates g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hL : ∀ y, L y = A *ᵥ y := fun y => rfl
  have hd' : HasFDerivAt (base_scale_factor (sym v')) (fderiv ℂ (base_scale_factor (sym v')) (L y)) (L y) :=
    (analyticity_of_sym_eval implies_theta_analyticity_2 hv' (L y)).differentiableAt.hasFDerivAt
  have homogeneous_poly_deriv_at_zero : ∀ η, fderiv ℂ (base_scale_factor (sym v)) y η = κ * fderiv ℂ (base_scale_factor (sym v')) (A *ᵥ y) (A *ᵥ η) := by
    intro η
    have h_sum_elim_eq : base_scale_factor (sym v) = fun y => κ * (base_scale_factor (sym v') ∘ L) y := funext fun y => h_log_height_bound_2 y
    rw [h_sum_elim_eq, ((hd'.comp y L.hasFDerivAt).const_mul κ).fderiv]
    rfl
  set X := fromRows (sym v) (1 : triplet_structure g) *ᵥ tau_shifted_sum (sym v) y + (base_scale_factor (sym v) y / 2) • y with hX
  set X' := fromRows (sym v') (1 : triplet_structure g) *ᵥ tau_shifted_sum (sym v') (A *ᵥ y) +
    (base_scale_factor (sym v') (A *ᵥ y) / 2) • (A *ᵥ y) with hX'
  have hc : -(2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have hJX : is_special_element_def *ᵥ X = κ • (Aᵀ *ᵥ (is_special_element_def *ᵥ X')) := by
    apply dotProduct_eq
    intro u
    have e := homogeneous_poly_deriv_at_zero u
    rw [((implies_theta_analyticity_2 g).2 v boolean_component_weight y).2.2.1 u, ((implies_theta_analyticity_2 g).2 v' hv' (A *ᵥ y)).2.2.1 (A *ᵥ u)] at e
    have matrix_right_inverse : (is_special_element_def *ᵥ X) ⬝ᵥ u = u ⬝ᵥ (is_special_element_def *ᵥ X) := dotProduct_comm _ _
    have matrix_left_inverse : (κ • (Aᵀ *ᵥ (is_special_element_def *ᵥ X'))) ⬝ᵥ u = κ * ((A *ᵥ u) ⬝ᵥ (is_special_element_def *ᵥ X')) := by
      rw [dotProduct_comm, dotProduct_smul, smul_eq_mul, dotProduct_mulVec, vecMul_transpose]
    rw [matrix_right_inverse, matrix_left_inverse]
    rw [← height_sum_bound_6, ← hX, ← hX'] at e
    apply mul_left_cancel₀ hc
    rw [e]
    ring
  have h_mul_le_9 : A *ᵥ X = κ • X' := by
    have h := congrArg (fun Z => (A * is_special_element_def) *ᵥ Z) hJX
    simp only [mulVec_mulVec, mulVec_smul] at h
    have m1 : A * is_special_element_def * is_special_element_def = -A := by rw [mul_assoc, height_sum_bound_6, J_squared, mul_neg, mul_one]
    have double_poly_map : A * is_special_element_def * (Aᵀ * is_special_element_def) = -1 := by rw [← mul_assoc, hA, height_sum_bound_6, symplectic_form_preserved_by_gamma, J_squared]
    rw [m1, double_poly_map, neg_mulVec, neg_mulVec, one_mulVec, smul_neg, neg_inj] at h
    exact h
  have sup_tangent_det_pos : fromRows (sym v') (1 : triplet_structure g) *ᵥ (j *ᵥ tau_shifted_sum (sym v) y) =
      fromRows (sym v') (1 : triplet_structure g) *ᵥ (κ • tau_shifted_sum (sym v') (A *ᵥ y)) := by
    rw [hX, hX', mulVec_add, mulVec_smul, smul_add, smul_smul, h_log_height_bound_2 y, mul_div_assoc] at h_mul_le_9
    rw [mulVec_mulVec, ← hP, ← mulVec_mulVec, mulVec_smul]
    exact add_right_cancel h_mul_le_9
  funext i
  have := congrFun sup_tangent_det_pos (Sum.inr i)
  simpa [fromRows_mulVec] using this

theorem proportional_forms_from_hypotheses_result : proportional_forms_from_hypotheses := by
  intro p_adic_main_theorem delta_eq_difference prove_group_action_analyticity implies_theta_analyticity_2 analytic_rat_vanishing g γ hγ v boolean_component_weight
  obtain ⟨hden, hv', hP, -⟩ := (delta_eq_difference g).2.2.2 γ v boolean_component_weight
  have hτ' : sym (extend_action γ v) = multiplicative_action_instance γ.1 (sym v) := ((prove_group_action_analyticity g v).2 γ hden).2.1
  obtain ⟨κ, hκ, log_height_rational_bound⟩ := linear_form_scaling_identity p_adic_main_theorem implies_theta_analyticity_2 γ hγ (sym v) boolean_component_weight
  rw [← hτ'] at log_height_rational_bound
  let L : (topologically_generates g → ℂ) →L[ℂ] (topologically_generates g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (coord_is_special ℂ γ))
  have hL : ∀ y, L y = coord_is_special ℂ γ *ᵥ y := fun y => rfl
  have h_log_height_bound_2 : ∀ y, base_scale_factor (sym v) y = κ * base_scale_factor (sym (extend_action γ v)) (coord_is_special ℂ γ *ᵥ y) := by
    have h0 := analytic_rat_vanishing (topologically_generates g) (fun y => base_scale_factor (sym v) y - κ * base_scale_factor (sym (extend_action γ v)) (L y))
      (fun y _ => (analyticity_of_sym_eval implies_theta_analyticity_2 boolean_component_weight y).sub
        (analyticAt_const.mul ((analyticity_of_sym_eval implies_theta_analyticity_2 hv' (L y)).comp (L.analyticAt y))))
      (fun y => by simp only [hL]; exact sub_eq_zero.mpr (log_height_rational_bound y))
    intro y
    simpa [hL, sub_eq_zero] using h0 y
  exact ⟨κ, hκ, fun y => ⟨h_log_height_bound_2 y, equivariant_map_scales_evaluation implies_theta_analyticity_2 γ boolean_component_weight hv' _ hP κ h_log_height_bound_2 y⟩⟩

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
