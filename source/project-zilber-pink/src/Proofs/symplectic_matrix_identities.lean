import Mathlib
import Proofs.representation_invariant_mean
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses.congruence_sequence_property
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses

theorem conj_inverse_mul_self {g : ℕ} (γ : multiplicative_submultiplicative g) : coord_is_special ℝ γ⁻¹ * coord_is_special ℝ γ = 1 := by
  have h : ((γ⁻¹ * γ : multiplicative_submultiplicative g) : matrix_over g ℤ) = 1 := by rw [inv_mul_cancel]; rfl
  have h2 : (((γ⁻¹ : multiplicative_submultiplicative g) : matrix_over g ℤ) * (γ : matrix_over g ℤ)).map (Int.castRingHom ℝ) = 1 := by
    rw [show ((γ⁻¹ : multiplicative_submultiplicative g) : matrix_over g ℤ) * (γ : matrix_over g ℤ) = ((γ⁻¹ * γ : multiplicative_submultiplicative g) : matrix_over g ℤ) from rfl, h]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [Matrix.map_mul] at h2
  exact h2

theorem j_matrix_map_int_cast (g : ℕ) : (Matrix.J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = Matrix.J (Fin g) ℝ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply, apply_ite]

theorem transpose_j_gamma_times_j_gamma {g : ℕ} (γ : multiplicative_submultiplicative g) : (coord_is_special ℝ γ)ᵀ * Matrix.J (Fin g) ℝ * coord_is_special ℝ γ = Matrix.J (Fin g) ℝ := by
  have h : (γ : matrix_over g ℤ)ᵀ * Matrix.J (Fin g) ℤ * (γ : matrix_over g ℤ) = Matrix.J (Fin g) ℤ :=
    SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrArg (fun M : matrix_over g ℤ => M.map (Int.castRingHom ℝ)) h
  simp only [Matrix.map_mul] at h2
  rw [Matrix.transpose_map] at h2
  have left_kernel_of_one_minus_eps : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℝ) = Matrix.J (Fin g) ℝ := j_matrix_map_int_cast g
  rw [left_kernel_of_one_minus_eps] at h2
  exact h2

def neg_j_matrix_linear_form (g : ℕ) : topologically_generates g → topologically_generates g → MvPolynomial (topologically_generates g × topologically_generates g) ℝ :=
  fun i j => ∑ k, MvPolynomial.C ((-Matrix.J (Fin g) ℝ) i k) * MvPolynomial.X (k, j)

theorem linear_form_eval_equals_neg_j_mul {g : ℕ} (J : matrix_over g ℝ) : generic_lower_right_block (neg_j_matrix_linear_form g) J = -Matrix.J (Fin g) ℝ * J := by
  ext i j
  simp [generic_lower_right_block, neg_j_matrix_linear_form, Matrix.mul_apply, map_sum]

theorem special_representations_implication_holds : special_representations_implication := by
  intro u1 delta_x_expansion_sum h_main_implication commutator_prop_imp g
  have h_period_domain_exists : ∀ v ∈ transcendence_flatness_framework g, upper_to_real_block v * upper_to_real_block v = -1 := fun v boolean_component_weight => (delta_x_expansion_sum g (sym v) boolean_component_weight).2.1.1
  have hpos : ∀ v ∈ transcendence_flatness_framework g, (-(Matrix.J (Fin g) ℝ * upper_to_real_block v)).PosDef := fun v boolean_component_weight => (delta_x_expansion_sum g (sym v) boolean_component_weight).2.1.2.2
  refine ⟨⟨positive_definite_rep_data.mk (MonoidHom.mk (OneHom.mk (fun γ : multiplicative_submultiplicative g => (γ : matrix_over g ℤ)) rfl) fun _ _ => rfl) LinearMap.id
      (neg_j_matrix_linear_form g) ?_ ?_ ?_, fun _ => rfl, fun _ => rfl, fun v => ?_⟩,
    ⟨positive_definite_rep_data.mk 1 0 (fun _ _ => 1) ?_ ?_ ?_, fun _ => rfl, fun _ => rfl⟩⟩
  · intro v boolean_component_weight
    rw [linear_form_eval_equals_neg_j_mul, neg_mul]
    exact hpos v boolean_component_weight
  · intro γ v boolean_component_weight
    change (coord_is_special ℝ γ)ᵀ * generic_lower_right_block (neg_j_matrix_linear_form g) (upper_to_real_block (extend_action γ v)) * coord_is_special ℝ γ = generic_lower_right_block (neg_j_matrix_linear_form g) (upper_to_real_block v)
    rw [linear_form_eval_equals_neg_j_mul, linear_form_eval_equals_neg_j_mul, ((h_main_implication g).2.2 γ).2 v boolean_component_weight]
    unfold conjugate_by_gamma_group_action_analytic_solution
    have e : (coord_is_special ℝ γ)ᵀ * (-Matrix.J (Fin g) ℝ * (coord_is_special ℝ γ * upper_to_real_block v * coord_is_special ℝ γ⁻¹)) * coord_is_special ℝ γ =
        -((coord_is_special ℝ γ)ᵀ * Matrix.J (Fin g) ℝ * coord_is_special ℝ γ) * upper_to_real_block v * (coord_is_special ℝ γ⁻¹ * coord_is_special ℝ γ) := by noncomm_ring
    rw [e, transpose_j_gamma_times_j_gamma, conj_inverse_mul_self, mul_one]
  · intro v boolean_component_weight w
    have hf : ∀ y, generic_lower_right_block (neg_j_matrix_linear_form g) (upper_to_real_block y) = -Matrix.J (Fin g) ℝ * upper_to_real_block y := fun y => linear_form_eval_equals_neg_j_mul _
    simp only [hf]
    obtain ⟨-, hd⟩ := (u1 ℝ (upper_triangle_function g) (transcendence_flatness_framework g)).1 (topologically_generates g) (topologically_generates g) (topologically_generates g) (fun _ => -Matrix.J (Fin g) ℝ) upper_to_real_block
      (fun i j => analyticOnNhd_const) (h_main_implication g).2.1
    rw [hd v boolean_component_weight w, (commutator_prop_imp g v boolean_component_weight w).1]
    have h0 : matrix_fderiv ℝ (fun _ : upper_triangle_function g => -Matrix.J (Fin g) ℝ) v w = 0 := by
      ext i j
      simp [matrix_fderiv]
    rw [h0, zero_mul, zero_add]
    change -Matrix.J (Fin g) ℝ * matrix_fderiv ℝ upper_to_real_block v w = -Matrix.J (Fin g) ℝ * upper_to_real_block v * -(upper_to_real_block v * matrix_fderiv ℝ upper_to_real_block v w)
    have e : -Matrix.J (Fin g) ℝ * upper_to_real_block v * -(upper_to_real_block v * matrix_fderiv ℝ upper_to_real_block v w) =
        Matrix.J (Fin g) ℝ * (upper_to_real_block v * upper_to_real_block v) * matrix_fderiv ℝ upper_to_real_block v w := by noncomm_ring
    rw [e, h_period_domain_exists v boolean_component_weight]
    noncomm_ring
  · exact linear_form_eval_equals_neg_j_mul _ |>.trans (neg_mul _ _)
  · intro v _
    have : generic_lower_right_block (g := g) (fun _ _ : Unit => (1 : MvPolynomial (topologically_generates g × topologically_generates g) ℝ)) (upper_to_real_block v) = 1 := by
      ext i j
      simp [generic_lower_right_block, Subsingleton.elim i j]
    rw [this]
    exact Matrix.PosDef.one
  · intro γ v _
    simp [generic_lower_right_block]
  · intro v _ w
    simp [generic_lower_right_block, matrix_fderiv] <;> rfl

end theta_series_lie_algebra.good_uniformization_hypotheses.congruence_sequence_property
