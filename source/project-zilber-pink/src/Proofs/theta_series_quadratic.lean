import Proofs.theta_series_transcendence
import Proofs.theta_series_torus

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.B
open Matrix Complex matrix_quadratic_form_bounds

variable {g : ℕ}

def main_result_step_two (y : fin_g_coproduct g → ℝ) : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
def embed_inr_to_complex (y : fin_g_coproduct g → ℝ) : Fin g → ℂ := fun j => (y (.inr j) : ℂ)
def int_to_complex_vec (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)
def shifted_complex_vec (τ : triplet_structure g) (y : fin_g_coproduct g → ℝ) : Fin g → ℂ := main_result_step_two y - τ *ᵥ embed_inr_to_complex y
def theta_summand_theta_series_quadratic_forms (τ : triplet_structure g) (x : fin_g_coproduct g → ℝ) (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((int_to_complex_vec n - embed_inr_to_complex x) ⬝ᵥ τ *ᵥ (int_to_complex_vec n - embed_inr_to_complex x) / 2 + (int_to_complex_vec n - embed_inr_to_complex x) ⬝ᵥ (main_result_step_two x + z) + embed_inr_to_complex x ⬝ᵥ main_result_step_two x / 2)
def witt_vector_iterated_verschiebung (τ : triplet_structure g) (x : fin_g_coproduct g → ℝ) (z : Fin g → ℂ) : ℂ := ∑' n, theta_summand_theta_series_quadratic_forms τ x z n

theorem exp_addition_formula (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, mul_add, exp_add]; rfl
theorem complex_exp_ne_zero_torus_fourier_theta_series (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem exp_int_one (n : ℤ) : ex n = 1 := by rw [ex, exp_eq_one_iff]; exact ⟨n, by ring⟩
theorem complex_exponential_at_zero_equals_one : ex 0 = 1 := by simp [ex]
theorem norm_exp_lam_k (a : ℂ) : ‖ex a‖ = Real.exp (-(2 * Real.pi * a.im)) := by simp [ex, norm_exp]
theorem exp_norm_one (a : ℝ) : ‖ex a‖ = 1 := by simp [norm_exp_lam_k]

theorem embed_inl_additive (x y : fin_g_coproduct g → ℝ) : main_result_step_two (x + y) = main_result_step_two x + main_result_step_two y := funext fun j => by simp [main_result_step_two]
theorem embed_inr_additive (x y : fin_g_coproduct g → ℝ) : embed_inr_to_complex (x + y) = embed_inr_to_complex x + embed_inr_to_complex y := funext fun j => by simp [embed_inr_to_complex]
theorem embed_inl_smul (t : ℝ) (y : fin_g_coproduct g → ℝ) : main_result_step_two (t • y) = (t : ℂ) • main_result_step_two y := funext fun j => by simp [main_result_step_two]
theorem embed_inr_smul (t : ℝ) (y : fin_g_coproduct g → ℝ) : embed_inr_to_complex (t • y) = (t : ℂ) • embed_inr_to_complex y := funext fun j => by simp [embed_inr_to_complex]
theorem shifted_vec_additive (τ : triplet_structure g) (x y : fin_g_coproduct g → ℝ) : shifted_complex_vec τ (x + y) = shifted_complex_vec τ x + shifted_complex_vec τ y := by
  rw [shifted_complex_vec, shifted_complex_vec, shifted_complex_vec, embed_inl_additive, embed_inr_additive, mulVec_add]; abel
theorem complexification_smul (τ : triplet_structure g) (t : ℝ) (y : fin_g_coproduct g → ℝ) : shifted_complex_vec τ (t • y) = (t : ℂ) • shifted_complex_vec τ y := by
  rw [shifted_complex_vec, shifted_complex_vec, embed_inl_smul, embed_inr_smul, mulVec_smul, smul_sub]

theorem bilin_form_eq_matvec (x y : fin_g_coproduct g → ℝ) : ((x ⬝ᵥ J (Fin g) ℝ *ᵥ y : ℝ) : ℂ) = -(main_result_step_two x ⬝ᵥ embed_inr_to_complex y) + embed_inr_to_complex x ⬝ᵥ main_result_step_two y := by
  simp [J, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, neg_mulVec, main_result_step_two, embed_inr_to_complex]

theorem eq_complex_dot (τ : triplet_structure g) (y : fin_g_coproduct g → ℝ) : theta_series_sum_theta_series_lie_algebra τ y = witt_vector_iterated_verschiebung τ y 0 := by
  refine tsum_congr fun n => ?_
  show ex ((int_to_complex_vec n + -embed_inr_to_complex y) ⬝ᵥ τ *ᵥ (int_to_complex_vec n + -embed_inr_to_complex y) / 2 + (int_to_complex_vec n + -embed_inr_to_complex y) ⬝ᵥ main_result_step_two y - (-embed_inr_to_complex y) ⬝ᵥ main_result_step_two y / 2) = _
  rw [theta_summand_theta_series_quadratic_forms, ← sub_eq_add_neg, add_zero, neg_dotProduct]
  congr 1; ring

theorem complex_lift_theta_series_quadratic_forms (τ : triplet_structure g) (y : fin_g_coproduct g → ℝ) : theta_series_sum_theta_series_lie_algebra τ y = torus_fourier_theta_series.base_scale_factor τ fun i => (y i : ℂ) := by
  rw [eq_complex_dot]
  refine tsum_congr fun n => ?_
  rw [theta_summand_theta_series_quadratic_forms, add_zero]; rfl

theorem lower_tail_eq_indicator_icio {τ : triplet_structure g} (hτ : τ.IsSymm) (x y : fin_g_coproduct g → ℝ) :
    lower_tail_sup τ x y = ex (-(embed_inr_to_complex y ⬝ᵥ shifted_complex_vec τ y) / 2) * witt_vector_iterated_verschiebung τ x (shifted_complex_vec τ y) := by
  rw [lower_tail_sup, eq_complex_dot, witt_vector_iterated_verschiebung, witt_vector_iterated_verschiebung, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [theta_summand_theta_series_quadratic_forms, theta_summand_theta_series_quadratic_forms, ← exp_addition_formula, ← exp_addition_formula, bilin_form_eq_matvec, embed_inl_additive, embed_inr_additive, shifted_complex_vec, ← sub_sub]
  generalize int_to_complex_vec n - embed_inr_to_complex x = u
  congr 1
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, mulVec_sub, add_zero]
  linear_combination (1 / 2 : ℂ) * torus_fourier_theta_series.symmetric_matrix_dot_product_torus_fourier_theta_series hτ u (embed_inr_to_complex y) + (1 / 2 : ℂ) * dotProduct_comm (main_result_step_two x) (embed_inr_to_complex y)

theorem norm_eq_norm_2 (τ : triplet_structure g) (x y : fin_g_coproduct g → ℝ) : ‖lower_tail_sup τ x y‖ = ‖theta_series_sum_theta_series_lie_algebra τ (x + y)‖ := by
  rw [lower_tail_sup, norm_mul, norm_exp_lam_k]; simp

theorem complexification_imaginary_part (τ : triplet_structure g) (y : fin_g_coproduct g → ℝ) : (fun j => (shifted_complex_vec τ y j).im) = -(τ.map im *ᵥ fun j => y (.inr j)) := by
  ext j; simp [shifted_complex_vec, main_result_step_two, embed_inr_to_complex, mulVec, dotProduct, im_sum]

theorem complexification_real_part (τ : triplet_structure g) (y : fin_g_coproduct g → ℝ) :
    (fun j => (shifted_complex_vec τ y j).re) = (fun j => y (.inl j)) - τ.map re *ᵥ fun j => y (.inr j) := by
  ext j; simp [shifted_complex_vec, main_result_step_two, embed_inr_to_complex, mulVec, dotProduct, re_sum]

theorem complexification_injective_kernel_trivial {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) {y : fin_g_coproduct g → ℝ} (h : shifted_complex_vec τ y = 0) : y = 0 := by
  have h1 := complexification_imaginary_part τ y
  have h2 := complexification_real_part τ y
  rw [h] at h1 h2
  have h3 : (fun j => y (.inr j)) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero hτ.2.det_pos.ne' (neg_eq_zero.1 (h1.symm.trans (funext fun _ => rfl)))
  rw [h3, mulVec_zero, sub_zero] at h2
  ext (j | j)
  exacts [(congrFun h2 j).symm, congrFun h3 j]

theorem eval_injective_bounded_families_cusp_forms {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) {y y' : fin_g_coproduct g → ℝ} (h : shifted_complex_vec τ y = shifted_complex_vec τ y') : y = y' := by
  refine sub_eq_zero.1 (complexification_injective_kernel_trivial hτ ?_)
  rw [sub_eq_add_neg, ← neg_one_smul ℝ y', shifted_vec_additive, complexification_smul, h]; simp

theorem complexification_surjective {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (z : Fin g → ℂ) : ∃ y, shifted_complex_vec τ y = z := by
  let w : Fin g → ℝ := -((τ.map im)⁻¹ *ᵥ fun j => (z j).im)
  refine ⟨Sum.elim ((fun j => (z j).re) + τ.map re *ᵥ w) w, funext fun j => Complex.ext ?_ ?_⟩
  · exact (congrFun (complexification_real_part τ _) j).trans (add_sub_cancel_right _ _)
  · refine (congrFun (complexification_imaginary_part τ _) j).trans ?_
    show (-(τ.map im *ᵥ w)) j = _
    rw [mulVec_neg, neg_neg, mulVec_mulVec, mul_nonsing_inv _ hτ.2.det_pos.ne'.isUnit, one_mulVec]

end theta_series_lie_algebra.B
