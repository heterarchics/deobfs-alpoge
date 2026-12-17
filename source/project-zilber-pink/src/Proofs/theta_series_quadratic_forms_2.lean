import Proofs.theta_series_quadratic
import Proofs.theta_series_modular

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.B
open Matrix Complex matrix_quadratic_form_bounds

variable {g r : ℕ}

def psi_alpha (y : fin_g_coproduct (g + r) → ℚ) (n : Fin g → ℤ) : Fin (g + r) → ℝ :=
  fun j => Fin.addCases (fun i => (n i : ℝ)) (fun _ => 0) j - y (.inr j)
def construct_H_from_e {κ : Type} (u : κ → ℝ) : κ → ℂ := fun j => (u j : ℂ)
def option_elim_nat {κ : Type} (u : κ → ℚ) : κ → ℝ := fun j => (u j : ℝ)
def theta_series_term_theta_series_quadratic_forms (T : triplet_structure (g + r)) (y : fin_g_coproduct (g + r) → ℚ) (n : Fin g → ℤ) : ℂ :=
  ex (construct_H_from_e (psi_alpha y n) ⬝ᵥ T *ᵥ construct_H_from_e (psi_alpha y n) / 2 + ((psi_alpha y n ⬝ᵥ option_elim_nat (y ∘ .inl) + option_elim_nat (y ∘ .inr) ⬝ᵥ option_elim_nat (y ∘ .inl) / 2 : ℝ) : ℂ))
def off_diag_param (y : fin_g_coproduct (g + r) → ℚ) : fin_g_coproduct g → ℚ := fun i => y (g_inverse_lipschitz g r (.inl i))
def sign_form (y : fin_g_coproduct (g + r) → ℚ) : Fin r → ℚ := fun j => y (.inl (Fin.natAdd g j))
def factorial_power_bound_inductive_growth_and_conjugacy_bounds (y : fin_g_coproduct (g + r) → ℚ) : Fin r → ℚ := fun j => -y (.inr (Fin.natAdd g j))

theorem dot_product_coe_complex_theta_series_quadratic_forms {κ : Type} [Fintype κ] (u v : κ → ℝ) : ((u ⬝ᵥ v : ℝ) : ℂ) = construct_H_from_e u ⬝ᵥ construct_H_from_e v := by simp [dotProduct, construct_H_from_e]

theorem matrix_vec_mul_coe_complex {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℝ) (v : κ → ℝ) : construct_H_from_e (A *ᵥ v) = real_cast_bound_at_level A *ᵥ construct_H_from_e v := by
  ext i; simp [mulVec, dotProduct, construct_H_from_e, real_cast_bound_at_level]

theorem matrix_vec_mul_coe_rational_complex {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℚ) (v : κ → ℚ) : option_elim_nat (A *ᵥ v) = map_to_real_x A *ᵥ option_elim_nat v := by
  ext i; simp [mulVec, dotProduct, option_elim_nat, map_to_real_x]

theorem theta_series_sum_decomposition_theta_series_quadratic_forms (T : triplet_structure (g + r)) (y : fin_g_coproduct (g + r) → ℚ) : filtration_matroid T y = ∑' n, theta_series_term_theta_series_quadratic_forms T y n := by
  refine tsum_congr fun n => ?_
  have hu : (fun j => Fin.addCases (motive := fun _ => ℂ) (fun i => (n i : ℂ)) (fun _ => 0) j + -(y (.inr j) : ℂ)) =
      construct_H_from_e (psi_alpha y n) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [construct_H_from_e, psi_alpha, sub_eq_add_neg]
  have ha : (fun j => -(y (.inr j) : ℂ)) = -construct_H_from_e (option_elim_nat (y ∘ .inr)) := by funext j; simp [construct_H_from_e, option_elim_nat]
  have hb : (fun j => (y (.inl j) : ℂ)) = construct_H_from_e (option_elim_nat (y ∘ .inl)) := by funext j; simp [construct_H_from_e, option_elim_nat]
  simp only []
  rw [hu, ha, hb, theta_series_term_theta_series_quadratic_forms, ofReal_add, ofReal_div, dot_product_coe_complex_theta_series_quadratic_forms, dot_product_coe_complex_theta_series_quadratic_forms, neg_dotProduct]
  congr 1
  push_cast; ring

theorem dot_product_split_sum {R : Type} [CommRing R] (u v : Fin (g + r) → R) :
    u ⬝ᵥ v = (u ∘ Fin.castAdd r) ⬝ᵥ (v ∘ Fin.castAdd r) + (u ∘ Fin.natAdd g) ⬝ᵥ (v ∘ Fin.natAdd g) :=
  Fin.sum_univ_add _

theorem theta_term_factorization_theta_series_quadratic_forms {T : triplet_structure (g + r)} (hT : T.IsSymm) (y : fin_g_coproduct (g + r) → ℚ) (n : Fin g → ℤ) :
    theta_series_term_theta_series_quadratic_forms T y n = theta_summand_theta_series_quadratic_forms (delta_i T) (option_elim_nat (off_diag_param y)) (twist_unit T *ᵥ construct_H_from_e (option_elim_nat (factorial_power_bound_inductive_growth_and_conjugacy_bounds y))) n *
      ex (construct_H_from_e (option_elim_nat (factorial_power_bound_inductive_growth_and_conjugacy_bounds y)) ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ construct_H_from_e (option_elim_nat (factorial_power_bound_inductive_growth_and_conjugacy_bounds y)) + construct_H_from_e (option_elim_nat (sign_form y))) / 2) := by
  have e1 : construct_H_from_e (psi_alpha y n) ∘ Fin.castAdd r = int_to_complex_vec n - embed_inr_to_complex (option_elim_nat (off_diag_param y)) := by
    funext i; simp only [construct_H_from_e, psi_alpha, Function.comp, Fin.addCases_left, ofReal_sub, ofReal_intCast]; rfl
  have e2 : construct_H_from_e (psi_alpha y n) ∘ Fin.natAdd g = construct_H_from_e (option_elim_nat (factorial_power_bound_inductive_growth_and_conjugacy_bounds y)) := by funext i; simp [construct_H_from_e, psi_alpha, option_elim_nat, factorial_power_bound_inductive_growth_and_conjugacy_bounds]
  have g_inverse_lipschitz : construct_H_from_e (option_elim_nat (y ∘ .inr)) ∘ Fin.natAdd g = -construct_H_from_e (option_elim_nat (factorial_power_bound_inductive_growth_and_conjugacy_bounds y)) := by funext i; simp [construct_H_from_e, option_elim_nat, factorial_power_bound_inductive_growth_and_conjugacy_bounds]
  have eventually_property_c_at_top : ∀ u : Fin (g + r) → ℂ, (T *ᵥ u) ∘ Fin.castAdd r =
      delta_i T *ᵥ (u ∘ Fin.castAdd r) + twist_unit T *ᵥ (u ∘ Fin.natAdd g) := fun u => funext fun i => dot_product_split_sum _ _
  have bounded_height_and_index_main_implication : ∀ u : Fin (g + r) → ℂ, (T *ᵥ u) ∘ Fin.natAdd g = (twist_unit T)ᵀ *ᵥ (u ∘ Fin.castAdd r) +
      T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ (u ∘ Fin.natAdd g) := fun u => funext fun i => by
    refine (dot_product_split_sum _ _).trans (congrArg (· + _) (Finset.sum_congr rfl fun k _ => ?_))
    exact congrArg (· * _) (hT.apply _ _)
  rw [theta_series_term_theta_series_quadratic_forms, theta_summand_theta_series_quadratic_forms, ← exp_addition_formula, ofReal_add, ofReal_div, dot_product_coe_complex_theta_series_quadratic_forms, dot_product_coe_complex_theta_series_quadratic_forms, dot_product_split_sum, dot_product_split_sum (construct_H_from_e (psi_alpha y n)),
    dot_product_split_sum (construct_H_from_e (option_elim_nat (y ∘ .inr))), eventually_property_c_at_top, bounded_height_and_index_main_implication, e1, e2, g_inverse_lipschitz,
    show construct_H_from_e (option_elim_nat (y ∘ .inl)) ∘ Fin.castAdd r = main_result_step_two (option_elim_nat (off_diag_param y)) from rfl,
    show construct_H_from_e (option_elim_nat (y ∘ .inr)) ∘ Fin.castAdd r = embed_inr_to_complex (option_elim_nat (off_diag_param y)) from rfl,
    show construct_H_from_e (option_elim_nat (y ∘ .inl)) ∘ Fin.natAdd g = construct_H_from_e (option_elim_nat (sign_form y)) from rfl]
  generalize int_to_complex_vec n - embed_inr_to_complex (option_elim_nat (off_diag_param y)) = u
  generalize construct_H_from_e (option_elim_nat (factorial_power_bound_inductive_growth_and_conjugacy_bounds y)) = m
  congr 1
  have h : m ⬝ᵥ (twist_unit T)ᵀ *ᵥ u = u ⬝ᵥ twist_unit T *ᵥ m := by rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
  simp only [dotProduct_add, neg_dotProduct, h]
  push_cast; ring

theorem theta_series_summable_theta_series_quadratic_forms {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (y : fin_g_coproduct (g + r) → ℚ) :
    Summable fun n => ‖theta_series_term_theta_series_quadratic_forms T y n‖ := by
  have e : ∀ (x : fin_g_coproduct g → ℝ) z n, theta_summand_theta_series_quadratic_forms (delta_i T) x z n =
      torus_fourier_theta_series.term (delta_i T) (Sum.elim (main_result_step_two x + z) (embed_inr_to_complex x)) n * ex (-(embed_inr_to_complex x ⬝ᵥ z) / 2) := fun x z n => by
    show _ = ex ((int_to_complex_vec n - embed_inr_to_complex x) ⬝ᵥ delta_i T *ᵥ (int_to_complex_vec n - embed_inr_to_complex x) / 2 + (int_to_complex_vec n - embed_inr_to_complex x) ⬝ᵥ (main_result_step_two x + z) +
      embed_inr_to_complex x ⬝ᵥ (main_result_step_two x + z) / 2) * _
    rw [theta_summand_theta_series_quadratic_forms, ← exp_addition_formula, dotProduct_add (embed_inr_to_complex x)]
    congr 1; ring
  simp only [theta_term_factorization_theta_series_quadratic_forms hT.1, e, norm_mul]
  exact ((torus_fourier_theta_series.term_series_abs_summable hT.2 _).mul_right _).mul_right _

theorem linear_map_identity {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (m : Fin r → ℝ) : shifted_complex_vec (delta_i T) (abs_ev T *ᵥ m) = twist_unit T *ᵥ construct_H_from_e m := by
  have hu : IsUnit ((delta_i T).map im).det := hT.2.2.det_pos.ne'.isUnit
  refine funext fun j => Complex.ext ((congrFun (complexification_real_part _ _) j).trans ?_) ((congrFun (complexification_imaginary_part _ _) j).trans ?_)
  · show ((((twist_unit T).map re - (delta_i T).map re * (((delta_i T).map im)⁻¹ * (twist_unit T).map im)) *ᵥ m) -
      (delta_i T).map re *ᵥ ((-(((delta_i T).map im)⁻¹ * (twist_unit T).map im)) *ᵥ m)) j = _
    rw [mulVec_mulVec, ← sub_mulVec, Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel]
    simp [mulVec, dotProduct, re_sum, construct_H_from_e]
  · show (-((delta_i T).map im *ᵥ ((-(((delta_i T).map im)⁻¹ * (twist_unit T).map im)) *ᵥ m))) j = _
    rw [mulVec_mulVec, Matrix.mul_neg, neg_mulVec, neg_neg, mul_nonsing_inv_cancel_left _ _ hu]
    simp [mulVec, dotProduct, im_sum, construct_H_from_e]

theorem theta_transformation_formula {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (y : fin_g_coproduct (g + r) → ℚ) :
    filtration_matroid T y = lower_tail_sup (delta_i T) (option_elim_nat (off_diag_param y)) (abs_ev T *ᵥ option_elim_nat (factorial_power_bound_inductive_growth_and_conjugacy_bounds y)) *
      ex (construct_H_from_e (option_elim_nat (factorial_power_bound_inductive_growth_and_conjugacy_bounds y)) ⬝ᵥ (at_5 T *ᵥ construct_H_from_e (option_elim_nat (factorial_power_bound_inductive_growth_and_conjugacy_bounds y)) + construct_H_from_e (option_elim_nat (sign_form y))) / 2) := by
  rw [theta_series_sum_decomposition_theta_series_quadratic_forms, tsum_congr (theta_term_factorization_theta_series_quadratic_forms hT.1 y), tsum_mul_right, lower_tail_eq_indicator_icio (τ := delta_i T) hT.2.1, linear_map_identity hT, mul_comm (ex _), mul_assoc,
    ← exp_addition_formula, show embed_inr_to_complex (abs_ev T *ᵥ option_elim_nat (factorial_power_bound_inductive_growth_and_conjugacy_bounds y)) = construct_H_from_e ((abs_ev T).toRows₂ *ᵥ option_elim_nat (factorial_power_bound_inductive_growth_and_conjugacy_bounds y)) from rfl, matrix_vec_mul_coe_complex, at_5]
  generalize construct_H_from_e (option_elim_nat (factorial_power_bound_inductive_growth_and_conjugacy_bounds y)) = m
  generalize real_cast_bound_at_level (abs_ev T).toRows₂ = V
  have h1 : m ⬝ᵥ (Vᵀ * twist_unit T) *ᵥ m = V *ᵥ m ⬝ᵥ twist_unit T *ᵥ m := by rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h2 : m ⬝ᵥ ((twist_unit T)ᵀ * V) *ᵥ m = V *ᵥ m ⬝ᵥ twist_unit T *ᵥ m := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  refine congrArg (witt_vector_iterated_verschiebung _ _ _ * ex ·) ?_
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, h1, h2, smul_eq_mul]
  ring

theorem theta_series_analytic_theta_series_quadratic_forms (hA : good_uniformization_hypotheses.analytic_sum_exp_series) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (y : fin_g_coproduct (g + r) → ℚ) :
    AnalyticAt ℂ (fun T' : Fin (g + r) → Fin (g + r) → ℂ => filtration_matroid (Matrix.of T') y) T := by
  obtain ⟨lam, hl, hY⟩ := torus_fourier_theta_series.posdef_matrix_lower_bound_torus_fourier_theta_series hT.2.2
  let ℓ : (Fin g → ℤ) → (Fin (g + r) → Fin (g + r) → ℂ) →L[ℂ] ℂ := fun n => LinearMap.toContinuousLinearMap
    { toFun := fun T' => Real.pi * I * (construct_H_from_e (psi_alpha y n) ⬝ᵥ Matrix.of T' *ᵥ construct_H_from_e (psi_alpha y n))
      map_add' := fun A B => by rw [← Matrix.of_add_of, add_mulVec, dotProduct_add, mul_add]
      map_smul' := fun s A => by rw [← Matrix.smul_of, smul_mulVec, dotProduct_smul]; simp; ring }
  have hℓ : ∀ n T', ℓ n T' = Real.pi * I * (construct_H_from_e (psi_alpha y n) ⬝ᵥ Matrix.of T' *ᵥ construct_H_from_e (psi_alpha y n)) := fun _ _ => rfl
  let c : (Fin g → ℤ) → ℂ := fun n => ex ((psi_alpha y n ⬝ᵥ option_elim_nat (y ∘ .inl) + option_elim_nat (y ∘ .inr) ⬝ᵥ option_elim_nat (y ∘ .inl) / 2 : ℝ) : ℂ)
  have e : ∀ T' n, theta_series_term_theta_series_quadratic_forms (Matrix.of T') y n = c n * exp (ℓ n T') := fun T' n => by
    rw [theta_series_term_theta_series_quadratic_forms, exp_addition_formula, mul_comm, hℓ]
    congr 1
    rw [ex]; congr 1; ring
  have hn : ∀ n, ‖ℓ n‖ ≤ Real.pi * ((g + r + 1 : ℕ) * (psi_alpha y n ⬝ᵥ psi_alpha y n)) := fun n => by
    have h0 : 0 ≤ psi_alpha y n ⬝ᵥ psi_alpha y n := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
    rw [hℓ, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    have h1 : ‖construct_H_from_e (psi_alpha y n) ⬝ᵥ Matrix.of A *ᵥ construct_H_from_e (psi_alpha y n)‖ ≤ (∑ a, |psi_alpha y n a|) ^ 2 * ‖A‖ := by
      rw [sq, mul_assoc, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul, construct_H_from_e, Complex.norm_real, Real.norm_eq_abs, Finset.sum_mul, mulVec, dotProduct]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)) (abs_nonneg _)
      rw [norm_mul, construct_H_from_e, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (A a) b).trans (norm_le_pi_norm A a)) (abs_nonneg _)
    refine h1.trans (mul_le_mul_of_nonneg_right (sq_sum_le_card_mul_sum_sq.trans ?_) (norm_nonneg _))
    simp only [sq_abs, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (by exact_mod_cast Nat.le_succ _) (le_of_eq (Finset.sum_congr rfl fun _ _ => sq _))
      (by positivity) (by positivity)
  have hT₁ : T - (I * (lam / 2 : ℝ)) • (1 : triplet_structure (g + r)) ∈ extended_siegel_domain g r := by
    have hs : (T - (I * (lam / 2 : ℝ)) • (1 : triplet_structure (g + r))).IsSymm := hT.1.sub (isSymm_one.smul _)
    have e1 : ((T - (I * (lam / 2 : ℝ)) • (1 : triplet_structure (g + r))).submatrix (Fin.castAdd r) (Fin.castAdd r)).map im =
        (T.submatrix (Fin.castAdd r) (Fin.castAdd r)).map im - (lam / 2) • 1 := by
      ext i j
      by_cases h : i = j <;> simp [h, Matrix.one_apply]
    refine ⟨hs, hs.submatrix _, ?_⟩
    rw [e1]
    refine PosDef.of_dotProduct_mulVec_pos (hT.2.2.isHermitian.sub (isHermitian_one.smul (IsSelfAdjoint.all _)))
      fun x hx => ?_
    have h1 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      fun h => hx (dotProduct_self_eq_zero.1 h.symm)
    have h2 := hY x
    rw [show ∑ i, x i ^ 2 = x ⬝ᵥ x from Finset.sum_congr rfl fun _ _ => sq _] at h2
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    nlinarith
  simp only [theta_series_sum_decomposition_theta_series_quadratic_forms, e]
  refine (hA _ _ c ℓ T (lam / 2 / (g + r + 1 : ℕ)) (by positivity)
    (Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (theta_series_summable_theta_series_quadratic_forms hT₁ y))).1
  rw [show theta_series_term_theta_series_quadratic_forms (T - (I * (lam / 2 : ℝ)) • (1 : triplet_structure (g + r))) y n = _ from e _ n, norm_mul, norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have e2 : ℓ n (T - (I * (lam / 2 : ℝ)) • (1 : triplet_structure (g + r))) =
      ℓ n T + ((Real.pi * (lam / 2 * (psi_alpha y n ⬝ᵥ psi_alpha y n)) : ℝ) : ℂ) := by
    show Real.pi * I * (construct_H_from_e (psi_alpha y n) ⬝ᵥ (T - (I * (lam / 2 : ℝ)) • (1 : triplet_structure (g + r))) *ᵥ construct_H_from_e (psi_alpha y n)) =
      Real.pi * I * (construct_H_from_e (psi_alpha y n) ⬝ᵥ T *ᵥ construct_H_from_e (psi_alpha y n)) + _
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, ← dot_product_coe_complex_theta_series_quadratic_forms, smul_eq_mul]
    generalize psi_alpha y n ⬝ᵥ psi_alpha y n = w
    push_cast
    linear_combination (-(Real.pi : ℂ) * (lam / 2) * w) * I_mul_I
  refine le_trans ?_ (congrArg re e2).ge
  rw [add_re, ofReal_re]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hn n) (by positivity)).trans (le_of_eq ?_))
  field_simp

end theta_series_lie_algebra.B
