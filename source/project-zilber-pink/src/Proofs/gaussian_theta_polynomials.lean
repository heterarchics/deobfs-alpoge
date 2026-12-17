module
public import Proofs.gaussian_theta_summability_3

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Real

private theorem positive_definite_matrix_nonsingular {g : ℕ} {c C : ℝ}
    {Y : Matrix (Fin g) (Fin g) ℝ} (hc : 0 < c) (hY : good_matrix_conditions c C Y) : Y.det ≠ 0 := by
  obtain ⟨-, -, hpd, hdiag⟩ := hY
  intro differentiability_of_matrix_determinant
  obtain ⟨v, boolean_component_weight, h_aeval_eq_y⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr differentiability_of_matrix_determinant
  obtain ⟨i, hi⟩ := Function.ne_iff.mp boolean_component_weight
  have tendsto_v : v i ≠ 0 := by simpa using hi
  have h1 := hpd v
  rw [h_aeval_eq_y, dotProduct_zero] at h1
  have hpos : 0 < ∑ j, Y j j * v j ^ 2 := by
    have h_diag_nonneg : 0 < Y i i := lt_of_lt_of_le hc (hdiag i)
    refine lt_of_lt_of_le (mul_pos h_diag_nonneg (by positivity : (0 : ℝ) < v i ^ 2)) ?_
    exact Finset.single_le_sum (f := fun j => Y j j * v j ^ 2)
      (fun j _ => mul_nonneg (hc.le.trans (hdiag j)) (sq_nonneg _)) (Finset.mem_univ i)
  nlinarith [mul_pos hc hpos]

private theorem matrix_vec_mul_inv_vec_eq_id {g : ℕ} {c C : ℝ}
    {Y : Matrix (Fin g) (Fin g) ℝ} (hc : 0 < c) (hY : good_matrix_conditions c C Y) (y : Fin g → ℝ) :
    Y *ᵥ (Y⁻¹ *ᵥ y) = y := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (positive_definite_matrix_nonsingular hc hY).isUnit,
    one_mulVec]

private theorem symmetric_matrix_quadratic_completion {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hS : Y.IsSymm)
    {x y : Fin g → ℝ} (hx : Y *ᵥ x = y) (v : Fin g → ℝ) :
    -π * (v ⬝ᵥ Y *ᵥ v) - 2 * π * (v ⬝ᵥ y) =
      -π * ((v + x) ⬝ᵥ Y *ᵥ (v + x)) + π * (x ⬝ᵥ Y *ᵥ x) := by
  have h1 : x ⬝ᵥ Y *ᵥ v = v ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hS.eq, hx, dotProduct_comm]
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h1, hx]
  ring

private theorem abs_le_one_plus_sq (t : ℝ) : |t| ≤ 1 + t ^ 2 := by
  nlinarith [sq_abs t, sq_nonneg (|t| - 1), abs_nonneg t]

private theorem mv_poly_eval_norm_bound_gaussian_theta_transformations_3 {g d : ℕ} (P : MvPolynomial (Fin g) ℂ)
    (hP : P.totalDegree ≤ d) (z : Fin g → ℝ) :
    ‖MvPolynomial.eval (fun i => (z i : ℂ)) P‖ ≤
      (∑ m ∈ P.support, ‖P.coeff m‖) * (1 + ∑ i, z i ^ 2) ^ d := by
  set T := 1 + ∑ i, z i ^ 2 with hT
  have hsq : ∀ i, z i ^ 2 ≤ ∑ j, z j ^ 2 := fun i =>
    Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
  have analytic_approx_3 : 1 ≤ T := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (z i))
    linarith
  have hzi : ∀ i, |z i| ≤ T := fun i => by linarith [abs_le_one_plus_sq (z i), hsq i]
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  gcongr
  have total_coeff_degree : ∑ i ∈ m.support, m i ≤ d := (MvPolynomial.le_totalDegree hm).trans hP
  calc ∏ i ∈ m.support, ‖(z i : ℂ) ^ m i‖ = ∏ i ∈ m.support, |z i| ^ m i := by
        simp [norm_pow, Complex.norm_real]
    _ ≤ ∏ i ∈ m.support, T ^ m i := by
        gcongr with i
        exact hzi i
    _ = T ^ (∑ i ∈ m.support, m i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ T ^ d := pow_le_pow_right₀ analytic_approx_3 total_coeff_degree

private def one_plus_sum_sq_pow (g d : ℕ) : MvPolynomial (Fin g) ℂ :=
  (1 + ∑ i, MvPolynomial.X i ^ 2) ^ d

private theorem one_plus_sum_sq_pow_total_degree (g d : ℕ) :
    (one_plus_sum_sq_pow g d).totalDegree ≤ 2 * d := by
  have h : (1 + ∑ i : Fin g, (MvPolynomial.X i : MvPolynomial (Fin g) ℂ) ^ 2).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (MvPolynomial.totalDegree_X_pow _ _).le
  calc (one_plus_sum_sq_pow g d).totalDegree ≤ d * 2 :=
        (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left d h)
    _ = 2 * d := mul_comm _ _

private theorem one_plus_sum_sq_pow_eval {g : ℕ} (d : ℕ) (v : Fin g → ℝ) :
    ‖MvPolynomial.eval (fun i => (v i : ℂ)) (one_plus_sum_sq_pow g d)‖ = (1 + ∑ i, v i ^ 2) ^ d := by
  have h : MvPolynomial.eval (fun i => (v i : ℂ)) (one_plus_sum_sq_pow g d) =
      ((1 + ∑ i, v i ^ 2 : ℝ) : ℂ) ^ d := by
    simp [one_plus_sum_sq_pow]
  rw [h, norm_pow, Complex.norm_of_nonneg (by positivity)]

theorem intermediate_implication_result : intermediate_implication_prop_gaussian_theta_transformations := by
  intro hD g d c C R hc
  obtain ⟨N₀, K, κ, hκ, log_bound_2⟩ := hD g (2 * d) c C (2 * R) hc
  refine ⟨N₀, K * (∑ m ∈ (one_plus_sum_sq_pow g d).support, ‖(one_plus_sum_sq_pow g d).coeff m‖) *
    (2 + 2 * g * R ^ 2) ^ d, κ, hκ, fun N hN Y hY u y hu hx P hP => ?_⟩
  set B : ℝ := 2 + 2 * g * R ^ 2 with hB
  set M : ℝ := ∑ m ∈ (one_plus_sum_sq_pow g d).support, ‖(one_plus_sum_sq_pow g d).coeff m‖ with hM
  set x := Y⁻¹ *ᵥ y with h_x_def
  have h_cone_fibration : Y *ᵥ x = y := matrix_vec_mul_inv_vec_eq_id hc hY y
  have hS : Y.IsSymm := hY.1
  set w : Fin g → ℝ := u + x with hw
  have h_partial_choice : ∀ i, |w i| ≤ 2 * R := fun i => by
    have := abs_add_le (u i) (x i)
    simp only [hw, Pi.add_apply]
    linarith [hu i, hx i]
  obtain ⟨hsum, hbound⟩ :=
    log_bound_2 N hN Y hY w h_partial_choice (one_plus_sum_sq_pow g d) (one_plus_sum_sq_pow_total_degree g d)
  set S := ∑ m ∈ P.support, ‖P.coeff m‖ with h_s_def_3
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hshift : ∀ k, shifted_rational_index w N k = shifted_rational_index u N k + x := fun k => by
    funext i
    simp only [shifted_rational_index, hw, Pi.add_apply]
    ring
  have exp_nilpotent_intertiner : ∀ k, exp (-π * (shifted_rational_index u N k ⬝ᵥ Y *ᵥ shifted_rational_index u N k) -
      2 * π * (shifted_rational_index u N k ⬝ᵥ y)) =
      exp (-π * (shifted_rational_index w N k ⬝ᵥ Y *ᵥ shifted_rational_index w N k)) * exp (π * (x ⬝ᵥ Y *ᵥ x)) :=
    fun k => by rw [symmetric_matrix_quadratic_completion hS h_cone_fibration, ← hshift, Real.exp_add]
  have hbase : ∀ k, 1 + ∑ i, shifted_rational_index u N k i ^ 2 ≤
      B * (1 + ∑ i, shifted_rational_index w N k i ^ 2) := fun k => by
    have hsq : ∀ i, shifted_rational_index u N k i ^ 2 ≤ 2 * shifted_rational_index w N k i ^ 2 + 2 * R ^ 2 :=
      fun i => by
        have e : shifted_rational_index u N k i = shifted_rational_index w N k i - x i := by
          rw [hshift]; simp
        have hx2 : x i ^ 2 ≤ R ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg (x i)) (hx i) 2
          rwa [sq_abs] at this
        rw [e]
        nlinarith [sq_nonneg (shifted_rational_index w N k i + x i)]
    have hsum' : ∑ i, shifted_rational_index u N k i ^ 2 ≤
        2 * ∑ i, shifted_rational_index w N k i ^ 2 + g * (2 * R ^ 2) := by
      refine (Finset.sum_le_sum fun i _ => hsq i).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hW : 0 ≤ ∑ i, shifted_rational_index w N k i ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hg : 0 ≤ (g : ℝ) * R ^ 2 * ∑ i, shifted_rational_index w N k i ^ 2 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg g) (sq_nonneg R)) hW
    rw [hB]
    nlinarith
  have hB1 : 0 ≤ B := by rw [hB]; positivity
  have existence_special_eigenvector : ∀ k, ‖MvPolynomial.eval (fun i => (shifted_rational_index u N k i : ℂ)) P‖ *
      exp (-π * (shifted_rational_index u N k ⬝ᵥ Y *ᵥ shifted_rational_index u N k) -
        2 * π * (shifted_rational_index u N k ⬝ᵥ y)) ≤
      (S * B ^ d * exp (π * (x ⬝ᵥ Y *ᵥ x))) *
        (‖MvPolynomial.eval (fun i => (shifted_rational_index w N k i : ℂ)) (one_plus_sum_sq_pow g d)‖ *
          exp (-π * (shifted_rational_index w N k ⬝ᵥ Y *ᵥ shifted_rational_index w N k))) := fun k => by
    rw [exp_nilpotent_intertiner k, one_plus_sum_sq_pow_eval]
    have h1 := mv_poly_eval_norm_bound_gaussian_theta_transformations_3 P hP (shifted_rational_index u N k)
    have h2 : (1 + ∑ i, shifted_rational_index u N k i ^ 2) ^ d ≤
        B ^ d * (1 + ∑ i, shifted_rational_index w N k i ^ 2) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hbase k) d
    calc ‖MvPolynomial.eval (fun i => (shifted_rational_index u N k i : ℂ)) P‖ *
          (exp (-π * (shifted_rational_index w N k ⬝ᵥ Y *ᵥ shifted_rational_index w N k)) *
            exp (π * (x ⬝ᵥ Y *ᵥ x)))
        ≤ (S * (1 + ∑ i, shifted_rational_index u N k i ^ 2) ^ d) *
          (exp (-π * (shifted_rational_index w N k ⬝ᵥ Y *ᵥ shifted_rational_index w N k)) *
            exp (π * (x ⬝ᵥ Y *ᵥ x))) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (S * (B ^ d * (1 + ∑ i, shifted_rational_index w N k i ^ 2) ^ d)) *
          (exp (-π * (shifted_rational_index w N k ⬝ᵥ Y *ᵥ shifted_rational_index w N k)) *
            exp (π * (x ⬝ᵥ Y *ᵥ x))) := by gcongr
      _ = _ := by ring
  have hcst : 0 ≤ S * B ^ d * exp (π * (x ⬝ᵥ Y *ᵥ x)) := by positivity
  refine ⟨Summable.of_nonneg_of_le (fun k => by positivity) existence_special_eigenvector (hsum.mul_left _), ?_⟩
  have h_circle_avg : Summable (fun k : Fin g → ℤ => if k = 0 then 0 else
      ‖MvPolynomial.eval (fun i => (shifted_rational_index w N k i : ℂ)) (one_plus_sum_sq_pow g d)‖ *
        exp (-π * (shifted_rational_index w N k ⬝ᵥ Y *ᵥ shifted_rational_index w N k))) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [positivity; exact le_rfl]) hsum
  have conditional_sum : ∀ k : Fin g → ℤ, (if k = 0 then 0 else
      ‖MvPolynomial.eval (fun i => (shifted_rational_index u N k i : ℂ)) P‖ *
        exp (-π * (shifted_rational_index u N k ⬝ᵥ Y *ᵥ shifted_rational_index u N k) -
          2 * π * (shifted_rational_index u N k ⬝ᵥ y))) ≤
      (S * B ^ d * exp (π * (x ⬝ᵥ Y *ᵥ x))) * (if k = 0 then 0 else
        ‖MvPolynomial.eval (fun i => (shifted_rational_index w N k i : ℂ)) (one_plus_sum_sq_pow g d)‖ *
          exp (-π * (shifted_rational_index w N k ⬝ᵥ Y *ᵥ shifted_rational_index w N k))) := fun k => by
    split_ifs
    · simp
    · exact existence_special_eigenvector k
  have summable_bound_2 := Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) conditional_sum
    (h_circle_avg.mul_left _)
  have h_approx_6 : exp (-π * (u ⬝ᵥ Y *ᵥ u) - 2 * π * (u ⬝ᵥ y)) =
      exp (-π * (w ⬝ᵥ Y *ᵥ w)) * exp (π * (x ⬝ᵥ Y *ᵥ x)) := by
    rw [symmetric_matrix_quadratic_completion hS h_cone_fibration, ← hw, Real.exp_add]
  calc _ ≤ ∑' k : Fin g → ℤ, (S * B ^ d * exp (π * (x ⬝ᵥ Y *ᵥ x))) * (if k = 0 then 0 else
        ‖MvPolynomial.eval (fun i => (shifted_rational_index w N k i : ℂ)) (one_plus_sum_sq_pow g d)‖ *
          exp (-π * (shifted_rational_index w N k ⬝ᵥ Y *ᵥ shifted_rational_index w N k))) :=
        Summable.tsum_le_tsum conditional_sum summable_bound_2 (h_circle_avg.mul_left _)
    _ = (S * B ^ d * exp (π * (x ⬝ᵥ Y *ᵥ x))) * ∑' k : Fin g → ℤ, (if k = 0 then 0 else
        ‖MvPolynomial.eval (fun i => (shifted_rational_index w N k i : ℂ)) (one_plus_sum_sq_pow g d)‖ *
          exp (-π * (shifted_rational_index w N k ⬝ᵥ Y *ᵥ shifted_rational_index w N k))) := tsum_mul_left
    _ ≤ (S * B ^ d * exp (π * (x ⬝ᵥ Y *ᵥ x))) *
        (K * M * exp (-κ * N) * exp (-π * (w ⬝ᵥ Y *ᵥ w))) :=
        mul_le_mul_of_nonneg_left hbound hcst
    _ = K * M * B ^ d * S * exp (-κ * N) * exp (-π * (u ⬝ᵥ Y *ᵥ u) - 2 * π * (u ⬝ᵥ y)) := by
        rw [h_approx_6]; ring

end bounded_height_framework.gaussian_theta_transformations
