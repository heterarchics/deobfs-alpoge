module
public import Proofs.cocycle_log_series

@[expose] public section

namespace valuation_height_bounds_3

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : mat2_zmod_p p → mat2_zmod_p p → ℍ → ℂ} {ψ : mat2_zmod_p p}

private theorem fourier_coefficient_subexponential_growth {A : ℕ} {f : ℍ → ℂ} {a : ℕ → ℤ}
    (hf : qparam_expansion_property p A f fun k => (a k : ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |(a n : ℝ)| ≤ B * exp (ε * n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨y, h_directed⟩ : ∃ y : ℝ, y = p * ε / (2 * π) := ⟨_, rfl⟩
  have hy : 0 < y := by rw [h_directed]; positivity
  let τ : ℍ := ⟨Complex.I * y, by simpa using hy⟩
  have hτ : (τ : ℂ).im = y := by simp [τ]
  have hq : ‖qParam p τ‖ = exp (-ε) := by
    rw [norm_qParam, hτ, h_directed]
    congr 1
    field_simp
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1
    (Metric.isBounded_range_of_tendsto _ (hf.2 τ).summable.tendsto_atTop_zero)
  refine ⟨max B 0, le_max_right _ _, fun n => ?_⟩
  have h1 := hB _ ⟨n, rfl⟩
  simp only [norm_mul, norm_pow, hq, ← Real.exp_nat_mul, Complex.norm_intCast] at h1
  have h2 : |(a n : ℝ)| = |(a n : ℝ)| * exp (n * -ε) * exp (ε * n) := by
    rw [mul_assoc, ← Real.exp_add, show (n : ℝ) * -ε + ε * n = 0 by ring, Real.exp_zero, mul_one]
  rw [h2]
  exact mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) (exp_pos _).le

private theorem bilinear_form_add_left_valuation_height_bounds_5 (X X' Y : mat2_zmod_p p) :
    matrix_trace_product_adjugate (X + X') Y = matrix_trace_product_adjugate X Y + matrix_trace_product_adjugate X' Y := by
  simp [matrix_trace_product_adjugate, Matrix.add_mul, Matrix.trace_add]

private theorem bilinear_form_sub_right (X Y Z : mat2_zmod_p p) :
    matrix_trace_product_adjugate X (Y - Z) = matrix_trace_product_adjugate X Y - matrix_trace_product_adjugate X Z := by
  simp only [matrix_trace_product_adjugate, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem sum_std_add_char_orthogonality (W : mat2_zmod_p p) :
    ∑ X : mat2_zmod_p p, (ZMod.stdAddChar (matrix_trace_product_adjugate X W) : ℂ) = if W = 0 then (p : ℂ) ^ 4 else 0 := by
  split_ifs with hW
  · subst hW
    simp only [matrix_trace_product_adjugate, Matrix.adjugate_zero, Matrix.mul_zero, Matrix.trace_zero,
      AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp [Matrix, ZMod.card]
    ring
  · obtain ⟨X₀, h_x_nonneg⟩ : ∃ X₀ : mat2_zmod_p p, matrix_trace_product_adjugate X₀ W ≠ 0 := by
      by_contra h
      simp only [ne_eq, not_exists, not_not] at h
      apply hW
      have h_val_bound_8 := h !![0, 0; 0, 1]
      have height_zero_one_bound := h !![0, 1; 0, 0]
      have eval_sum_result := h !![0, 0; 1, 0]
      have hd_one_one := h !![1, 0; 0, 0]
      simp [matrix_trace_product_adjugate, Matrix.adjugate_fin_two, Matrix.trace_fin_two] at h_val_bound_8 height_zero_one_bound eval_sum_result hd_one_one
      ext i j
      fin_cases i <;> fin_cases j <;> simp_all
    have kernel_nonzero : (ZMod.stdAddChar (matrix_trace_product_adjugate X₀ W) : ℂ) ≠ 1 := by
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))]
      exact fun h => h_x_nonneg (ZMod.injective_stdAddChar h)
    have hshift : ∑ X : mat2_zmod_p p, (ZMod.stdAddChar (matrix_trace_product_adjugate X W) : ℂ) =
        ZMod.stdAddChar (matrix_trace_product_adjugate X₀ W) * ∑ X : mat2_zmod_p p, (ZMod.stdAddChar (matrix_trace_product_adjugate X W) : ℂ) := by
      rw [Finset.mul_sum]
      calc ∑ X : mat2_zmod_p p, (ZMod.stdAddChar (matrix_trace_product_adjugate X W) : ℂ)
          = ∑ X : mat2_zmod_p p, (ZMod.stdAddChar (matrix_trace_product_adjugate (X + X₀) W) : ℂ) :=
            (Fintype.sum_equiv (Equiv.addRight X₀) _ _ (fun X => rfl)).symm
        _ = _ := by
            refine Finset.sum_congr rfl fun X _ => ?_
            rw [bilinear_form_add_left_valuation_height_bounds_5, AddChar.map_add_eq_mul, mul_comm]
    have h1 : (1 - (ZMod.stdAddChar (matrix_trace_product_adjugate X₀ W) : ℂ)) *
        ∑ X : mat2_zmod_p p, (ZMod.stdAddChar (matrix_trace_product_adjugate X W) : ℂ) = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 kernel_nonzero.symm)

private theorem fourier_transform_norm_squared (f : mat2_zmod_p p → ℂ) :
    ∑ X : mat2_zmod_p p, ‖∑ Y, (ZMod.stdAddChar (matrix_trace_product_adjugate X Y) : ℂ) * f Y‖ ^ 2 =
      (p : ℝ) ^ 4 * ∑ Y, ‖f Y‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have key : ∀ X : mat2_zmod_p p, (∑ Y, (ZMod.stdAddChar (matrix_trace_product_adjugate X Y) : ℂ) * f Y) *
      (starRingEnd ℂ) (∑ Y, (ZMod.stdAddChar (matrix_trace_product_adjugate X Y) : ℂ) * f Y) =
      ∑ Y, ∑ Z, f Y * (starRingEnd ℂ) (f Z) * ZMod.stdAddChar (matrix_trace_product_adjugate X (Y - Z)) := by
    intro X
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Z _ => ?_
    rw [map_mul, ← AddChar.map_neg_eq_conj, bilinear_form_sub_right, sub_eq_add_neg,
      AddChar.map_add_eq_mul]
    ring
  calc ∑ X : mat2_zmod_p p, ((‖∑ Y, (ZMod.stdAddChar (matrix_trace_product_adjugate X Y) : ℂ) * f Y‖ : ℂ)) ^ 2
      = ∑ X : mat2_zmod_p p, ∑ Y, ∑ Z,
          f Y * (starRingEnd ℂ) (f Z) * ZMod.stdAddChar (matrix_trace_product_adjugate X (Y - Z)) := by
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [← key X, Complex.mul_conj']
    _ = ∑ Y, ∑ Z, f Y * (starRingEnd ℂ) (f Z) *
          ∑ X : mat2_zmod_p p, (ZMod.stdAddChar (matrix_trace_product_adjugate X (Y - Z)) : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Z _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ Y, f Y * (starRingEnd ℂ) (f Y) * (p : ℂ) ^ 4 := by
        refine Finset.sum_congr rfl fun Y _ => ?_
        simp_rw [sum_std_add_char_orthogonality, sub_eq_zero, mul_ite, mul_zero]
        simp
    _ = (p : ℂ) ^ 4 * ∑ Y, ((‖f Y‖ : ℂ)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Complex.mul_conj']
        ring

private theorem norm_invariant_under_modular_action_single_congruence {A : ℕ} {f : ℍ → ℂ} {a : ℕ → ℂ}
    (hf : qparam_expansion_property p A f a) {s : ZMod p} (ha : ∀ k : ℕ, a k ≠ 0 → ((k : ℤ) : ZMod p) = s)
    (τ : ℍ) : ‖f (ModularGroup.T • τ)‖ = ‖f τ‖ := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hq : qParam p (ModularGroup.T • τ : ℍ) =
      qParam p τ * Complex.exp (((2 * π / p : ℝ) : ℂ) * Complex.I) := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, qParam, qParam, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have log_height_bound_2 : ∀ k, a k * qParam p (ModularGroup.T • τ : ℍ) ^ k =
      (ZMod.stdAddChar s : ℂ) * (a k * qParam p τ ^ k) := by
    intro k
    by_cases hk : a k = 0
    · simp [hk]
    · have hc : Complex.exp (((2 * π / p : ℝ) : ℂ) * Complex.I) ^ k =
          Complex.exp (2 * π * Complex.I * ((k : ℤ) : ℂ) / p) := by
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hq, mul_pow, hc, ← ZMod.stdAddChar_coe, ha k hk]
      ring
  have h2 := (hf.2 τ).mul_left (ZMod.stdAddChar s : ℂ)
  simp_rw [← log_height_bound_2] at h2
  have h3 := (hf.2 (ModularGroup.T • τ)).unique h2
  have hn : ‖qParam p (ModularGroup.T • τ : ℍ)‖ = ‖qParam p τ‖ := by
    rw [hq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have zero_character_bounded_denominator : ‖qParam p τ‖ ^ A ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (Complex.exp_ne_zero _))
  have h4 := congrArg norm h3
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, hn, AddChar.norm_apply, one_mul] at h4
  exact mul_left_cancel₀ zero_character_bounded_denominator h4

private theorem sl2z_action_im_bound_valuation_height_bounds_5 (g : SL(2, ℤ)) (τ : ℍ) : (g • τ).im ≤ max τ.im (1 / τ.im) := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  by_cases hg : g 1 0 = 0
  · have : g 1 1 ≠ 0 := fun hg' => zero_ne_one <| by
      simpa only [Matrix.det_fin_two, hg, hg', mul_zero, mul_zero, sub_zero] using g.det_coe
    have : (1 : ℝ) ≤ g 1 1 ^ 2 := mod_cast (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs this)
    refine le_trans ?_ <| le_max_left _ _
    rw [show Complex.normSq ((g 1 0) * τ + (g 1 1)) = (g 1 1) ^ 2 by simp [hg, sq]]
    simpa [field] using inv_le_one_of_one_le₀ this
  · refine le_trans ?_ <| le_max_right _ _
    rw [show 1 / τ.im = τ.im / τ.im ^ 2 by field_simp]
    gcongr
    rw [show Complex.normSq ((g 1 0) * τ + (g 1 1)) =
      ((g 1 0) * τ.re + (g 1 1)) ^ 2 + (g 1 0) ^ 2 * τ.im ^ 2 by simp [Complex.normSq_apply]; ring]
    have : (1 : ℝ) ≤ g 1 0 ^ 2 := mod_cast (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hg)
    nlinarith

private theorem modular_group_generated_by_S_T {G : ℍ → ℝ} (hS : ∀ τ, G (ModularGroup.S • τ) = G τ)
    (hT : ∀ τ, G (ModularGroup.T • τ) = G τ) (g : SL(2, ℤ)) : ∀ τ, G (g • τ) = G τ := by
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact hS
    · exact hT
  | one => simp
  | mul x y _ _ hx hy => intro τ; rw [mul_smul, hx, hy]
  | inv x _ hx => intro τ; rw [← hx (x⁻¹ • τ), smul_inv_smul]

private theorem modular_form_growth_bound_valuation_height_bounds_5_3 {A : ℕ} {f : ℍ → ℂ} {a : ℕ → ℤ}
    (hf : qparam_expansion_property p A f fun k => (a k : ℂ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℍ, 4 / 5 ≤ τ.im → ‖f τ‖ ≤ B * exp (2 * π * A * τ.im / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨B, hB0, hB⟩ := fourier_coefficient_subexponential_growth hf (ε := π / p) (by positivity)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = exp (-(3 * π / (5 * p))) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ (exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr, exp_lt_one_iff, neg_lt_zero]
    positivity
  have h_rprime_le_card : 0 < 1 - r := by linarith
  refine ⟨B * (1 - r)⁻¹, by positivity, fun τ hτ => ?_⟩
  have hq : ‖qParam p τ‖ = exp (-(2 * π * τ.im / p)) := by
    rw [norm_qParam]
    congr 1
    simp only [UpperHalfPlane.coe_im]
    ring
  have hsum : ‖qParam p τ ^ A * f τ‖ ≤ B * (1 - r)⁻¹ := by
    refine (hf.2 τ).norm_le_of_bounded ((hasSum_geometric_of_lt_one hr0 hr1).mul_left B)
      fun k => ?_
    rw [norm_mul, norm_pow, hq, Complex.norm_intCast]
    calc |(a k : ℝ)| * exp (-(2 * π * τ.im / p)) ^ k
        ≤ B * exp (π / p * k) * exp (-(2 * π * τ.im / p)) ^ k := by
          gcongr
          exact hB k
      _ ≤ B * r ^ k := by
          rw [hr, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
          gcongr
          have hk : (0 : ℝ) ≤ k := k.cast_nonneg
          have e1 : π / p * k + k * -(2 * π * τ.im / p) = k * (π / p) * (1 - 2 * τ.im) := by ring
          have e2 : (k : ℝ) * -(3 * π / (5 * p)) = k * (π / p) * (-3 / 5) := by field_simp
          rw [e1, e2]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hnorm : ‖qParam p τ ^ A * f τ‖ = exp (-(2 * π * A * τ.im / p)) * ‖f τ‖ := by
    rw [norm_mul, norm_pow, hq, ← Real.exp_nat_mul]
    congr 2
    ring
  calc ‖f τ‖ = exp (2 * π * A * τ.im / p) * ‖qParam p τ ^ A * f τ‖ := by
        rw [hnorm, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ exp (2 * π * A * τ.im / p) * (B * (1 - r)⁻¹) := by gcongr
    _ = B * (1 - r)⁻¹ * exp (2 * π * A * τ.im / p) := mul_comm _ _

private theorem fourier_coefficient_bound_from_sup_norm {A : ℕ} {f : ℍ → ℂ} {a : ℕ → ℤ}
    (hf : qparam_expansion_property p A f fun k => (a k : ℂ)) {y M : ℝ} (hy : 0 < y)
    (hM : ∀ τ : ℍ, τ.im = y → ‖f τ‖ ≤ M) (n : ℕ) :
    |(a n : ℝ)| ≤ M * exp (2 * π * y * n / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨P, hP⟩ : ∃ P : FormalMultilinearSeries ℂ ℂ ℂ,
      P = FormalMultilinearSeries.ofScalars ℂ fun k => (a k : ℂ) := ⟨_, rfl⟩
  let R : NNReal := ⟨exp (-(2 * π * y / p)), (exp_pos _).le⟩
  let ρ : NNReal := ⟨exp (-(π * y / p)), (exp_pos _).le⟩
  have r_nonneg : 0 < R := by
    rw [← NNReal.coe_pos]
    exact exp_pos _
  have rho_r_eq_zero : (R : ℝ) < ρ := by
    change exp (-(2 * π * y / p)) < exp (-(π * y / p))
    rw [exp_lt_exp, neg_lt_neg_iff]
    have : 0 < π * y / p := by positivity
    linarith [show 2 * π * y / p = 2 * (π * y / p) by ring]
  obtain ⟨B, hB0, hB⟩ := fourier_coefficient_subexponential_growth hf (ε := π * y / p) (by positivity)
  have delta_bound_hypothesis : (ρ : ENNReal) ≤ P.radius := by
    refine P.le_radius_of_bound B fun k => ?_
    rw [hP, FormalMultilinearSeries.ofScalars_norm, Complex.norm_intCast]
    change |(a k : ℝ)| * exp (-(π * y / p)) ^ k ≤ B
    calc |(a k : ℝ)| * exp (-(π * y / p)) ^ k
        ≤ B * exp (π * y / p * k) * exp (-(π * y / p)) ^ k := by
          gcongr
          exact hB k
      _ = B := by
          rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
          ring_nf
          simp
  have h_delta_bound_4 : (0 : ENNReal) < ρ := by
    rw [ENNReal.coe_pos, ← NNReal.coe_pos]
    exact exp_pos _
  have hPs := (P.hasFPowerSeriesOnBall (h_delta_bound_4.trans_le delta_bound_hypothesis)).mono h_delta_bound_4 delta_bound_hypothesis
  have hdiff : DifferentiableOn ℂ P.sum (Metric.closedBall 0 R) := by
    refine hPs.differentiableOn.mono ?_
    rw [Metric.eball_coe]
    exact Metric.closedBall_subset_ball rho_r_eq_zero
  have hC := hdiff.hasFPowerSeriesOnBall r_nonneg
  have heq := hC.hasFPowerSeriesAt.eq_formalMultilinearSeries hPs.hasFPowerSeriesAt
  have h_deriv_bound_4 : ∀ θ : ℝ, ‖P.sum (circleMap 0 R θ)‖ ≤ M := by
    intro θ
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = p * θ / (2 * π) := ⟨_, rfl⟩
    let τ : ℍ := ⟨(x : ℂ) + y * Complex.I, by simpa using hy⟩
    have hτ : τ.im = y := by simp [τ]
    have h_eq_num : qParam p τ = circleMap 0 R θ := by
      have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
      have h_scaling_factor : (τ : ℂ) = x + y * Complex.I := rfl
      have h_transform_set_2 : (R : ℝ) = exp (-(2 * π * y / p)) := rfl
      rw [circleMap_zero, qParam, h_scaling_factor, h_transform_set_2, Complex.ofReal_exp, ← Complex.exp_add, hx]
      congr 1
      push_cast
      field_simp
      linear_combination (2 * π * y) * Complex.I_mul_I
    have hsum : P.sum (circleMap 0 R θ) = qParam p τ ^ A * f τ := by
      rw [← h_eq_num, hP]
      refine Eq.trans (FormalMultilinearSeries.ofScalars_sum_eq _ _) ?_
      simp only [smul_eq_mul]
      exact (hf.2 τ).tsum_eq
    have h_prime_le : ‖qParam p τ‖ ^ A ≤ 1 := by
      rw [h_eq_num, norm_circleMap_zero]
      exact pow_le_one₀ (abs_nonneg _) (by
        rw [abs_of_nonneg R.coe_nonneg]
        change exp (-(2 * π * y / p)) ≤ 1
        rw [exp_le_one_iff, neg_nonpos]
        positivity)
    rw [hsum, norm_mul, norm_pow]
    calc ‖qParam p τ‖ ^ A * ‖f τ‖ ≤ 1 * ‖f τ‖ := by gcongr
      _ = ‖f τ‖ := one_mul _
      _ ≤ M := hM τ hτ
  have hint : ∫ θ in (0 : ℝ)..2 * π, ‖P.sum (circleMap 0 R θ)‖ ≤ M * (2 * π) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := M)
      (f := fun θ => ‖P.sum (circleMap 0 R θ)‖) fun θ _ => by rw [norm_norm]; exact h_deriv_bound_4 θ
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at h
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h)
  have h_deg : |(a n : ℝ)| = ‖cauchyPowerSeries P.sum 0 R n‖ := by
    rw [heq, hP, FormalMultilinearSeries.ofScalars_norm, Complex.norm_intCast]
  rw [h_deg]
  refine (norm_cauchyPowerSeries_le _ _ _ n).trans ?_
  have hR : |(R : ℝ)|⁻¹ ^ n = exp (2 * π * y * n / p) := by
    rw [abs_of_nonneg R.coe_nonneg]
    change (exp (-(2 * π * y / p)))⁻¹ ^ n = _
    rw [← Real.exp_neg, neg_neg, ← Real.exp_nat_mul]
    ring_nf
  rw [hR]
  gcongr
  calc (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖P.sum (circleMap 0 R θ)‖
      ≤ (2 * π)⁻¹ * (M * (2 * π)) := by gcongr
    _ = M := by field_simp

private theorem good_coefficient_system.theta_series_cusp_bound (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.det = t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X (τ : ℍ), τ.im ≤ 1 →
      ‖F ψ X τ‖ ≤ B * exp (2 * π * m₀ * (1 / τ.im) / p) := by
  obtain ⟨exp_nilpotent_intertiner, hS, -, -, hres, -⟩ := H.2.2 ψ hψ
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hinv := modular_group_generated_by_S_T (G := fun τ => ∑ X, ‖F ψ X τ‖ ^ 2) (fun τ => by
      simp only [hS, norm_mul, mul_pow, ← Finset.mul_sum, fourier_transform_norm_squared, norm_inv, norm_pow,
        Complex.norm_natCast]
      field_simp) fun τ => by
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [norm_invariant_under_modular_action_single_congruence (exp_nilpotent_intertiner X) (s := m₀ - X.det)]
    intro k hk
    by_contra kernel_nonzero
    refine hk ?_
    rw [hres _ X fun h => kernel_nonzero ?_, Int.cast_zero]
    push_cast at h ⊢
    linear_combination h
  choose B hB0 hB using fun X => modular_form_growth_bound_valuation_height_bounds_5_3 (exp_nilpotent_intertiner X)
  refine ⟨√(∑ X, B X ^ 2), sqrt_nonneg _, fun X τ hτ => ?_⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
  have ideal_restriction_norm_bound : 4 / 5 ≤ (g • τ).im := by
    nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg, (g • τ).im_pos]
  have bound_monotone_exponent : (g • τ).im ≤ 1 / τ.im := by
    refine (sl2z_action_im_bound_valuation_height_bounds_5 g τ).trans (max_le (hτ.trans ?_) le_rfl)
    rw [le_div_iff₀ τ.im_pos, one_mul]
    exact hτ
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = exp (2 * π * m₀ * (1 / τ.im) / p) := ⟨_, rfl⟩
  have h_e_eq_zero : 0 ≤ E := hE ▸ (exp_pos _).le
  rw [← hE, ← sqrt_sq h_e_eq_zero, ← sqrt_mul (by positivity)]
  refine le_sqrt_of_sq_le ?_
  calc ‖F ψ X τ‖ ^ 2 ≤ ∑ Y, ‖F ψ Y τ‖ ^ 2 :=
        Finset.single_le_sum (f := fun Y => ‖F ψ Y τ‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ X)
    _ = ∑ Y, ‖F ψ Y (g • τ)‖ ^ 2 := (hinv g τ).symm
    _ ≤ ∑ Y, B Y ^ 2 * E ^ 2 := by
        refine Finset.sum_le_sum fun Y _ => ?_
        rw [← mul_pow]
        gcongr
        refine (hB Y _ ideal_restriction_norm_bound).trans ?_
        have := hB0 Y
        rw [hE]
        gcongr
    _ = (∑ Y, B Y ^ 2) * E ^ 2 := by rw [Finset.sum_mul]

theorem good_coefficient_system.fourier_coefficient_subexponential_bound (H : good_coefficient_system t N₀ m₀ c F) :
    ∃ C K : ℝ, ∀ ψ : mat2_zmod_p p, ψ.det = t → ∀ (m : ℤ) (X : mat2_zmod_p p),
      |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have cubic_diophantine_bound_for_helper_fn : ∀ ψ : mat2_zmod_p p, ∃ B : ℝ, 0 ≤ B ∧ (ψ.det = t → ∀ X (τ : ℍ), τ.im ≤ 1 →
      ‖F ψ X τ‖ ≤ B * exp (2 * π * m₀ * (1 / τ.im) / p)) := by
    intro ψ
    by_cases hψ : ψ.det = t
    · obtain ⟨B, hB0, hB⟩ := H.theta_series_cusp_bound hψ
      exact ⟨B, hB0, fun _ => hB⟩
    · exact ⟨0, le_rfl, fun h => absurd h hψ⟩
  choose B hB0 hB using cubic_diophantine_bound_for_helper_fn
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * π * (m₀ + 1) / p := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hsum : 0 ≤ ∑ ψ, B ψ := Finset.sum_nonneg fun ψ _ => hB0 ψ
  refine ⟨(∑ ψ, B ψ) * exp (K * √(m₀ + 1)), K, fun ψ hψ m X => ?_⟩
  obtain ⟨exp_nilpotent_intertiner, -, -, ideal_restriction_norm_bound, -⟩ := H.2.2 ψ hψ
  by_cases hm : m < -(m₀ : ℤ)
  · rw [ideal_restriction_norm_bound m X hm, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = (k : ℤ) - m₀ := ⟨(m + m₀).toNat, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = √(k + 1) := ⟨_, rfl⟩
  have transition_matrix_existence : (0 : ℝ) ≤ k := k.cast_nonneg
  have hw1 : 1 ≤ w := by rw [hw]; exact le_sqrt_of_sq_le (by linarith)
  have exists_lift_with_decomposition : w * w = k + 1 := by rw [hw]; exact mul_self_sqrt (by linarith)
  have hw0 : 0 < w := by linarith
  have h_bound_40 : w ≤ √(m₀ + 1) + √(m : ℝ) := by
    have final_assembly_result : (k : ℝ) = m + m₀ := by rw [hk]; push_cast; ring
    have h1 : (m : ℝ) ≤ √(m : ℝ) ^ 2 := by
      rcases le_total 0 (m : ℝ) with h | h
      · exact (sq_sqrt h).ge
      · exact h.trans (sq_nonneg _)
    have h2 : √((m₀ : ℝ) + 1) ^ 2 = m₀ + 1 := sq_sqrt (by positivity)
    rw [hw]
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg (sqrt_nonneg ((m₀ : ℝ) + 1)) (sqrt_nonneg (m : ℝ))]
  have h_deg := fourier_coefficient_bound_from_sup_norm (exp_nilpotent_intertiner X) (y := 1 / w) (by positivity)
    (M := B ψ * exp (2 * π * m₀ * w / p)) (fun τ hτ => by
      have h := hB ψ hψ X τ (by rw [hτ, div_le_one hw0]; exact hw1)
      rwa [hτ, one_div_one_div] at h) k
  rw [← hk] at h_deg
  refine h_deg.trans ?_
  rw [mul_assoc (B ψ), mul_assoc (∑ ψ, B ψ), ← Real.exp_add, ← Real.exp_add]
  have b_le_g_sub_u : B ψ ≤ ∑ ψ, B ψ := Finset.single_le_sum (fun ψ _ => hB0 ψ) (Finset.mem_univ ψ)
  refine mul_le_mul b_le_g_sub_u (exp_le_exp.2 ?_) (exp_pos _).le hsum
  have h_nk_plus_k_bound : 1 / w * k ≤ w := by
    rw [one_div, inv_mul_le_iff₀ hw0]
    linarith
  calc 2 * π * m₀ * w / p + 2 * π * (1 / w) * k / p
      = 2 * π * m₀ * w / p + 2 * π * (1 / w * k) / p := by ring
    _ ≤ 2 * π * m₀ * w / p + 2 * π * w / p := by gcongr
    _ = K * w := by rw [hK]; ring
    _ ≤ K * (√(m₀ + 1) + √(m : ℝ)) := by gcongr
    _ = K * √(m₀ + 1) + K * √(m : ℝ) := mul_add _ _ _

theorem good_coefficient_system.p_divides_N0 (H : good_coefficient_system t N₀ m₀ c F) : p ∣ N₀ ∧ p ≤ N₀ := by
  have hψ : (!![1, 0; 0, t] : mat2_zmod_p p).det = t := by simp [Matrix.det_fin_two]
  have h := H.2.2 _ hψ
  have hd := h.2.2.1 0 !![0, 1; 0, 0]
  rw [h.2.2.2.2.2.1 _ (by simp [Matrix.det_fin_two])
    (fun h0 => by simpa using congrFun (congrFun h0 0) 1),
    if_pos (by simp [matrix_trace_product_adjugate, Matrix.adjugate_fin_two, Matrix.trace_fin_two])] at hd
  have hdvd : p ∣ N₀ := by exact_mod_cast (dvd_mul_left (p : ℤ) 2).trans hd
  exact ⟨hdvd, Nat.le_of_dvd (lt_of_lt_of_le (by norm_num) H.1) hdvd⟩

end valuation_height_bounds_3
