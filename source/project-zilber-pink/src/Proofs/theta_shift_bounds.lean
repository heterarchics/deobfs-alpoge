module
public import Proofs.theta_transformation_psd

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private lemma matrix_sum_linear_shift (T : upper_triangle_indices g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (t : ℂ) :
    ∑ p : upper_triangle_indices g, (T p : ℂ) * (τ + t • (1 : Matrix (Fin g) (Fin g) ℂ)) p.1.1 p.1.2 =
      ∑ p : upper_triangle_indices g, (T p : ℂ) * τ p.1.1 p.1.2 + t * (diagonal_sum_gaussian_theta_transformations_2 T : ℂ) := by
  have hd : ∑ p : upper_triangle_indices g, (T p : ℂ) * (if p.1.1 = p.1.2 then t else 0) =
      t * (diagonal_sum_gaussian_theta_transformations_2 T : ℂ) := by
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter, diagonal_sum_gaussian_theta_transformations_2, Int.cast_sum, Finset.mul_sum]
    symm
    refine Finset.sum_nbij (fun j : Fin g => (⟨(j, j), le_refl j⟩ : upper_triangle_indices g)) ?_ ?_ ?_ ?_
    · intro j _
      simp
    · intro i _ j _ h
      simpa using congrArg (fun p : upper_triangle_indices g => p.1.1) h
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
      refine ⟨p.1.1, by simp, ?_⟩
      ext <;> simp [hp]
    · intro j _
      ring
  simp only [Matrix.add_apply, Matrix.smul_apply, one_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  rw [← hd]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by split_ifs <;> ring

private lemma imaginary_part_matrix_shift_gaussian_theta_transformations (τ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) :
    (τ + t • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im =
      τ.map Complex.im + t.im • (1 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  by_cases h : i = j <;> simp [one_apply, h]

private lemma imaginary_matrix_quadratic_lower_bound {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hr : imaginary_part_lower_bound_condition c τ) (x : Fin g → ℝ) :
    c ^ 2 * ∑ i, x i ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x := by
  calc c ^ 2 * ∑ i, x i ^ 2 = c * ∑ i, c * x i ^ 2 := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ c * ∑ i, (τ i i).im * x i ^ 2 := by
        gcongr with i
        exact hr.1 i
    _ ≤ _ := hr.2.2.1 x

private lemma positive_def_preserved_under_shift {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_imag τ) (hr : imaginary_part_lower_bound_condition c τ) {t : ℂ} (ht : -c ^ 2 < t.im) :
    symmetric_positive_definite_imag (τ + t • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsSymm
    rw [transpose_add, transpose_smul, transpose_one, hτ.1.eq]
  · rw [imaginary_part_matrix_shift_gaussian_theta_transformations]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · have h1 : (τ.map Complex.im).IsHermitian := hτ.2.1
      unfold Matrix.IsHermitian at h1 ⊢
      rw [conjTranspose_add, h1, conjTranspose_smul, conjTranspose_one, star_trivial]
    · have h1 := imaginary_matrix_quadratic_lower_bound hc hr x
      have h2 : 0 < ∑ i, x i ^ 2 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
        exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
          lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))⟩
      have h3 : x ⬝ᵥ (t.im • (1 : Matrix (Fin g) (Fin g) ℝ)) *ᵥ x = t.im * ∑ i, x i ^ 2 := by
        simp only [smul_mulVec, one_mulVec, dotProduct, sq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      simp only [star_trivial, add_mulVec, dotProduct_add, h3]
      nlinarith

private lemma det_imaginary_part_shift_bound {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_imag τ) (hr : imaginary_part_lower_bound_condition c τ) :
    (τ.map Complex.im).det ≤
      2 ^ g * (τ.map Complex.im + (-(c ^ 2 / 2)) • (1 : Matrix (Fin g) (Fin g) ℝ)).det := by
  set Y := τ.map Complex.im with hY
  have hH : Y.IsHermitian := hτ.2.1
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ i, c ^ 2 ≤ hH.eigenvalues i := by
    intro i
    rw [hH.eigenvalues_eq i]
    have boolean_component_weight : ∑ j, (hH.eigenvectorBasis i : Fin g → ℝ) j ^ 2 = 1 := by
      have := (hH.eigenvectorBasis.orthonormal.1 i)
      rw [EuclideanSpace.norm_eq] at this
      rw [Real.sqrt_eq_one] at this
      simpa using this
    have := imaginary_matrix_quadratic_lower_bound hc hr (hH.eigenvectorBasis i : Fin g → ℝ)
    rw [boolean_component_weight, mul_one] at this
    simpa using this
  have differentiability_of_matrix_determinant : (Y + (-(c ^ 2 / 2)) • (1 : Matrix (Fin g) (Fin g) ℝ)).det =
      ∏ i, (hH.eigenvalues i - c ^ 2 / 2) := by
    have e := Matrix.eval_charpoly Y (c ^ 2 / 2)
    rw [hH.charpoly_eq, Polynomial.eval_prod] at e
    have hneg : Y + (-(c ^ 2 / 2)) • (1 : Matrix (Fin g) (Fin g) ℝ) =
        -(Matrix.scalar (Fin g) (c ^ 2 / 2) - Y) := by
      ext i j
      by_cases h : i = j <;> simp [one_apply, h, sub_eq_add_neg]
    rw [hneg, det_neg, ← e]
    simp only [Fintype.card_fin, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      RCLike.ofReal_real_eq_id, id]
    rw [show (-1 : ℝ) ^ g = ∏ _i : Fin g, (-1 : ℝ) by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [hH.det_eq_prod_eigenvalues, differentiability_of_matrix_determinant]
  rw [show (2 : ℝ) ^ g = ∏ _i : Fin g, (2 : ℝ) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
  · have := homogeneous_form_eval_diophantine_approximation_main_2 i
    simp only [RCLike.ofReal_real_eq_id, id]
    exact le_trans (sq_nonneg c) this
  · have := homogeneous_form_eval_diophantine_approximation_main_2 i
    simp only [RCLike.ofReal_real_eq_id, id]
    linarith

private lemma power_series_max_on_closed_ball {ι : Type*} {β : ι → ℂ} {e : ι → ℕ} {r R C : ℝ}
    (hr : 0 < r) (hrR : r < R) (hs : Summable fun i => ‖β i‖ * R ^ e i)
    (hC : ∀ q : ℂ, ‖q‖ = r → ‖∑' i, β i * q ^ e i‖ ≤ C) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖∑' i, β i * z ^ e i‖ ≤ C := by
  have hd : DifferentiableOn ℂ (fun q : ℂ => ∑' i, β i * q ^ e i) (Metric.ball 0 R) := by
    refine differentiableOn_tsum_of_summable_norm (F := fun i (q : ℂ) => β i * q ^ e i) hs
      (fun i => ?_) Metric.isOpen_ball fun i w hw => ?_
    · exact ((differentiable_const _).mul (differentiable_id.pow _)).differentiableOn
    · rw [norm_mul, norm_pow]
      have hw' : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
      gcongr
  have hdc : DiffContOnCl ℂ (fun q : ℂ => ∑' i, β i * q ^ e i) (Metric.ball 0 r) := by
    refine DifferentiableOn.diffContOnCl (hd.mono ?_)
    rw [closure_ball (0 : ℂ) hr.ne']
    exact Metric.closedBall_subset_ball hrR
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
    (fun q hq => hC q ?_) ?_
  · rw [frontier_ball (0 : ℂ) hr.ne'] at hq
    simpa using hq
  · rw [closure_ball (0 : ℂ) hr.ne']
    simpa using hz

private lemma fourier_sum_shift_decomposition {L : ℕ} {N : ℤ} {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    {a : (upper_triangle_indices g → ℤ) → ℂ} (ha : ∀ T, a T ≠ 0 → N ≤ diagonal_sum_gaussian_theta_transformations_2 T)
    {τ₀ : Matrix (Fin g) (Fin g) ℂ} {t : ℂ}
    (hF : HasSum (fun T : upper_triangle_indices g → ℤ => a T * exp (2 * Real.pi * I *
      (∑ p : upper_triangle_indices g, (T p : ℂ) * (τ₀ + t • (1 : Matrix (Fin g) (Fin g) ℂ)) p.1.1 p.1.2) /
        (L : ℂ))) (F (τ₀ + t • (1 : Matrix (Fin g) (Fin g) ℂ)))) :
    HasSum (fun T : upper_triangle_indices g → ℤ => a T * exp (2 * Real.pi * I *
      (∑ p : upper_triangle_indices g, (T p : ℂ) * τ₀ p.1.1 p.1.2) / (L : ℂ)) *
        exp (2 * Real.pi * I * t / (L : ℂ)) ^ (diagonal_sum_gaussian_theta_transformations_2 T - N).toNat)
      (F (τ₀ + t • (1 : Matrix (Fin g) (Fin g) ℂ)) / exp (2 * Real.pi * I * t / (L : ℂ)) ^ N) := by
  set q := exp (2 * Real.pi * I * t / (L : ℂ)) with hq_def
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  have h := hF.div_const (q ^ N)
  have key : ∀ T : upper_triangle_indices g → ℤ, a T * exp (2 * Real.pi * I *
      (∑ p : upper_triangle_indices g, (T p : ℂ) * (τ₀ + t • (1 : Matrix (Fin g) (Fin g) ℂ)) p.1.1 p.1.2) /
        (L : ℂ)) / q ^ N = a T * exp (2 * Real.pi * I *
      (∑ p : upper_triangle_indices g, (T p : ℂ) * τ₀ p.1.1 p.1.2) / (L : ℂ)) *
        q ^ (diagonal_sum_gaussian_theta_transformations_2 T - N).toNat := by
    intro T
    by_cases hT : a T = 0
    · simp [hT]
    have hN := ha T hT
    rw [matrix_sum_linear_shift, mul_add, add_div, Complex.exp_add]
    have h2 : exp (2 * Real.pi * I * (t * diagonal_sum_gaussian_theta_transformations_2 T) / (L : ℂ)) = q ^ diagonal_sum_gaussian_theta_transformations_2 T := by
      rw [hq_def, ← Complex.exp_int_mul]
      congr 1
      ring
    have h3 : q ^ diagonal_sum_gaussian_theta_transformations_2 T = q ^ (diagonal_sum_gaussian_theta_transformations_2 T - N).toNat * q ^ N := by
      rw [← zpow_natCast, ← zpow_add₀ hq, Int.toNat_of_nonneg (by linarith), sub_add_cancel]
    rw [h2, h3]
    field_simp
  simp only [key] at h
  exact h

private lemma fourier_max_norm_shift_bound {c : ℝ} (hc : 0 < c) {k : ℕ}
    {F : Matrix (Fin g) (Fin g) ℂ → ℂ} {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_tau0_nonneg : symmetric_positive_definite_imag τ₀)
    (hr : imaginary_part_lower_bound_condition c τ₀)
    (hmax : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_imag τ → weighted_norm_gaussian_theta_transformations k F τ ≤ weighted_norm_gaussian_theta_transformations k F τ₀)
    {t : ℂ} (ht : t.im = -(c ^ 2 / 2)) :
    ‖F (τ₀ + t • (1 : Matrix (Fin g) (Fin g) ℂ))‖ ≤ ‖F τ₀‖ * ((2 : ℝ) ^ g) ^ ((k : ℝ) / 4) := by
  have hs : symmetric_positive_definite_imag (τ₀ + t • (1 : Matrix (Fin g) (Fin g) ℂ)) :=
    positive_def_preserved_under_shift hc h_tau0_nonneg hr (by rw [ht]; nlinarith)
  have h := hmax _ hs
  unfold weighted_norm_gaussian_theta_transformations at h
  rw [imaginary_part_matrix_shift_gaussian_theta_transformations, ht] at h
  set D := (τ₀.map Complex.im + (-(c ^ 2 / 2)) • (1 : Matrix (Fin g) (Fin g) ℝ)).det with hd_def
  set D₀ := (τ₀.map Complex.im).det with d0_def
  have hD : 0 < D := by
    have := hs.2.det_pos
    rwa [imaginary_part_matrix_shift_gaussian_theta_transformations, ht] at this
  have hD0 : 0 ≤ D₀ := h_tau0_nonneg.2.det_pos.le
  have hle : D₀ ≤ 2 ^ g * D := det_imaginary_part_shift_bound hc h_tau0_nonneg hr
  have tk_plus_one_le : 0 ≤ (k : ℝ) / 4 := by positivity
  have h2 : D₀ ^ ((k : ℝ) / 4) ≤ ((2 : ℝ) ^ g) ^ ((k : ℝ) / 4) * D ^ ((k : ℝ) / 4) := by
    rw [← Real.mul_rpow (by positivity) hD.le]
    exact Real.rpow_le_rpow hD0 hle tk_plus_one_le
  have h_prime_2 : 0 < D ^ ((k : ℝ) / 4) := Real.rpow_pos_of_pos hD _
  have h4 : ‖F (τ₀ + t • (1 : Matrix (Fin g) (Fin g) ℂ))‖ * D ^ ((k : ℝ) / 4) ≤
      ‖F τ₀‖ * ((2 : ℝ) ^ g) ^ ((k : ℝ) / 4) * D ^ ((k : ℝ) / 4) := by
    calc _ ≤ ‖F τ₀‖ * D₀ ^ ((k : ℝ) / 4) := h
      _ ≤ ‖F τ₀‖ * (((2 : ℝ) ^ g) ^ ((k : ℝ) / 4) * D ^ ((k : ℝ) / 4)) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right h4 h_prime_2

theorem vanishing_conjecture_main : vanishing_conjecture := by
  intro g L c hL hc
  set A : ℝ := 2 * Real.pi * (c ^ 2 / 2) / L with hA
  have h_num_ne_zero : 0 < A := by positivity
  refine ⟨(g * Real.log 2 / 4 + 1) / A, ?_⟩
  intro k F τ₀ hk exp_nilpotent_intertiner h_tau0_nonneg h_main_bound_2 hmax
  obtain ⟨a, ha, hF⟩ := exp_nilpotent_intertiner
  set N : ℤ := ⌈(g * Real.log 2 / 4 + 1) / A * k⌉ with hN
  have haN : ∀ T, a T ≠ 0 → N ≤ diagonal_sum_gaussian_theta_transformations_2 T := fun T hT => Int.ceil_le.mpr (ha T hT).2
  set β : (upper_triangle_indices g → ℤ) → ℂ := fun T => a T * exp (2 * Real.pi * I *
    (∑ p : upper_triangle_indices g, (T p : ℂ) * τ₀ p.1.1 p.1.2) / (L : ℂ)) with hβ
  set e : (upper_triangle_indices g → ℤ) → ℕ := fun T => (diagonal_sum_gaussian_theta_transformations_2 T - N).toNat with he
  have has_deriv_at_smul_single : ∀ t : ℂ, -c ^ 2 < t.im → HasSum
      (fun T => β T * exp (2 * Real.pi * I * t / (L : ℂ)) ^ e T)
      (F (τ₀ + t • (1 : Matrix (Fin g) (Fin g) ℂ)) / exp (2 * Real.pi * I * t / (L : ℂ)) ^ N) :=
    fun t ht => fourier_sum_shift_decomposition haN (hF _ (positive_def_preserved_under_shift hc h_tau0_nonneg h_main_bound_2 ht))
  set r : ℝ := Real.exp A with h_def_3
  set R : ℝ := Real.exp (2 * Real.pi * (3 * c ^ 2 / 4) / L) with r_def
  have hr1 : 1 < r := by
    have := Real.exp_lt_exp.mpr h_num_ne_zero
    rwa [Real.exp_zero] at this
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hrR : r < R := by
    rw [h_def_3, r_def, Real.exp_lt_exp, hA]
    have : 2 * Real.pi * (c ^ 2 / 2) < 2 * Real.pi * (3 * c ^ 2 / 4) := by
      nlinarith [Real.pi_pos, pow_pos hc 2]
    exact (div_lt_div_iff_of_pos_right hL').mpr this
  have hsum : Summable fun T => ‖β T‖ * R ^ e T := by
    set s : ℝ := -(3 * c ^ 2 / 4) with hs
    have h := has_deriv_at_smul_single ((s : ℂ) * I) (by
      rw [Complex.im_ofReal_mul, Complex.I_im, mul_one, hs]
      nlinarith [pow_pos hc 2])
    have hq : exp (2 * Real.pi * I * ((s : ℂ) * I) / (L : ℂ)) = (R : ℂ) := by
      rw [r_def, Complex.ofReal_exp]
      congr 1
      have hI : I * I = -1 := Complex.I_mul_I
      rw [hs]
      push_cast
      linear_combination (2 * Real.pi * (-(3 * c ^ 2 / 4)) / (L : ℂ)) * hI
    rw [hq] at h
    have h_r_nonneg : 0 < R := Real.exp_pos _
    simpa [norm_mul, norm_pow, Complex.norm_real, abs_of_pos h_r_nonneg] using
      (summable_norm_iff.mpr h.summable)
  set P : ℝ := ((2 : ℝ) ^ g) ^ ((k : ℝ) / 4) with hP
  have hbound : ∀ q : ℂ, ‖q‖ = r → ‖∑' T, β T * q ^ e T‖ ≤ ‖F τ₀‖ * P / r ^ N := by
    intro q hq
    have zero_character_bounded_denominator : q ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hq
      linarith
    set t : ℂ := ((L / (2 * Real.pi) : ℝ) : ℂ) * (-I * Complex.log q) with t_def
    have het : exp (2 * Real.pi * I * t / (L : ℂ)) = q := by
      have : 2 * Real.pi * I * t / (L : ℂ) = Complex.log q := by
        have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        have hI : I * I = -1 := Complex.I_mul_I
        rw [t_def]
        push_cast
        field_simp
        linear_combination (-Complex.log q) * hI
      rw [this, Complex.exp_log zero_character_bounded_denominator]
    have hti : t.im = -(c ^ 2 / 2) := by
      rw [t_def, Complex.im_ofReal_mul]
      simp only [neg_mul, Complex.neg_im, Complex.I_mul_im, Complex.log_re, hq, h_def_3,
        Real.log_exp, hA]
      field_simp
    have h := has_deriv_at_smul_single t (by rw [hti]; nlinarith)
    rw [het] at h
    rw [h.tsum_eq, norm_div, norm_zpow, hq]
    gcongr
    exact fourier_max_norm_shift_bound hc h_tau0_nonneg h_main_bound_2 hmax hti
  have h1 := power_series_max_on_closed_ball (by positivity : 0 < r) hrR hsum hbound (z := 1)
    (by simpa using hr1.le)
  have hv1 : ∑' T, β T * (1 : ℂ) ^ e T = F τ₀ := by
    have h := has_deriv_at_smul_single 0 (by simp; positivity)
    simp only [mul_zero, zero_div, Complex.exp_zero, _root_.one_zpow, div_one, zero_smul,
      add_zero] at h
    exact h.tsum_eq
  rw [hv1] at h1
  have hrN : 0 < r ^ N := zpow_pos (by positivity) _
  have h_t_2 : P < r ^ N := by
    have e1 : P = Real.exp (Real.log ((2 : ℝ) ^ g) * ((k : ℝ) / 4)) :=
      Real.rpow_def_of_pos (by positivity) _
    have e2 : r ^ N = Real.exp (A * N) := by
      rw [h_def_3, ← Real.rpow_intCast, ← Real.exp_mul]
    rw [e1, e2, Real.exp_lt_exp, Real.log_pow]
    have hceil : (g * Real.log 2 / 4 + 1) / A * k ≤ N := Int.le_ceil _
    rw [div_mul_eq_mul_div, div_le_iff₀ h_num_ne_zero] at hceil
    have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hF0 : ‖F τ₀‖ = 0 := by
    by_contra kernel_nonzero
    have hpos : 0 < ‖F τ₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm kernel_nonzero)
    have h5 := (le_div_iff₀ hrN).mp h1
    have reduction_coordinate_height_dichotomy := mul_lt_mul_of_pos_left h_t_2 hpos
    linarith
  exact norm_eq_zero.mp hF0

end bounded_height_framework.gaussian_theta_transformations
