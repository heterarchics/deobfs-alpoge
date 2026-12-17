module
public import Proofs.jacobian_vanishing_ideal

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.gaussian_theta_lattice_bound

open Matrix Complex

variable {g : ℕ}

def scaled_int_vector (M : ℕ) (v : Fin g → ℤ) : Fin g → ℝ := fun j => (v j : ℝ) / M

def theta_exponential_factor (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ) (z : Fin g → ℂ) : ℂ :=
  cexp (Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ z))

def lattice_shift_factor (l : Option (Fin g) → ℂ) (u : Fin g → ℝ) : ℂ :=
  l none + 2 * Real.pi * I * ∑ j, l (some j) * (u j : ℂ)

def theta_term_gaussian_theta_lattice_bound (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (l : Option (Fin g) → ℂ) (v : Fin g → ℤ) : ℂ :=
  lattice_shift_factor l (scaled_int_vector M v) * theta_exponential_factor τ (scaled_int_vector M v) z

def phase_factor_gaussian_theta_lattice_bound (M : ℕ) (v : Fin g → ℤ) (b : Fin g → Fin M) : ℂ :=
  cexp (2 * Real.pi * I * ∑ j, (v j : ℂ) * ((b j : ℕ) : ℂ) / (M : ℂ) ^ 2)

def lift_integer_vector (M : ℕ) (n : Fin g → ℤ) (a : Fin g → Fin M) : Fin g → ℤ :=
  fun j => M * n j + ((a j : ℕ) : ℤ)

lemma posdef_matrix_eigenvalue_lower_bound (Y : Matrix (Fin g) (Fin g) ℝ) (hY : Y.PosDef) :
    ∃ l : ℝ, 0 < l ∧ ∀ x : Fin g → ℝ, l * ∑ j, x j ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun x => by simp⟩
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  have kernel_nonzero : (Metric.sphere (0 : Fin g → ℝ) 1).Nonempty := ⟨fun _ => 1, by simp⟩
  have hcont : Continuous fun x : Fin g → ℝ => x ⬝ᵥ Y *ᵥ x := by
    simp only [dotProduct, mulVec]
    fun_prop
  obtain ⟨x₀, hx₀, exists_orthogonal_nilpotent_element⟩ :=
    (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn kernel_nonzero hcont.continuousOn
  have h_x0_ne_zero : x₀ ≠ 0 := fun h => by simp [h] at hx₀
  have hm : 0 < x₀ ⬝ᵥ Y *ᵥ x₀ := by simpa using hY.dotProduct_mulVec_pos h_x0_ne_zero
  set m := x₀ ⬝ᵥ Y *ᵥ x₀
  refine ⟨m / g, by positivity, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hy : r⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, r, inv_mul_cancel₀ hr.ne']
  have h1 : m ≤ (r⁻¹ • x) ⬝ᵥ Y *ᵥ (r⁻¹ • x) := exists_orthogonal_nilpotent_element hy
  have h2 : (r⁻¹ • x) ⬝ᵥ Y *ᵥ (r⁻¹ • x) = r⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) := by
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have h3 : ∑ j, x j ^ 2 ≤ g * r ^ 2 := by
    calc ∑ j, x j ^ 2 ≤ ∑ _j : Fin g, r ^ 2 := Finset.sum_le_sum fun j _ => by
          have := norm_le_pi_norm x j
          rw [Real.norm_eq_abs] at this
          nlinarith [abs_nonneg (x j), sq_abs (x j)]
      _ = g * r ^ 2 := by simp
  have hQ : m * r ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
    have := mul_le_mul_of_nonneg_left (h1.trans_eq h2) (sq_nonneg r)
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul, mul_comm] at this
  calc m / g * ∑ j, x j ^ 2 ≤ m / g * (g * r ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = m * r ^ 2 := by field_simp
    _ ≤ _ := hQ

lemma summable_product_of_summable_gaussian_theta_lattice_bound {h : ℤ → ℝ} (hs : Summable h) (h0 : ∀ n, 0 ≤ h n) :
    ∀ g : ℕ, Summable fun n : Fin g → ℤ => ∏ j, h (n j)
  | 0 => Summable.of_finite
  | g + 1 => by
    rw [← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).summable_iff]
    refine (hs.mul_of_nonneg (summable_product_of_summable_gaussian_theta_lattice_bound hs h0 g) (fun n => h0 n)
      fun n => Finset.prod_nonneg fun j _ => h0 (n j)).congr fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

lemma summable_gaussian_with_linear {a C : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2 + C * |(n : ℝ)|) := by
  have hs := summable_pow_mul_jacobiTheta₂_term_bound (C / (2 * Real.pi))
    (div_pos ha Real.pi_pos) 0
  refine hs.congr fun n => ?_
  rw [pow_zero, one_mul]
  congr 1
  push_cast
  field_simp
  ring

lemma summable_scaled_gaussian_product {M : ℕ} (hM : 0 < M) {a D : ℝ} (ha : 0 < a) :
    Summable fun v : Fin g → ℤ =>
      ∏ j, Real.exp (-a * scaled_int_vector M v j ^ 2 + D * |scaled_int_vector M v j|) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine (summable_product_of_summable_gaussian_theta_lattice_bound (summable_gaussian_with_linear (a := a / (M : ℝ) ^ 2)
    (C := D / M) (by positivity)) (fun _ => (Real.exp_pos _).le) g).congr fun v => ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [scaled_int_vector, abs_div, Nat.abs_cast]
  congr 1
  field_simp

lemma real_part_theta_exponent (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ)
    (w : Fin g → ℂ) :
    (Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
        2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ w)).re =
      -Real.pi * (u ⬝ᵥ τ.map Complex.im *ᵥ u) - 2 * Real.pi * ∑ j, u j * (w j).im := by
  simp [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, mul_re, mul_im]
  ring

lemma norm_bound_theta_exponential {τ : Matrix (Fin g) (Fin g) ℂ} {lam R C : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (main_result_ref : 2 * Real.pi * R ≤ C) (u : Fin g → ℝ) (w : Fin g → ℂ) (hw : ∀ j, |(w j).im| ≤ R) :
    ‖theta_exponential_factor τ u w‖ ≤ ∏ j, Real.exp (-(Real.pi * lam) * u j ^ 2 + C * |u j|) := by
  rw [theta_exponential_factor, Complex.norm_exp, real_part_theta_exponent, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have log_height_bound_2 : ∀ j, -(u j * (w j).im) ≤ R * |u j| := fun j => by
    calc -(u j * (w j).im) ≤ |u j * (w j).im| := neg_le_abs _
      _ = |u j| * |(w j).im| := abs_mul _ _
      _ ≤ |u j| * R := mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)
      _ = R * |u j| := mul_comm _ _
  have h1 : -∑ j, u j * (w j).im ≤ R * ∑ j, |u j| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => log_height_bound_2 j
  have h2 : (2 * Real.pi * R) * ∑ j, |u j| ≤ C * ∑ j, |u j| :=
    mul_le_mul_of_nonneg_right main_result_ref (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left (hq u) Real.pi_pos.le
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith [Real.pi_pos]

lemma norm_bound_lattice_shift (l : Option (Fin g) → ℂ) (u : Fin g → ℝ) :
    ‖lattice_shift_factor l u‖ ≤
      (‖l none‖ + 2 * Real.pi * ∑ j, ‖l (some j)‖) * ∏ j, Real.exp |u j| := by
  rw [← Real.exp_sum]
  have hS : 0 ≤ ∑ j, |u j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have fourier_parity : 1 ≤ Real.exp (∑ j, |u j|) := Real.one_le_exp hS
  have trunc_error_bound_2 : ∀ j, |u j| ≤ Real.exp (∑ j, |u j|) := fun j =>
    (Finset.single_le_sum (fun i _ => abs_nonneg (u i)) (Finset.mem_univ j)).trans
      (by linarith [Real.add_one_le_exp (∑ j, |u j|)])
  have hsum : ∑ j, ‖l (some j)‖ * |u j| ≤ (∑ j, ‖l (some j)‖) * Real.exp (∑ j, |u j|) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (trunc_error_bound_2 j) (norm_nonneg _)
  have h2 : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
  have hb : ‖lattice_shift_factor l u‖ ≤ ‖l none‖ + 2 * Real.pi * ∑ j, ‖l (some j)‖ * |u j| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, h2]
    gcongr
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  have h5 := mul_le_mul_of_nonneg_left fourier_parity (norm_nonneg (l none))
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  nlinarith

lemma summable_theta_term_scaled {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (z : Fin g → ℂ) (l : Option (Fin g) → ℂ) :
    Summable (theta_term_gaussian_theta_lattice_bound M τ z l) := by
  obtain ⟨lam, is_homogeneous_5, hq⟩ := posdef_matrix_eigenvalue_lower_bound (τ.map Complex.im) hτ.2
  have hz : ∀ j, |(z j).im| ≤ ∑ i, |(z i).im| := fun j =>
    Finset.single_le_sum (f := fun i => |(z i).im|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  have hK : 0 ≤ ‖l none‖ + 2 * Real.pi * ∑ j, ‖l (some j)‖ := by positivity
  refine Summable.of_norm_bounded ((summable_scaled_gaussian_product hM (a := Real.pi * lam)
    (D := 2 * Real.pi * ∑ i, |(z i).im| + 1) (by positivity)).mul_left
      (‖l none‖ + 2 * Real.pi * ∑ j, ‖l (some j)‖)) fun v => ?_
  rw [theta_term_gaussian_theta_lattice_bound, norm_mul]
  refine (mul_le_mul (norm_bound_lattice_shift l _)
    (norm_bound_theta_exponential hq le_rfl _ z hz) (norm_nonneg _) (by positivity)).trans
      (le_of_eq ?_)
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Real.exp_add]
  ring_nf

lemma theta_series_shift_decomposition {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : Fin g → ℂ) (c : derivation_rank_kernel_structure g M) :
    theta_series_with_shift_gaussian_theta_transformations_3 M τ w c = ∑' n, theta_exponential_factor τ (scaled_int_vector M (lift_integer_vector M n c.1))
      (w + fun j => ((c.2 j : ℕ) : ℂ) / M) := by
  unfold theta_series_with_shift_gaussian_theta_transformations_3
  congr 1
  funext n
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hu : (fun j => ((scaled_int_vector M (lift_integer_vector M n c.1) j : ℝ) : ℂ)) =
      fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M := by
    funext j
    simp only [scaled_int_vector, lift_integer_vector]
    push_cast
    field_simp
  rw [theta_exponential_factor, hu]
  rfl

lemma theta_shift_integer_decomposition {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (v : Fin g → ℤ) (z : Fin g → ℂ) (b : Fin g → Fin M) :
    theta_exponential_factor τ (scaled_int_vector M v) (z + fun j => ((b j : ℕ) : ℂ) / M) =
      theta_exponential_factor τ (scaled_int_vector M v) z * phase_factor_gaussian_theta_lattice_bound M v b := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have psi_single_dot_v_eq_psi_v : ((fun j => ((scaled_int_vector M v j : ℝ) : ℂ)) ⬝ᵥ (z + fun j => ((b j : ℕ) : ℂ) / M)) =
      ((fun j => ((scaled_int_vector M v j : ℝ) : ℂ)) ⬝ᵥ z) +
        ∑ j, (v j : ℂ) * ((b j : ℕ) : ℂ) / (M : ℂ) ^ 2 := by
    simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [scaled_int_vector]
    push_cast
    field_simp
  rw [theta_exponential_factor, theta_exponential_factor, phase_factor_gaussian_theta_lattice_bound, ← Complex.exp_add, psi_single_dot_v_eq_psi_v]
  congr 1
  ring

def real_dot_clm (u : Fin g → ℝ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ j, (u j : ℂ) • ContinuousLinearMap.proj j

lemma real_dot_clm_apply (u : Fin g → ℝ) (w : Fin g → ℂ) :
    real_dot_clm u w = (fun j => (u j : ℂ)) ⬝ᵥ w := by
  simp [real_dot_clm, dotProduct]

lemma real_dot_clm_norm_bound (u : Fin g → ℝ) : ‖real_dot_clm u‖ ≤ ∏ j, Real.exp |u j| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [real_dot_clm_apply, dotProduct, ← Real.exp_sum]
  have hS : ∑ j, |u j| ≤ Real.exp (∑ j, |u j|) := by
    linarith [Real.add_one_le_exp (∑ j, |u j|)]
  calc ‖∑ j, (u j : ℂ) * w j‖ ≤ ∑ j, |u j| * ‖w‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w j) (abs_nonneg _)
    _ = (∑ j, |u j|) * ‖w‖ := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hS (norm_nonneg _)

lemma theta_shift_fderiv (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ)
    (s x : Fin g → ℂ) :
    HasFDerivAt (fun w => theta_exponential_factor τ u (w + s))
      (theta_exponential_factor τ u (x + s) • ((2 * Real.pi * I) • real_dot_clm u)) x := by
  have he : (fun w => theta_exponential_factor τ u (w + s)) = fun w =>
      cexp ((Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
        2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ s)) +
        ((2 * Real.pi * I) • real_dot_clm u) w) := by
    funext w
    rw [theta_exponential_factor, _root_.smul_apply, real_dot_clm_apply, smul_eq_mul,
      dotProduct_add]
    ring_nf
  rw [he]
  have := (((2 * Real.pi * I) • real_dot_clm u).hasFDerivAt (x := x)).const_add
    (Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
        2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ s))
  convert this.cexp using 2
  exact congrFun he x

lemma theta_derivative_norm_bound {τ : Matrix (Fin g) (Fin g) ℂ} {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (u : Fin g → ℝ) (w : Fin g → ℂ) (hw : ∀ j, |(w j).im| ≤ R) :
    ‖theta_exponential_factor τ u w • ((2 * Real.pi * I) • real_dot_clm u)‖ ≤
      2 * Real.pi *
        ∏ j, Real.exp (-(Real.pi * lam) * u j ^ 2 + (2 * Real.pi * R + 1) * |u j|) := by
  have hT := norm_bound_theta_exponential hq le_rfl u w hw
  have hL := real_dot_clm_norm_bound u
  have h2 : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
  rw [norm_smul, norm_smul, h2]
  calc ‖theta_exponential_factor τ u w‖ * (2 * Real.pi * ‖real_dot_clm u‖)
      ≤ (∏ j, Real.exp (-(Real.pi * lam) * u j ^ 2 + 2 * Real.pi * R * |u j|)) *
          (2 * Real.pi * ∏ j, Real.exp |u j|) := by gcongr
    _ = _ := by
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Real.exp_add]
        ring_nf

lemma index_map_injective_gaussian_theta_lattice_bound {M : ℕ} (hM : 0 < M) (a : Fin g → Fin M) :
    Function.Injective fun n => lift_integer_vector M n a := by
  intro n n' h
  funext j
  have := congrFun h j
  simp only [lift_integer_vector] at this
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  exact mul_left_cancel₀ hM' (by linarith)

lemma theta_euler_equation {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (z : Fin g → ℂ) (l : Option (Fin g) → ℂ) (c : derivation_rank_kernel_structure g M) :
    l none * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c +
        ∑ j, l (some j) * fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c) z (Pi.single j 1) =
      ∑' n, theta_term_gaussian_theta_lattice_bound M τ z l (lift_integer_vector M n c.1) *
        phase_factor_gaussian_theta_lattice_bound M (lift_integer_vector M n c.1) c.2 := by
  obtain ⟨lam, is_homogeneous_5, hq⟩ := posdef_matrix_eigenvalue_lower_bound (τ.map Complex.im) hτ.2
  set s : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M with hs
  set U : (Fin g → ℤ) → Fin g → ℝ := fun n => scaled_int_vector M (lift_integer_vector M n c.1) with hU
  set R : ℝ := ‖z‖ + 1 with hR
  have im_eq_neg_c_sq : ∀ j, (s j).im = 0 := fun j => by simp [hs]
  have hball : ∀ x ∈ Metric.ball z 1, ∀ j, |((x + s) j).im| ≤ R := by
    intro x hx j
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [Pi.add_apply, Complex.add_im, im_eq_neg_c_sq, add_zero]
    calc |(x j).im| ≤ ‖x j‖ := abs_im_le_norm _
      _ ≤ ‖x‖ := norm_le_pi_norm x j
      _ ≤ ‖z‖ + ‖x - z‖ := norm_le_norm_add_norm_sub' x z
      _ ≤ R := by rw [hR]; linarith
  have h_summable_exp_product : Summable fun n => ∏ j, Real.exp (-(Real.pi * lam) * U n j ^ 2 +
      (2 * Real.pi * R + 1) * |U n j|) :=
    (summable_scaled_gaussian_product hM (a := Real.pi * lam) (D := 2 * Real.pi * R + 1)
      (by positivity)).comp_injective (index_map_injective_gaussian_theta_lattice_bound hM c.1)
  have h_smoothness_bound := h_summable_exp_product.mul_left (2 * Real.pi)
  have hz : z ∈ Metric.ball z 1 := Metric.mem_ball_self one_pos
  have rational_in_zmultiples_implies_zero : Summable fun n => theta_exponential_factor τ (U n) (z + s) :=
    Summable.of_norm_bounded h_summable_exp_product fun n =>
      norm_bound_theta_exponential hq (by linarith) (U n) (z + s) (hball z hz)
  have hθ : (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c) = fun w => ∑' n, theta_exponential_factor τ (U n) (w + s) := by
    funext w
    exact theta_series_shift_decomposition hM τ w c
  have hD := hasFDerivAt_tsum_of_isPreconnected h_smoothness_bound Metric.isOpen_ball
    (convex_ball z 1).isPreconnected (fun n x _ => theta_shift_fderiv τ (U n) s x)
    (fun n x hx => theta_derivative_norm_bound hq (U n) (x + s) (hball x hx)) hz rational_in_zmultiples_implies_zero hz
  rw [← hθ] at hD
  have h_sum_eq_13 : Summable fun n =>
      theta_exponential_factor τ (U n) (z + s) • ((2 * Real.pi * I) • real_dot_clm (U n)) :=
    Summable.of_norm_bounded h_smoothness_bound fun n => theta_derivative_norm_bound hq (U n) (z + s) (hball z hz)
  have complex_sign_to_zmod2 : ∀ j n, (theta_exponential_factor τ (U n) (z + s) • ((2 * Real.pi * I) • real_dot_clm (U n)))
      (Pi.single j 1) = theta_exponential_factor τ (U n) (z + s) * (2 * Real.pi * I * (U n j : ℂ)) := by
    intro j n
    simp [real_dot_clm_apply, dotProduct, Pi.single_apply]
  have hderiv : ∀ j, fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c) z (Pi.single j 1) =
      ∑' n, theta_exponential_factor τ (U n) (z + s) * (2 * Real.pi * I * (U n j : ℂ)) := by
    intro j
    rw [hD.fderiv]
    have := (ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ))).map_tsum h_sum_eq_13
    simp only [ContinuousLinearMap.apply_apply] at this
    rw [this]
    exact tsum_congr fun n => complex_sign_to_zmod2 j n
  have finsum_eq_sum_eval_bound : ∀ j, Summable fun n =>
      theta_exponential_factor τ (U n) (z + s) * (2 * Real.pi * I * (U n j : ℂ)) := fun j =>
    (h_sum_eq_13.mapL (ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ)))).congr fun n => by
      rw [ContinuousLinearMap.apply_apply]
      exact complex_sign_to_zmod2 j n
  rw [theta_series_shift_decomposition hM τ z c]
  simp_rw [hderiv, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun j _ => (finsum_eq_sum_eval_bound j).mul_left _,
    ← Summable.tsum_add (rational_in_zmultiples_implies_zero.mul_left _) (summable_sum fun j _ => (finsum_eq_sum_eval_bound j).mul_left _)]
  refine tsum_congr fun n => ?_
  simp only [hU, hs]
  rw [theta_term_gaussian_theta_lattice_bound, mul_assoc (lattice_shift_factor _ _), ← theta_shift_integer_decomposition hM, lattice_shift_factor,
    add_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

def formal_derivs (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : derivation_rank_kernel_structure g M) : Option (Fin g) → ℂ :=
  fun t => t.elim (theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) fun j =>
    fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c) z (Pi.single j 1)

lemma theta_derivative_span_not_top {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ}
    (h : ∀ I : Option (Fin g) → derivation_rank_kernel_structure g M, extended_jacobian_determinant M τ z I = 0) :
    Submodule.span ℂ (Set.range (formal_derivs M τ z)) ≠ ⊤ := by
  intro htop
  obtain ⟨b, hb, h_deformation, hli⟩ := exists_linearIndependent ℂ (Set.range (formal_derivs M τ z))
  rw [htop] at h_deformation
  let B : Module.Basis b ℂ (Option (Fin g) → ℂ) :=
    Module.Basis.mk hli (by rw [Subtype.range_coe, h_deformation])
  have : Finite b := Module.Finite.finite_basis B
  have hcard : Nat.card b = Nat.card (Option (Fin g)) := by
    rw [← Module.finrank_eq_nat_card_basis B, Module.finrank_fintype_fun_eq_card,
      Nat.card_eq_fintype_card]
  obtain ⟨e⟩ := Finite.card_eq.1 hcard
  have hmem : ∀ s, ∃ c, formal_derivs M τ z c = (e.symm s : Option (Fin g) → ℂ) :=
    fun s => hb (e.symm s).2
  choose I hI using hmem
  have hrows : LinearIndependent ℂ
      (Matrix.of fun s t : Option (Fin g) => formal_derivs M τ z (I s) t) := by
    have : (Matrix.of fun s t : Option (Fin g) => formal_derivs M τ z (I s) t) =
        fun s => (e.symm s : Option (Fin g) → ℂ) := by
      funext s t
      simp [hI]
    rw [this]
    exact hli.comp _ e.symm.injective
  have hunit := (Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 hrows)
  exact hunit.ne_zero (h I)

lemma theta_nonzero_orthogonal_vector {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {z : Fin g → ℂ} (h : ∀ I : Option (Fin g) → derivation_rank_kernel_structure g M, extended_jacobian_determinant M τ z I = 0) :
    ∃ l : Option (Fin g) → ℂ, l ≠ 0 ∧ ∀ c : derivation_rank_kernel_structure g M,
      l none * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c +
        ∑ j, l (some j) * fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c) z (Pi.single j 1) = 0 := by
  obtain ⟨f, rational_in_zmultiples_implies_zero, hle⟩ :=
    Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 (theta_derivative_span_not_top h))
  have sieve_exists : ∀ t : Option (Fin g),
      (fun j => if t = j then (1 : ℂ) else 0) = Pi.single t 1 := by
    intro t
    funext j
    simp [Pi.single_apply, eq_comm]
  have hf : ∀ x, f x = ∑ t, x t * f (Pi.single t 1) := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    simp [sieve_exists]
  refine ⟨fun t => f (Pi.single t 1), fun hl => rational_in_zmultiples_implies_zero ?_, fun c => ?_⟩
  · refine LinearMap.ext fun x => ?_
    rw [hf x]
    simp [fun t => congrFun hl t]
  · have h1 : f (formal_derivs M τ z c) = 0 := hle (Submodule.subset_span ⟨c, rfl⟩)
    rw [hf, Fintype.sum_option] at h1
    simpa [formal_derivs, mul_comm] using h1

end bounded_height_framework_2.gaussian_theta_transformations.gaussian_theta_lattice_bound
