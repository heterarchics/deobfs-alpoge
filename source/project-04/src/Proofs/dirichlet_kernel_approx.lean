import Mathlib
import Proofs.root_unity_dft_kernel

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.dirichlet_kernel_approximation

open Complex Set Filter Topology Metric

noncomputable def dirichlet_kernel_sum (p n : ℕ) (u : ℂ) : ℂ :=
  ∑ i ∈ Finset.range n, Complex.exp (2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * u)

noncomputable def periodic_function_approximation (φ : ℂ → ℂ) (p n : ℕ) (t : ℂ) : ℂ :=
  (1 / (n : ℂ)) * ∑ j ∈ Finset.range n, φ ((j : ℂ) / (n : ℂ)) * dirichlet_kernel_sum p n (t - (j : ℂ) / (n : ℂ))

noncomputable def complex_sine_pi_n_t (n : ℕ) (t : ℂ) : ℂ := Complex.sin ((Real.pi : ℂ) * (n : ℂ) * t)

theorem rational_function_periodicity (p n : ℕ) (u : ℂ) : dirichlet_kernel_sum p n (u + 1) = dirichlet_kernel_sum p n u := by
  unfold dirichlet_kernel_sum
  refine Finset.sum_congr rfl fun i _ => ?_
  have : 2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * (u + 1) =
      2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * u +
        (((i : ℤ) - p : ℤ) : ℂ) * (2 * Real.pi * I) := by ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem phi_function_periodicity (φ : ℂ → ℂ) (p n : ℕ) (t : ℂ) : periodic_function_approximation φ p n (t + 1) = periodic_function_approximation φ p n t := by
  unfold periodic_function_approximation
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_sub_right_comm, rational_function_periodicity]

theorem rational_function_at_rational_point {p n : ℕ} (hn : 0 < n) (e : ℤ) :
    dirichlet_kernel_sum p n ((e : ℂ) / (n : ℂ)) = if (n : ℤ) ∣ e then (n : ℂ) else 0 := by
  have hω := primitive_root_of_unity_dirichlet_kernel_approximation hn
  have h_orthogonal_nilpotent : base_preimage n ≠ 0 := hω.ne_zero hn.ne'
  have log_height_bound : ∀ i : ℕ, Complex.exp (2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) *
      ((e : ℂ) / (n : ℂ))) = base_preimage n ^ (-(p : ℤ) * e) * (base_preimage n ^ e) ^ i := by
    intro i
    have h1 : 2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * ((e : ℂ) / (n : ℂ)) =
        ((((i : ℤ) - p) * e : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I / (n : ℂ)) := by push_cast; ring
    rw [h1, Complex.exp_int_mul]
    change base_preimage n ^ (((i : ℤ) - p) * e) = _
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ h_orthogonal_nilpotent]
    congr 1; ring
  unfold dirichlet_kernel_sum
  rw [Finset.sum_congr rfl (fun i _ => log_height_bound i), ← Finset.mul_sum]
  split_ifs with hdvd
  · have h1 : base_preimage n ^ e = 1 := (hω.zpow_eq_one_iff_dvd e).2 hdvd
    have h2 : base_preimage n ^ (-(p : ℤ) * e) = 1 := by rw [mul_comm, zpow_mul, h1, one_zpow]
    rw [h2, h1]; simp
  · have h1 : base_preimage n ^ e ≠ 1 := fun h => hdvd ((hω.zpow_eq_one_iff_dvd e).1 h)
    rw [geom_sum_eq h1]
    have h2 : (base_preimage n ^ e) ^ n = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow]
    rw [h2]; simp

theorem phi_function_at_rational_point (φ : ℂ → ℂ) {p n : ℕ} (hn : 0 < n) (l : ℤ) :
    periodic_function_approximation φ p n ((l : ℂ) / (n : ℂ)) = φ ((((l % n).toNat : ℕ) : ℂ) / (n : ℂ)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  have h_norm_quotient_2 : (((l % n).toNat : ℕ) : ℤ) = l % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hnz.ne')
  have mod_lt_n : (l % n).toNat < n := by have := Int.emod_lt_of_pos l hnz; omega
  unfold periodic_function_approximation
  rw [Finset.sum_eq_single (l % n).toNat]
  · have : (l : ℂ) / n - (((l % n).toNat : ℕ) : ℂ) / n = (((l - (((l % n).toNat : ℕ) : ℤ) : ℤ)) : ℂ) / n := by
      push_cast; ring
    rw [this, rational_function_at_rational_point hn, if_pos]
    · field_simp
    · rw [h_norm_quotient_2]; exact Int.modEq_iff_dvd.1 (Int.mod_modEq l n)
  · intro j hj hypothesis_j
    have : (l : ℂ) / n - (j : ℂ) / n = (((l - j : ℤ)) : ℂ) / n := by push_cast; ring
    rw [this, rational_function_at_rational_point hn, if_neg, mul_zero]
    intro hd
    apply hypothesis_j
    have hjn : j < n := Finset.mem_range.1 hj
    have hm : (j : ℤ) % n = l % n := Int.modEq_iff_dvd.2 hd
    have h1 : (j : ℤ) % n = j := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hjn)
    omega
  · intro h; exact absurd (Finset.mem_range.2 mod_lt_n) h

theorem periodic_integer_translation {φ : ℂ → ℂ} {Y : ℝ} (hper : ∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t) (q : ℤ) :
    ∀ t : ℂ, |t.im| ≤ Y → φ (t + q) = φ t := by
  induction q using Int.induction_on with
  | zero => intro t _; simp
  | succ k ih =>
    intro t ht
    have h1 := hper (t + ((k : ℤ) : ℂ)) (by simpa using ht)
    have : t + (((k : ℤ) + 1 : ℤ) : ℂ) = t + ((k : ℤ) : ℂ) + 1 := by push_cast; ring
    rw [this, h1, ih t ht]
  | pred k ih =>
    intro t ht
    have h1 := hper (t + ((-(k : ℤ) - 1 : ℤ) : ℂ)) (by simpa using ht)
    have : t + ((-(k : ℤ) - 1 : ℤ) : ℂ) + 1 = t + ((-(k : ℤ) : ℤ) : ℂ) := by push_cast; ring
    rw [← h1, this, ih t ht]

end elliptic_torsion_conjecture.weierstrass_period_bounds.dirichlet_kernel_approximation

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.dirichlet_kernel_approximation

open Complex Set Filter Topology Metric

theorem sin_norm_squared_formula (z : ℂ) : ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have h1 : Complex.sin z = ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ) +
      ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.sin_add_mul_I]; push_cast; ring
  rw [h1, Complex.sq_norm, Complex.normSq_add_mul_I]
  linear_combination (Real.sin z.re) ^ 2 * Real.cosh_sq z.im +
    (Real.sinh z.im) ^ 2 * Real.sin_sq_add_cos_sq z.re

theorem pi_n_z_real_part (n : ℕ) (z : ℂ) : ((Real.pi : ℂ) * (n : ℂ) * z).re = Real.pi * n * z.re := by
  simp [Complex.mul_re]

theorem pi_n_z_imaginary_part (n : ℕ) (z : ℂ) : ((Real.pi : ℂ) * (n : ℂ) * z).im = Real.pi * n * z.im := by
  simp [Complex.mul_im]

theorem sinh_lower_bound_complex_sine_norm (n : ℕ) (z : ℂ) : |Real.sinh (Real.pi * n * z.im)| ≤ ‖complex_sine_pi_n_t n z‖ := by
  have h := sin_norm_squared_formula ((Real.pi : ℂ) * (n : ℂ) * z)
  rw [pi_n_z_real_part, pi_n_z_imaginary_part] at h
  have h2 : |Real.sinh (Real.pi * n * z.im)| ^ 2 ≤ ‖complex_sine_pi_n_t n z‖ ^ 2 := by
    rw [sq_abs, complex_sine_pi_n_t, h]; nlinarith [sq_nonneg (Real.sin (Real.pi * n * z.re))]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1 h2

theorem complex_sine_norm_upper_bound_cosh (n : ℕ) (z : ℂ) : ‖complex_sine_pi_n_t n z‖ ≤ Real.cosh (Real.pi * n * z.im) := by
  have h := sin_norm_squared_formula ((Real.pi : ℂ) * (n : ℂ) * z)
  rw [pi_n_z_real_part, pi_n_z_imaginary_part] at h
  have h2 : ‖complex_sine_pi_n_t n z‖ ^ 2 ≤ Real.cosh (Real.pi * n * z.im) ^ 2 := by
    rw [complex_sine_pi_n_t, h, Real.cosh_sq]
    nlinarith [Real.sin_sq_le_one (Real.pi * n * z.re)]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos _).le).1 h2

theorem sin_pi_n_has_deriv (n : ℕ) (t : ℂ) :
    HasDerivAt (complex_sine_pi_n_t n) (Complex.cos ((Real.pi : ℂ) * n * t) * ((Real.pi : ℂ) * n)) t := by
  have h : HasDerivAt (fun x : ℂ => (Real.pi : ℂ) * n * x) ((Real.pi : ℂ) * n) t := by
    simpa using (hasDerivAt_id' t).const_mul ((Real.pi : ℂ) * (n : ℂ))
  exact h.csin

theorem odd_n_angle_shift_decomposition {p n : ℕ} (hn : n = 2 * p + 1) (t : ℂ) :
    (Real.pi : ℂ) * (n : ℂ) * (t + 1) = ((Real.pi : ℂ) * n * t + Real.pi) + (p : ℂ) * (2 * Real.pi) := by
  rw [hn]; push_cast; ring

theorem periodicity_sign_shift {p n : ℕ} (hn : n = 2 * p + 1) (t : ℂ) : complex_sine_pi_n_t n (t + 1) = - complex_sine_pi_n_t n t := by
  unfold complex_sine_pi_n_t
  rw [odd_n_angle_shift_decomposition hn, Complex.sin_add_nat_mul_two_pi, Complex.sin_add_pi]

theorem odd_n_deriv_anti_periodicity {p n : ℕ} (hn : n = 2 * p + 1) (t : ℂ) :
    deriv (complex_sine_pi_n_t n) (t + 1) = - deriv (complex_sine_pi_n_t n) t := by
  rw [(sin_pi_n_has_deriv n (t + 1)).deriv, (sin_pi_n_has_deriv n t).deriv, odd_n_angle_shift_decomposition hn,
    Complex.cos_add_nat_mul_two_pi, Complex.cos_add_pi]
  ring

theorem sin_pi_n_zeros_are_simple {n : ℕ} (hn : 0 < n) {z : ℂ} (h : complex_sine_pi_n_t n z = 0) : deriv (complex_sine_pi_n_t n) z ≠ 0 := by
  rw [(sin_pi_n_has_deriv n z).deriv]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine mul_ne_zero ?_ (mul_ne_zero hπ hn')
  intro hc
  have := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * n * z)
  unfold complex_sine_pi_n_t at h
  rw [h, hc] at this; norm_num at this

theorem kernel_vanishes_on_lattice {n : ℕ} (hn : 0 < n) {z : ℂ} (h : complex_sine_pi_n_t n z = 0) :
    ∃ k : ℤ, z = (k : ℂ) / (n : ℂ) := by
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  refine ⟨k, ?_⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [eq_div_iff hn']
  apply mul_left_cancel₀ hπ
  linear_combination hk

theorem exp_pi_lt_23_5 : Real.exp Real.pi < 23.5 := by
  have h1 : Real.exp Real.pi < Real.exp 3.1416 := Real.exp_lt_exp.2 Real.pi_lt_d4
  have h2 : Real.exp 3.1416 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 0.1416 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
  have h3 : Real.exp 0.1416 < 1 / (1 - 0.1416) :=
    Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
  have h4 := Real.exp_one_lt_d9
  have h5 : 0 < Real.exp 1 := Real.exp_pos 1
  have reduction_coordinate_height_dichotomy : 0 < Real.exp 0.1416 := Real.exp_pos _
  have h7 : Real.exp 1 * Real.exp 1 * Real.exp 1 < 2.7182818286 * 2.7182818286 * 2.7182818286 := by
    have := mul_lt_mul'' h4 h4 h5.le h5.le
    exact mul_lt_mul'' this h4 (by positivity) h5.le
  have z_sub_x_ne_zero : Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 0.1416 <
      2.7182818286 * 2.7182818286 * 2.7182818286 * (1 / (1 - 0.1416)) :=
    mul_lt_mul'' h7 h3 (by positivity) reduction_coordinate_height_dichotomy.le
  rw [h2] at h1
  have : (2.7182818286 : ℝ) * 2.7182818286 * 2.7182818286 * (1 / (1 - 0.1416)) < 23.5 := by norm_num
  linarith

theorem cosh_pi_le_12 : Real.cosh Real.pi ≤ 12 := by
  rw [Real.cosh_eq]
  have h1 := exp_pi_lt_23_5
  have h2 : Real.pi + 1 ≤ Real.exp Real.pi := Real.add_one_le_exp _
  have h3 : Real.exp (-Real.pi) * Real.exp Real.pi = 1 := by rw [← Real.exp_add]; simp
  have h4 : 0 < Real.exp (-Real.pi) := Real.exp_pos _
  have h5 : Real.exp (-Real.pi) ≤ 1 / 4 := by nlinarith [Real.pi_gt_three]
  linarith

end elliptic_torsion_conjecture.weierstrass_period_bounds.dirichlet_kernel_approximation

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.dirichlet_kernel_approximation

open Complex Set Filter Topology Metric

theorem norm_bound_odd_degree_kernel {p n : ℕ} (hn : n = 2 * p + 1) (u : ℂ) :
    ‖dirichlet_kernel_sum p n u‖ ≤ n * Real.exp (2 * Real.pi * p * |u.im|) := by
  unfold dirichlet_kernel_sum
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ Finset.range n, ‖Complex.exp (2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * u)‖
      ≤ Real.exp (2 * Real.pi * p * |u.im|) := by
    intro i hi
    have hi' : i < n := Finset.mem_range.1 hi
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have hasFDeriv_re_of_hasDerivAt : (2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * u).re =
        -(2 * Real.pi * ((i : ℝ) - p) * u.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hasFDeriv_re_of_hasDerivAt]
    have hm : |(i : ℝ) - p| ≤ p := by
      rw [abs_le]
      have : (i : ℝ) ≤ 2 * p := by
        have : i ≤ 2 * p := by omega
        exact_mod_cast this
      constructor <;> linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    have h1 : -(((i : ℝ) - p) * u.im) ≤ |((i : ℝ) - p) * u.im| := neg_le_abs _
    have h2 : |((i : ℝ) - p) * u.im| ≤ p * |u.im| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    nlinarith [Real.pi_pos]
  refine (Finset.sum_le_sum this).trans ?_
  simp

theorem norm_bound_interp_with_small_values (φ : ℂ → ℂ) {p n : ℕ} (hn : n = 2 * p + 1) {ε : ℝ}
    (extended_node_to_base : ∀ j : ℕ, j < n → ‖φ ((j : ℂ) / (n : ℂ))‖ ≤ ε) (t : ℂ) :
    ‖periodic_function_approximation φ p n t‖ ≤ n * ε * Real.exp (2 * Real.pi * p * |t.im|) := by
  have quadratic_form_real_part_nonnegativity : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast quadratic_form_real_part_nonnegativity
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) (extended_node_to_base 0 quadratic_form_real_part_nonnegativity)
  unfold periodic_function_approximation
  rw [norm_mul]
  have hE := Real.exp_pos (2 * Real.pi * p * |t.im|)
  have h1 : ‖∑ j ∈ Finset.range n, φ ((j : ℂ) / (n : ℂ)) * dirichlet_kernel_sum p n (t - (j : ℂ) / (n : ℂ))‖ ≤
      n * (ε * (n * Real.exp (2 * Real.pi * p * |t.im|))) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ Finset.range n, ‖φ ((j : ℂ) / (n : ℂ)) * dirichlet_kernel_sum p n (t - (j : ℂ) / (n : ℂ))‖ ≤
        ε * (n * Real.exp (2 * Real.pi * p * |t.im|)) := by
      intro j hj
      rw [norm_mul]
      have hk := norm_bound_odd_degree_kernel hn (t - (j : ℂ) / (n : ℂ))
      have hasFDeriv_im_of_hasDerivAt : (t - (j : ℂ) / (n : ℂ)).im = t.im := by
        have : (j : ℂ) / (n : ℂ) = (((j : ℝ) / n : ℝ) : ℂ) := by push_cast; try rfl
        rw [this, Complex.sub_im, Complex.ofReal_im, sub_zero]
      rw [hasFDeriv_im_of_hasDerivAt] at hk
      exact mul_le_mul (extended_node_to_base j (Finset.mem_range.1 hj)) hk (norm_nonneg _) hε
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have h2 : ‖(1 : ℂ) / (n : ℂ)‖ = 1 / (n : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h2]
  calc 1 / (n : ℝ) * ‖∑ j ∈ Finset.range n, φ ((j : ℂ) / (n : ℂ)) * dirichlet_kernel_sum p n (t - (j : ℂ) / (n : ℂ))‖
      ≤ 1 / (n : ℝ) * (n * (ε * (n * Real.exp (2 * Real.pi * p * |t.im|)))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = n * ε * Real.exp (2 * Real.pi * p * |t.im|) := by field_simp

theorem periodic_interp_agrees_at_roots (φ : ℂ → ℂ) {p n : ℕ} (hn : n = 2 * p + 1) {Y : ℝ} (hY : 0 ≤ Y)
    (hper : ∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t) {z : ℂ} (hz : complex_sine_pi_n_t n z = 0) :
    φ z - periodic_function_approximation φ p n z = 0 ∧ z.im = 0 := by
  have quadratic_form_real_part_nonnegativity : 0 < n := by omega
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast quadratic_form_real_part_nonnegativity.ne'
  obtain ⟨k, rfl⟩ := kernel_vanishes_on_lattice quadratic_form_real_part_nonnegativity hz
  have hnz : (0 : ℤ) < n := by exact_mod_cast quadratic_form_real_part_nonnegativity
  have h_norm_quotient_2 : (((k % n).toNat : ℕ) : ℤ) = k % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hnz.ne')
  have degree_le_x : (k : ℂ) / n = (((k % n).toNat : ℕ) : ℂ) / n + ((k / n : ℤ) : ℂ) := by
    have h1 : ((k % n : ℤ) : ℂ) + (n : ℂ) * ((k / n : ℤ) : ℂ) = (k : ℂ) := by
      exact_mod_cast Int.emod_add_mul_ediv k n
    have h2 : ((((k % n).toNat : ℕ) : ℤ) : ℂ) = ((k % n : ℤ) : ℂ) := by rw [h_norm_quotient_2]
    push_cast at h2
    rw [← h1, ← h2]; field_simp
  have hasFDeriv_im_of_hasDerivAt : ((((k % n).toNat : ℕ) : ℂ) / n).im = 0 := by
    have : (((k % n).toNat : ℕ) : ℂ) / (n : ℂ) = (((((k % n).toNat : ℕ) : ℝ) / n : ℝ) : ℂ) := by
      push_cast; try rfl
    rw [this, Complex.ofReal_im]
  refine ⟨?_, ?_⟩
  · rw [phi_function_at_rational_point φ quadratic_form_real_part_nonnegativity k, degree_le_x, periodic_integer_translation hper _ _ (by rw [hasFDeriv_im_of_hasDerivAt, abs_zero]; exact hY), sub_self]
  · have : (k : ℂ) / (n : ℂ) = (((k : ℝ) / n : ℝ) : ℂ) := by push_cast; try rfl
    rw [this, Complex.ofReal_im]

end elliptic_torsion_conjecture.weierstrass_period_bounds.dirichlet_kernel_approximation
