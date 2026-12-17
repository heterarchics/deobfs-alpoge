import Mathlib
import Proofs.complex_quotient_smooth
import Proofs.weierstrass_function_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.dirichlet_kernel_approximation

open Complex Set Filter Topology Metric

noncomputable def base_preimage (n : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))

noncomputable def scaled_root_of_unity (r : ℝ) (n j : ℕ) : ℂ :=
  (r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (n : ℂ))

noncomputable def geometric_sum_divided (r : ℝ) (n j : ℕ) (s : ℂ) : ℂ :=
  (1 / (n : ℂ)) * ∑ m ∈ Finset.range n, (s / scaled_root_of_unity r n j) ^ m

noncomputable def dft_sum (φ : ℂ → ℂ) (r : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, φ (scaled_root_of_unity r n j) * geometric_sum_divided r n j s

theorem scaled_root_eq (r : ℝ) (n j : ℕ) : scaled_root_of_unity r n j = (r : ℂ) * base_preimage n ^ j := by
  rw [scaled_root_of_unity, base_preimage, ← Complex.exp_nat_mul]; congr 2; ring

theorem primitive_root_of_unity_dirichlet_kernel_approximation {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (base_preimage n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

theorem root_power_norm_one {n : ℕ} (hn : 0 < n) (j : ℕ) : ‖base_preimage n ^ j‖ = 1 := by
  rw [norm_pow, (primitive_root_of_unity_dirichlet_kernel_approximation hn).norm'_eq_one hn.ne', one_pow]

theorem scaled_root_norm {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) (j : ℕ) : ‖scaled_root_of_unity r n j‖ = r := by
  rw [scaled_root_eq, norm_mul, root_power_norm_one hn, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]

theorem basis_orthogonality {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {j k : ℕ} (hj : j < n) (hk : k < n) :
    geometric_sum_divided r n j (scaled_root_of_unity r n k) = if j = k then 1 else 0 := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hω := primitive_root_of_unity_dirichlet_kernel_approximation hn
  have h_orthogonal_nilpotent : base_preimage n ≠ 0 := hω.ne_zero hn.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [geometric_sum_divided, scaled_root_eq, scaled_root_eq]
  have hq : (r : ℂ) * base_preimage n ^ k / ((r : ℂ) * base_preimage n ^ j) = base_preimage n ^ k / base_preimage n ^ j := by
    field_simp
  rw [hq]
  split_ifs with hjk
  · subst hjk
    have : base_preimage n ^ j / base_preimage n ^ j = 1 := div_self (pow_ne_zero _ h_orthogonal_nilpotent)
    rw [this]; simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
  · have kernel_nonzero : base_preimage n ^ k / base_preimage n ^ j ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq (pow_ne_zero _ h_orthogonal_nilpotent)] at h
      exact hjk (hω.pow_inj hk hj h).symm
    rw [geom_sum_eq kernel_nonzero]
    have house_pow_le_pow_house : (base_preimage n ^ k / base_preimage n ^ j) ^ n = 1 := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm k, mul_comm j, pow_mul, pow_mul, hω.pow_eq_one,
        one_pow, one_pow, div_one]
    rw [house_pow_le_pow_house]; simp

theorem dft_eval_at_root (φ : ℂ → ℂ) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) :
    dft_sum φ r n (scaled_root_of_unity r n k) = φ (scaled_root_of_unity r n k) := by
  rw [dft_sum, Finset.sum_eq_single k]
  · rw [basis_orthogonality hr hn hk hk, if_pos rfl, mul_one]
  · intro j hj hjk
    rw [basis_orthogonality hr hn (Finset.mem_range.1 hj) hk, if_neg hjk, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 hk) h

theorem basis_norm_bound {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) (j : ℕ) {s : ℂ} {B : ℝ}
    (hB : ∀ m : ℕ, m < n → (‖s‖ / r) ^ m ≤ B) : ‖geometric_sum_divided r n j s‖ ≤ B := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [geometric_sum_divided, norm_mul]
  have h1 : ‖∑ m ∈ Finset.range n, (s / scaled_root_of_unity r n j) ^ m‖ ≤ n * B := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ m ∈ Finset.range n, ‖(s / scaled_root_of_unity r n j) ^ m‖ ≤ B := by
      intro m hm
      rw [norm_pow, norm_div, scaled_root_norm hr hn]; exact hB m (Finset.mem_range.1 hm)
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have h2 : ‖(1 : ℂ) / (n : ℂ)‖ = 1 / (n : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h2]
  calc 1 / (n : ℝ) * ‖∑ m ∈ Finset.range n, (s / scaled_root_of_unity r n j) ^ m‖ ≤ 1 / (n : ℝ) * (n * B) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = B := by field_simp

theorem dft_norm_bound (φ : ℂ → ℂ) {r ε : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {s : ℂ} {B : ℝ}
    (hB : ∀ m : ℕ, m < n → (‖s‖ / r) ^ m ≤ B)
    (extended_node_to_base : ∀ j : ℕ, j < n → ‖φ (scaled_root_of_unity r n j)‖ ≤ ε) : ‖dft_sum φ r n s‖ ≤ n * ε * B := by
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0 hn)
  rw [dft_sum]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ Finset.range n, ‖φ (scaled_root_of_unity r n j) * geometric_sum_divided r n j s‖ ≤ ε * B := by
    intro j hj
    rw [norm_mul]
    exact mul_le_mul (extended_node_to_base j (Finset.mem_range.1 hj)) (basis_norm_bound hr hn j hB)
      (norm_nonneg _) (le_trans (norm_nonneg _) (extended_node_to_base j (Finset.mem_range.1 hj)))
  refine (Finset.sum_le_sum this).trans ?_
  simp [mul_assoc]

end elliptic_torsion_conjecture.weierstrass_period_bounds.dirichlet_kernel_approximation

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.dirichlet_kernel_approximation

open Complex Set Filter Topology Metric

theorem root_factorization {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ^ n - (r : ℂ) ^ n = 0) :
    ∃ i < n, scaled_root_of_unity r n i = z := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have : NeZero n := ⟨hn.ne'⟩
  have h1 : (z / r) ^ n = 1 := by
    rw [div_pow, sub_eq_zero.1 hz, div_self (pow_ne_zero _ hr')]
  obtain ⟨i, hi, hω⟩ := (primitive_root_of_unity_dirichlet_kernel_approximation hn).eq_pow_of_pow_eq_one h1
  refine ⟨i, hi, ?_⟩
  rw [scaled_root_eq, hω]; field_simp

theorem disk_function_bound_instance_dirichlet_kernel_approximation : elliptic_torsion_conjecture.weierstrass_period_bounds.A.disk_function_bound := by
  intro φ M ε r n hn hr norm_inv_two_real_le_one hε hd hM extended_node_to_base s hs
  have root_norm_bound : ∀ j : ℕ, j < n → ‖φ (scaled_root_of_unity r n j)‖ ≤ ε := extended_node_to_base
  have omega1_relation : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr1 : r ≤ 1 := by linarith
  have hrn : r ^ n ≤ r := pow_le_of_le_one hr.le hr1 hn.ne'
  set P : ℂ → ℂ := dft_sum φ r n with hP
  set sf : ℂ → ℂ := fun w => w ^ n - (r : ℂ) ^ n with approximation_bound_transfer
  set g : ℂ → ℂ := fun w => φ w - P w with hg
  have h_divides : Differentiable ℂ P := by
    rw [hP]; unfold dft_sum geometric_sum_divided; fun_prop
  have theorem_aux : Differentiable ℂ sf := by rw [approximation_bound_transfer]; fun_prop
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hfr : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball 0 one_ne_zero
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (hd.mono ball_subset_closedBall).sub h_divides.differentiableOn
  have alg_elem_in_bot_over_alg_closed : ContinuousOn g (closure (ball (0 : ℂ) 1)) := by
    rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]; exact hd.continuousOn.sub h_divides.continuous.continuousOn
  have h_sin_root_implies : ∀ z, sf z = 0 → g z = 0 := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := root_factorization hr hn hz
    simp only [hg, hP, dft_eval_at_root φ hr hn hi, sub_self]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ z ∈ ball (0 : ℂ) 1, sf z = 0 → g z = 0 ∧ deriv sf z ≠ 0 := by
    intro z _ hz
    refine ⟨h_sin_root_implies z hz, ?_⟩
    have homogeneous_poly_deriv_at_zero : HasDerivAt sf ((n : ℂ) * z ^ (n - 1)) z := by
      rw [approximation_bound_transfer]; exact (hasDerivAt_pow n z).sub_const _
    rw [homogeneous_poly_deriv_at_zero.deriv]
    have norm_nonneg_z : z ≠ 0 := by
      rintro rfl
      have : (r : ℂ) ^ n = 0 := by simpa [approximation_bound_transfer, zero_pow hn.ne'] using hz
      exact pow_ne_zero n (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0) this
    exact mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ norm_nonneg_z)
  have h_sphere_subset : ∀ z : ℂ, ‖z‖ = 1 → 1 / 2 ≤ ‖sf z‖ := by
    intro z hz
    have h1 : ‖z ^ n‖ - ‖(r : ℂ) ^ n‖ ≤ ‖sf z‖ := norm_sub_norm_le _ _
    rw [norm_pow, hz, one_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h1
    linarith
  have hout : ∀ z ∈ closure (ball (0 : ℂ) 1), z ∉ ball (0 : ℂ) 1 → sf z ≠ 0 := by
    intro z hz hz'
    rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right, not_lt] at hz'
    have := h_sphere_subset z (le_antisymm hz hz')
    intro h0; rw [h0, norm_zero] at this; linarith
  have h_irred_poly := quotient_diff_cont_on_cl isOpen_ball hgd theorem_aux alg_elem_in_bot_over_alg_closed house_zero_eq_zero_house_function_and_theta_polynomials hout
  set C : ℝ := 2 * (M + n * ε * (1 / r) ^ (n - 1)) with hC
  have norm_pow_bound_2 : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ m : ℕ, m < n → (‖z‖ / r) ^ m ≤ (1 / r) ^ (n - 1) := by
    intro z hz m hm
    have h1r : 1 ≤ 1 / r := by rw [le_div_iff₀ hr]; linarith
    calc (‖z‖ / r) ^ m ≤ (1 / r) ^ m :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hz hr.le) m
      _ ≤ (1 / r) ^ (n - 1) := pow_le_pow_right₀ h1r (by omega)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ z ∈ frontier (ball (0 : ℂ) 1), ‖delta_quadratic_membership g sf z‖ ≤ C := by
    intro z hz
    rw [hfr, mem_sphere, dist_zero_right] at hz
    have hs0 : sf z ≠ 0 := by
      have := h_sphere_subset z hz; intro h0; rw [h0, norm_zero] at this; linarith
    rw [quotient_nonzero_case hs0, norm_div]
    have h_cond : ‖g z‖ ≤ M + n * ε * (1 / r) ^ (n - 1) := by
      have h1 : ‖g z‖ ≤ ‖φ z‖ + ‖P z‖ := norm_sub_le _ _
      have h2 := hM z hz.le
      have h3 : ‖P z‖ ≤ n * ε * (1 / r) ^ (n - 1) :=
        dft_norm_bound φ hr hn (norm_pow_bound_2 z hz.le) root_norm_bound
      linarith
    have log_height_upper_bound_height_bounds_and_monotonicity := h_sphere_subset z hz
    rw [div_le_iff₀ (by linarith), hC]
    nlinarith [norm_nonneg (g z)]
  have s_in_open_unit_ball : s ∈ closure (ball (0 : ℂ) 1) := by
    rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, mem_closedBall, dist_zero_right]; linarith
  have hq := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball h_irred_poly homogeneous_poly_eval_bound_galois_valuation_analytic_structure s_in_open_unit_ball
  have h_divisibility_4 : φ s = P s + sf s * delta_quadratic_membership g sf s := by
    rw [quotient_times_denominator (h_sin_root_implies s)]; simp [hg]
  have hPs : ‖P s‖ ≤ n * ε * 1 := by
    refine dft_norm_bound φ hr hn (fun m _ => ?_) root_norm_bound
    exact pow_le_one₀ (by positivity) (by rw [div_le_one hr]; exact hs)
  have h_norm_bound_26 : ‖sf s‖ ≤ 2 * r ^ n := by
    have h1 : ‖sf s‖ ≤ ‖s ^ n‖ + ‖(r : ℂ) ^ n‖ := norm_sub_le _ _
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h1
    have : ‖s‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) hs n
    linarith
  have v_le_bound_expr : r ^ n * (1 / r) ^ (n - 1) = r := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_comm (r ^ k) r, mul_assoc, ← mul_pow,
      mul_one_div_cancel hr.ne', one_pow, mul_one]
  have H_product_rule : ‖sf s * delta_quadratic_membership g sf s‖ ≤ 2 * r ^ n * C := by
    rw [norm_mul]; exact mul_le_mul h_norm_bound_26 hq (norm_nonneg _) (by positivity)
  have exp_nilpotent_intertiner : 2 * r ^ n * C = 4 * M * r ^ n + 4 * n * ε * r := by
    have : 2 * r ^ n * C = 4 * M * r ^ n + 4 * n * ε * (r ^ n * (1 / r) ^ (n - 1)) := by
      rw [hC]; ring
    rw [this, v_le_bound_expr]
  rw [h_divisibility_4]
  have hfin : (n : ℝ) * ε + (4 * M * r ^ n + 4 * n * ε * r) ≤ 5 * n * ε + 4 * M * r ^ n := by
    have : 4 * (n : ℝ) * ε * r ≤ 4 * n * ε := by
      have h0 : 0 ≤ 4 * (n : ℝ) * ε := by positivity
      nlinarith
    linarith
  calc ‖P s + sf s * delta_quadratic_membership g sf s‖ ≤ ‖P s‖ + ‖sf s * delta_quadratic_membership g sf s‖ := norm_add_le _ _
    _ ≤ n * ε * 1 + 2 * r ^ n * C := add_le_add hPs H_product_rule
    _ ≤ 5 * n * ε + 4 * M * r ^ n := by rw [exp_nilpotent_intertiner, mul_one]; exact hfin

end elliptic_torsion_conjecture.weierstrass_period_bounds.dirichlet_kernel_approximation

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

theorem disk_function_bound_instance_weierstrass_period_bounds : elliptic_torsion_conjecture.weierstrass_period_bounds.A.disk_function_bound := elliptic_torsion_conjecture.weierstrass_period_bounds.dirichlet_kernel_approximation.disk_function_bound_instance_dirichlet_kernel_approximation

end elliptic_torsion_conjecture.weierstrass_period_bounds
