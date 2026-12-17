module
public import Proofs.modular_independence
public import Proofs.power_series_convergence
public import Proofs.upper_half_plane_action
public import Proofs.qparam_nonvanishing
public import Proofs.qparam_eval_bound
public import Proofs.cauchy_coefficient_estimate
public import Proofs.analytic_factor_zeros
public import Proofs.meromorphic_nonzero_countable
public import Proofs.sieve_log_height_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

namespace modular_power_series_analysis

theorem periodic_qparam_countable_preimage {s : Set ℂ} (hs : s.Countable) :
    {τ : ℍ | Function.Periodic.qParam 1 τ ∈ s}.Countable := by
  have hinj : Set.InjOn (fun τ : ℍ ↦ (Function.Periodic.qParam 1 τ, ⌊τ.re⌋)) Set.univ := by
    intro τ _ τ' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h.1
    have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hτ : (τ : ℂ) = τ' + n := by
      refine mul_left_cancel₀ h2 ?_
      simp only [Complex.ofReal_one, div_one] at hn
      rw [hn]
      ring
    have hasFDeriv_re_of_hasDerivAt : τ.re = τ'.re + n := by simpa using congrArg Complex.re hτ
    have quadratic_form_real_part_nonnegativity : n = 0 := by
      have h3 := h.2
      rw [hasFDeriv_re_of_hasDerivAt, Int.floor_add_intCast] at h3
      omega
    ext
    simp [hτ, quadratic_form_real_part_nonnegativity]
  refine ((hs.prod (Set.countable_univ : (Set.univ : Set ℤ).Countable)).preimage_of_injOn
    (hinj.mono (Set.subset_univ _))).mono fun τ hτ ↦ ?_
  exact ⟨hτ, trivial⟩

theorem power_series_has_sum_near_zero {β : ℕ → ℤ} {f : ℂ → ℂ}
    (h : ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (β n : ℂ) * q ^ n) (f q)) :
    power_series_converges_near_zero ((PowerSeries.mk β).map (Int.castRingHom ℂ)) f :=
  hasSum_implies_converges_near_zero (by filter_upwards [h] with q hq; simpa using hq)

theorem algebraic_independence_power_series (local_hyp : sl2z_action_upper_half_plane) (U : Fin 2 → ℂ → ℂ) (b' : Fin 2 → ℕ → ℤ)
    (extension_defect : ∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q))
    (threshold_bound_indexing_construction : ∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), U i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * U i (Function.Periodic.qParam 1 τ))
    (h_pow_le_pow_6 : ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * U 0 q ^ (k : ℕ) * U 1 q ^ (D - k) = 0}.Countable)
    (w : ℍ → ℂ) (u : ℂ → ℂ) (b : ℕ → ℤ) (hu : MeromorphicOn u (Metric.ball 0 1))
    (hw : ∀ τ : ℍ, w τ = u (Function.Periodic.qParam 1 τ))
    (hb : ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b n : ℂ) * q ^ n) (u q))
    (m D : ℕ) (γ : Fin m → SL(2, ℤ))
    (hinj : ¬ {τ : ℍ | Function.Injective fun i ↦ w (γ i • τ)}.Countable)
    (c : Fin m × Fin (D + 1) → ℤ) (hc : c ≠ 0) :
    ∑ x, c x • (PowerSeries.mk b ^ (x.1 : ℕ) * PowerSeries.mk (b' 0) ^ (x.2 : ℕ) *
      PowerSeries.mk (b' 1) ^ (D - x.2)) ≠ 0 := by
  intro house_zero_eq_zero_house_function_and_theta_polynomials
  have compose_group_laws : ∀ i, ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q) :=
    fun i ↦ eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun q hq ↦
      extension_defect i q (mem_ball_zero_iff.mp hq)
  set Φ : ℂ → ℂ := fun q ↦ ∑ x : Fin m × Fin (D + 1),
    (c x : ℂ) * (u q ^ (x.1 : ℕ) * U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2)) with hΦ
  have h_converges_near_zero : power_series_converges_near_zero 0 Φ := by
    have h := power_series_converges_near_zero.finsum_x Finset.univ
      (fun x ↦ c x • ((PowerSeries.mk b).map (Int.castRingHom ℂ) ^ (x.1 : ℕ) *
        (PowerSeries.mk (b' 0)).map (Int.castRingHom ℂ) ^ (x.2 : ℕ) *
          (PowerSeries.mk (b' 1)).map (Int.castRingHom ℂ) ^ (D - x.2)))
      (fun x q ↦ (c x : ℂ) * (u q ^ (x.1 : ℕ) * U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2)))
      fun x _ ↦
      ((((power_series_has_sum_near_zero hb).pow (x.1 : ℕ)).mul
        ((power_series_has_sum_near_zero (compose_group_laws 0)).pow (x.2 : ℕ))).mul
          ((power_series_has_sum_near_zero (compose_group_laws 1)).pow (D - x.2))).weierstrass_condition_smul (c x)
    have h0 := congrArg (PowerSeries.map (Int.castRingHom ℂ)) house_zero_eq_zero_house_function_and_theta_polynomials
    simp only [map_sum, map_zsmul, map_mul, map_pow, map_zero] at h0
    rw [h0] at h
    exact h
  have h_meromorphic_2 : MeromorphicOn Φ (Metric.ball 0 1) := by
    have h_chi_mul : ∀ i, MeromorphicOn (U i) (Metric.ball 0 1) := fun i ↦
      (analytic_on_ball_of_hasSum 1 _ _ (extension_defect i)).meromorphicOn
    intro q hq
    exact MeromorphicAt.fun_sum fun x _ ↦ (MeromorphicAt.const _ q).mul
      ((((hu q hq).pow _).mul ((h_chi_mul 0 q hq).pow _)).mul ((h_chi_mul 1 q hq).pow _))
  have morphism_evaluation_at_points := meromorphic_nonzero_countable Φ h_meromorphic_2
    (h_converges_near_zero.zero_series_converges_to_zero.filter_mono nhdsWithin_le_nhds)
  set P : Fin m → ℍ → ℂ := fun i τ ↦ ∑ k : Fin (D + 1), (c (i, k) : ℂ) *
    U 0 (Function.Periodic.qParam 1 τ) ^ (k : ℕ) * U 1 (Function.Periodic.qParam 1 τ) ^ (D - k)
    with hP
  have h_pi_transform : ∀ i, ∀ (σ : SL(2, ℤ)) (τ : ℍ), P i (σ • τ) =
      ((σ 1 0 : ℤ) * (τ : ℂ) + (σ 1 1 : ℤ)) ^ (12 * D) * P i τ := by
    intro i σ τ
    simp only [hP, threshold_bound_indexing_construction, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k : ℕ) + (D - k) = D := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp k.is_lt)
    have hj : ∀ j : ℂ, j ^ (12 * D) = j ^ (12 * (k : ℕ)) * j ^ (12 * (D - k)) := fun j ↦ by
      rw [← pow_add, ← mul_add, hk]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hj]
    ring
  have hsub : {τ : ℍ | ∑ i, P i τ * w τ ^ (i : ℕ) ≠ 0} ⊆
      {τ : ℍ | Function.Periodic.qParam 1 τ ∈ {q : ℂ | ‖q‖ < 1 ∧ Φ q ≠ 0}} := by
    intro τ hτ
    refine ⟨Function.Periodic.norm_qParam_lt_one zero_lt_one (by simpa using τ.im_pos), ?_⟩
    have heq : ∑ i, P i τ * w τ ^ (i : ℕ) = Φ (Function.Periodic.qParam 1 τ) := by
      simp only [hP, hΦ, hw, Fintype.sum_prod_type, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    exact heq ▸ hτ
  have not_indep_x := local_hyp w m (12 * D) γ P h_pi_transform hinj ((periodic_qparam_countable_preimage morphism_evaluation_at_points).mono hsub)
  obtain ⟨⟨i₀, k₀⟩, hx⟩ := Function.ne_iff.mp hc
  have hc' : (fun k : Fin (D + 1) ↦ (c (i₀, k) : ℂ)) ≠ 0 := fun h ↦
    hx (by simpa using congrFun h k₀)
  refine not_indep_x ((periodic_qparam_countable_preimage (h_pow_le_pow_6 D _ hc')).mono fun τ hτ ↦ ?_)
  exact ⟨Function.Periodic.norm_qParam_lt_one zero_lt_one (by simpa using τ.im_pos), hτ i₀⟩


theorem matrix_action_bottom_row (M : ℕ) (τ : ℍ) :
    (((lower_unipotent_matrix_valuation_height_bounds_5_3 M) 1 0 : ℤ) : ℂ) * (τ : ℂ) + (((lower_unipotent_matrix_valuation_height_bounds_5_3 M) 1 1 : ℤ) : ℂ) =
      (M : ℂ) * τ + 1 := by
  simp [lower_unipotent_matrix_valuation_height_bounds_5_3]

theorem main_logarithmic_inequality (h_s_upper_bound : analytic_coefficient_inequality) (h_intro_var_11 : power_series_integer_combination)
    (local_hyp : sl2z_action_upper_half_plane) (C : ℝ) (U : Fin 2 → ℂ → ℂ) (b' : Fin 2 → ℕ → ℤ)
    (extension_defect : ∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q))
    (threshold_bound_indexing_construction : ∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), U i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * U i (Function.Periodic.qParam 1 τ))
    (h_cubic : ∀ i, ∀ Y : ℝ, 0 < Y → Y ≤ 1 → ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖U i q‖ ≤ C / Y ^ 12)
    (h_pow_le_pow_6 : ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * U 0 q ^ (k : ℕ) * U 1 q ^ (D - k) = 0}.Countable)
    (M : ℕ) (hM : 1 ≤ M) (w : ℍ → ℂ) (u : ℂ → ℂ) (b : ℕ → ℤ)
    (hu : MeromorphicOn u (Metric.ball 0 1))
    (hw : ∀ τ : ℍ, w τ = u (Function.Periodic.qParam 1 τ))
    (hb : ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b n : ℂ) * q ^ n) (u q))
    (hinv : ∀ τ : ℍ, w (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ) = w τ) (m : ℕ) (hm : 1 ≤ m) (γ : Fin m → SL(2, ℤ))
    (hinj : ¬ {τ : ℍ | Function.Injective fun i ↦ w (γ i • τ)}.Countable)
    (B : Polynomial ℂ) (A : ℂ → ℂ) (hB0 : B.eval 0 = 1)
    (hA : AnalyticOnNhd ℂ A (Metric.closedBall 0 (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))))))
    (hAB : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) → B.eval q ≠ 0 →
      A q = B.eval q * u q)
    (Y : ℝ) (log_height_nonneg_3 : 1 / (8 * (M : ℝ) ^ 2) ≤ Y) (h_r_bound_le_qy : Y ≤ 1 / (4 * (M : ℝ) ^ 2))
    (K₀ : ℝ) (hK₀ : 1 ≤ K₀) (hK : ∀ τ : ℍ, τ.im = Y → |(M : ℝ) * τ.re + 1| ≤ M * Y →
      ‖B.eval (Function.Periodic.qParam 1 τ)‖ ≤
        K₀ * ‖B.eval (Function.Periodic.qParam 1 (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ : ℍ))‖)
    (hat_predicate bounded_quadratic_form_condition_main_reduction_assembly : ℝ) (hSA : 1 ≤ hat_predicate) (hSB : 1 ≤ bounded_quadratic_form_condition_main_reduction_assembly)
    (analytic_bound : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) → ‖A q‖ ≤ hat_predicate)
    (hBS : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) → ‖B.eval q‖ ≤ bounded_quadratic_form_condition_main_reduction_assembly)
    (D : ℕ) (hD : 1 ≤ D) :
    2 * π * (((m * (D + 1)) / 2 : ℕ) : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - 2 * Y) ≤
      (log 3 + 2 * log m + 2 * log (hat_predicate ^ m * bounded_quadratic_form_condition_main_reduction_assembly ^ m) + 2 * Y * (m * log K₀)) +
        D * (2 * log (max C 1 / Y ^ 12) + 24 * Y * log (1 / (M * Y))) + 2 * log (D + 1) := by
  set C₁ := max C 1 with hC₁
  have c_one_le : 1 ≤ C₁ := le_max_right _ _
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hM1
  have h_dot_product_pos : 0 < Y := lt_of_lt_of_le (by positivity) log_height_nonneg_3
  have quadratic_bound_2 : 4 * (M : ℝ) ^ 2 * Y ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at h_r_bound_le_qy
    linarith
  have h_valid_pair : Y ≤ 1 / 4 := by nlinarith
  have h_y_upper_bound : Y ≤ 1 := by linarith
  have pos_product : 0 < (M : ℝ) * Y := by positivity
  have m_times_y_le_one : (M : ℝ) * Y ≤ 1 := by nlinarith
  set r₀ := exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) with hr₀
  set r := exp (-2 * π * Y) with hr
  have finrank_pos_4 : 0 < r := exp_pos _
  have h_r_le_r0 : r ≤ r₀ := exp_le_exp.mpr (by nlinarith [pi_pos])
  have h_r0_le_one : r₀ < 1 := by
    have : 0 < 1 / (8 * (M : ℝ) ^ 2) := by positivity
    calc r₀ < exp 0 := exp_lt_exp.mpr (by nlinarith [pi_pos])
      _ = 1 := exp_zero
  have hr1 : r ≤ 1 := h_r_le_r0.trans h_r0_le_one.le
  have h_one_le_half_div : 1 ≤ m * (D + 1) / 2 := (Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith)
  have h_mul_div_le : 2 * (m * (D + 1) / 2) ≤ m * (D + 1) := Nat.mul_div_le _ 2
  have hcard : Fintype.card (Fin m × Fin (D + 1)) = m * (D + 1) := by simp
  obtain ⟨a, ha⟩ : ∃ a : Fin m × Fin (D + 1) → PowerSeries ℤ,
      a = fun x ↦ PowerSeries.mk b ^ (x.1 : ℕ) *
      PowerSeries.mk (b' 0) ^ (x.2 : ℕ) * PowerSeries.mk (b' 1) ^ (D - x.2) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin m × Fin (D + 1) → ℂ → ℂ, f = fun x q ↦ A q ^ (x.1 : ℕ) *
      B.eval q ^ (m - x.1) * U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin m × Fin (D + 1) → ℂ → ℂ, g = fun x q ↦ u q ^ (x.1 : ℕ) *
      U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2) := ⟨_, rfl⟩
  have hfg : ∀ x q, ‖q‖ ≤ r₀ → f x q = B.eval q ^ m * g x q := by
    intro x q hq
    have hi : (x.1 : ℕ) < m := x.1.is_lt
    simp only [hf, hg]
    by_cases h_b_ne_zero : B.eval q = 0
    · rw [h_b_ne_zero, zero_pow (by omega), zero_pow (by omega)]
      simp
    · rw [hAB q hq h_b_ne_zero, mul_pow]
      have house_pow_le_pow_house : B.eval q ^ m = B.eval q ^ (x.1 : ℕ) * B.eval q ^ (m - x.1) := by
        rw [← pow_add, Nat.add_sub_cancel' hi.le]
      rw [house_pow_le_pow_house]
      ring
  have compose_group_laws : ∀ i, ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q) :=
    fun i ↦ eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun q hq ↦
      extension_defect i q (mem_ball_zero_iff.mp hq)
  have series_converges : ∀ x, power_series_converges_near_zero ((a x).map (Int.castRingHom ℂ)) (g x) := fun x ↦ by
    have h := (((power_series_has_sum_near_zero hb).pow (x.1 : ℕ)).mul
      ((power_series_has_sum_near_zero (compose_group_laws 0)).pow (x.2 : ℕ))).mul
        ((power_series_has_sum_near_zero (compose_group_laws 1)).pow (D - x.2))
    simpa only [ha, hg, map_mul, map_pow] using h
  obtain ⟨homogeneous_approximation, b_le_approximation⟩ : ∃ homogeneous_approximation : PowerSeries ℂ, homogeneous_approximation = (B : PowerSeries ℂ) ^ m := ⟨_, rfl⟩
  have const_coeff_one : PowerSeries.constantCoeff homogeneous_approximation = 1 := by
    rw [b_le_approximation, map_pow, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, hB0,
      one_pow]
  have w_closed_ball_nhds : Metric.closedBall (0 : ℂ) r₀ ∈ 𝓝 0 := Metric.closedBall_mem_nhds 0 (exp_pos _)
  have series_converges_2 : ∀ x, power_series_converges_near_zero (homogeneous_approximation * (a x).map (Int.castRingHom ℂ)) (f x) := fun x ↦ by
    rw [b_le_approximation]
    exact (((polynomial_converges_to_eval B).pow m).mul (series_converges x)).congr
      (eventually_of_mem w_closed_ball_nhds fun q hq ↦ (hfg x q (mem_closedBall_zero_iff.mp hq)).symm)
  have hu_det_bound : ∀ i, AnalyticOnNhd ℂ (U i) (Metric.ball 0 1) := fun i ↦
    analytic_on_ball_of_hasSum 1 _ _ (extension_defect i)
  have bound_exists : ∀ x, AnalyticOnNhd ℂ (f x) (Metric.closedBall 0 r) := fun x q hq ↦ by
    have hq' : ‖q‖ ≤ r := mem_closedBall_zero_iff.mp hq
    have h1 : q ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
    have h2 : q ∈ Metric.closedBall (0 : ℂ) r₀ := mem_closedBall_zero_iff.mpr (hq'.trans h_r_le_r0)
    rw [hf]
    exact ((((hA q h2).pow _).mul ((B.differentiable.analyticAt q).pow _)).mul
      ((hu_det_bound 0 q h1).pow _)).mul ((hu_det_bound 1 q h1).pow _)
  set h_product_def := hat_predicate ^ m * bounded_quadratic_form_condition_main_reduction_assembly ^ m * (C₁ / Y ^ 12) ^ D with main_product
  have h_cy_ne_zero : 1 ≤ C₁ / Y ^ 12 :=
    (one_le_div (pow_pos h_dot_product_pos 12)).mpr ((pow_le_one₀ h_dot_product_pos.le h_y_upper_bound).trans c_one_le)
  have h_one_le : 1 ≤ h_product_def :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hSA)
      (one_le_pow₀ hSB)) (one_le_pow₀ h_cy_ne_zero)
  have bilinear_form_action_on_f_i : ∀ x q, ‖q‖ ≤ r → ‖f x q‖ ≤ h_product_def := by
    intro x q hq
    have zero_character_bounded_denominator : ‖q‖ ≤ r₀ := hq.trans h_r_le_r0
    have hU : ∀ i, ‖U i q‖ ≤ C₁ / Y ^ 12 := fun i ↦
      (h_cubic i Y h_dot_product_pos h_y_upper_bound q hq).trans (by gcongr; exact le_max_left _ _)
    have hk : (x.2 : ℕ) + (D - x.2) = D := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp x.2.is_lt)
    have h1 : ‖A q‖ ^ (x.1 : ℕ) ≤ hat_predicate ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) (analytic_bound q zero_character_bounded_denominator) _).trans
        (pow_le_pow_right₀ hSA x.1.is_lt.le)
    have h2 : ‖B.eval q‖ ^ (m - x.1) ≤ bounded_quadratic_form_condition_main_reduction_assembly ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) (hBS q zero_character_bounded_denominator) _).trans
        (pow_le_pow_right₀ hSB (Nat.sub_le _ _))
    have h3 : ‖U 0 q‖ ^ (x.2 : ℕ) ≤ (C₁ / Y ^ 12) ^ (x.2 : ℕ) :=
      pow_le_pow_left₀ (norm_nonneg _) (hU 0) _
    have h4 : ‖U 1 q‖ ^ (D - x.2) ≤ (C₁ / Y ^ 12) ^ (D - x.2) :=
      pow_le_pow_left₀ (norm_nonneg _) (hU 1) _
    calc ‖f x q‖ = ‖A q‖ ^ (x.1 : ℕ) * ‖B.eval q‖ ^ (m - x.1) * ‖U 0 q‖ ^ (x.2 : ℕ) *
          ‖U 1 q‖ ^ (D - x.2) := by simp [hf, norm_pow]
      _ ≤ hat_predicate ^ m * bounded_quadratic_form_condition_main_reduction_assembly ^ m * (C₁ / Y ^ 12) ^ (x.2 : ℕ) * (C₁ / Y ^ 12) ^ (D - x.2) := by
          gcongr
      _ = h_product_def := by rw [main_product, mul_assoc (hat_predicate ^ m * bounded_quadratic_form_condition_main_reduction_assembly ^ m), ← pow_add, hk]
  set e₀ := m * (D + 1) / 2 with he₀
  set S := h_product_def / r ^ e₀ with hS
  have h_exists_2 : r ^ e₀ ≤ 1 := pow_le_one₀ finrank_pos_4.le hr1
  have hS1 : 1 ≤ S := by
    rw [hS, le_div_iff₀ (pow_pos finrank_pos_4 _)]
    nlinarith
  have h_deg : ∀ x, ∀ j < e₀,
      ‖PowerSeries.coeff j (homogeneous_approximation * (a x).map (Int.castRingHom ℂ))‖ ≤ S := by
    intro x j hj
    refine (cauchy_estimate_coefficient_bound r h_product_def finrank_pos_4 (f x) _ (bound_exists x) (bilinear_form_action_on_f_i x)
      (series_converges_2 x).q_expansion_converges j).trans ?_
    exact div_le_div_of_nonneg_left (by linarith) (pow_pos finrank_pos_4 _)
      (pow_le_pow_of_le_one finrank_pos_4.le hr1 hj.le)
  obtain ⟨c, hc0, hcb, h_s_c_ne_zero⟩ := h_intro_var_11 (Fin m × Fin (D + 1)) e₀ S a homogeneous_approximation h_one_le_half_div
    (by rw [hcard]; exact h_mul_div_le) hS1 const_coeff_one h_deg
  have hane : (∑ x, c x • a x) ≠ 0 := by
    rw [ha]
    exact algebraic_independence_power_series local_hyp U b' extension_defect threshold_bound_indexing_construction h_pow_le_pow_6 w u b hu hw hb m D γ hinj c hc0
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun q ↦ ∑ x, (c x : ℂ) * f x q := ⟨_, rfl⟩
  have h_series_converges_near_zero : power_series_converges_near_zero (homogeneous_approximation * (∑ x, c x • a x).map (Int.castRingHom ℂ)) F := by
    have h := power_series_converges_near_zero.finsum_x Finset.univ (fun x ↦ c x • (homogeneous_approximation * (a x).map (Int.castRingHom ℂ)))
      (fun x q ↦ (c x : ℂ) * f x q) fun x _ ↦ (series_converges_2 x).weierstrass_condition_smul (c x)
    have heq : homogeneous_approximation * (∑ x, c x • a x).map (Int.castRingHom ℂ) =
        ∑ x, c x • (homogeneous_approximation * (a x).map (Int.castRingHom ℂ)) := by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [map_zsmul, mul_smul_comm]
    rw [heq, hF]
    exact h
  have h_analytic_nearby : AnalyticOnNhd ℂ F (Metric.closedBall 0 r) := fun q hq ↦ by
    rw [hF]
    exact Finset.analyticAt_fun_sum _ fun x _ ↦ analyticAt_const.mul (bound_exists x q hq)
  obtain ⟨e, G, he, analytic_at_g, h_min_spec, hFG⟩ := factor_out_zeros_analytic r finrank_pos_4 F homogeneous_approximation _ e₀ h_analytic_nearby const_coeff_one
    hane h_s_c_ne_zero h_series_converges_near_zero.q_expansion_converges
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → ℂ, Φ = fun q ↦ ∑ x, (c x : ℂ) * g x q := ⟨_, rfl⟩
  have h_mem_phi : ∀ q, ‖q‖ ≤ r₀ → F q = B.eval q ^ m * Φ q := by
    intro q hq
    simp only [hF, hΦ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hfg x q hq]; ring
  have periodic_phi_eq : ∀ τ : ℍ, Φ (Function.Periodic.qParam 1 (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ : ℍ)) =
      ((M : ℂ) * τ + 1) ^ (12 * D) * Φ (Function.Periodic.qParam 1 τ) := by
    intro τ
    have hu' : u (Function.Periodic.qParam 1 (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ : ℍ)) =
        u (Function.Periodic.qParam 1 τ) := by
      rw [← hw, ← hw]
      exact hinv τ
    have hU' : ∀ i, U i (Function.Periodic.qParam 1 (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ : ℍ)) =
        ((M : ℂ) * τ + 1) ^ 12 * U i (Function.Periodic.qParam 1 τ) := fun i ↦ by
      rw [threshold_bound_indexing_construction i (lower_unipotent_matrix_valuation_height_bounds_5_3 M) τ, matrix_action_bottom_row]
    simp only [hΦ, hg, hu', hU', Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hk : (x.2 : ℕ) + (D - x.2) = D := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp x.2.is_lt)
    have hj : ∀ j : ℂ, j ^ (12 * D) = j ^ (12 * (x.2 : ℕ)) * j ^ (12 * (D - x.2)) := fun j ↦ by
      rw [← pow_add, ← mul_add, hk]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hj]
    ring
  have h_eq_num : ∀ τ : ℍ, τ.im = Y → ‖Function.Periodic.qParam 1 τ‖ ≤ r₀ := fun τ hτ ↦ by
    rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im, hτ, div_one]
    exact h_r_le_r0
  have h_tau_bound_2 : ∀ τ : ℍ, τ.im = Y → |(M : ℝ) * τ.re + 1| ≤ M * Y →
      ‖Function.Periodic.qParam 1 (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ : ℍ)‖ ≤ r₀ := fun τ hτ hx ↦ by
    have hasFDeriv_im_of_hasDerivAt := im_of_smul_lower_bound M hM τ (hτ ▸ hx)
    rw [hτ] at hasFDeriv_im_of_hasDerivAt
    have hle : 1 / (8 * (M : ℝ) ^ 2) ≤ (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ : ℍ).im :=
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)).trans hasFDeriv_im_of_hasDerivAt
    rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im, div_one, hr₀]
    exact exp_le_exp.mpr (by nlinarith [pi_pos])
  set K := K₀ ^ m / ((M : ℝ) * Y) ^ (12 * D) with h_k_def_2
  have hK1 : 1 ≤ K := by
    rw [h_k_def_2, le_div_iff₀ (pow_pos pos_product _), one_mul]
    exact (pow_le_one₀ pos_product.le m_times_y_le_one).trans (one_le_pow₀ hK₀)
  have h_intro_b : ∀ τ : ℍ, τ.im = Y → |(M : ℝ) * τ.re + 1| ≤ M * Y →
      ‖Function.Periodic.qParam 1 τ ^ e * G (Function.Periodic.qParam 1 τ)‖ ≤
        K * ‖Function.Periodic.qParam 1 (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ : ℍ) ^ e *
          G (Function.Periodic.qParam 1 (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ : ℍ))‖ := by
    intro τ hτ hx
    rw [← hFG, ← hFG, h_mem_phi _ (h_eq_num τ hτ), h_mem_phi _ (h_tau_bound_2 τ hτ hx), periodic_phi_eq τ, norm_mul, norm_mul,
      norm_mul, norm_pow, norm_pow, norm_pow]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hK τ hτ hx) m
    have h2 : ((M : ℝ) * Y) ^ (12 * D) ≤ ‖(M : ℂ) * τ + 1‖ ^ (12 * D) :=
      pow_le_pow_left₀ pos_product.le (hτ ▸ M_times_tau_im_le_norm M τ) _
    have hX : 0 < ((M : ℝ) * Y) ^ (12 * D) := pow_pos pos_product _
    calc ‖B.eval (Function.Periodic.qParam 1 τ)‖ ^ m * ‖Φ (Function.Periodic.qParam 1 τ)‖
        ≤ (K₀ * ‖B.eval (Function.Periodic.qParam 1 (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ : ℍ))‖) ^ m *
            ‖Φ (Function.Periodic.qParam 1 τ)‖ := by gcongr
      _ = K * (‖B.eval (Function.Periodic.qParam 1 (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ : ℍ))‖ ^ m *
            (((M : ℝ) * Y) ^ (12 * D) * ‖Φ (Function.Periodic.qParam 1 τ)‖)) := by
          rw [h_k_def_2, mul_pow, div_mul_eq_mul_div, eq_div_iff hX.ne']
          ring
      _ ≤ K * (‖B.eval (Function.Periodic.qParam 1 (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ : ℍ))‖ ^ m *
            (‖(M : ℂ) * τ + 1‖ ^ (12 * D) * ‖Φ (Function.Periodic.qParam 1 τ)‖)) := by
          gcongr
  have h_u_pos : 0 < S := lt_of_lt_of_le one_pos hS1
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < m * (D + 1) := by positivity
  set derivation_frame_existence := ((m : ℝ) * (D + 1)) * (3 * ((m : ℝ) * (D + 1)) * S) * h_product_def with h_finite_dim_field
  have hbound : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖q ^ e * G q‖ ≤ derivation_frame_existence := by
    intro q hq
    rw [← hFG, hF]
    calc ‖∑ x, (c x : ℂ) * f x q‖ ≤ ∑ x, ‖(c x : ℂ) * f x q‖ := norm_sum_le _ _
      _ ≤ ∑ _x : Fin m × Fin (D + 1), 3 * ((m : ℝ) * (D + 1)) * S * h_product_def := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [norm_mul]
        have hcx : ‖(c x : ℂ)‖ ≤ 3 * ((m : ℝ) * (D + 1)) * S := by
          have h := hcb x
          rw [hcard] at h
          simpa [Complex.norm_intCast] using h
        exact mul_le_mul hcx (bilinear_form_action_on_f_i x q hq) (norm_nonneg _) (by positivity)
      _ = derivation_frame_existence := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, h_finite_dim_field]
        push_cast
        ring
  have derivation_frame := h_s_upper_bound M e Y derivation_frame_existence K G hM h_dot_product_pos h_r_bound_le_qy hK1 analytic_at_g h_min_spec hbound h_intro_b
  have commutator_in_r : 0 ≤ 1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y := by
    have h4 : 4 * Y ≤ 1 / (M : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h5 : 2 * Y ^ 2 ≤ 2 * Y * (1 / 4) := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_valid_pair h_dot_product_pos.le) (by norm_num)
    linarith
  have coroot_commutes_with_other_e : (e₀ : ℝ) ≤ e := by exact_mod_cast he
  have hLHS : 2 * π * (e₀ : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y) ≤
      2 * π * (e : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y) := by
    gcongr
  have one_lt_bound : 0 < h_product_def := lt_of_lt_of_le one_pos h_one_le
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hD0 : (0 : ℝ) < D + 1 := by positivity
  have log_le_log_height : log ((m : ℝ) * (D + 1)) = log m + log (D + 1) := Real.log_mul hm0.ne' hD0.ne'
  have h_log_decomposition : log h_product_def = log (hat_predicate ^ m * bounded_quadratic_form_condition_main_reduction_assembly ^ m) + D * log (C₁ / Y ^ 12) := by
    rw [main_product, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h_log_le_2 : log S = log h_product_def + e₀ * (2 * π * Y) := by
    rw [hS, Real.log_div one_lt_bound.ne' (pow_pos finrank_pos_4 _).ne', Real.log_pow, hr, Real.log_exp]
    ring
  have h_log_expansion : log derivation_frame_existence = log 3 + 2 * (log m + log (D + 1)) + 2 * log (hat_predicate ^ m * bounded_quadratic_form_condition_main_reduction_assembly ^ m) +
      2 * (D * log (C₁ / Y ^ 12)) + e₀ * (2 * π * Y) := by
    rw [h_finite_dim_field, Real.log_mul (by positivity) one_lt_bound.ne', Real.log_mul quadratic_form_real_part_nonnegativity.ne' (by positivity),
      Real.log_mul (by positivity) h_u_pos.ne', Real.log_mul (by norm_num) quadratic_form_real_part_nonnegativity.ne', log_le_log_height, h_log_le_2,
      h_log_decomposition]
    ring
  have log_k_nonneg : log K = m * log K₀ + 12 * D * log (1 / (M * Y)) := by
    rw [h_k_def_2, Real.log_div (by positivity) (pow_pos pos_product _).ne', Real.log_pow, Real.log_pow,
      one_div, Real.log_inv]
    push_cast
    ring
  rw [h_log_expansion, log_k_nonneg] at derivation_frame
  linarith

end modular_power_series_analysis

theorem main_theorem_injective_fiber_bound : modular_power_series_analysis := by
  intro h_s_upper_bound h_intro_var_11 hLP h_intro_5 local_hyp
  obtain ⟨C, U, b', extension_defect, threshold_bound_indexing_construction, h_cubic, h_pow_le_pow_6⟩ := hLP
  obtain ⟨C', hC'⟩ := main_sieve_bound_valuation_height_bounds_5 (max C 1)
  refine ⟨C', fun M w hM hw hinv m γ hinj ↦ ?_⟩
  obtain ⟨u, b, hu, hwu, hb⟩ := hw
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have hY : 0 < 1 / (4 * (M : ℝ) ^ 2) := by positivity
    have h_r_bound_le_qy : 1 / (4 * (M : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    have h_defect_bound : (M : ℝ) * (1 / (4 * (M : ℝ) ^ 2)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      nlinarith
    have h1 : 0 ≤ log (max C 1 / (1 / (4 * (M : ℝ) ^ 2)) ^ 12) :=
      Real.log_nonneg ((one_le_div (pow_pos hY 12)).mpr
        ((pow_le_one₀ hY.le h_r_bound_le_qy).trans (le_max_right _ _)))
    have h2 : 0 ≤ log (1 / (M * (1 / (4 * (M : ℝ) ^ 2)))) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr h_defect_bound)
    refine hC' M 0 (1 / (4 * (M : ℝ) ^ 2)) 0 0 hM
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)) le_rfl fun D _ ↦ ?_
    simp only [zero_mul, Nat.zero_div, Nat.cast_zero, mul_zero, zero_add, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg zero_le_two h1) (mul_nonneg (by positivity) h2))
  have hu0 : AnalyticAt ℂ u 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hb
    exact modular_power_series_analysis.analytic_on_ball_of_hasSum ε _ u (fun q hq ↦ hball (by simpa using hq)) 0
      (Metric.mem_ball_self hε)
  have h_r0_le_one : exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) < 1 := by
    have : 0 < 1 / (8 * (M : ℝ) ^ 2) := by positivity
    calc _ < exp 0 := exp_lt_exp.mpr (by nlinarith [pi_pos])
      _ = 1 := exp_zero
  obtain ⟨B, A, hB0, hA, hAB⟩ := h_intro_5 u (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))) hu hu0 h_r0_le_one
  obtain ⟨Y, log_height_nonneg_3, h_r_bound_le_qy, h_y_b⟩ := exists_horizontally_nonvanishing_strip M hM B hB0
  have h_dot_product_pos : 0 < Y := lt_of_lt_of_le (by positivity) log_height_nonneg_3
  obtain ⟨K₀, hK₀, hK⟩ := qparam_eval_bound M hM Y h_dot_product_pos B
    fun τ hτ ↦ (h_y_b τ hτ).2
  obtain ⟨hat_predicate, hSA⟩ :=
    (isCompact_closedBall (0 : ℂ) _).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨bounded_quadratic_form_condition_main_reduction_assembly, hSB⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall (0 : ℂ) (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))))
    B.differentiable.continuous.continuousOn
  refine hC' M m Y (log 3 + 2 * log m + 2 * log (max hat_predicate 1 ^ m * max bounded_quadratic_form_condition_main_reduction_assembly 1 ^ m) +
    2 * Y * (m * log K₀)) 2 hM log_height_nonneg_3 h_r_bound_le_qy fun D hD ↦ ?_
  exact modular_power_series_analysis.main_logarithmic_inequality h_s_upper_bound h_intro_var_11 local_hyp C U b' extension_defect threshold_bound_indexing_construction h_cubic h_pow_le_pow_6 M hM w u b hu hwu hb
    hinv m hm γ hinj B A hB0 hA hAB Y log_height_nonneg_3 h_r_bound_le_qy K₀ hK₀ hK (max hat_predicate 1) (max bounded_quadratic_form_condition_main_reduction_assembly 1)
    (le_max_right _ _) (le_max_right _ _)
    (fun q hq ↦ (hSA q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _))
    (fun q hq ↦ (hSB q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _)) D hD

end valuation_height_bounds_4
