import Mathlib

open Metric Set Filter Topology Complex Real

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.analytic_factorization_2.holomorphic_annulus_estimates


private lemma norm_bound_via_weighted_sum_holomorphic_annulus_estimates {k : ℕ} {x : Fin k → ℂ} {ρ C : ℝ} (hρ : 0 < ρ) (n : ℕ)
    (h : ∑ i, ‖x i‖ ^ 2 * ρ ^ (2 * n) ≤ C) : ‖x‖ ≤ √C * ρ⁻¹ ^ n := by
  have rho_pow_pos : 0 < ρ ^ n := pow_pos hρ n
  have hC : 0 ≤ √C * ρ⁻¹ ^ n := by positivity
  refine (pi_norm_le_iff_of_nonneg hC).2 fun i => ?_
  have hi : ‖x i‖ ^ 2 * ρ ^ (2 * n) ≤ C :=
    le_trans (Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2 * ρ ^ (2 * n))
      (fun _ _ => by positivity) (Finset.mem_univ i)) h
  have h2 : ‖x i‖ * ρ ^ n ≤ √C := by
    apply Real.le_sqrt_of_sq_le
    calc (‖x i‖ * ρ ^ n) ^ 2 = ‖x i‖ ^ 2 * ρ ^ (2 * n) := by ring
      _ ≤ C := hi
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ rho_pow_pos]
  exact h2

private lemma partial_sum_series_norm_bound {k : ℕ} {b : ℕ → Fin k → ℂ} {a : ℕ → Fin k → ℂ} {β : ℕ → ℝ}
    {σ : ℝ} (hσ : 0 ≤ σ) (N : ℕ) (corollary_Q : ∀ n, N < n → b n = 0) (hb : ∀ n, ‖b n‖ ≤ β n)
    (ha : ∀ n, ‖a n‖ ≤ β n) (hs : Summable fun n => σ ^ n * (2 * β n)) {z : ℂ} (hz : ‖z‖ ≤ σ) :
    ‖∑ n ∈ Finset.range (N + 1), z ^ n • b n - ∑' n, z ^ n • a n‖ ≤
      ∑' n, σ ^ n * ‖b n - a n‖ := by
  have hle : ∀ n, ‖z ^ n • (b n - a n)‖ ≤ σ ^ n * ‖b n - a n‖ := fun n => by
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz n) (norm_nonneg _)
  have hdom : ∀ n, σ ^ n * ‖b n - a n‖ ≤ σ ^ n * (2 * β n) := fun n =>
    mul_le_mul_of_nonneg_left (by
      calc ‖b n - a n‖ ≤ ‖b n‖ + ‖a n‖ := norm_sub_le _ _
        _ ≤ 2 * β n := by linarith [hb n, ha n]) (pow_nonneg hσ n)
  have hs1 : Summable fun n => σ ^ n * ‖b n - a n‖ :=
    Summable.of_nonneg_of_le (fun n => by positivity) hdom hs
  have pfaffian_as_determinant_of_submatrix : Summable fun n => ‖z ^ n • (b n - a n)‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle hs1
  have hsa : Summable fun n => z ^ n • a n := by
    refine Summable.of_norm_bounded (g := fun n => σ ^ n * (2 * β n)) hs fun n => ?_
    rw [norm_smul, norm_pow]
    have hβ : 0 ≤ β n := (norm_nonneg _).trans (ha n)
    calc ‖z‖ ^ n * ‖a n‖ ≤ σ ^ n * β n :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz n) (ha n) (norm_nonneg _)
            (pow_nonneg hσ n)
      _ ≤ σ ^ n * (2 * β n) := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hσ n)
  have hfin : ∑ n ∈ Finset.range (N + 1), z ^ n • b n = ∑' n, z ^ n • b n := by
    rw [tsum_eq_sum]
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [corollary_Q n (by omega), smul_zero]
  have quadratic_form_bound_by_rank : Summable fun n => z ^ n • b n := by
    refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn => ?_
    rw [Finset.mem_range, not_lt] at hn
    rw [corollary_Q n (by omega), smul_zero]
  rw [hfin, ← quadratic_form_bound_by_rank.tsum_sub hsa]
  simp_rw [← smul_sub]
  exact (norm_tsum_le_tsum_norm pfaffian_as_determinant_of_submatrix).trans (pfaffian_as_determinant_of_submatrix.tsum_le_tsum hle hs1)

private lemma annulus_is_open_cauchy_integral_extension (r R : ℝ) : IsOpen {z : ℂ | max r 0 < ‖z‖ ∧ ‖z‖ < R} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private lemma matrix_vector_product_differentiable {k : ℕ} {G : ℂ → Fin k → Fin k → ℂ} {p : ℂ → Fin k → ℂ}
    {U : Set ℂ} (hG : DifferentiableOn ℂ G U) (hp : DifferentiableOn ℂ p U) (c : ℂ) :
    DifferentiableOn ℂ (fun z => fun i => c * ∑ j, G z i j * p z j) U := by
  refine differentiableOn_pi.2 fun i => ?_
  refine DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun j _ => ?_) c
  exact (differentiableOn_pi.1 (differentiableOn_pi.1 hG i) j).mul (differentiableOn_pi.1 hp j)

private lemma scaled_matrix_product_differentiable {k : ℕ} {G : ℂ → Fin k → Fin k → ℂ} {p : ℂ → Fin k → ℂ}
    {r R : ℝ} (hG : DifferentiableOn ℂ G {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R})
    (hp : DifferentiableOn ℂ p {z : ℂ | max r 0 < ‖z‖ ∧ ‖z‖ < R}) (c : ℂ) (m : ℕ) :
    DifferentiableOn ℂ (fun z => (z ^ (m + 1))⁻¹ • fun i => c * ∑ j, G z i j * p z j)
      {z : ℂ | max r 0 < ‖z‖ ∧ ‖z‖ < R} := by
  have hsub : {z : ℂ | max r 0 < ‖z‖ ∧ ‖z‖ < R} ⊆ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} :=
    fun z hz => ⟨(le_max_left r 0).trans_lt hz.1, hz.2⟩
  refine DifferentiableOn.smul (𝕜' := ℂ) ?_ (matrix_vector_product_differentiable (hG.mono hsub) hp c)
  refine ((differentiable_pow (m + 1)).differentiableOn).inv fun z hz => ?_
  exact pow_ne_zero _ (norm_pos_iff.1 ((le_max_right r 0).trans_lt hz.1))

private lemma contour_integral_radius_invariance_holomorphic_annulus_estimates {k : ℕ} {G : ℂ → Fin k → Fin k → ℂ} {p : ℂ → Fin k → ℂ}
    {r R ρ : ℝ} (hr : r < 1) (h_rho_ge_one : 1 ≤ ρ) (h_rho_bound_3 : ρ < R)
    (hG : DifferentiableOn ℂ G {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R})
    (hp : DifferentiableOn ℂ p {z : ℂ | max r 0 < ‖z‖ ∧ ‖z‖ < R}) (c : ℂ) (m : ℕ) :
    (∮ z in C(0, ρ), (z ^ (m + 1))⁻¹ • fun i => c * ∑ j, G z i j * p z j) =
      ∮ z in C(0, 1), (z ^ (m + 1))⁻¹ • fun i => c * ∑ j, G z i j * p z j := by
  have hF := scaled_matrix_product_differentiable hG hp c m
  have hmax : max r 0 < 1 := max_lt hr one_pos
  refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable one_pos h_rho_ge_one
    countable_empty (hF.continuousOn.mono fun z hz => ?_) fun z hz => ?_
  · rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hz
    exact ⟨hmax.trans_le hz.2, hz.1.trans_lt h_rho_bound_3⟩
  · rw [sdiff_empty, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hz
    exact hF.differentiableAt ((annulus_is_open_cauchy_integral_extension r R).mem_nhds ⟨hmax.trans hz.2, hz.1.trans h_rho_bound_3⟩)

private lemma unit_circle_integral_of_constant {k : ℕ} (m : ℕ) (e : Fin k → ℂ) :
    (∮ z in C(0, 1), (z ^ (m + 1))⁻¹ • e) = if m = 0 then (2 * π * I) • e else 0 := by
  rw [circleIntegral.integral_smul_const]
  rcases m with _ | m
  · have h := circleIntegral.integral_sub_inv_of_mem_ball (c := (0 : ℂ)) (w := 0) (R := 1)
      (by simp)
    simp only [sub_zero] at h
    simp [h]
  · have h := circleIntegral.integral_sub_zpow_of_ne (n := -((m + 2 : ℕ) : ℤ)) (by omega) 0 0 1
    simp only [sub_zero, zpow_neg, zpow_natCast] at h
    simp [h]

private lemma scaled_matrix_product_continuous {k : ℕ} {G : ℂ → Fin k → Fin k → ℂ} {p : ℂ → Fin k → ℂ}
    {S : Set ℂ} (hG : ContinuousOn G S) (hp : ContinuousOn p S) (h0 : (0 : ℂ) ∉ S) (c : ℂ)
    (m : ℕ) : ContinuousOn (fun z => (z ^ (m + 1))⁻¹ • fun i => c * ∑ j, G z i j * p z j) S := by
  refine ContinuousOn.smul ((continuous_pow (m + 1)).continuousOn.inv₀ fun z hz => ?_) ?_
  · exact pow_ne_zero _ fun h => h0 (h ▸ hz)
  refine continuousOn_pi.2 fun i => ContinuousOn.mul continuousOn_const ?_
  refine continuousOn_finsetSum _ fun j _ => ?_
  exact (continuousOn_pi.1 (continuousOn_pi.1 hG i) j).mul (continuousOn_pi.1 hp j)

private lemma matrix_vector_norm_bound_holomorphic_annulus_estimates {k : ℕ} {A : Fin k → Fin k → ℂ} {M : ℝ} (hA : ‖A‖ ≤ M) (c : ℂ)
    (w : Fin k → ℂ) : ‖fun i => c * ∑ j, A i j * w j‖ ≤ ‖c‖ * (k * M) * ‖w‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hA
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
  calc ‖∑ j, A i j * w j‖ ≤ ∑ j, ‖A i j * w j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin k, M * ‖w‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)).trans hA)
          (norm_le_pi_norm w j) (norm_nonneg _) hM
    _ = k * M * ‖w‖ := by simp [mul_assoc]

private lemma contour_integral_limit_continuous_convergence {k : ℕ} {G : ℂ → Fin k → Fin k → ℂ} {P : ℕ → ℂ → Fin k → ℂ}
    {v : ℂ → Fin k → ℂ} {δ : ℕ → ℝ} (hG : ContinuousOn G (sphere 0 1))
    (hP : ∀ j, ContinuousOn (P j) (sphere 0 1)) (boolean_component_weight : ContinuousOn v (sphere 0 1))
    (hδ : Tendsto δ atTop (𝓝 0)) (h_matrix_identity : ∀ j, ∀ z ∈ sphere (0 : ℂ) 1, ‖P j z - v z‖ ≤ δ j)
    (c : ℂ) (m : ℕ) :
    Tendsto (fun j => ∮ z in C(0, 1), (z ^ (m + 1))⁻¹ • fun i => c * ∑ l, G z i l * P j z l)
      atTop (𝓝 (∮ z in C(0, 1), (z ^ (m + 1))⁻¹ • fun i => c * ∑ l, G z i l * v z l)) := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hG
  have h0 : (0 : ℂ) ∉ sphere (0 : ℂ) 1 := by simp
  have hF := scaled_matrix_product_continuous hG boolean_component_weight h0 c m
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_)
    (by simpa using (hδ.const_mul (‖c‖ * (k * M))).const_mul (2 * π * 1))
  have h_scaled_product_cont := scaled_matrix_product_continuous hG (hP j) h0 c m
  have hsub := circleIntegral.integral_sub (h_scaled_product_cont.circleIntegrable zero_le_one)
    (hF.circleIntegrable zero_le_one)
  rw [← hsub]
  refine (circleIntegral.norm_integral_le_of_norm_le_const (E := Fin k → ℂ)
    (C := ‖c‖ * (k * M) * δ j) zero_le_one fun z hz => ?_).trans (le_of_eq (by ring))
  have coordinate_satisfies_H : ‖z‖ = 1 := by simpa using hz
  rw [← smul_sub, norm_smul, norm_inv, norm_pow, coordinate_satisfies_H, one_pow, inv_one, one_mul]
  have heq : ((fun i => c * ∑ l, G z i l * P j z l) - fun i => c * ∑ l, G z i l * v z l) =
      fun i => c * ∑ l, G z i l * (P j z - v z) l := by
    ext i
    simp [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [heq]
  refine (matrix_vector_norm_bound_holomorphic_annulus_estimates (hM z hz) c _).trans ?_
  have omega1_relation : 0 ≤ M := (norm_nonneg _).trans (hM z hz)
  exact mul_le_mul_of_nonneg_left (h_matrix_identity j z hz) (by positivity)

theorem cone_covering_from_tower {k : ℕ} {G : ℂ → Fin k → Fin k → ℂ} {r R c ρ C : ℝ} (hr : r < 1) (h_rho_ge_one : 1 < ρ)
    (h_rho_bound_3 : ρ < R) (hG : DifferentiableOn ℂ G {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R}) (e : Fin k → ℂ)
    (a : ℕ → ℕ → Fin k → ℂ)
    (hbound : ∀ N, ∑ n ∈ Finset.range (N + 1), ∑ i, ‖a N n i‖ ^ 2 * ρ ^ (2 * n) ≤ C)
    (heq : ∀ N, ∀ m ≤ N, (∮ z in C(0, ρ), (z ^ (m + 1))⁻¹ •
        (fun i => (c : ℂ) * ∑ j, G z i j * ∑ n ∈ Finset.range (N + 1), z ^ n * a N n j)) =
          if m = 0 then (2 * π * I) • e else 0) :
    ∃ R₁ : ℝ, 1 < R₁ ∧ ∃ v : ℂ → Fin k → ℂ, DifferentiableOn ℂ v (ball 0 R₁) ∧
      ∀ m : ℕ, (∮ z in C(0, 1), (z ^ (m + 1))⁻¹ • (fun i => (c : ℂ) * ∑ j, G z i j * v z j - e i)) = 0 := by
  classical
  have h_delta_bound_3 : 0 < ρ := by linarith
  set C' := max C 0 with hC'
  set β : ℕ → ℝ := fun n => √C' * ρ⁻¹ ^ n with hβ
  set b : ℕ → ℕ → Fin k → ℂ := fun N n => if n ≤ N then a N n else 0 with b_def_3
  have corollary_Q : ∀ N n, N < n → b N n = 0 := fun N n h => by simp [b, not_le.2 h]
  have hb : ∀ N n, ‖b N n‖ ≤ β n := by
    intro N n
    by_cases hn : n ≤ N
    · simp only [b, hn, ↓reduceIte]
      refine norm_bound_via_weighted_sum_holomorphic_annulus_estimates h_delta_bound_3 n (le_trans ?_ ((hbound N).trans (le_max_left C 0)))
      exact Finset.single_le_sum (f := fun n => ∑ i, ‖a N n i‖ ^ 2 * ρ ^ (2 * n))
        (fun _ _ => by positivity) (Finset.mem_range.2 (by omega))
    · simp only [b, hn, ↓reduceIte, norm_zero, β]
      positivity
  set K : Set (ℕ → Fin k → ℂ) := Set.pi univ fun n => closedBall 0 (β n) with h_k_def_2
  have hK : IsCompact K := isCompact_univ_pi fun n => isCompact_closedBall _ _
  have hmem : ∀ N, b N ∈ K := fun N n _ => mem_closedBall_zero_iff.2 (hb N n)
  obtain ⟨a₀, haK, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have ha : ∀ n, ‖a₀ n‖ ≤ β n := fun n => mem_closedBall_zero_iff.1 (haK n (mem_univ n))
  have h_deg : ∀ n, Tendsto (fun j => b (φ j) n) atTop (𝓝 (a₀ n)) :=
    fun n => tendsto_pi_nhds.1 hlim n
  set σ := (1 + ρ) / 2 with sigma_def
  have hσ1 : 1 < σ := by rw [sigma_def]; linarith
  have sigma_lt_rho : σ < ρ := by rw [sigma_def]; linarith
  have h_sigma_exists_2 : 0 ≤ σ := by linarith
  have hs : Summable fun n => σ ^ n * (2 * β n) := by
    have hq : σ * ρ⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one h_delta_bound_3]; exact sigma_lt_rho
    have h := (summable_geometric_of_lt_one (by positivity) hq).mul_left (2 * √C')
    refine h.congr fun n => ?_
    simp only [β, mul_pow]
    ring
  set P : ℕ → ℂ → Fin k → ℂ := fun N z => ∑ n ∈ Finset.range (N + 1), z ^ n • b N n with h_p_def_2
  set v : ℂ → Fin k → ℂ := fun z => ∑' n, z ^ n • a₀ n with v_def_x
  set δ : ℕ → ℝ := fun N => ∑' n, σ ^ n * ‖b N n - a₀ n‖ with h_det_eq_5
  have h_matrix_identity : ∀ N z, ‖z‖ ≤ σ → ‖P N z - v z‖ ≤ δ N :=
    fun N z hz => partial_sum_series_norm_bound h_sigma_exists_2 N (corollary_Q N) (hb N) ha hs hz
  have hδ : Tendsto (fun j => δ (φ j)) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun j n => σ ^ n * ‖b (φ j) n - a₀ n‖) (g := fun _ => (0 : ℝ)) hs
      (fun n => by
        have h1 : Tendsto (fun j => ‖b (φ j) n - a₀ n‖) atTop (𝓝 0) := by
          simpa using ((h_deg n).sub_const (a₀ n)).norm
        simpa using h1.const_mul (σ ^ n))
      (Eventually.of_forall fun j n => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (by linarith [hb (φ j) n, ha n])) (pow_nonneg h_sigma_exists_2 n))
    simpa using h
  have h_divides : ∀ N, Differentiable ℂ (P N) := fun N =>
    Differentiable.fun_sum fun n _ => (differentiable_pow n).smul_const (b N n)
  have hunif : TendstoUniformlyOn (fun j => P (φ j)) v atTop (ball 0 σ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hδ.eventually (gt_mem_nhds hε)] with j hj z hz
    rw [dist_comm, dist_eq_norm]
    exact (h_matrix_identity _ z (mem_ball_zero_iff.1 hz).le).trans_lt hj
  have boolean_component_weight : DifferentiableOn ℂ v (ball 0 σ) :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun j => (h_divides _).differentiableOn) isOpen_ball
  refine ⟨σ, hσ1, v, boolean_component_weight, fun m => ?_⟩
  have hPa : ∀ N z j, P N z j = ∑ n ∈ Finset.range (N + 1), z ^ n * a N n j := by
    intro N z j
    simp only [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp [b, Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)]
  have coefficients_realizable_as_mvpolynomials : ∀ N, m ≤ N → (∮ z in C(0, 1), (z ^ (m + 1))⁻¹ •
      fun i => (c : ℂ) * ∑ j, G z i j * P N z j) = if m = 0 then (2 * π * I) • e else 0 := by
    intro N hN
    rw [← contour_integral_radius_invariance_holomorphic_annulus_estimates hr h_rho_ge_one.le h_rho_bound_3 hG (h_divides N).differentiableOn (c : ℂ) m,
      ← heq N m hN]
    simp only [hPa]
  have h_sphere_subset : sphere (0 : ℂ) 1 ⊆ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by linarith, by linarith⟩
  have sphere_subset_ball_2 : sphere (0 : ℂ) 1 ⊆ ball 0 σ := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_ball_zero_iff]
    linarith
  have h_continuous_on_5 : ContinuousOn G (sphere 0 1) := hG.continuousOn.mono h_sphere_subset
  have hvc : ContinuousOn v (sphere 0 1) := boolean_component_weight.continuousOn.mono sphere_subset_ball_2
  have h_contour_integral_limit := contour_integral_limit_continuous_convergence (P := fun j => P (φ j)) (v := v)
    (δ := fun j => δ (φ j)) h_continuous_on_5 (fun j => (h_divides _).continuous.continuousOn) hvc hδ
    (fun j z hz => h_matrix_identity _ z (by rw [mem_sphere_zero_iff_norm] at hz; linarith)) (c : ℂ) m
  have hF : (∮ z in C(0, 1), (z ^ (m + 1))⁻¹ • fun i => (c : ℂ) * ∑ l, G z i l * v z l) =
      if m = 0 then (2 * π * I) • e else 0 := by
    refine tendsto_nhds_unique h_contour_integral_limit (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop m] with j hj
    exact (coefficients_realizable_as_mvpolynomials (φ j) (hj.trans (hφ.id_le j))).symm
  have h0 : (0 : ℂ) ∉ sphere (0 : ℂ) 1 := by simp
  have hi1 := (scaled_matrix_product_continuous h_continuous_on_5 hvc h0 (c : ℂ) m).circleIntegrable zero_le_one
  have hinv : ContinuousOn (fun z : ℂ => (z ^ (m + 1))⁻¹) (sphere 0 1) :=
    (continuous_pow (m + 1)).continuousOn.inv₀ fun z hz =>
      pow_ne_zero _ (ne_of_mem_sphere hz one_ne_zero)
  have norm_inv_two_i_complex_le_one : CircleIntegrable (fun z : ℂ => (z ^ (m + 1))⁻¹ • e) 0 1 :=
    (hinv.smul (continuousOn_const (c := e))).circleIntegrable zero_le_one
  have hsplit : (fun z : ℂ => (z ^ (m + 1))⁻¹ • fun i => (c : ℂ) * ∑ j, G z i j * v z j - e i) =
      fun z => ((z ^ (m + 1))⁻¹ • fun i => (c : ℂ) * ∑ j, G z i j * v z j) -
        (z ^ (m + 1))⁻¹ • e := funext fun z => by rw [← smul_sub]; rfl
  rw [hsplit, circleIntegral.integral_sub hi1 norm_inv_two_i_complex_le_one, hF, unit_circle_integral_of_constant]
  exact sub_self _

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.analytic_factorization_2.holomorphic_annulus_estimates
