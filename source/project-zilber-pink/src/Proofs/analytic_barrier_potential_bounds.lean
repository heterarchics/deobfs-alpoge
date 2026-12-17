import Mathlib
import Proofs.analytic_matrix_cocycle
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

private def locally_representable_by_analytic_max (S : Finset ℂ) (ψ : ℂ → ℝ) : Prop :=
  ∀ t0, t0 ∉ S → ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
    (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ real_laplacian_complex f t ∧ f t ≤ ψ t) ∧
    ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = ψ t

private def log_barrier_function (S : Finset ℂ) (c z : ℂ) : ℝ :=
  ∑ a ∈ S, Real.log ‖z - a‖ - ((S.card : ℝ) + 1) * Real.log ‖z - c‖ + (‖z - c‖ ^ 2)⁻¹

private lemma locally_representable_implies_continuous {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : locally_representable_by_analytic_max S ψ) {t0 : ℂ} (height_of_finite_family_nonneg : t0 ∉ S) : ContinuousAt ψ t0 := by
  obtain ⟨r, hr, 𝓕, hfin, hbound, h_extra_17⟩ := hloc t0 height_of_finite_family_nonneg
  obtain ⟨f_i_nonzero, rational_in_zmultiples_implies_zero, -⟩ := h_extra_17 t0 (mem_ball_self hr)
  have kernel_nonzero : hfin.toFinset.Nonempty := ⟨f_i_nonzero, hfin.mem_toFinset.2 rational_in_zmultiples_implies_zero⟩
  have heq : (fun t => hfin.toFinset.sup' kernel_nonzero fun f => f t) =ᶠ[𝓝 t0] ψ := by
    filter_upwards [ball_mem_nhds t0 hr] with t ht
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun f hf => (hbound f (hfin.mem_toFinset.1 hf) t ht).2.2
    · obtain ⟨f, hf, hft⟩ := h_extra_17 t ht
      rw [← hft]
      exact Finset.le_sup' (fun g : ℂ → ℝ => g t) (hfin.mem_toFinset.2 hf)
  refine ContinuousAt.congr ?_ heq
  exact ContinuousAt.finset_sup'_apply kernel_nonzero fun f hf =>
    (hbound f (hfin.mem_toFinset.1 hf) t0 (mem_ball_self hr)).1.continuousAt

private lemma no_local_max_with_perturbation (h_transfer : zero_bound_transfer) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : locally_representable_by_analytic_max S ψ) {G : ℂ → ℝ} {z : ℂ} (hz : z ∉ S) (hG : AnalyticAt ℝ G z)
    (hessian_zero : 0 < real_laplacian_complex G z) {ε : ℝ} (hε : 0 < ε) : ¬ IsLocalMax (fun w => ψ w + ε * G w) z := by
  intro h_intro_40
  obtain ⟨r, hr, 𝓕, -, hbound, h_extra_17⟩ := hloc z hz
  obtain ⟨f, hf, hfz⟩ := h_extra_17 z (mem_ball_self hr)
  obtain ⟨bound_exists, hz_in_ball, -⟩ := hbound f hf z (mem_ball_self hr)
  have is_local_max : IsLocalMax (fun w => f w + ε * G w) z := by
    filter_upwards [h_intro_40, ball_mem_nhds z hr] with w hw hwb
    have hfw := (hbound f hf w hwb).2.2
    have hw' : ψ w + ε * G w ≤ ψ z + ε * G z := hw
    show f w + ε * G w ≤ f z + ε * G z
    rw [hfz]
    linarith
  have hsum : AnalyticAt ℝ (fun w => f w + ε * G w) z := bound_exists.add (analyticAt_const.mul hG)
  have hneg := h_transfer.1 (fun w => f w + ε * G w) z hsum is_local_max
  rw [h_transfer.2.1 f G ε z bound_exists hG] at hneg
  nlinarith [mul_pos hε hessian_zero]

private lemma log_barrier_analytic_and_positive (h_transfer : zero_bound_transfer) {S : Finset ℂ} {c z : ℂ} (h_witness_4 : z ∉ S)
    (coeff_complex_height_bound : z ≠ c) : AnalyticAt ℝ (log_barrier_function S c) z ∧ 0 < real_laplacian_complex (log_barrier_function S c) z := by
  obtain ⟨-, h_linear_map, nonvanishing_log_representation⟩ := h_transfer
  have hsum : ∀ T : Finset ℂ, z ∉ T →
      AnalyticAt ℝ (fun w => ∑ a ∈ T, Real.log ‖w - a‖) z ∧
        real_laplacian_complex (fun w => ∑ a ∈ T, Real.log ‖w - a‖) z = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact ⟨analyticAt_const, by simp [real_laplacian_complex]⟩
    | insert a T ha ih =>
      intro hz
      have hza : z ≠ a := fun h => hz (h ▸ Finset.mem_insert_self _ _)
      have hypothesis_z : z ∉ T := fun h => hz (Finset.mem_insert_of_mem h)
      obtain ⟨hT, h_ih_result_4⟩ := ih hypothesis_z
      obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer, -, -⟩ := nonvanishing_log_representation a z hza
      have h_sum_elim_eq : (fun w => ∑ b ∈ insert a T, Real.log ‖w - b‖) =
          fun w => Real.log ‖w - a‖ + 1 * ∑ b ∈ T, Real.log ‖w - b‖ := by
        funext w
        rw [Finset.sum_insert ha, one_mul]
      rw [h_sum_elim_eq]
      refine ⟨imaginary_part_inequality.add (analyticAt_const.mul hT), ?_⟩
      rw [h_linear_map _ _ _ _ imaginary_part_inequality hT, main_implication_one_holds_number_theoretic_transfer, h_ih_result_4]
      ring
  obtain ⟨hS1, hS2⟩ := hsum S h_witness_4
  obtain ⟨hc1, norm_inv_two_complex_le_one, hi1, norm_inv_two_i_complex_le_one⟩ := nonvanishing_log_representation c z coeff_complex_height_bound
  have hmid : AnalyticAt ℝ (fun w => ∑ a ∈ S, Real.log ‖w - a‖ +
      (-((S.card : ℝ) + 1)) * Real.log ‖w - c‖) z := hS1.add (analyticAt_const.mul hc1)
  have h_sum_elim_eq : log_barrier_function S c = fun w => (∑ a ∈ S, Real.log ‖w - a‖ +
      (-((S.card : ℝ) + 1)) * Real.log ‖w - c‖) + 1 * (‖w - c‖ ^ 2)⁻¹ := by
    funext w
    simp only [log_barrier_function]
    ring
  rw [h_sum_elim_eq]
  refine ⟨hmid.add (analyticAt_const.mul hi1), ?_⟩
  rw [h_linear_map _ _ _ _ hmid hi1, h_linear_map _ _ _ _ hS1 hc1, hS2, norm_inv_two_complex_le_one]
  linarith

private lemma barrier_bounded_near_poles {S : Finset ℂ} {ψ : ℂ → ℝ} {c : ℂ} (hc : c ∉ S)
    (degree_bound_eq_2 : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) {a : ℂ} (ha : a ∈ S) : ∀ᶠ z in 𝓝[≠] a, ψ z + ε * log_barrier_function S c z < M := by
  classical
  set H : ℂ → ℝ := fun z => ∑ b ∈ S.erase a, Real.log ‖z - b‖ -
    ((S.card : ℝ) + 1) * Real.log ‖z - c‖ + (‖z - c‖ ^ 2)⁻¹ with hH
  have hsplit : ∀ z, log_barrier_function S c z = Real.log ‖z - a‖ + H z := by
    intro z
    simp only [log_barrier_function, hH, ← Finset.add_sum_erase S (fun b => Real.log ‖z - b‖) ha]
    ring
  have hac : a ≠ c := fun h => hc (h ▸ ha)
  have hnorm : ∀ b : ℂ, ContinuousAt (fun z : ℂ => ‖z - b‖) a := fun b =>
    (continuous_id.sub continuous_const).norm.continuousAt
  have hsum : ContinuousAt (fun z => ∑ b ∈ S.erase a, Real.log ‖z - b‖) a := by
    refine tendsto_finsetSum _ fun b hb => ?_
    exact (hnorm b).log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm))
  have hnc : ‖a - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hac)
  have h_continuous_at_2 : ContinuousAt H a :=
    (hsum.sub (continuousAt_const.mul ((hnorm c).log hnc))).add
      (((hnorm c).pow 2).inv₀ (pow_ne_zero 2 hnc))
  have hB : ∀ᶠ z in 𝓝[≠] a, H z < H a + 1 :=
    nhdsWithin_le_nhds (h_continuous_at_2.eventually (Iio_mem_nhds (lt_add_one (H a))))
  have hψ := degree_bound_eq_2 a ha (ε / 2) (half_pos hε)
  have nonvanishing_log_representation : ∀ᶠ z in 𝓝[≠] a, Real.log ‖z - a‖ < 2 * (M - ε * (H a + 1)) / ε :=
    (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE a)).eventually_lt_atBot _
  filter_upwards [hB, hψ, nonvanishing_log_representation] with z coordinate_satisfies_H hz2 hz3
  rw [hsplit]
  have h1 : ε * H z < ε * (H a + 1) := mul_lt_mul_of_pos_left coordinate_satisfies_H hε
  have h2 : Real.log ‖z - a‖ * ε < 2 * (M - ε * (H a + 1)) := (lt_div_iff₀ hε).mp hz3
  nlinarith

private lemma potential_plus_kernel_bounded_above {S : Finset ℂ} {ψ : ℂ → ℝ} (c : ℂ)
    (h_eventually_le_log : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) : ∀ᶠ z in Bornology.cobounded ℂ, ψ z + ε * log_barrier_function S c z < M := by
  have hnorm := tendsto_norm_cobounded_atTop (E := ℂ)
  have nonvanishing_log_representation : Tendsto (fun z : ℂ => Real.log ‖z‖) (Bornology.cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp hnorm
  set C : ℝ := (2 * (S.card : ℝ) + 1) * Real.log 2 + 1 with hC
  filter_upwards [h_eventually_le_log (ε / 2) (half_pos hε),
    hnorm.eventually_ge_atTop (∑ a ∈ S, ‖a‖ + 2 * ‖c‖ + 2),
    nonvanishing_log_representation.eventually_gt_atTop (2 * (ε * C - M) / ε)] with z hψ hR hL
  have sum_abs_nonneg : 0 ≤ ∑ a ∈ S, ‖a‖ := Finset.sum_nonneg fun a _ => norm_nonneg a
  have hz : 0 < ‖z‖ := by linarith [norm_nonneg c]
  have h_log_mul : Real.log (2 * ‖z‖) = Real.log 2 + Real.log ‖z‖ :=
    Real.log_mul two_ne_zero hz.ne'
  have hsum : ∑ a ∈ S, Real.log ‖z - a‖ ≤ (S.card : ℝ) * (Real.log 2 + Real.log ‖z‖) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a ha => ?_
    have ha' : ‖a‖ ≤ ∑ b ∈ S, ‖b‖ :=
      Finset.single_le_sum (f := fun b => ‖b‖) (fun b _ => norm_nonneg b) ha
    have diag_conjugator_low_eigenvalue : ‖z‖ - ‖a‖ ≤ ‖z - a‖ := norm_sub_norm_le z a
    have bound_monotone_exponent : ‖z - a‖ ≤ ‖z‖ + ‖a‖ := norm_sub_le z a
    rw [← h_log_mul]
    exact Real.log_le_log (by linarith [norm_nonneg c]) (by linarith [norm_nonneg c])
  have coeff_complex_height_bound : ‖z‖ - ‖c‖ ≤ ‖z - c‖ := norm_sub_norm_le z c
  have log_norm_sub_log_two : Real.log ‖z‖ - Real.log 2 ≤ Real.log ‖z - c‖ := by
    rw [← Real.log_div hz.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) (by linarith)
  have hinv : (‖z - c‖ ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hcard : (0 : ℝ) ≤ (S.card : ℝ) + 1 := by positivity
  have h_mul_le_mul_card := mul_le_mul_of_nonneg_left log_norm_sub_log_two hcard
  have h_inv_weight_sq : log_barrier_function S c z ≤ -Real.log ‖z‖ + C := by
    unfold log_barrier_function
    rw [hC]
    nlinarith
  have hL' : 2 * (ε * C - M) < Real.log ‖z‖ * ε := (div_lt_iff₀ hε).1 hL
  nlinarith [mul_le_mul_of_nonneg_left h_inv_weight_sq hε.le]

private lemma exists_kernel_maximizer_on_sphere (h_transfer : zero_bound_transfer) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : locally_representable_by_analytic_max S ψ)
    (degree_bound_eq_2 : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖)
    (h_eventually_le_log : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖)
    {c : ℂ} (hc : c ∉ S) {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) {t : ℂ} (ht : t ∉ S)
    (htc : r ≤ ‖t - c‖) :
    ∃ z, ‖z - c‖ = r ∧ ψ t + ε * log_barrier_function S c t ≤ ψ z + ε * log_barrier_function S c z := by
  classical
  set Φ : ℂ → ℝ := fun w => ψ w + ε * log_barrier_function S c w
  set M := Φ t
  have hδ : ∀ a, ∃ δ > 0, a ∈ S → ∀ z, z ≠ a → ‖z - a‖ < δ → Φ z < M := by
    intro a
    by_cases ha : a ∈ S
    · have h := barrier_bounded_near_poles hc degree_bound_eq_2 hε M ha
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
      obtain ⟨δ, hδ, h⟩ := h
      refine ⟨δ, hδ, fun _ z hza hz => h ?_ hza⟩
      rwa [dist_eq_norm]
    · exact ⟨1, one_pos, fun h => absurd h ha⟩
  choose δ h_delta hδ using hδ
  obtain ⟨pair_relation_def, -, r_nonneg⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1
    (potential_plus_kernel_bounded_above c h_eventually_le_log hε M)
  have h_integrable_10 : ∀ z, M ≤ Φ z → ‖z‖ ≤ pair_relation_def := by
    intro z hz
    by_contra h
    refine (r_nonneg ?_).not_ge hz
    simpa [mem_closedBall, dist_zero_right] using h
  have box_extension_bound : ∀ z, M ≤ Φ z → ∀ a ∈ S, z ≠ a → δ a ≤ ‖z - a‖ := by
    intro z hz a ha hza
    by_contra h
    exact (hδ a ha z hza (not_le.1 h)).not_ge hz
  set K : Set ℂ := closedBall (0 : ℂ) (pair_relation_def + 1) ∩ {z | r ≤ ‖z - c‖} ∩
    ⋂ a ∈ S, {z | δ a / 2 ≤ ‖z - a‖} with hK
  have k_char : ∀ z, z ∈ K ↔ ‖z‖ ≤ pair_relation_def + 1 ∧ r ≤ ‖z - c‖ ∧ ∀ a ∈ S, δ a / 2 ≤ ‖z - a‖ := by
    intro z
    simp only [hK, Set.mem_inter_iff, Set.mem_iInter₂, mem_closedBall, dist_zero_right,
      Set.mem_ofPred_eq, and_assoc]
  have k_subset_s : ∀ z ∈ K, z ∉ S ∧ z ≠ c := by
    intro z hz
    obtain ⟨-, coeff_complex_height_bound, hza⟩ := (k_char z).1 hz
    refine ⟨fun h_witness_4 => ?_, fun reverse_direction => ?_⟩
    · have h := hza z h_witness_4
      rw [sub_self, norm_zero] at h
      linarith [h_delta z]
    · rw [reverse_direction, sub_self, norm_zero] at coeff_complex_height_bound
      linarith
  have weighted_sum_bound_sieve_approximation_implications : t ∈ K := by
    refine (k_char t).2 ⟨by linarith [h_integrable_10 t le_rfl], htc, fun a ha => ?_⟩
    have h := box_extension_bound t le_rfl a ha (fun h => ht (h ▸ ha))
    linarith [h_delta a]
  have h_power_bound_compact : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) (pair_relation_def + 1)).of_isClosed_subset ?_
      (fun z hz => hz.1.1)
    exact (isClosed_closedBall.inter (isClosed_le continuous_const (by fun_prop))).inter
      (isClosed_biInter fun a _ => isClosed_le continuous_const (by fun_prop))
  have hcont : ContinuousOn Φ K := by
    intro z hz
    obtain ⟨h_witness_4, coeff_complex_height_bound⟩ := k_subset_s z hz
    exact ((locally_representable_implies_continuous hloc h_witness_4).add (continuousAt_const.mul
      (log_barrier_analytic_and_positive h_transfer h_witness_4 coeff_complex_height_bound).1.continuousAt)).continuousWithinAt
  obtain ⟨z, z_in_closed_ball, max_on_closed_ball⟩ := h_power_bound_compact.exists_isMaxOn ⟨t, weighted_sum_bound_sieve_approximation_implications⟩ hcont
  have h_m_le_z : M ≤ Φ z := isMaxOn_iff.1 max_on_closed_ball t weighted_sum_bound_sieve_approximation_implications
  obtain ⟨h_witness_4, coeff_complex_height_bound⟩ := k_subset_s z z_in_closed_ball
  obtain ⟨-, h_log_deriv_eq, -⟩ := (k_char z).1 z_in_closed_ball
  refine ⟨z, ?_, h_m_le_z⟩
  rcases h_log_deriv_eq.eq_or_lt with h | h
  · exact h.symm
  exfalso
  set V : Set ℂ := ball (0 : ℂ) (pair_relation_def + 1) ∩ {w | r < ‖w - c‖} ∩
    ⋂ a ∈ S, {w | δ a / 2 < ‖w - a‖} with hV
  have hVopen : IsOpen V :=
    (isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))).inter
      (isOpen_biInter_finset fun a _ => isOpen_lt continuous_const (by fun_prop))
  have hzV : z ∈ V := by
    simp only [hV, Set.mem_inter_iff, Set.mem_iInter₂, mem_ball, dist_zero_right, Set.mem_ofPred_eq]
    refine ⟨⟨by linarith [h_integrable_10 z h_m_le_z], h⟩, fun a ha => ?_⟩
    have h' := box_extension_bound z h_m_le_z a ha (fun hza => h_witness_4 (hza ▸ ha))
    linarith [h_delta a]
  have hVK : V ⊆ K := by
    intro w hw
    simp only [hV, Set.mem_inter_iff, Set.mem_iInter₂, mem_ball, dist_zero_right,
      Set.mem_ofPred_eq] at hw
    exact (k_char w).2 ⟨hw.1.1.le, hw.1.2.le, fun a ha => (hw.2 a ha).le⟩
  have hfl_result : IsLocalMax Φ z :=
    max_on_closed_ball.isLocalMax (Filter.mem_of_superset (hVopen.mem_nhds hzV) hVK)
  have hG := log_barrier_analytic_and_positive h_transfer h_witness_4 coeff_complex_height_bound
  exact no_local_max_with_perturbation h_transfer hloc h_witness_4 hG.1 hG.2 hε hfl_result

private lemma kernel_upper_bound {S : Finset ℂ} {c z : ℂ} {r : ℝ} (hz : ‖z - c‖ = r) :
    log_barrier_function S c z ≤ ∑ a ∈ S, (r + ‖c - a‖) - ((S.card : ℝ) + 1) * Real.log r + (r ^ 2)⁻¹ := by
  unfold log_barrier_function
  rw [hz]
  have hsum : ∑ a ∈ S, Real.log ‖z - a‖ ≤ ∑ a ∈ S, (r + ‖c - a‖) := by
    refine Finset.sum_le_sum fun a _ => ?_
    calc Real.log ‖z - a‖ ≤ ‖z - a‖ := Real.log_le_self (norm_nonneg _)
      _ ≤ ‖z - c‖ + ‖c - a‖ := norm_sub_le_norm_sub_add_norm_sub z c a
      _ = r + ‖c - a‖ := by rw [hz]
  linarith

private lemma potential_max_principle (h_transfer : zero_bound_transfer) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : locally_representable_by_analytic_max S ψ)
    (degree_bound_eq_2 : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖)
    (h_eventually_le_log : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖)
    {t c : ℂ} (ht : t ∉ S) (hc : c ∉ S) : ψ t ≤ ψ c := by
  by_cases htc : t = c
  · rw [htc]
  have hdist : 0 < ‖t - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr htc)
  refine le_of_forall_pos_lt_add fun η hη => ?_
  obtain ⟨height_zero_real, hr0, hball⟩ :=
    Metric.continuousAt_iff.mp (locally_representable_implies_continuous hloc hc) (η / 2) (by positivity)
  obtain ⟨r, h_r_def⟩ : ∃ r, r = min (height_zero_real / 2) (‖t - c‖ / 2) := ⟨_, rfl⟩
  have hr : 0 < r := h_r_def ▸ lt_min (by positivity) (by positivity)
  have monic_root_height_bound : r ≤ ‖t - c‖ := h_r_def ▸ (min_le_right _ _).trans (by linarith)
  have h_r_lt_poly_f : r < height_zero_real := h_r_def ▸ (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ a ∈ S, (r + ‖c - a‖) - ((S.card : ℝ) + 1) * Real.log r + (r ^ 2)⁻¹ :=
    ⟨_, rfl⟩
  obtain ⟨D, h_disc_eq⟩ : ∃ D, D = |B - log_barrier_function S c t| + 1 := ⟨_, rfl⟩
  have hD : 0 < D := h_disc_eq ▸ by positivity
  have hε : 0 < η / (2 * D) := by positivity
  obtain ⟨z, hz, hle⟩ := exists_kernel_maximizer_on_sphere h_transfer hloc degree_bound_eq_2 h_eventually_le_log hc hr hε ht monic_root_height_bound
  have psi_lt_bound : ψ z < ψ c + η / 2 := by
    have h := hball (x := z) (by rw [dist_eq_norm, hz]; exact h_r_lt_poly_f)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  have hwz : η / (2 * D) * log_barrier_function S c z ≤ η / (2 * D) * B :=
    mul_le_mul_of_nonneg_left (hB ▸ kernel_upper_bound hz) hε.le
  have key : η / (2 * D) * (B - log_barrier_function S c t) ≤ η / 2 := by
    calc η / (2 * D) * (B - log_barrier_function S c t) ≤ η / (2 * D) * D := by
          gcongr
          linarith [le_abs_self (B - log_barrier_function S c t)]
      _ = η / 2 := by field_simp
  nlinarith [hle, hwz, key, psi_lt_bound]

theorem laplacian_implies_constancy_instance : laplacian_implies_constancy := by
  intro h_transfer S ψ hloc degree_bound_eq_2 h_eventually_le_log t ht t' ht'
  exact le_antisymm (potential_max_principle h_transfer hloc degree_bound_eq_2 h_eventually_le_log ht ht')
    (potential_max_principle h_transfer hloc degree_bound_eq_2 h_eventually_le_log ht' ht)

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
