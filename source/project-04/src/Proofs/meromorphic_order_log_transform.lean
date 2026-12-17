import Proofs.order_weight_cocycle_props

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Order
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

private lemma factor_out_integer_power_near_zero {m : ℕ} {Y : ℂ → complex_vector_main_multivariable_approximation (m + 2)} (h_meromorphic_on : ∀ i, MeromorphicAt (fun s => Y s i) 0)
    (hinj : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (Y s) ∧ Y s 0 = 0) :
    ∃ (n : ℤ) (V : ℂ → complex_vector_main_multivariable_approximation (m + 2)) (w : complex_vector_main_multivariable_approximation (m + 2)), (∀ s ≠ 0, ∀ i, Y s i = s ^ n * V s i) ∧
      Tendsto V (𝓝[≠] 0) (𝓝 w) ∧ ∃ i j, w i ≠ w j := by
  have hfin : ∀ i, i ≠ 0 → meromorphicOrderAt (fun s => Y s i) 0 ≠ ⊤ := by
    intro i hi htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    obtain ⟨s, hs, hs0⟩ := (htop.and hinj).exists
    exact hi (hs0.1 (hs.trans hs0.2.symm))
  obtain ⟨ord, irred_set_eq⟩ : ∃ ord : Fin (m + 2) → ℤ,
      ∀ i, i ≠ 0 → meromorphicOrderAt (fun s => Y s i) 0 = ord i := by
    have hex : ∀ i, ∃ k : ℤ, i ≠ 0 → meromorphicOrderAt (fun s => Y s i) 0 = k := by
      intro i
      by_cases hi : i = 0
      · exact ⟨0, fun h => (h hi).elim⟩
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (hfin i hi)
        exact ⟨k, fun _ => hk.symm⟩
    choose ord add_order_eq_n using hex
    exact ⟨ord, add_order_eq_n⟩
  have kernel_nonzero : (Finset.univ.erase (0 : Fin (m + 2))).Nonempty := ⟨1, by simp⟩
  obtain ⟨j₀, sieve_bound, inf_mem_eq⟩ := Finset.exists_mem_eq_inf' kernel_nonzero ord
  have exists_orthogonal_nilpotent_element : ∀ i, i ≠ 0 → ord j₀ ≤ ord i := fun i hi =>
    inf_mem_eq ▸ Finset.inf'_le _ (by simp [hi])
  have j0_ne_zero : j₀ ≠ 0 := (Finset.mem_erase.mp sieve_bound).1
  have hlim : ∀ i, ∃ wi : ℂ, Tendsto (fun s => s ^ (-ord j₀) * Y s i) (𝓝[≠] 0) (𝓝 wi) ∧
      (i = 0 → wi = 0) ∧ (i = j₀ → wi ≠ 0) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      refine ⟨0, ?_, fun _ => rfl, fun h => (j0_ne_zero h.symm).elim⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [hinj] with s hs
      simp [hs.2]
    · obtain ⟨g, hg, hg0, h_estimate_2⟩ := (meromorphicOrderAt_eq_int_iff (h_meromorphic_on i)).mp (irred_set_eq i hi)
      have hk : 0 ≤ ord i - ord j₀ := sub_nonneg.mpr (exists_orthogonal_nilpotent_element i hi)
      refine ⟨(0 : ℂ) ^ (ord i - ord j₀).toNat * g 0, ?_, fun h => (hi h).elim, fun h => ?_⟩
      · have hcont : ContinuousAt (fun s : ℂ => s ^ (ord i - ord j₀).toNat * g s) 0 :=
          (continuousAt_id.pow _).mul hg.continuousAt
        refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [h_estimate_2, self_mem_nhdsWithin] with s hs hs0
        have h_derivation_6 : s ≠ 0 := by simpa using hs0
        rw [hs, sub_zero, smul_eq_mul, ← mul_assoc, ← zpow_add₀ h_derivation_6, ← zpow_natCast,
          Int.toNat_of_nonneg hk, show -ord j₀ + ord i = ord i - ord j₀ by ring]
      · subst h
        simp [hg0]
  choose w hw using hlim
  refine ⟨ord j₀, fun s i => s ^ (-ord j₀) * Y s i, w, fun s hs i => ?_,
    tendsto_pi_nhds.mpr fun i => (hw i).1, j₀, 0, ?_⟩
  · show Y s i = s ^ ord j₀ * (s ^ (-ord j₀) * Y s i)
    rw [← mul_assoc, ← zpow_add₀ hs, add_neg_cancel, zpow_zero, one_mul]
  · rw [(hw 0).2.1 rfl]
    exact (hw j₀).2.2 rfl

private lemma log_growth_determines_exponent {m : ℕ} {Y V : ℂ → complex_vector_main_multivariable_approximation m} {w : complex_vector_main_multivariable_approximation m} {n : ℤ} {a : ℝ}
    (y_subset_valuation_subring : ∀ s ≠ 0, ∀ i, Y s i = s ^ n * V s i) (hV : Tendsto V (𝓝[≠] 0) (𝓝 w)) (hw : w ≠ 0)
    (h : log_growth_condition_height_bound_conjectures_3 Y (fun y => Real.log (squared_norm_sum_main_multivariable_approximation y)) a) : a = n := by
  obtain ⟨c, hc⟩ := h
  have hcont : Continuous (fun v : complex_vector_main_multivariable_approximation m => squared_norm_sum_main_multivariable_approximation v) := by
    unfold squared_norm_sum_main_multivariable_approximation
    fun_prop
  have hpos : 0 < squared_norm_sum_main_multivariable_approximation w := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    have hi' : w i ≠ 0 := hi
    unfold squared_norm_sum_main_multivariable_approximation
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩
  have hN : Tendsto (fun s => squared_norm_sum_main_multivariable_approximation (V s)) (𝓝[≠] 0) (𝓝 (squared_norm_sum_main_multivariable_approximation w)) := (hcont.tendsto w).comp hV
  have nonvanishing_log_representation : Tendsto (fun s => Real.log (squared_norm_sum_main_multivariable_approximation (V s))) (𝓝[≠] 0) (𝓝 (Real.log (squared_norm_sum_main_multivariable_approximation w))) :=
    (Real.continuousAt_log hpos.ne').tendsto.comp hN
  have hK : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < squared_norm_sum_main_multivariable_approximation (V s) ∧
      |Real.log (squared_norm_sum_main_multivariable_approximation (V s))| ≤ |Real.log (squared_norm_sum_main_multivariable_approximation w)| + 1 := by
    refine (hN.eventually (lt_mem_nhds hpos)).and ?_
    filter_upwards [nonvanishing_log_representation.eventually (Metric.closedBall_mem_nhds _ one_pos)] with s hs
    rw [Real.dist_eq] at hs
    linarith [abs_sub_abs_le_abs_sub (Real.log (squared_norm_sum_main_multivariable_approximation (V s))) (Real.log (squared_norm_sum_main_multivariable_approximation w))]
  have fiber_product_construction : ∀ s ≠ (0 : ℂ), 0 < squared_norm_sum_main_multivariable_approximation (V s) → Real.log (squared_norm_sum_main_multivariable_approximation (Y s)) - a * Real.log (‖s‖ ^ 2) =
      2 * (n - a) * Real.log ‖s‖ + Real.log (squared_norm_sum_main_multivariable_approximation (V s)) := by
    intro s hs hVs
    have analytic_at_squared_norm : squared_norm_sum_main_multivariable_approximation (Y s) = (‖s‖ ^ n) ^ 2 * squared_norm_sum_main_multivariable_approximation (V s) := by
      unfold squared_norm_sum_main_multivariable_approximation
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [y_subset_valuation_subring s hs i, norm_mul, norm_zpow, mul_pow]
    have hs' : 0 < ‖s‖ := norm_pos_iff.mpr hs
    rw [analytic_at_squared_norm, Real.log_mul (by positivity) hVs.ne']
    simp only [Real.log_pow, Real.log_zpow]
    push_cast
    ring
  have hbot : Tendsto (fun s : ℂ => Real.log ‖s‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  by_contra kernel_nonzero
  have hna : 0 < |(n : ℝ) - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm kernel_nonzero))
  have hlt : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      Real.log ‖s‖ < -((c + |Real.log (squared_norm_sum_main_multivariable_approximation w)| + 1) / (2 * |(n : ℝ) - a|)) - 1 :=
    hbot.eventually (eventually_lt_atBot _)
  obtain ⟨s, hs0, ⟨norm_sum_positive_2, hVK⟩, hcs, hls⟩ := (eventually_mem_nhdsWithin.and (hK.and (hc.and hlt))).exists
  have h_derivation_6 : s ≠ 0 := hs0
  have hcs' : |Real.log (squared_norm_sum_main_multivariable_approximation (Y s)) - a * Real.log (‖s‖ ^ 2)| ≤ c := hcs
  rw [fiber_product_construction s h_derivation_6 norm_sum_positive_2] at hcs'
  have h1 : |2 * ((n : ℝ) - a) * Real.log ‖s‖| ≤ c + |Real.log (squared_norm_sum_main_multivariable_approximation w)| + 1 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hcs'
    obtain ⟨h3, h4⟩ := abs_le.mp hVK
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_mul, abs_two] at h1
  have h2 : |Real.log ‖s‖| ≤ (c + |Real.log (squared_norm_sum_main_multivariable_approximation w)| + 1) / (2 * |(n : ℝ) - a|) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith [neg_abs_le (Real.log ‖s‖)]

private lemma distinct_entries_implies_local_sector {m : ℕ} {w : complex_vector_main_multivariable_approximation m} (hw : ∃ i j, w i ≠ w j) :
    ∃ (S : Finset (Fin m)) (φ : ℝ), S.Nonempty ∧ S ≠ Finset.univ ∧ ∀ᶠ v in 𝓝 w, separates_points_by_algebra_maps S v φ := by
  obtain ⟨i, j, hij⟩ := hw
  set φ := Complex.arg (w j - w i)
  set h : Fin m → ℝ := fun k => (Complex.exp (-φ * Complex.I) * w k).re
  have kernel_nonzero : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ _⟩
  set μ := Finset.univ.inf' kernel_nonzero h
  have hμ : ∀ k, μ ≤ h k := fun k => Finset.inf'_le _ (Finset.mem_univ k)
  have hji : h i < h j := by
    have hz : Complex.exp (-φ * Complex.I) * (w j - w i) = (‖w j - w i‖ : ℂ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (w j - w i)]
      rw [mul_left_comm, ← Complex.exp_add]
      simp [φ]
    have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re hz
    simp only [mul_sub, Complex.sub_re, Complex.ofReal_re] at hasFDeriv_re_of_hasDerivAt
    have : 0 < ‖w j - w i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hij))
    simp only [h]
    linarith
  refine ⟨Finset.univ.filter fun k => h k = μ, φ, ?_, ?_, ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' kernel_nonzero h
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.symm⟩⟩
  · intro hS
    have hj : j ∈ Finset.univ.filter fun k => h k = μ := by
      rw [hS]
      exact Finset.mem_univ j
    have h_j_le_mu : h j = μ := (Finset.mem_filter.mp hj).2
    linarith [hμ i]
  · have cubic_diophantine_bound_for_helper_fn : ∀ k l, ∀ᶠ v in 𝓝 w, k ∈ Finset.univ.filter (fun k => h k = μ) →
        l ∉ Finset.univ.filter (fun k => h k = μ) → 0 < (Complex.exp (-φ * Complex.I) * (v l - v k)).re := by
      intro k l
      by_cases hk : k ∈ Finset.univ.filter (fun k => h k = μ)
      · by_cases hl : l ∈ Finset.univ.filter (fun k => h k = μ)
        · exact Eventually.of_forall fun _ _ hl' => absurd hl hl'
        · have h_eq_mu : h k = μ := (Finset.mem_filter.mp hk).2
          have twelve_sum_le_mu : h l ≠ μ := fun e => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
          have hpos : 0 < (Complex.exp (-φ * Complex.I) * (w l - w k)).re := by
            have := lt_of_le_of_ne (hμ l) (Ne.symm twelve_sum_le_mu)
            simp only [h] at h_eq_mu this
            rw [mul_sub, Complex.sub_re]
            linarith
          have hcont : Continuous fun v : complex_vector_main_multivariable_approximation m => (Complex.exp (-φ * Complex.I) * (v l - v k)).re := by
            fun_prop
          exact (hcont.tendsto w |>.eventually_const_lt hpos).mono fun v fatou_component _ _ => fatou_component
      · exact Eventually.of_forall fun _ hk' => absurd hk' hk
    filter_upwards [eventually_all.mpr fun k => eventually_all.mpr (cubic_diophantine_bound_for_helper_fn k)] with v fatou_component
    exact fun k hk l hl => fatou_component k l hk hl

private lemma circle_map_preserves_sector {m : ℕ} {S : Finset (Fin m)} {v : complex_vector_main_multivariable_approximation m} {φ r θ : ℝ} (n : ℤ) (hr : 0 < r)
    (h : separates_points_by_algebra_maps S v φ) : separates_points_by_algebra_maps S (fun i => circleMap 0 r θ ^ n * v i) (φ + n * θ) := by
  intro i hi j hj
  have he : Complex.exp (-((φ + n * θ : ℝ) : ℂ) * Complex.I) * Complex.exp (θ * Complex.I) ^ n =
      Complex.exp (-φ * Complex.I) := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have key : Complex.exp (-((φ + n * θ : ℝ) : ℂ) * Complex.I) *
      (circleMap 0 r θ ^ n * v j - circleMap 0 r θ ^ n * v i) =
      ((r ^ n : ℝ) : ℂ) * (Complex.exp (-φ * Complex.I) * (v j - v i)) := by
    rw [← he, circleMap, zero_add, mul_zpow, Complex.ofReal_zpow]
    ring
  rw [key, Complex.re_ofReal_mul]
  exact mul_pos (zpow_pos hr n) (h i hi j hj)

private lemma periodic_increment_integer {E T : Type} (c : T → T → ℝ) (b : E × ℝ → T)
    (h : ∀ e φ t, c t (b (e, φ + 2 * Real.pi)) = c t (b (e, φ)) + 1) (e : E) (φ : ℝ) (t : T) (n : ℤ) :
    c t (b (e, φ + 2 * Real.pi * n)) = c t (b (e, φ)) + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 := h e (φ + 2 * Real.pi * k) t
    push_cast at ih ⊢
    rw [show φ + 2 * Real.pi * ((k : ℝ) + 1) = φ + 2 * Real.pi * k + 2 * Real.pi by ring, h1, ih]
    ring
  | pred k ih =>
    have h1 := h e (φ + 2 * Real.pi * (-(k : ℝ) - 1)) t
    push_cast at ih ⊢
    rw [show φ + 2 * Real.pi * (-(k : ℝ) - 1) + 2 * Real.pi = φ + 2 * Real.pi * -(k : ℝ) by ring, ih] at h1
    linarith

private lemma locally_constant_path_endpoints_equal {X T : Type} [TopologicalSpace X] (b : X → T) (p : ℝ → X) {l : ℝ} (hl : 0 ≤ l)
    (hp : ContinuousOn p (Icc 0 l)) (h : ∀ θ ∈ Icc 0 l, ∀ᶠ x in 𝓝 (p θ), b x = b (p θ)) : b (p l) = b (p 0) := by
  let _ : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  have hc : ContinuousOn (b ∘ p) (Icc 0 l) := fun θ hθ => by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    exact (hp θ hθ).tendsto.eventually (h θ hθ)
  exact isPreconnected_Icc.constant hc ⟨hl, le_rfl⟩ ⟨le_rfl, hl⟩

theorem order_log_transform_property_statement : order_log_transform_property := by
  intro d A Y a h_meromorphic_on hinj add_order_eq_n
  obtain ⟨n, V, w, y_subset_valuation_subring, hV, i₀, j₀, hij⟩ := factor_out_integer_power_near_zero h_meromorphic_on hinj
  have hw0 : w ≠ 0 := fun h => hij (by simp [h])
  have ha : a = n := log_growth_determines_exponent y_subset_valuation_subring hV hw0 add_order_eq_n
  obtain ⟨S, φ, hS, cover_by_balls_2, h_last_5⟩ := distinct_entries_implies_local_sector ⟨i₀, j₀, hij⟩
  obtain ⟨b, h_fix_result, h_fix_property, h_fix⟩ := A.fix S hS cover_by_balls_2
  have aeval_height_bound_height_valuation_bounds : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (Y s) ∧ separates_points_by_algebra_maps S (V s) φ :=
    (hinj.mono fun s h => h.1).and (hV.eventually h_last_5)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp aeval_height_bound_height_valuation_bounds)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr γ hγ embedding_negation g hg
  have existence_special_eigenvector : ∀ θ ∈ Icc 0 (2 * Real.pi), Function.Injective (A.q (γ θ)) ∧
      separates_points_by_algebra_maps S (A.q (γ θ)) (φ + n * θ) := by
    intro θ hθ
    have hs0 : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr.1.ne'
    have h_second_component_4 : dist (circleMap 0 r θ) 0 < ε := by
      rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
      exact hr.2
    obtain ⟨h1, h2⟩ := hball h_second_component_4 hs0
    have hY : Y (circleMap 0 r θ) = fun i => circleMap 0 r θ ^ n * V (circleMap 0 r θ) i :=
      funext (y_subset_valuation_subring _ hs0)
    rw [embedding_negation θ hθ]
    refine ⟨h1, ?_⟩
    rw [hY]
    exact circle_map_preserves_sector n hr.1 h2
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have multi_index_state_construction := locally_constant_path_endpoints_equal b (fun θ => (γ θ, φ + n * θ)) h2π
    (hγ.prodMk (by fun_prop : Continuous fun θ : ℝ => φ + n * θ).continuousOn)
    (fun θ hθ => h_fix_result _ (existence_special_eigenvector θ hθ).1 (existence_special_eigenvector θ hθ).2)
  simp only [mul_zero, add_zero, hg, h_fix_property] at multi_index_state_construction
  refine ⟨b (γ 0, φ + 2 * Real.pi * n), fun t => ?_⟩
  have h_int_exists := periodic_increment_integer A.c b h_fix (γ 0) φ t n
  rw [show φ + n * (2 * Real.pi) = φ + 2 * Real.pi * n by ring] at multi_index_state_construction
  rw [multi_index_state_construction, h_int_exists, ha]
  ring

end bounded_height_framework.height_bound_conjectures_2.Order
