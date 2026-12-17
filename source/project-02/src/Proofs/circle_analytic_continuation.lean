import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Metric Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
open group_cocycle_and_valuation_axioms

variable {k d : ℕ}

private theorem eventually_nhds_implies_eventually_circle {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, P (circleMap 0 r θ) := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr θ
  apply hP
  rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
  exact hr.2

private theorem continuous_clopen_constant {X : Type} [TopologicalSpace X] {Ω : Set X} (sym_implies : IsClopen Ω)
    {f : ℝ → X} (hf : Continuous f) {a : ℝ} (ha : f a ∈ Ω) (b : ℝ) : f b ∈ Ω := by
  have h : f ⁻¹' Ω = univ := (sym_implies.preimage hf).eq_univ ⟨a, ha⟩
  have hb : b ∈ f ⁻¹' Ω := h ▸ mem_univ b
  exact hb

private theorem strict_mono_interval_unique {a : ℕ → ℝ} (ha : StrictMono a) {z : ℝ} {s t : ℕ}
    (hs : z ∈ Ioo (a s) (a (s + 1))) (ht : z ∈ Ioo (a t) (a (t + 1))) : s = t := by
  by_contra kernel_nonzero
  rcases Nat.lt_or_gt_of_ne kernel_nonzero with h | h
  · have := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.2, ht.1]
  · have := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.1, ht.2]

private theorem poly_roots_multiset_match {n : ℕ} {y z : Fin n → ℂ}
    (h : ∏ i, (X - C (y i)) = ∏ i, (X - C (z i))) (p : Fin n) : ∃ i, y p = z i := by
  have bounded_integral_power_and_root : (∏ i, (X - C (z i))).eval (y p) = 0 := by
    rw [← h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
  rw [eval_prod, Finset.prod_eq_zero_iff] at bounded_integral_power_and_root
  obtain ⟨i, -, hi⟩ := bounded_integral_power_and_root
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩

private theorem circle_param_continuous {u : ℂ → integral_data k d} {r : ℝ} {x : ℝ → good_function_structure_probabilistic_independence_bounds k d}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) (hu : ∀ θ, ContinuousAt u (circleMap 0 r θ)) : Continuous x := by
  refine continuous_induced_rng.2 ?_
  have h : (Subtype.val ∘ x) = fun θ => u (circleMap 0 r θ) := funext hx
  rw [h]
  exact continuous_iff_continuousAt.2 fun θ => (hu θ).comp (continuous_circleMap 0 r).continuousAt

private theorem circle_param_periodic {u : ℂ → integral_data k d} {r : ℝ} {x : ℝ → good_function_structure_probabilistic_independence_bounds k d}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) : Function.Periodic x (2 * Real.pi) := fun θ =>
  Subtype.ext (by rw [hx, hx, periodic_circleMap 0 r θ])

private theorem analytic_nonvanishing_local_bound_root_continuation_monodromy (valuation_subring_conditions_hold : valuation_subring_conditions) (monodromy_axiom : braid_group_monodromy_axiom) (puiseux_root_resolution_theorem : puiseux_root_resolution)
    (nested : circular_monodromy_decomposition) (monodromy_axioms_2 : monodromy_axioms) (h_prop_e : local_deformation_and_multiplicity) (Q : main_prop_structure k (d + 2))
    (A : dynamical_system_data (good_function_structure_probabilistic_independence_bounds k (d + 2))) (Ω : Set (good_function_structure_probabilistic_independence_bounds k (d + 2))) (v : Fin k) (hQ : Q.Val_valid_encoding_pair A Ω v)
    (u : ℂ → integral_data k (d + 2)) (hu : AnalyticAt ℂ u 0) (hn : ¬(u 0).sub_equiv_mapped_inductive)
    (hg : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).good_function_structure_probabilistic_independence_bounds) {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (h_k_g_snd : is_valid_configuration (u 0) L a β) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : ℝ → good_function_structure_probabilistic_independence_bounds k (d + 2), x 0 ∈ Ω → (∀ θ, (x θ).1 = u (circleMap 0 r θ)) →
      ¬has_lift_with_monodromy A x 1 := by
  classical
  obtain ⟨N, y, hN, hy, H_product_rule⟩ := puiseux_root_resolution_theorem (d + 2) (fun s => (u s).2) (analyticAt_snd.comp hu)
    (hg.mono fun s hs => hs.2)
  have h_c_times_e_ne_zero : pad_with_N (u 0).2 = ∏ i, (X - C (y 0 i)) := by
    simpa [zero_pow hN.ne'] using H_product_rule.self_of_nhds
  have hτ : ∀ i, ∃ t < L, y 0 i = β t := fun i => h_k_g_snd.2.2 (y 0 i) (Or.inr (by
    rw [h_c_times_e_ne_zero, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)))
  choose τ term_txxhqi hτ using hτ
  have hβ : ∀ t < L, ∀ t' < L, (β t).re = (β t').re → t = t' := fun t ht t' ht' h =>
    strict_mono_interval_unique h_k_g_snd.1 (h_k_g_snd.2.1 t ht) (h ▸ h_k_g_snd.2.1 t' ht')
  have house_pow_le_pow_house : Tendsto (fun s : ℂ => s ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((continuous_pow N).tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa [zero_pow hN.ne'] using h
    · filter_upwards [self_mem_nhdsWithin] with s hs using pow_ne_zero N hs
  have hinj : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (y s) := by
    filter_upwards [house_pow_le_pow_house.eventually hg, nhdsWithin_le_nhds H_product_rule] with s hs hps
    have h := hs.2
    rw [hps] at h
    exact separable_prod_X_sub_C_iff.1 h
  have hasFDeriv_re_of_hasDerivAt : ∀ i j, (y 0 i).re = (y 0 j).re → y 0 i = y 0 j := fun i j h => by
    rw [hτ i, hτ j] at h ⊢
    rw [hβ _ (term_txxhqi i) _ (term_txxhqi j) h]
  obtain ⟨ω, hω⟩ := nested (d + 2) Q.R y hy hinj hasFDeriv_re_of_hasDerivAt
  have hcol : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ i, (y s i).re ∈ Ioo (a (τ i)) (a (τ i + 1)) := by
    rw [eventually_all]
    intro i
    have hc : ContinuousAt (fun s => (y s i).re) 0 :=
      Complex.continuous_re.continuousAt.comp ((continuous_apply i).continuousAt.comp hy.continuousAt)
    exact hc.eventually_mem (isOpen_Ioo.mem_nhds (by rw [hτ i]; exact h_k_g_snd.2.1 _ (term_txxhqi i)))
  obtain ⟨h_local_bound_4, O, hO, h_rational_zmultiple⟩ := h_prop_e k d Q (u 0) L a β h_k_g_snd
  have box_extension_bound : ∀ᶠ s in 𝓝 (0 : ℂ), u s ∈ O ∧ ContinuousAt u s :=
    (hu.continuousAt.eventually_mem hO).and (hu.eventually_analyticAt.mono fun s hs => hs.continuousAt)
  have bounded_integral_power_and_root : Tendsto (fun r : ℝ => r ^ (N : ℝ)⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((Real.continuous_rpow_const (inv_nonneg.2 (Nat.cast_nonneg N))).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hN.ne'))] at h
    · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _
  filter_upwards [bounded_integral_power_and_root.eventually (hω.and (eventually_nhds_implies_eventually_circle (H_product_rule.and hcol))),
    eventually_nhds_implies_eventually_circle box_extension_bound, self_mem_nhdsWithin] with r hρ hr hr0 x hx0 hx h_iterate_succ
  obtain ⟨rho_bound_2, h_deriv_bound_7⟩ := hρ
  have h_rho_le_wide_d : (r ^ (N : ℝ)⁻¹) ^ N = r := Real.rpow_inv_natCast_pow (le_of_lt hr0) hN.ne'
  have hxc := circle_param_continuous hx fun θ => (hr θ).2
  have hxp := circle_param_periodic hx
  have h_lift_monodromy : has_lift_with_monodromy A (fun θ => x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)) 1 := by
    simpa using ((monodromy_axioms_2 _ A 1).1 x hxc).2 hxp h_iterate_succ (N * ω) (N * k.factorial)
  have continuous_theta : Continuous fun θ => x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ) := hxc.comp (by fun_prop)
  have clopen_constant := continuous_clopen_constant hQ.1 hxc hx0 (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)
  have continuous_all : Continuous fun θ => (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)).valid_frame_to_embedding :=
    continuous_induced_rng.2 ((continuous_snd.comp continuous_subtype_val).comp continuous_theta)
  obtain ⟨φ, hφ, -⟩ := ((monodromy_axiom _ _ Q.R.K Q.R.cocycle).1 _ continuous_all).1
  have hfix := ((hQ.2 _ φ 1 continuous_theta clopen_constant hφ h_lift_monodromy).1).1 rfl
  have pad_with_n_eq : ∀ θ : ℝ, pad_with_N (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)).valid_frame_to_embedding.1 =
      ∏ i, (X - C (y (circleMap 0 (r ^ (N : ℝ)⁻¹) (ω + (k.factorial : ℕ) * θ)) i)) := fun θ => by
    have h := (h_deriv_bound_7 (ω + (k.factorial : ℕ) * θ)).1
    rw [circleMap_zero_pow, h_rho_le_wide_d] at h
    change pad_with_N (x _).1.2 = _
    rw [hx, ← h]
    congr 4
    push_cast
    ring
  obtain ⟨col, ψ, l, hφψ, hmono, h_const_apply, hl, h_indexed_bound_4⟩ := rho_bound_2 k.factorial _ φ pad_with_n_eq hφ
  have hclosed := valuation_subring_conditions_hold.twist d (Fin k) _ k.factorial col ψ l (Q.edges _).1.1 (Nat.factorial_pos k)
    (by simp) hmono h_const_apply hl (hφψ ▸ hfix)
  obtain ⟨left_block, h_block, h_factorization_11⟩ := h_rational_zmultiple (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)) (by rw [hx]; exact (hr _).1)
  have v_le_bound_expr : ∀ p, ∃ i, Q.R.y (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)).valid_frame_to_embedding p =
      y (circleMap 0 (r ^ (N : ℝ)⁻¹) ω) i ∧ left_block p = τ i := fun p => by
    obtain ⟨i, hi⟩ := poly_roots_multiset_match ((Q.R.prod _).symm.trans (pad_with_n_eq 0)) p
    rw [show ((k.factorial : ℕ) : ℝ) * 0 = 0 from mul_zero _, add_zero] at hi
    refine ⟨i, hi, strict_mono_interval_unique h_k_g_snd.1 ((h_block.2 p).2) ?_⟩
    rw [hi]
    exact (h_deriv_bound_7 ω).2 i
  have h_c_prime_3 : ∀ p q, col p = col q ↔ left_block p = left_block q := fun p q => by
    obtain ⟨i, hi, hpi⟩ := v_le_bound_expr p
    obtain ⟨j, hj, q_pow_ne_zero⟩ := v_le_bound_expr q
    rw [h_indexed_bound_4 p q i j hi hj, hpi, q_pow_ne_zero, hτ i, hτ j]
    exact ⟨fun h => hβ _ (term_txxhqi i) _ (term_txxhqi j) (congrArg Complex.re h), fun h => by rw [h]⟩
  have hnormal : ∀ t < L, (u 0).is_normalized_x (β t) := fun t ht => by
    refine (h_factorization_11 t ht).2.2.2 fun w => ?_
    by_cases hp : ∃ p, left_block p = t
    · obtain ⟨p, rfl⟩ := hp
      have h_claim : (Finset.univ.filter fun i => left_block i = left_block p) = transport_object col p := by
        ext j
        simp [transport_object, h_c_prime_3]
      rw [h_claim]
      exact hclosed p w
    · push Not at hp
      have hempty : (Finset.univ.filter fun i => left_block i = t) = ∅ := by
        ext j
        simp [hp j]
      rw [hempty]
      refine ⟨1, one_pos, ?_⟩
      have h1 : bounded_height_framework.height_bound_conjectures_2.Order.involution_of_finset (∅ : Finset (Fin (d + 2))) = 1 := by
        simp [bounded_height_framework.height_bound_conjectures_2.Order.involution_of_finset, bounded_height_framework.height_bound_conjectures_2.Order.product_eval]
      rw [h1, one_pow]
      exact (valuation_subring_conditions_hold.apply_swaps_along_list d (Fin k) _ w).2.2.1
  apply hn
  intro T
  by_cases hT : ∃ t < L, T = β t
  · obtain ⟨t, ht, rfl⟩ := hT
    exact hnormal t ht
  · push Not at hT
    exact h_local_bound_4 T hT

theorem main_implication_chain_result_5 : prop_l_implication_chain := by
  intro valuation_subring_conditions_hold monodromy_axiom puiseux_root_resolution_theorem nested scale_power_two monodromy_axioms_2 bilinear_product_of_scaled_basis_elements h_prop_e k d Q A Ω v hQ u hu hn hg
  obtain ⟨η, L, a, β, h_k_g_snd⟩ := bilinear_product_of_scaled_basis_elements k (d + 2) (u 0) Q.pos
  have hS := scale_power_two k (d + 2)
  have cone_satisfaction : ∀ (κ : ℂ) (w : integral_data k (d + 2)), κ ≠ 0 → ((integral_data.loc_scale κ w).good_function_structure_probabilistic_independence_bounds ↔ w.good_function_structure_probabilistic_independence_bounds) := fun κ w hκ =>
    ((hS.2 w κ).2.2.2.1 hκ).2.2
  have hκ : Complex.exp (η * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have h_lift_preserves_pair : AnalyticAt ℂ (fun s : ℂ => (Complex.exp (η * Complex.I), u s)) 0 :=
    AnalyticAt.prod analyticAt_const hu
  have hu' : AnalyticAt ℂ (fun s => integral_data.loc_scale (Complex.exp (η * Complex.I)) (u s)) 0 :=
    AnalyticAt.comp (g := fun w : ℂ × integral_data k (d + 2) => integral_data.loc_scale w.1 w.2)
      (f := fun s : ℂ => (Complex.exp (η * Complex.I), u s)) (hS.1 _ trivial) h_lift_preserves_pair
  have hn' : ¬(integral_data.loc_scale (Complex.exp (η * Complex.I)) (u 0)).sub_equiv_mapped_inductive := fun h =>
    hn ((((hS.2 (u 0) _).2.2.2.1 hκ).2.1).1 h)
  have hg' : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (integral_data.loc_scale (Complex.exp (η * Complex.I)) (u s)).good_function_structure_probabilistic_independence_bounds :=
    hg.mono fun s hs => (cone_satisfaction _ _ hκ).2 hs
  have hA := analytic_nonvanishing_local_bound_root_continuation_monodromy valuation_subring_conditions_hold monodromy_axiom puiseux_root_resolution_theorem nested monodromy_axioms_2 h_prop_e Q A Ω v hQ _ hu' hn' hg'
    h_k_g_snd
  have hE : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt u s := hu.eventually_analyticAt.mono fun s hs => hs.continuousAt
  filter_upwards [hA, eventually_nhds_implies_eventually_circle hE] with r hr hc x g hx0 hx h_iterate_succ hg1
  subst hg1
  have hxc := circle_param_continuous hx hc
  let H : ℝ × ℝ → good_function_structure_probabilistic_independence_bounds k (d + 2) := fun p =>
    ⟨integral_data.loc_scale (Complex.exp ((p.2 * η : ℝ) * Complex.I)) (x p.1).1,
      (cone_satisfaction _ _ (Complex.exp_ne_zero _)).2 (x p.1).2⟩
  have h_continuous_on : Continuous H := by
    refine continuous_induced_rng.2 ?_
    change Continuous ((fun w : ℂ × integral_data k (d + 2) => integral_data.loc_scale w.1 w.2) ∘
      fun p : ℝ × ℝ => (Complex.exp ((p.2 * η : ℝ) * Complex.I), (x p.1).1))
    exact hS.1.continuous.comp (by fun_prop)
  have h_lattice_invariant : ∀ t, H (2 * Real.pi, t) = H (0, t) := fun t => by
    have h := circle_param_periodic hx 0
    rw [zero_add] at h
    simp only [H, h]
  have h_alg_indep_apply : (fun θ => H (θ, 0)) = x := funext fun θ => Subtype.ext (by simp [H, (hS.2 _ 1).1])
  have has_lift_mono := (monodromy_axioms_2 _ A 1).2 H h_continuous_on h_lattice_invariant (h_alg_indep_apply ▸ h_iterate_succ)
  have h_log_height_nonneg : H (0, 1) ∈ Ω := continuous_clopen_constant hQ.1 (f := fun t => H (0, t))
    (h_continuous_on.comp (by fun_prop)) (a := 0) (by simpa only [h_alg_indep_apply] using congrFun h_alg_indep_apply 0 ▸ hx0) 1
  exact hr (fun θ => H (θ, 1)) h_log_height_nonneg (fun θ => by simp [H, hx]) has_lift_mono

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
