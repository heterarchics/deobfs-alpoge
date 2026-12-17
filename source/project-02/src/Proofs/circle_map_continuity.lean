import Proofs.composite_algebraic_frame

noncomputable section

open Set Filter Topology Metric Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
open group_cocycle_and_valuation_axioms root_continuation_monodromy Complex
open cocycle_weight_difference (reduced_hypotheses_structure)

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

variable {k d n : ℕ}

private theorem circle_param_continuous {u : ℂ → resolution_configuration_properties k d n} {r : ℝ} {x : ℝ → approximation_conditions_one_point_action_gl_transform k d n}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) (hu : ∀ θ, ContinuousAt u (circleMap 0 r θ)) : Continuous x := by
  refine continuous_induced_rng.2 ?_
  have h : (Subtype.val ∘ x) = fun θ => u (circleMap 0 r θ) := funext hx
  rw [h]
  exact continuous_iff_continuousAt.2 fun θ => (hu θ).comp (continuous_circleMap 0 r).continuousAt

private theorem circle_param_periodic {u : ℂ → resolution_configuration_properties k d n} {r : ℝ} {x : ℝ → approximation_conditions_one_point_action_gl_transform k d n}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) : Function.Periodic x (2 * Real.pi) := fun θ =>
  Subtype.ext (by rw [hx, hx, periodic_circleMap 0 r θ])

private theorem nondegenerate_local_bound (forall_transfer : composite_algebraic_properties_structure) (type_instance_cocycle_weight_difference_3 : reduced_hypotheses_structure) (implies_analytic_separable : polynomial_analytic_separable_property)
    (continuity_partition : continuity_and_partition_conditions) (cond_a_implies_l_2 : column_compatibility_property) (cond_a_f_implies_o : column_membership_equivalence_property) (Q : extended_frame_structure k d n)
    (A : dynamical_system_data (approximation_conditions_one_point_action_gl_transform k (d + 2) n)) (Ω : Set (approximation_conditions_one_point_action_gl_transform k (d + 2) n)) (v : Fin k) (hQ : Q.Val_valid_encoding_pair A Ω v)
    (u : ℂ → resolution_configuration_properties k (d + 2) n) (hu : AnalyticAt ℂ u 0) (hgen : (u 0).not_algebraically_independent_wrt_bound) (hn : ¬(u 0).sub_equiv_mapped_inductive)
    (hg : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).good_function_structure_probabilistic_independence_bounds) {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (h_k_g_snd : reduction_candidate_def (u 0) L a β) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : ℝ → approximation_conditions_one_point_action_gl_transform k (d + 2) n, x 0 ∈ Ω → (∀ θ, (x θ).1 = u (circleMap 0 r θ)) →
      ¬has_lift_with_monodromy A x 1 := by
  classical
  have left_kernel_of_one_minus_eps := implies_analytic_separable k (d + 2) n (d + n + 2) Q.pos (by omega)
  have hb : AnalyticAt ℂ (fun s => pair_multiset_count (d + n + 2) (u s)) 0 := (left_kernel_of_one_minus_eps.1 (u 0) (mem_univ _)).comp hu
  obtain ⟨N, y, hN, hy, H_product_rule⟩ := forall_transfer.puiseux_root_resolution_theorem (d + n + 2) (fun s => pair_multiset_count (d + n + 2) (u s)) hb
    (hg.mono fun s hs => (left_kernel_of_one_minus_eps.2 (u s)).2.1 hs)
  have h_c_times_e_ne_zero : pad_with_N (pair_multiset_count (d + n + 2) (u 0)) = ∏ i, (X - C (y 0 i)) := by
    simpa [zero_pow hN.ne'] using H_product_rule.self_of_nhds
  have hτ : ∀ i, ∃ t < L, y 0 i = β t := fun i => by
    have bounded_integral_power_and_root : (pad_with_N (pair_multiset_count (d + n + 2) (u 0))).eval (y 0 i) = 0 := by
      rw [h_c_times_e_ne_zero, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [(left_kernel_of_one_minus_eps.2 (u 0)).1, eval_mul, mul_eq_zero] at bounded_integral_power_and_root
    rcases bounded_integral_power_and_root with h | h
    · exact h_k_g_snd.1.2.2 (y 0 i) (Or.inr h)
    · rw [eval_prod, Finset.prod_eq_zero_iff] at h
      obtain ⟨p, -, hp⟩ := h
      obtain ⟨t, ht, existence_special_eigenvector⟩ := h_k_g_snd.2 p
      refine ⟨t, ht, ?_⟩
      rw [← existence_special_eigenvector]
      simpa [sub_eq_zero] using hp
  choose τ term_txxhqi hτ using hτ
  have hβ : ∀ t < L, ∀ t' < L, (β t).re = (β t').re → t = t' := fun t ht t' ht' h =>
    strict_mono_interval_unique h_k_g_snd.1.1 (h_k_g_snd.1.2.1 t ht) (h ▸ h_k_g_snd.1.2.1 t' ht')
  have house_pow_le_pow_house : Tendsto (fun s : ℂ => s ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((continuous_pow N).tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa [zero_pow hN.ne'] using h
    · filter_upwards [self_mem_nhdsWithin] with s hs using pow_ne_zero N hs
  have hinj : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (y s) := by
    filter_upwards [house_pow_le_pow_house.eventually hg, nhdsWithin_le_nhds H_product_rule] with s hs hps
    have h := (left_kernel_of_one_minus_eps.2 (u (s ^ N))).2.1 hs
    rw [hps] at h
    exact separable_prod_X_sub_C_iff.1 h
  have hasFDeriv_re_of_hasDerivAt : ∀ i j, (y 0 i).re = (y 0 j).re → y 0 i = y 0 j := fun i j h => by
    rw [hτ i, hτ j] at h ⊢
    rw [hβ _ (term_txxhqi i) _ (term_txxhqi j) h]
  obtain ⟨ω, hω⟩ := forall_transfer.nested (d + n + 2) Q.R' y hy hinj hasFDeriv_re_of_hasDerivAt
  have hcol : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ i, (y s i).re ∈ Ioo (a (τ i)) (a (τ i + 1)) := by
    rw [eventually_all]
    intro i
    have hc : ContinuousAt (fun s => (y s i).re) 0 :=
      Complex.continuous_re.continuousAt.comp ((continuous_apply i).continuousAt.comp hy.continuousAt)
    exact hc.eventually_mem (isOpen_Ioo.mem_nhds (by rw [hτ i]; exact h_k_g_snd.1.2.1 _ (term_txxhqi i)))
  obtain ⟨O, hO, h_n_ne_zero_2⟩ := cond_a_implies_l_2 k d n Q (u 0) L a β h_k_g_snd
  obtain ⟨O', h_comap_bound, hNN⟩ := cond_a_f_implies_o k d n Q (u 0) L a β h_k_g_snd
  have box_extension_bound : ∀ᶠ s in 𝓝 (0 : ℂ), (u s ∈ O ∧ u s ∈ O') ∧ ContinuousAt u s :=
    ((hu.continuousAt.eventually_mem hO).and (hu.continuousAt.eventually_mem h_comap_bound)).and
      (hu.eventually_analyticAt.mono fun s hs => hs.continuousAt)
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
    simpa using ((forall_transfer.monodromy_axioms_2 _ A 1).1 x hxc).2 hxp h_iterate_succ (N * ω) (N * k.factorial)
  have continuous_theta : Continuous fun θ => x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ) := hxc.comp (by fun_prop)
  have clopen_constant := continuous_clopen_constant hQ.1 hxc hx0 (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)
  have continuous_all : Continuous fun θ => Q.all (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)) :=
    (continuity_partition k d n Q).1.comp continuous_theta
  obtain ⟨φ, hφ, -⟩ := ((forall_transfer.monodromy_axiom _ _ Q.R'.K Q.R'.cocycle).1 _ continuous_all).1
  have hfix := ((hQ.2 _ φ 1 continuous_theta clopen_constant hφ h_lift_monodromy).1).1 rfl
  have pad_with_n_eq : ∀ θ : ℝ, pad_with_N (Q.all (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ))).1 =
      ∏ i, (X - C (y (circleMap 0 (r ^ (N : ℝ)⁻¹) (ω + (k.factorial : ℕ) * θ)) i)) := fun θ => by
    have h := (h_deriv_bound_7 (ω + (k.factorial : ℕ) * θ)).1
    rw [circleMap_zero_pow, h_rho_le_wide_d] at h
    rw [Q.all_eq, hx, ← h]
    congr 4
    push_cast
    ring
  obtain ⟨col, ψ, l, hφψ, hmono, h_const_apply, hl, h_indexed_bound_4⟩ := rho_bound_2 k.factorial _ φ pad_with_n_eq hφ
  have hclosed := type_instance_cocycle_weight_difference_3.factorial_divisibility (d + n) (Fin k) _ k.factorial col ψ l (Nat.factorial_pos k) (by simp) hmono h_const_apply
    hl (hφψ ▸ hfix)
  have h_witness_92 : (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)).1 ∈ O ∧
      (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)).1 ∈ O' := by
    rw [hx]
    exact (hr _).1
  obtain ⟨left_block, h_block⟩ := (h_n_ne_zero_2 _ h_witness_92.1).1
  have v_le_bound_expr : ∀ p, ∃ i, Q.R'.y (Q.all (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0))) p =
      y (circleMap 0 (r ^ (N : ℝ)⁻¹) ω) i ∧ left_block p = τ i := fun p => by
    obtain ⟨i, hi⟩ := poly_roots_multiset_match ((Q.R'.prod _).symm.trans (pad_with_n_eq 0)) p
    rw [show ((k.factorial : ℕ) : ℝ) * 0 = 0 from mul_zero _, add_zero] at hi
    refine ⟨i, hi, strict_mono_interval_unique h_k_g_snd.1.1 ((h_block.2 p).2) ?_⟩
    rw [hi]
    exact (h_deriv_bound_7 ω).2 i
  have h_c_prime_3 : ∀ p q, col p = col q ↔ left_block p = left_block q := fun p q => by
    obtain ⟨i, hi, hpi⟩ := v_le_bound_expr p
    obtain ⟨j, hj, q_pow_ne_zero⟩ := v_le_bound_expr q
    rw [h_indexed_bound_4 p q i j hi hj, hpi, q_pow_ne_zero, hτ i, hτ j]
    exact ⟨fun h => hβ _ (term_txxhqi i) _ (term_txxhqi j) (congrArg Complex.re h), fun h => by rw [h]⟩
  have h_claim : ∀ p, transport_object left_block p = transport_object col p := fun p => by
    ext j
    simp [transport_object, h_c_prime_3]
  exact hn ((hNN _ h_witness_92.2 left_block h_block).2 hgen fun p w => h_claim p ▸ hclosed p w)

theorem nine_step_implication_chain_b : prop_b_root_continuity_and_factorization := by
  intro forall_transfer type_instance_cocycle_weight_difference_3 implies_analytic_separable composite_implies_scalar continuity_partition cond_a_implies_j_2 cond_a_implies_l_2 cond_a_f_implies_o k d n Q A Ω v hQ u hu hgen hn hg
  obtain ⟨η, L, a, β, h_k_g_snd⟩ := cond_a_implies_j_2 k (d + 2) n (u 0) Q.pos
  have hS := composite_implies_scalar k (d + 2) n
  have hκ : Complex.exp (η * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have cone_satisfaction : ∀ (κ : ℂ) (w : resolution_configuration_properties k (d + 2) n), κ ≠ 0 → ((w.loc_scale κ).good_function_structure_probabilistic_independence_bounds ↔ w.good_function_structure_probabilistic_independence_bounds) := fun κ w hκ =>
    ((hS.2 w κ).2.2.1 hκ).2.1
  have h_lift_preserves_pair : AnalyticAt ℂ (fun s : ℂ => (Complex.exp (η * Complex.I), u s)) 0 :=
    AnalyticAt.prod analyticAt_const hu
  have hu' : AnalyticAt ℂ (fun s => (u s).loc_scale (Complex.exp (η * Complex.I))) 0 :=
    AnalyticAt.comp (g := fun w : ℂ × resolution_configuration_properties k (d + 2) n => w.2.loc_scale w.1)
      (f := fun s : ℂ => (Complex.exp (η * Complex.I), u s)) (hS.1 _ trivial) h_lift_preserves_pair
  have h_ratio_well_def : ((u 0).loc_scale (Complex.exp (η * Complex.I))).not_algebraically_independent_wrt_bound := ((hS.2 (u 0) _).2.2.1 hκ).2.2.2 hgen
  have hn' : ¬((u 0).loc_scale (Complex.exp (η * Complex.I))).sub_equiv_mapped_inductive := fun h =>
    hn (((hS.2 (u 0) _).2.2.1 hκ).1.1 h)
  have hg' : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ((u s).loc_scale (Complex.exp (η * Complex.I))).good_function_structure_probabilistic_independence_bounds :=
    hg.mono fun s hs => (cone_satisfaction _ _ hκ).2 hs
  have hA := nondegenerate_local_bound forall_transfer type_instance_cocycle_weight_difference_3 implies_analytic_separable continuity_partition cond_a_implies_l_2 cond_a_f_implies_o Q A Ω v hQ _ hu' h_ratio_well_def hn'
    hg' h_k_g_snd
  have hE : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt u s := hu.eventually_analyticAt.mono fun s hs => hs.continuousAt
  filter_upwards [hA, eventually_nhds_implies_eventually_circle hE] with r hr hc x g hx0 hx h_iterate_succ hg1
  subst hg1
  have hxc := circle_param_continuous hx hc
  let H : ℝ × ℝ → approximation_conditions_one_point_action_gl_transform k (d + 2) n := fun p =>
    ⟨(x p.1).1.loc_scale (Complex.exp ((p.2 * η : ℝ) * Complex.I)), (cone_satisfaction _ _ (Complex.exp_ne_zero _)).2 (x p.1).2⟩
  have h_continuous_on : Continuous H := by
    refine continuous_induced_rng.2 ?_
    change Continuous ((fun w : ℂ × resolution_configuration_properties k (d + 2) n => w.2.loc_scale w.1) ∘
      fun p : ℝ × ℝ => (Complex.exp ((p.2 * η : ℝ) * Complex.I), (x p.1).1))
    exact hS.1.continuous.comp (by fun_prop)
  have h_lattice_invariant : ∀ t, H (2 * Real.pi, t) = H (0, t) := fun t => by
    have h := circle_param_periodic hx 0
    rw [zero_add] at h
    simp only [H, h]
  have h_alg_indep_apply : (fun θ => H (θ, 0)) = x := funext fun θ => Subtype.ext (by simp [H, (hS.2 _ 1).1])
  have has_lift_mono := (forall_transfer.monodromy_axioms_2 _ A 1).2 H h_continuous_on h_lattice_invariant (h_alg_indep_apply ▸ h_iterate_succ)
  have h_log_height_nonneg : H (0, 1) ∈ Ω := continuous_clopen_constant hQ.1 (f := fun t => H (0, t))
    (h_continuous_on.comp (by fun_prop)) (a := 0) (by simpa only [h_alg_indep_apply] using congrFun h_alg_indep_apply 0 ▸ hx0) 1
  exact hr (fun θ => H (θ, 1)) h_log_height_nonneg (fun θ => by simp [H, hx]) has_lift_mono

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
