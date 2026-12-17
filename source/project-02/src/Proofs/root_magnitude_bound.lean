import Proofs.braid_monodromy_axioms
import Proofs.separable_polynomial_roots_2
import Proofs.poly_root_differentiability

noncomputable section

open Set Filter Topology Metric Polynomial Complex
open scoped Real

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy

private lemma number_field_root_norm_bound {d : ℕ} {c y : Fin d → ℂ} (h : pad_with_N c = ∏ i, (X - C (y i)))
    (i : Fin d) : ‖y i‖ ≤ 1 + ∑ j, ‖c j‖ := by
  have bounded_integral_power_and_root : (y i) ^ d + ∑ j : Fin d, c j * (y i) ^ (j : ℕ) = 0 := by
    have := congrArg (eval (y i)) h
    simp only [pad_with_N, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
      eval_prod, eval_sub] at this
    rw [this]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hsum : 0 ≤ ∑ j, ‖c j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hy : ‖y i‖ ≤ 1
  · linarith
  push Not at hy
  have hd : 0 < d := Fin.pos i
  have house_pow_le_pow_house : ‖y i‖ ^ d ≤ (∑ j, ‖c j‖) * ‖y i‖ ^ (d - 1) := by
    have e : (y i) ^ d = -∑ j : Fin d, c j * (y i) ^ (j : ℕ) := eq_neg_of_add_eq_zero_left bounded_integral_power_and_root
    rw [← norm_pow, e, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow]
    gcongr
    · exact hy.le
    · omega
  have hpos : 0 < ‖y i‖ ^ (d - 1) := by positivity
  have : ‖y i‖ * ‖y i‖ ^ (d - 1) ≤ (∑ j, ‖c j‖) * ‖y i‖ ^ (d - 1) := by
    rwa [← pow_succ', Nat.sub_add_cancel hd]
  linarith [le_of_mul_le_mul_right this hpos]

theorem main_result_169 : root_continuity_to_puiseux_resolution_implication := by
  intro h_s_eq_2 d b hb hsep
  obtain ⟨-, -, ⟨v, frame_derivative_formula, h_val_eq_one_5⟩, -, -⟩ := h_s_eq_2 d 0
  have pad_injective : ∀ b₁ b₂ : Fin d → ℂ, pad_with_N b₁ = pad_with_N b₂ → b₁ = b₂ :=
    fun b₁ b₂ h => (h_s_eq_2 d b₂).2.2.2.1 b₁ h
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ s in 𝓝 (0 : ℂ), DifferentiableAt ℂ b s ∧ ‖b s‖ < ‖b 0‖ + 1 ∧
      (s ∈ ({0}ᶜ : Set ℂ) → (pad_with_N (b s)).Separable) :=
    (hb.eventually_analyticAt.mono fun s hs => hs.differentiableAt).and
      ((hb.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).and
        (eventually_nhdsWithin_iff.1 hsep))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 homogeneous_form_eval_diophantine_approximation_main_2
  set Ω : Set ℂ := {w : ℂ | w.re < Real.log r} with h_omega_3
  have h_is_open_2 : IsOpen Ω := isOpen_lt continuous_re continuous_const
  have neighbor_clopen : Convex ℝ Ω := convex_halfSpace_re_lt _
  have exp_in_ball : ∀ w ∈ Ω, exp w ∈ ball (0 : ℂ) r ∧ exp w ≠ 0 := by
    intro w hw
    refine ⟨?_, exp_ne_zero w⟩
    rw [mem_ball_zero_iff, norm_exp]
    calc Real.exp w.re < Real.exp (Real.log r) := Real.exp_lt_exp.2 hw
      _ = r := Real.exp_log hr
  set c : ℂ → Fin d → ℂ := fun w => b (exp w) with h_c_def_4
  have hcd : ∀ w ∈ Ω, DifferentiableAt ℂ c w :=
    fun w hw => (hball _ (exp_in_ball w hw).1).1.comp w differentiableAt_exp
  have pad_separable_2 : ∀ w ∈ Ω, (pad_with_N (c w)).Separable :=
    fun w hw => (hball _ (exp_in_ball w hw).1).2.2 (exp_in_ball w hw).2
  obtain ⟨F, hFc, hF⟩ := separable_root_permutation_action.continuous_root_selection_on_convex_open_set h_s_eq_2 neighbor_clopen h_is_open_2
    (fun w hw => (hcd w hw).continuousAt.continuousWithinAt) pad_separable_2
  have hinj : ∀ w ∈ Ω, Function.Injective (F w) := by
    intro w hw i j hij
    have hnd := nodup_roots (pad_separable_2 w hw)
    have e : Multiset.map (fun i => X - C (F w i)) Finset.univ.val =
        (Multiset.map (F w) Finset.univ.val).map (fun a => X - C a) := by
      rw [Multiset.map_map]
      rfl
    rw [hF w hw, Finset.prod_eq_multiset_prod, e, roots_multiset_prod_X_sub_C] at hnd
    exact (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).1 hnd i (by simp) j (by simp) hij
  have h_exists_f_3 : ∀ w ∈ Ω, DifferentiableAt ℂ F w := fun w hw =>
    differentiability_of_polynomial_roots.differentiable_roots_of_polynomial (hcd w hw) (hFc.continuousAt (h_is_open_2.mem_nhds hw))
      (Filter.eventually_of_mem (h_is_open_2.mem_nhds hw) fun w' hw' => hF w' hw') (hinj w hw)
  have hshift : ∀ (w : ℂ) (z : ℂ), z.re = 0 → w ∈ Ω → w + z ∈ Ω := by
    intro w z hz hw
    simpa [h_omega_3, hz] using hw
  obtain ⟨σ, hσ⟩ := separable_root_permutation_action.root_selection_unique_up_to_permutation neighbor_clopen.isPreconnected hFc
    (G := fun w => F (w + 2 * π * I))
    (hFc.comp (continuousOn_id.add continuousOn_const)
      fun w hw => hshift w _ (by simp) hw) pad_separable_2 hF
    (fun w hw => by
      have e : c w = c (w + 2 * π * I) := by simp only [h_c_def_4, exp_periodic w]
      rw [e]
      exact hF _ (hshift w _ (by simp) hw))
  set N := Fintype.card (Equiv.Perm (Fin d)) with card_def_2
  have hN : 0 < N := Fintype.card_pos
  have h_scale_result : σ ^ N = 1 := pow_card_eq_one
  have tower_growth_result : ∀ n : ℕ, ∀ w ∈ Ω, F (w + n * (2 * π * I)) = F w ∘ ⇑(σ ^ n) := by
    intro n
    induction n with
    | zero => intro w hw; simp
    | succ n ih =>
      intro w hw
      have hmem : w + n * (2 * π * I) ∈ Ω := hshift w _ (by simp) hw
      have e : w + ((n + 1 : ℕ) : ℂ) * (2 * π * I) = w + n * (2 * π * I) + 2 * π * I := by
        push_cast; ring
      rw [e, hσ _ hmem, ih w hw, pow_succ, Equiv.Perm.coe_mul, Function.comp_assoc]
  have hpos : ∀ n : ℕ, ∀ w ∈ Ω, F (w + n * (N * (2 * π * I))) = F w := by
    intro n w hw
    have := tower_growth_result (n * N) w hw
    rw [pow_mul', h_scale_result, one_pow, Equiv.Perm.coe_one, Function.comp_id] at this
    rw [← this]
    congr 1
    push_cast
    ring
  have hper : ∀ w ∈ Ω, ∀ k : ℤ, w + k * (N * (2 * π * I)) ∈ Ω →
      F (w + k * (N * (2 * π * I))) = F w := by
    intro w hw k hk
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact_mod_cast hpos n w hw
    · have := hpos n _ hk
      rw [show w + ((-(n : ℤ) : ℤ) : ℂ) * (N * (2 * π * I)) + n * (N * (2 * π * I)) = w by
        push_cast; ring] at this
      exact this.symm
  set ρ := Real.exp (Real.log r / N) with h_rho_def_3
  have hρ : 0 < ρ := Real.exp_pos _
  have term_yadlve : (0 : ℝ) < N := by exact_mod_cast hN
  have exp_norm_bound : ∀ ℓ : ℂ, ‖exp ℓ‖ < ρ → (N : ℂ) * ℓ ∈ Ω := by
    intro ℓ h
    rw [norm_exp, h_rho_def_3, Real.exp_lt_exp, lt_div_iff₀ term_yadlve] at h
    simp only [h_omega_3, mem_ofPred_eq, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
    linarith
  set Y : ℂ → Fin d → ℂ := fun s => F (N * log s) with h_y_def_4
  have hY : ∀ (s ℓ : ℂ), exp ℓ = s → ‖s‖ < ρ → Y s = F (N * ℓ) := by
    intro s ℓ hℓ hs
    have hs0 : s ≠ 0 := hℓ ▸ exp_ne_zero ℓ
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (hℓ.trans (exp_log hs0).symm)
    have hmem : (N : ℂ) * log s ∈ Ω := exp_norm_bound _ (by rwa [exp_log hs0])
    have tau_maps_into_o : (N : ℂ) * ℓ ∈ Ω := exp_norm_bound _ (by rwa [hℓ])
    rw [hk, show (N : ℂ) * (log s + k * (2 * π * I)) = N * log s + k * (N * (2 * π * I)) by
      ring] at tau_maps_into_o ⊢
    exact (hper _ hmem k tau_maps_into_o).symm
  have h_diff_at_5 : DifferentiableOn ℂ Y (ball 0 ρ \ {0}) := by
    rintro s ⟨hs, hs0⟩
    have h_derivation_7 : s ≠ 0 := hs0
    apply DifferentiableAt.differentiableWithinAt
    by_cases h_swap_in_slit_plane : s ∈ slitPlane
    · exact (h_exists_f_3 _ (exp_norm_bound (log s) (by rwa [exp_log h_derivation_7, ← mem_ball_zero_iff]))).comp s
        ((differentiableAt_log h_swap_in_slit_plane).const_mul _)
    · have hneg : -s ∈ slitPlane := by
        rw [mem_slitPlane_iff] at h_swap_in_slit_plane ⊢
        push Not at h_swap_in_slit_plane
        left
        have hasFDeriv_re_of_hasDerivAt : s.re ≠ 0 := fun h => h_derivation_7 (Complex.ext h h_swap_in_slit_plane.2)
        simp only [neg_re]
        exact neg_pos.2 (lt_of_le_of_ne h_swap_in_slit_plane.1 hasFDeriv_re_of_hasDerivAt)
      set ℓ : ℂ → ℂ := fun t => log (-t) + π * I with h_lift_sum
      have exp_eq_id : ∀ t : ℂ, t ≠ 0 → exp (ℓ t) = t := by
        intro t ht
        simp [h_lift_sum, exp_add, exp_log (neg_ne_zero.2 ht), exp_pi_mul_I]
      have heq : (F ∘ fun t => (N : ℂ) * ℓ t) =ᶠ[𝓝 s] Y := by
        filter_upwards [isOpen_ball.mem_nhds hs, isOpen_compl_singleton.mem_nhds hs0]
          with t ht height_of_finite_family_nonneg
        exact (hY t (ℓ t) (exp_eq_id t height_of_finite_family_nonneg) (mem_ball_zero_iff.1 ht)).symm
      have hd : DifferentiableAt ℂ (F ∘ fun t => (N : ℂ) * ℓ t) s := by
        refine (h_exists_f_3 _ (exp_norm_bound (ℓ s) ?_)).comp s ?_
        · rw [exp_eq_id s h_derivation_7]
          exact mem_ball_zero_iff.1 hs
        · exact (((differentiableAt_log hneg).comp s differentiableAt_id.neg).add_const _).const_mul _
      exact heq.differentiableAt_iff.1 hd
  set M : ℝ := 1 + ∑ _j : Fin d, (‖b 0‖ + 1) with matrix_def_proof
  have h_kappa_prop : ∀ s ∈ ball (0 : ℂ) ρ \ {0}, ‖Y s‖ ≤ M := by
    rintro s ⟨hs, hs0⟩
    have h_derivation_7 : s ≠ 0 := hs0
    have hw := exp_norm_bound (log s) (by rwa [exp_log h_derivation_7, ← mem_ball_zero_iff])
    have continuous_on_ball := (hball _ (exp_in_ball _ hw).1).2.1
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine (number_field_root_norm_bound (hF _ hw) i).trans ?_
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
    exact (norm_le_pi_norm (c _) j).trans continuous_on_ball.le
  set Y' := Function.update Y 0 (limUnder (𝓝[≠] (0 : ℂ)) Y) with h_def_y
  have diff_on_ball_2 : DifferentiableOn ℂ Y' (ball 0 ρ) :=
    differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 hρ) h_diff_at_5
      ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact h_kappa_prop s hs⟩
  have h_analytic_at_9 : AnalyticAt ℂ Y' 0 := diff_on_ball_2.analyticAt (ball_mem_nhds 0 hρ)
  have fiber_product_construction : ∀ s ∈ ball (0 : ℂ) ρ, s ≠ 0 → b (s ^ N) = v (Y' s) := by
    intro s hs hs0
    have hw := exp_norm_bound (log s) (by rwa [exp_log hs0, ← mem_ball_zero_iff])
    have e1 : Y' s = Y s := Function.update_of_ne hs0 _ _
    have e2 : exp (N * log s) = s ^ N := by rw [exp_nat_mul, exp_log hs0]
    apply pad_injective
    rw [h_val_eq_one_5, e1, h_y_def_4, ← e2]
    exact hF _ hw
  have ideal_power_exponent_ge_one : ContinuousAt (fun s : ℂ => b (s ^ N)) 0 := by
    exact hb.continuousAt.comp_of_eq (continuous_pow N).continuousAt (zero_pow hN.ne')
  have in_valuation_subring : ContinuousAt (fun s => v (Y' s)) 0 :=
    (frame_derivative_formula (Y' 0) (mem_univ _)).continuousAt.comp h_analytic_at_9.continuousAt
  have h0 : b (0 ^ N) = v (Y' 0) := by
    have eval_diophantine_fn : (fun s : ℂ => b (s ^ N)) =ᶠ[𝓝[≠] 0] fun s => v (Y' s) := by
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hρ), self_mem_nhdsWithin]
        with s hs hs0
      exact fiber_product_construction s hs hs0
    exact tendsto_nhds_unique ((ideal_power_exponent_ge_one.tendsto.mono_left nhdsWithin_le_nhds).congr' eval_diophantine_fn)
      (in_valuation_subring.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨N, Y', hN, h_analytic_at_9, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with s hs
  by_cases hs0 : s = 0
  · subst hs0
    rw [h0, h_val_eq_one_5]
  · rw [fiber_product_construction s hs hs0, h_val_eq_one_5]

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
