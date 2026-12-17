import Mathlib
import Proofs.analytic_closure_props
set_option autoImplicit false

namespace bilinear_form_shift_operator
open Matrix Complex Filter Topology

private theorem zero_bilinear_form_shift_operator {ι : Type} : evaluate_over_D (0 : ι → ℤ) = 0 := by
  funext i; simp [evaluate_over_D]

private theorem additive_bilinear_form_shift_operator_3 {ι : Type} (a b : ι → ℤ) : evaluate_over_D (a + b) = evaluate_over_D a + evaluate_over_D b := by
  funext i; simp [evaluate_over_D]

variable {ι : Type} [Fintype ι]

private theorem continuous_vanishes_on_dyadic {g : ℝ → ℂ} (hg : Continuous g)
    (h : ∀ (n : ℕ) (j : ℤ), g ((j : ℝ) / 2 ^ n) = 0) (c : ℝ) : g c = 0 := by
  have ht : Tendsto (fun n : ℕ => ((⌊c * 2 ^ n⌋ : ℤ) : ℝ) / 2 ^ n) atTop (𝓝 c) := by
    have h0 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h0.const_sub c)
      tendsto_const_nhds (fun n => ?_) (fun n => ?_)
    · have hp : (0 : ℝ) < 2 ^ n := by positivity
      rw [le_div_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne']
      linarith [Int.sub_one_lt_floor (c * 2 ^ n)]
    · have hp : (0 : ℝ) < 2 ^ n := by positivity
      rw [div_le_iff₀ hp]
      exact Int.floor_le _
  exact tendsto_nhds_unique ((hg.tendsto c).comp ht)
    (tendsto_const_nhds.congr fun n => (h n _).symm)

private theorem matrix_vector_vanishing {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (hf : smooth_decay_condition E J f) (q w : ι → ℝ) (h : ∀ t : ℝ, f (t • w + q) = 0) : f (J *ᵥ w + q) = 0 := by
  set g : ℂ → ℂ := fun t =>
    structure_morphism_data E q f (cons_bit J t w) * exp ((Real.pi * ‖t‖ ^ 2 * norm_sq_of_bounded_degree E J w / 2 : ℝ) : ℂ) with hg
  have hd : Differentiable ℂ g := hf.matrix_eq_entrywise q w
  have finrank_eq_3 : ∀ t : ℝ, g t = 0 := by
    intro t
    simp [hg, structure_morphism_data, cons_bit, h]
  have delta_neighborhood : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    have ht : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    exact ht.frequently (Frequently.of_forall fun n => finrank_eq_3 _)
  have hI : g I = 0 :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (f := g) (fun z _ => hd.analyticAt z)
      isPreconnected_univ (Set.mem_univ 0) delta_neighborhood (Set.mem_univ I)
  simpa [hg, structure_morphism_data, cons_bit, exp_decay_factor, Complex.exp_ne_zero] using hI

theorem norm_bound_implies_approximation_transfer : prime_coprime_property → etale_subring_valuation := by
  intro homogeneous_ideal_mem ι _ _ E J f L N ω hN hL hf hz
  let P : Set (Submodule ℝ (ι → ℝ)) := {U | evaluate_over_D ω ∈ U ∧ ∀ u ∈ U, ∀ a ∈ L, f (u + evaluate_over_D a) = 0}
  have has_deriv_at_smul_single : Submodule.span ℝ {evaluate_over_D ω} ∈ P := by
    refine ⟨Submodule.mem_span_singleton_self _, fun u hu a ha => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact continuous_vanishes_on_dyadic (g := fun c : ℝ => f (c • evaluate_over_D ω + evaluate_over_D a))
      (by have := hf.cont; fun_prop)
      (fun n j => hz n j a ha) c
  obtain ⟨U, u_maximal, hmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance P ⟨_, has_deriv_at_smul_single⟩
  have grow_function : ∀ V ∈ P, U ≤ V → V ≤ U := fun V hV hUV => by
    by_contra hVU
    exact hmax V hV (lt_of_le_of_ne hUV fun e => hVU (e ▸ le_rfl))
  have left_kernel_of_one_minus_eps : ∀ x ∈ U, J *ᵥ x ∈ U := by
    intro x hx
    let V := U ⊔ U.map (Matrix.mulVecLin J)
    have hV : V ∈ P := by
      refine ⟨Submodule.mem_sup_left u_maximal.1, fun v boolean_component_weight a ha => ?_⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 boolean_component_weight
      obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.1 hy
      have := matrix_vector_vanishing hf (u + evaluate_over_D a) u' fun t => by
        rw [← add_assoc]
        exact u_maximal.2 _ (U.add_mem (U.smul_mem t hu') hu) a ha
      rwa [Matrix.mulVecLin_apply, show u + J *ᵥ u' + evaluate_over_D a = J *ᵥ u' + (u + evaluate_over_D a) by abel]
    exact grow_function V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem (f := Matrix.mulVecLin J) hx))
  rcases homogeneous_ideal_mem ι U L N hN hL with log_height_rational_bound | ⟨w, h_intro_80, hw⟩
  · refine ⟨U, ⟨log_height_rational_bound, left_kernel_of_one_minus_eps, u_maximal.1⟩, fun x hx => ?_⟩
    simpa [zero_bilinear_form_shift_operator] using u_maximal.2 x hx 0 L.zero_mem
  · exfalso
    let S : Set (ι → ℝ) := {x | ∃ u ∈ U, ∃ a ∈ L, x = u + evaluate_over_D a}
    have hS : ∀ x ∈ closure S, f x = 0 := by
      have hsub : S ⊆ f ⁻¹' {0} := by
        rintro _ ⟨u, hu, a, ha, rfl⟩
        exact u_maximal.2 u hu a ha
      exact fun x hx => closure_minimal hsub (isClosed_singleton.preimage hf.cont) hx
    have bound_add_diophantine_approximation_bounds_7 : ∀ y ∈ S, ∀ x ∈ closure S, x + y ∈ closure S := by
      rintro _ ⟨u, hu, a, ha, rfl⟩ x hx
      refine map_mem_closure (f := fun x => x + (u + evaluate_over_D a)) (by fun_prop) hx ?_
      rintro _ ⟨u', hu', a', ha', rfl⟩
      refine ⟨u' + u, U.add_mem hu' hu, a' + a, L.add_mem ha' ha, ?_⟩
      simp only [additive_bilinear_form_shift_operator_3]
      abel
    let V := U ⊔ Submodule.span ℝ {w}
    have hV : V ∈ P := by
      refine ⟨Submodule.mem_sup_left u_maximal.1, fun v boolean_component_weight a ha => ?_⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 boolean_component_weight
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have := hS _ (bound_add_diophantine_approximation_bounds_7 _ ⟨u, hu, a, ha, rfl⟩ _ (hw c))
      rwa [show c • w + (u + evaluate_over_D a) = u + c • w + evaluate_over_D a by abel] at this
    exact h_intro_80 (grow_function V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)))

end bilinear_form_shift_operator
