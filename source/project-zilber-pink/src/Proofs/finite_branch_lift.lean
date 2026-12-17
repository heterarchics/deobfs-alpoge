import Proofs.good_uniformization_hypotheses
import Proofs.analytic_separation_rigidity

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses.P
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses

theorem proportional_entries_from : goal_d := fun nonvanishing_foundation d _ h f h0 hf hg =>
  zero_dim_cover_existence h f (nonvanishing_foundation d h h0) hf fun a ha => hg a ha.1 ha.2.1 ha.2.2

theorem finite_level_cover_result : hypotheses_for_branch_cover := by
  intro prove_group_action_analyticity analytic_section_extension_lemma G d e _ _ h S Γ hS f hf kernel_nonzero
  have hI : I ∈ bounded_coefficient_condition_bounded_growth_radical := by simp [bounded_coefficient_condition_bounded_growth_radical]
  have ho : IsOpen bounded_coefficient_condition_bounded_growth_radical := isOpen_lt continuous_const continuous_im
  obtain ⟨r, hr, 𝓑, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := hS.loc (f I) (kernel_nonzero I hI)
  have := fun σ (hσ : σ ∈ 𝓑) => analytic_section_extension_lemma G d e h S Γ hS f hf kernel_nonzero I hI _ ((k_leq_R_bound σ hσ).2 _ (mem_ball_self hr))
  choose! B germ_valuation_axioms etale_lifting general_block_matrix using this
  refine ⟨B '' 𝓑, bound_iterated.image _, ?_, fun u hu q hq => ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨germ_valuation_axioms σ hσ, general_block_matrix σ hσ⟩
  obtain ⟨β, c1, c2, abs_le_one_cases⟩ := analytic_section_extension_lemma G d e h S Γ hS f hf kernel_nonzero u hu q hq
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := card_le_two_pow_T _ (abs_le_one_cases I hI) (mem_ball_self hr)
  refine ⟨γ, hγ, B σ, ⟨σ, hσ, rfl⟩, ?_⟩
  have analytic : AnalyticOnNhd ℂ (fun t => fiber_action_on_point γ (B σ t)) bounded_coefficient_condition_bounded_growth_radical := fun t ht =>
    (AnalyticAt.comp (g := extend_action γ) (f := fun t => (B σ t).1)
      ((prove_group_action_analyticity G _).2 γ ((hS.mem _ (general_block_matrix σ hσ t ht)).2 γ hγ)).1
      (analyticAt_fst.comp (germ_valuation_axioms σ hσ t ht))).prod (analyticAt_snd.comp (germ_valuation_axioms σ hσ t ht))
  have e2 : β I = fiber_action_on_point γ (B σ I) := by rw [etale_lifting σ hσ]; exact e1
  obtain ⟨W, hW, hi⟩ := hS.inj _ (abs_le_one_cases I hI)
  have t1 : ∀ᶠ t in 𝓝 I, (f t, β t) ∈ W := ((hf I hI).prod (c1 I hI)).continuousAt.eventually hW
  have t2 : ∀ᶠ t in 𝓝 I, (f t, fiber_action_on_point γ (B σ t)) ∈ W :=
    ((hf I hI).prod (analytic I hI)).continuousAt.eventually (by rw [e2] at hW; exact hW)
  rw [← c2]
  refine c1.eqOn_of_preconnected_of_eventuallyEq analytic (convex_halfSpace_im_gt 0).isPreconnected hI ?_ hu
  filter_upwards [t1, t2, ho.mem_nhds hI] with t a1 a2 a3
  exact congrArg Prod.snd (hi ⟨abs_le_one_cases t a3, a1⟩ ⟨hS.u_range_countable γ hγ _ (general_block_matrix σ hσ t a3), a2⟩ rfl)

section
variable {G : ℕ} {d e R : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (full_point G d e)}
  {Γ : Subgroup (multiplicative_submultiplicative G)}

def fiber_image_set_finite_branch_covering (S : Set (full_point G d e)) (F : full_point G d e → R) (w : d → ℂ) : Set R := {v | ∃ q, (w, q) ∈ S ∧ F (w, q) = v}

theorem local_finite_branch_decomposition (hS : good_set_conditions h S Γ) {F : full_point G d e → R} (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, fiber_action_on_point γ p.2) = F p)
    {w : d → ℂ} (hw : MvPolynomial.eval w h ≠ 0) : ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → approximation_structure_probabilistic_independence_bounds G e), 𝓑.Finite ∧
      (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (ball w r) ∧ ∀ x ∈ ball w r, (x, σ x) ∈ S) ∧
      ∀ x ∈ ball w r, fiber_image_set_finite_branch_covering S F x = (fun φ => φ x) '' ((fun σ y => F (y, σ y)) '' 𝓑) := by
  obtain ⟨r, hr, 𝓑, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := hS.loc w hw
  refine ⟨r, hr, 𝓑, bound_iterated, k_leq_R_bound, fun x hx => Set.ext fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, σ, hσ, e1⟩ := card_le_two_pow_T _ hq hx
    have e2 : q = fiber_action_on_point γ (σ x) := e1
    refine ⟨_, ⟨σ, hσ, rfl⟩, ?_⟩
    rw [e2]
    exact (hF γ hγ _ ((k_leq_R_bound σ hσ).2 x hx)).symm
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨σ x, (k_leq_R_bound σ hσ).2 x hx, rfl⟩

theorem finite_basis_lift_existence (fl : finite_basis_property) (hS : good_set_conditions h S Γ) {F : full_point G d e → R}
    (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, fiber_action_on_point γ p.2) = F p) {a : ℂ → d → ℂ} (ha : chain_and_tails_property h a) :
    ∃ 𝓑 : Set (ℂ → full_point G d e), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Lift h S β) ∧
      ∀ u : ℂ, 0 < u.im → ∀ v ∈ fiber_image_set_finite_branch_covering S F (a u), ∃ β ∈ 𝓑, F (β u) = v := by
  obtain ⟨𝓑, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := fl G d e h S Γ hS a ha.1 ha.2.1
  refine ⟨(fun β u => (a u, β u)) '' 𝓑, bound_iterated.image _, ?_, ?_⟩
  · rintro _ ⟨β, hβ, rfl⟩
    exact ⟨fun u hu => (ha.1 u hu).prod ((k_leq_R_bound β hβ).1 u hu), (k_leq_R_bound β hβ).2, ha.2.2⟩
  · rintro u hu _ ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, β, hβ, rfl⟩ := card_le_two_pow_T u hu q hq
    exact ⟨_, ⟨β, hβ, rfl⟩, (hF γ hγ _ ((k_leq_R_bound β hβ).2 u hu)).symm⟩
end

theorem secondary_invariance_implication : main_implication_invariance := by
  intro _ nonvanishing_foundation fl _ G d e _ _ h S Γ hS F hA hF hE
  obtain ⟨P, P0, hP⟩ := polynomial_annihilator_on_nonzero_locus h (fiber_image_set_finite_branch_covering S F) (nonvanishing_foundation d h hS.ne) (fun w hw => by
    obtain ⟨r, hr, 𝓑, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := local_finite_branch_decomposition hS hF hw
    refine ⟨r, hr, _, bound_iterated.image _, ?_, card_le_two_pow_T⟩
    rintro _ ⟨σ, hσ, rfl⟩ x hx
    exact AnalyticAt.comp (g := F) (f := fun y => (y, σ y)) (hA _ ((k_leq_R_bound σ hσ).2 x hx))
      (analyticAt_id.prod ((k_leq_R_bound σ hσ).1 x hx))) fun a ha => by
    obtain ⟨𝓑, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := finite_basis_lift_existence fl hS hF ha
    choose! C hC using fun β (hβ : β ∈ 𝓑) => hE β (k_leq_R_bound β hβ)
    obtain ⟨M, hM⟩ := (bound_iterated.image C).bddAbove
    refine ⟨|M|, fun u u1 double_submodule_via_product v boolean_component_weight => ?_⟩
    obtain ⟨β, hβ, rfl⟩ := card_le_two_pow_T u (by linarith) v boolean_component_weight
    have := (hM ⟨β, hβ, rfl⟩).trans (le_abs_self M)
    exact (hC β hβ u u1 double_submodule_via_product).trans (mul_le_mul this (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right this (by linarith))) (Real.exp_pos _).le (abs_nonneg M))
  exact ⟨P, P0, fun p hp => hP p.1 (hS.mem p hp).1 _ ⟨p.2, hp, rfl⟩⟩

theorem hypotheses_for_constancy_holds : hypotheses_for_constancy := by
  intro fiber_nonempty_under_nonvanishing main_implies_analytic matrix_left_inverse fl G d e _ _ h S Γ hS hc φ hA hF hL hE p₀ hp₀
  have hw := (hS.mem p₀ hp₀).1
  obtain ⟨c, h_s_c_ne_zero⟩ := common_element_in_V real_laplacian_complex matrix_left_inverse h (fiber_image_set_finite_branch_covering S φ) (fun w hw => by
    obtain ⟨r, hr, 𝓑, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := local_finite_branch_decomposition hS hF hw
    refine ⟨r, hr, _, bound_iterated.image _, ?_, ?_, card_le_two_pow_T⟩
    · obtain ⟨q, hq⟩ := fiber_nonempty_under_nonvanishing G d e h S Γ hS ⟨p₀, hp₀⟩ w hw
      have : φ (w, q) ∈ fiber_image_set_finite_branch_covering S φ w := ⟨q, hq, rfl⟩
      rw [card_le_two_pow_T w (mem_ball_self hr)] at this
      exact Set.Nonempty.of_image ⟨_, this⟩
    · rintro _ ⟨σ, hσ, rfl⟩ x z t ht
      have l1 : AnalyticAt ℂ (fun s : ℂ => x + s • z) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have choice_q_H_pi_bound : AnalyticAt ℂ (fun s : ℂ => (x + s • z, σ (x + s • z))) t :=
        l1.prod (AnalyticAt.comp (g := σ) (f := fun s : ℂ => x + s • z) ((k_leq_R_bound σ hσ).1 _ ht) l1)
      exact ⟨AnalyticAt.comp (g := φ) (f := fun s : ℂ => (x + s • z, σ (x + s • z)))
        (hA _ ((k_leq_R_bound σ hσ).2 _ ht)) (choice_q_H_pi_bound.restrictScalars (𝕜 := ℝ)), hL _ t choice_q_H_pi_bound
        ((l1.continuousAt.eventually (isOpen_ball.mem_nhds ht)).mono fun s hs => (k_leq_R_bound σ hσ).2 _ hs)⟩)
    (fun a ha ε hε => by
      obtain ⟨𝓑, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := finite_basis_lift_existence fl hS hF ha
      choose! Y hY using fun β (hβ : β ∈ 𝓑) => hE β (k_leq_R_bound β hβ) ε hε
      obtain ⟨M, hM⟩ := (bound_iterated.image Y).bddAbove
      refine ⟨max M 1, fun u u1 double_submodule_via_product v boolean_component_weight => ?_⟩
      obtain ⟨β, hβ, rfl⟩ := card_le_two_pow_T u (lt_of_lt_of_le one_pos ((le_max_right _ _).trans double_submodule_via_product)) v boolean_component_weight
      exact hY β hβ u u1 ((hM ⟨β, hβ, rfl⟩).trans ((le_max_left _ _).trans double_submodule_via_product))) _ hw
  obtain ⟨r, hr, 𝓑, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := local_finite_branch_decomposition hS hF hw
  have ex : ∃ σ ∈ 𝓑, ∃ x ∈ ball p₀.1 r, ∀ᶠ y in 𝓝 x, φ (y, σ y) = c := by
    by_contra hn
    have hUo : IsOpen {w | MvPolynomial.eval w h ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
    obtain ⟨y, a1, a2, a3⟩ := ((lifted_polynomial isOpen_ball bound_iterated.toFinset (fun σ y => φ (y, σ y) ≠ c) (fun σ hσ x hx => by
      have hσ' := bound_iterated.mem_toFinset.1 hσ
      refine ⟨fun k => ContinuousAt.eventually_ne (ContinuousAt.comp (g := φ) (f := fun y => (y, σ y))
        (hA _ ((k_leq_R_bound σ hσ').2 x hx)).continuousAt
        (continuousAt_id.prodMk ((k_leq_R_bound σ hσ').1 x hx).continuousAt)) k, fun k => hn ⟨σ, hσ', x, hx, ?_⟩⟩
      simpa using k) _ (mem_ball_self hr)).and_eventually
        (Filter.Eventually.and (ball_mem_nhds _ hr) (hUo.mem_nhds hw))).exists
    have := h_s_c_ne_zero y a3
    rw [card_le_two_pow_T y a2] at this
    obtain ⟨_, ⟨σ, hσ, rfl⟩, k⟩ := this
    exact a1 σ (bound_iterated.mem_toFinset.2 hσ) k
  obtain ⟨σ, hσ, x, hx, ev⟩ := ex
  have all := main_implies_analytic G d e h S Γ hS hc (fun p => ((φ p - c : ℝ) : ℂ))
    (fun p hp => AnalyticAt.comp (g := ofRealCLM) (f := fun p => φ p - c) (ofRealCLM.analyticAt _)
      ((hA p hp).sub analyticAt_const))
    ⟨x, σ, ((k_leq_R_bound σ hσ).1 x hx).continuousAt, by
      filter_upwards [ev, isOpen_ball.mem_nhds hx] with y a1 a2
      exact ⟨(k_leq_R_bound σ hσ).2 y a2, by rw [a1, sub_self, ofReal_zero]⟩⟩
  intro q hq
  have e1 := ofReal_eq_zero.1 (all p₀ hp₀)
  have e2 := ofReal_eq_zero.1 (all q hq)
  linarith

end theta_series_lie_algebra.good_uniformization_hypotheses.P
