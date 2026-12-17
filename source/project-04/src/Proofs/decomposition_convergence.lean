import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

open Metric Filter Topology Set

theorem extended_prop_implies_decomposition_convergence : prop_implication_m_main_implication_framework := by
  intro hk hdiag n Y _ _ C F hC hF
  have := hC.t2
  have := hC.second
  have hG := hk.germ n Y C hC
  have hr : ∀ x ∈ C.base_preimage, ∃ r > 0, ∃ b : ℝ, (∀ᶠ k in atTop,
      DifferentiableOn ℂ (F k ∘ C.sec x) (ball (C.p x) r) ∧
      ∀ z ∈ ball (C.p x) r, ‖F k (C.sec x z)‖ ≤ b) ∧
      ∀ ξ ∈ ball (C.p x) r, C.sec (C.sec x ξ) =ᶠ[𝓝 ξ] C.sec x := by
    intro x hx
    obtain ⟨s, hs, b, hb⟩ := hF x hx
    obtain ⟨t, ht, height_one_spectrum_of_maximal⟩ := Metric.eventually_nhds_iff_ball.1 (hG.sec_vanishing x hx)
    refine ⟨min s t, lt_min hs ht, b, ?_, ?_⟩
    · filter_upwards [hb] with k degree_le_x
      exact ⟨degree_le_x.1.mono (ball_subset_ball (min_le_left _ _)),
        fun z hz => degree_le_x.2 z (ball_subset_ball (min_le_left _ _) hz)⟩
    · intro ξ hξ
      exact (height_one_spectrum_of_maximal ξ (ball_subset_ball (min_le_right _ _) hξ)).2.2
  choose! r hr0 b hb cone_witt_cond using hr
  let W : C.base_preimage → Set Y := fun x =>
    interior {y | C.sec (x : Y) (C.p y) = y ∧ C.p y ∈ ball (C.p (x : Y)) (r x)}
  have h_is_open_w : ∀ x, IsOpen (W x) := fun x => isOpen_interior
  have prod_pow_in_set : ∀ x : C.base_preimage, (x : Y) ∈ W x := by
    rintro ⟨x, hx⟩
    show x ∈ interior {y | C.sec x (C.p y) = y ∧ C.p y ∈ ball (C.p x) (r x)}
    rw [mem_interior_iff_mem_nhds]
    have h2 : ∀ᶠ y in 𝓝 x, C.p y ∈ ball (C.p x) (r x) :=
      hC.cont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (hr0 x hx)))
    exact (hC.sec x hx).2.and h2
  obtain ⟨T, h_continuous_6, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable W h_is_open_w
  have hcov : ∀ y ∈ C.base_preimage, ∃ x ∈ T,
      C.sec (x : Y) (C.p y) = y ∧ C.p y ∈ ball (C.p (x : Y)) (r x) := by
    intro y hy
    have hyU : y ∈ ⋃ x ∈ T, W x := by
      rw [hTU]; exact mem_iUnion.2 ⟨⟨y, hy⟩, prod_pow_in_set ⟨y, hy⟩⟩
    obtain ⟨x, h_prod_ne_zero, hyx⟩ := mem_iUnion₂.1 hyU
    have hy' : y ∈ {y' | C.sec (x : Y) (C.p y') = y' ∧ C.p y' ∈ ball (C.p (x : Y)) (r x)} :=
      interior_subset hyx
    exact ⟨x, h_prod_ne_zero, hy'⟩
  rcases C.base_preimage.eq_empty_or_nonempty with hE | ⟨y_is_nonzero, hy0⟩
  · refine ⟨0, id, strictMono_id, fun x hx => ?_, fun x hx => ?_⟩ <;> simp [hE] at hx
  obtain ⟨x0, hx0_2, -⟩ := hcov y_is_nonzero hy0
  obtain ⟨e, he⟩ := h_continuous_6.exists_eq_range ⟨x0, hx0_2⟩
  let P : ℕ → (ℕ → ℕ) → Prop := fun i ν => ∃ g : main_multivariable_approximation.complex_vector_main_multivariable_approximation n → ℂ,
    DifferentiableOn ℂ g (ball (C.p (e i : Y)) (r (e i))) ∧ ∀ ξ ∈ ball (C.p (e i : Y)) (r (e i)),
      Tendsto (fun k => F (ν k) (C.sec (e i : Y) ξ)) atTop (𝓝 (g ξ))
  have reduce_polynomial_identity_to_S : ∀ (i : ℕ) (ν : ℕ → ℕ), StrictMono ν → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P i (ν ∘ ρ) := by
    intro i ν hν
    have hci : (e i : Y) ∈ C.base_preimage := (e i).2
    obtain ⟨g, σ, hσ, hgd, hgt⟩ := ((hk.V_smoothness_transfer n _ isOpen_ball).2
      (fun k => F (ν k) ∘ C.sec (e i : Y)) (by
        intro y hy
        refine ⟨r (e i) - dist y (C.p (e i : Y)), sub_pos.2 hy, b (e i), ?_⟩
        have hsub : ball y (r (e i) - dist y (C.p (e i : Y))) ⊆ ball (C.p (e i : Y)) (r (e i)) :=
          ball_subset_ball' (by linarith)
        filter_upwards [hν.tendsto_atTop.eventually (hb (e i) hci)] with k degree_le_x
        exact ⟨degree_le_x.1.mono hsub, fun z hz => degree_le_x.2 z (hsub hz)⟩))
    exact ⟨σ, hσ, g, hgd, fun ξ hξ => hgt.tendsto_at hξ⟩
  have h_forall_i_4 : ∀ i (ν ν' ρ : ℕ → ℕ), P i ν → Tendsto ρ atTop atTop → ν' =ᶠ[atTop] ν ∘ ρ →
      P i ν' := by
    rintro i ν ν' ρ ⟨g, hgd, hgt⟩ hρ hypothesis_8
    refine ⟨g, hgd, fun ξ hξ => ((hgt ξ hξ).comp hρ).congr' ?_⟩
    filter_upwards [hypothesis_8] with k degree_le_x
    show F (ν (ρ k)) _ = F (ν' k) _
    rw [degree_le_x]; rfl
  obtain ⟨ν, hν, hP⟩ := hdiag P reduce_polynomial_identity_to_S h_forall_i_4
  have hP' : ∀ i, ∃ g : main_multivariable_approximation.complex_vector_main_multivariable_approximation n → ℂ,
      DifferentiableOn ℂ g (ball (C.p (e i : Y)) (r (e i))) ∧ ∀ ξ ∈ ball (C.p (e i : Y)) (r (e i)),
        Tendsto (fun k => F (ν k) (C.sec (e i : Y) ξ)) atTop (𝓝 (g ξ)) := hP
  choose g hgd hgt using hP'
  have hcov' : ∀ y ∈ C.base_preimage, ∃ i,
      C.sec (e i : Y) (C.p y) = y ∧ C.p y ∈ ball (C.p (e i : Y)) (r (e i)) := by
    intro y hy
    obtain ⟨x, h_prod_ne_zero, h1, h2⟩ := hcov y hy
    rw [he] at h_prod_ne_zero
    obtain ⟨i, rfl⟩ := h_prod_ne_zero
    exact ⟨i, h1, h2⟩
  refine ⟨fun y => limUnder atTop (fun k => F (ν k) y), ν, hν, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, h1, h2⟩ := hcov' x hx
    have hs := cone_witt_cond (e i : Y) (e i).2 (C.p x) h2
    rw [h1] at hs
    have hd : DifferentiableAt ℂ (g i) (C.p x) :=
      (hgd i).differentiableAt (isOpen_ball.mem_nhds h2)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hs, isOpen_ball.mem_nhds h2] with ξ hξ tail_in_ball
    show limUnder atTop (fun k => F (ν k) (C.sec x ξ)) = g i ξ
    rw [hξ]
    exact (hgt i ξ tail_in_ball).limUnder_eq
  · intro y hy
    obtain ⟨i, h1, h2⟩ := hcov' y hy
    have h_bound_76 := hgt i (C.p y) h2
    rw [h1] at h_bound_76
    exact tendsto_nhds_limUnder ⟨_, h_bound_76⟩

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
