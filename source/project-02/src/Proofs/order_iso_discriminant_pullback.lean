import Proofs.order_weight_cocycle_props

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Order
open main_multivariable_approximation (lifting_data_valuation_ring_axioms)

variable {X Z G : Type}

private lemma order_iso_apply_zero (ξ : lifting_data_valuation_ring_axioms 1) : scaled_y0 (ξ 0) = ξ := by
  funext i
  fin_cases i
  rfl

private lemma order_iso_map_continuous : Continuous scaled_y0 := continuous_pi fun _ => continuous_id

private lemma differentiable_order_weight_and_properties : Differentiable ℂ scaled_y0 := differentiable_pi.2 fun _ => differentiable_id

private lemma exists_nonzero_polynomial_for_discriminant {C : structure_with_polynomial_data X 1} (hΔ : C.Δ ≠ 0) :
    ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ t, Q.eval t = MvPolynomial.eval (scaled_y0 t) C.Δ := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ t, ((MvPolynomial.aeval fun _ => Polynomial.X : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] Polynomial ℂ)
      C.Δ).eval t = MvPolynomial.eval (scaled_y0 t) C.Δ := by
    intro t
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [Polynomial.aeval_X]
    rfl
  refine ⟨_, fun hQ => hΔ (MvPolynomial.funext fun ξ => ?_), homogeneous_form_eval_diophantine_approximation_main_2⟩
  rw [← order_iso_apply_zero ξ, ← homogeneous_form_eval_diophantine_approximation_main_2, hQ, Polynomial.eval_zero, map_zero]

private lemma finite_zero_set_from_polynomial {C : structure_with_polynomial_data X 1} {Q : Polynomial ℂ} (hQ : Q ≠ 0)
    (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ t, Q.eval t = MvPolynomial.eval (scaled_y0 t) C.Δ) : (cons_zero_extend C).Finite := by
  convert Polynomial.finite_setOfPred_isRoot hQ using 1
  ext t
  simp [cons_zero_extend, homogeneous_form_eval_diophantine_approximation_main_2]

variable [TopologicalSpace X] [TopologicalSpace Z]

private lemma pullback_via {R : structure_with_polynomial_data X 1} {O : Set (lifting_data_valuation_ring_axioms 1)} {σ : lifting_data_valuation_ring_axioms 1 → X} (h : R.local_section O σ) :
    two_column_witt_vector R (scaled_y0 ⁻¹' O) (σ ∘ scaled_y0) :=
  ⟨h.1.preimage order_iso_map_continuous, h.2.1.comp order_iso_map_continuous.continuousOn (mapsTo_preimage _ _), fun _ ht => h.2.2 _ ht⟩

private lemma pushforward_via_projection {R : structure_with_polynomial_data X 1} {O : Set ℂ} {τ : ℂ → X} (h : two_column_witt_vector R O τ) :
    R.local_section ((fun ξ : lifting_data_valuation_ring_axioms 1 => ξ 0) ⁻¹' O) (fun ξ => τ (ξ 0)) :=
  ⟨h.1.preimage (continuous_apply 0), h.2.1.comp (continuous_apply 0).continuousOn (mapsTo_preimage _ _),
    fun ξ hξ => ⟨(h.2.2 _ hξ).1, (h.2.2 _ hξ).2.trans (order_iso_apply_zero ξ)⟩⟩

variable [Group G] [MulAction G Z]

private lemma group_action_sum_bound_order_weight_and_properties {π : Z → X} {Ω : Set X} (h : valid_polarization_structure G π Ω) {s : Z → ℂ} {b : ℝ} {z : Z}
    (hz : π z ∈ Ω) (hb : ∀ A : Finset Z, (∀ w ∈ A, π w = π z) → ∑ w ∈ A, ‖s w‖ ^ 2 ≤ b) (A : Finset G) :
    ∑ g ∈ A, ‖s (g⁻¹ • z)‖ ^ 2 ≤ b := by
  classical
  have hinj : Set.InjOn (fun g : G => g⁻¹ • z) A := by
    intro g _ k _ hgk
    exact inv_injective ((h.trans z _ hz (h.inv _ _)).unique rfl hgk.symm)
  rw [← Finset.sum_image (f := fun w => ‖s w‖ ^ 2) hinj]
  refine hb _ fun w hw => ?_
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hw
  exact h.inv _ _

private lemma tsum_equals_orbit_sum {π : Z → X} {Ω : Set X} (h : valid_polarization_structure G π Ω) (s : Z → ℂ) {z : Z}
    (hz : π z ∈ Ω) : sum_phi π s (π z) = ∑' g : G, ‖s (g⁻¹ • z)‖ ^ 2 := by
  have hbij : Function.Bijective fun g : G => (⟨g⁻¹ • z, h.inv _ _⟩ : π ⁻¹' {π z}) := by
    refine ⟨fun g k hgk => inv_injective ((h.trans z _ hz (h.inv _ _)).unique rfl (Subtype.ext_iff.1 hgk).symm),
      fun w => ?_⟩
    obtain ⟨u, hu, -⟩ := h.trans z w hz w.2
    exact ⟨u⁻¹, Subtype.ext (by simpa using hu)⟩
  exact ((Equiv.ofBijective _ hbij).tsum_eq fun w : π ⁻¹' {π z} => ‖s w‖ ^ 2).symm

theorem order_prop_seven : order_prop_7_order_weight_and_properties_3 := by
  intro f_is_additive frame X Z G _ _ _ _ C π hC hπ
  obtain ⟨hsplit, homogeneous_component_preserved_under_move, hcover, hlocal⟩ := frame 1 X Z G C π hC hπ
  obtain ⟨Q, hQ, homogeneous_form_eval_diophantine_approximation_main_2⟩ := exists_nonzero_polynomial_for_discriminant hC.1
  refine ⟨⟨Q, hQ, homogeneous_form_eval_diophantine_approximation_main_2⟩, finite_zero_set_from_polynomial hQ homogeneous_form_eval_diophantine_approximation_main_2, ?_, ?_, ?_⟩
  · intro O hO hconv hroots
    obtain ⟨τ, hτ, hbij⟩ := hsplit ((fun ξ : lifting_data_valuation_ring_axioms 1 => ξ 0) ⁻¹' O) (hO.preimage (continuous_apply 0))
      (hconv.linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0))
      (fun ξ hξ => by simpa [cons_zero_extend, order_iso_apply_zero] using hroots hξ)
    exact ⟨fun i => τ i ∘ scaled_y0, fun i => pullback_via (hτ i), fun t ht => hbij (scaled_y0 t) ht⟩
  · intro z hz
    obtain ⟨O, σ, hσ, hO, h_sigma_cond⟩ := hcover z hz
    refine ⟨scaled_y0 ⁻¹' O, σ ∘ scaled_y0, pullback_via hσ, ?_, ?_⟩
    · show scaled_y0 (C.p (π z) 0) ∈ O
      rw [order_iso_apply_zero]
      exact hO
    · show σ (scaled_y0 (C.p (π z) 0)) = z
      rw [order_iso_apply_zero]
      exact h_sigma_cond
  · intro O τ hτ
    have hσ := pushforward_via_projection hτ
    obtain ⟨hbase, hg, hloc⟩ := homogeneous_component_preserved_under_move _ _ hσ
    have hmem : ∀ w ∈ O, π (τ w) ∈ C.Ω := fun w hw => (hτ.2.2 w hw).1
    refine ⟨fun g => pullback_via (hg g),
      fun t ht => ⟨hloc (scaled_y0 t) ht, (f_is_additive.lintegral_tsum_ite_eq_change_of_vars 1 X C hC).2.2.2.1 _ _ hbase (scaled_y0 t) ht⟩, ?_, ?_⟩
    · intro O' τ' t hτ' ht ht' heq
      obtain ⟨g, hgt⟩ := hlocal _ _ _ _ (scaled_y0 t) hσ (pushforward_via_projection hτ') ht ht' heq
      exact ⟨g, (order_iso_map_continuous.tendsto t).eventually hgt⟩
    · intro s L hs hL
      obtain ⟨non_splitting_chain, K, hK⟩ := hs
      have hcont : ContinuousOn (fun w => π (τ w)) O :=
        hbase.2.1.comp order_iso_map_continuous.continuousOn fun w hw => hw
      refine ⟨⟨hτ.1, fun g => ?_, fun t ht => ?_⟩, fun t ht => tsum_equals_orbit_sum hπ s (hmem t ht)⟩
      · exact (non_splitting_chain _ _ (hg g⁻¹)).comp differentiable_order_weight_and_properties.differentiableOn fun w hw => hw
      · have hLc : ContinuousAt (fun w => L (π (τ w))) t :=
          (hL.comp hcont fun w hw => hmem w hw).continuousAt (hτ.1.mem_nhds ht)
        refine ⟨|K| * Real.exp (L (π (τ t)) + 1), ?_⟩
        filter_upwards [hτ.1.mem_nhds ht, Filter.Tendsto.eventually hLc (gt_mem_nhds (lt_add_one (L (π (τ t)))))]
          with w hw hlt A
        exact (group_action_sum_bound_order_weight_and_properties hπ (hmem w hw) (fun A hA => hK _ (hmem w hw) A hA) A).trans
          ((mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hlt.le) (abs_nonneg K)))

end bounded_height_framework.height_bound_conjectures_2.Order
