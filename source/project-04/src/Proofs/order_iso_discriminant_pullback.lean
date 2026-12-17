import Proofs.order_weight_cocycle_props

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Order
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

variable {X Z G : Type}

private lemma order_iso_apply_zero (ξ : complex_vector_main_multivariable_approximation 1) : frame_point_map (ξ 0) = ξ := by
  funext i
  fin_cases i
  rfl

private lemma order_iso_map_continuous : Continuous frame_point_map := continuous_pi fun _ => continuous_id

private lemma differentiable_order_weight_and_properties : Differentiable ℂ frame_point_map := differentiable_pi.2 fun _ => differentiable_id

private lemma exists_nonzero_polynomial_for_discriminant {C : structure_with_polynomial_data X 1} (hΔ : C.Δ ≠ 0) :
    ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ t, Q.eval t = MvPolynomial.eval (frame_point_map t) C.Δ := by
  have aeval_height_bound_height_valuation_bounds : ∀ t, ((MvPolynomial.aeval fun _ => Polynomial.X : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] Polynomial ℂ)
      C.Δ).eval t = MvPolynomial.eval (frame_point_map t) C.Δ := by
    intro t
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [Polynomial.aeval_X]
    rfl
  refine ⟨_, fun hQ => hΔ (MvPolynomial.funext fun ξ => ?_), aeval_height_bound_height_valuation_bounds⟩
  rw [← order_iso_apply_zero ξ, ← aeval_height_bound_height_valuation_bounds, hQ, Polynomial.eval_zero, map_zero]

private lemma finite_zero_set_from_polynomial {C : structure_with_polynomial_data X 1} {Q : Polynomial ℂ} (hQ : Q ≠ 0)
    (aeval_height_bound_height_valuation_bounds : ∀ t, Q.eval t = MvPolynomial.eval (frame_point_map t) C.Δ) : (discriminant_zero_set C).Finite := by
  convert Polynomial.finite_setOfPred_isRoot hQ using 1
  ext t
  simp [discriminant_zero_set, aeval_height_bound_height_valuation_bounds]

variable [TopologicalSpace X] [TopologicalSpace Z]

private lemma pullback_via {R : structure_with_polynomial_data X 1} {O : Set (complex_vector_main_multivariable_approximation 1)} {σ : complex_vector_main_multivariable_approximation 1 → X} (h : R.local_section O σ) :
    local_section_condition R (frame_point_map ⁻¹' O) (σ ∘ frame_point_map) :=
  ⟨h.1.preimage order_iso_map_continuous, h.2.1.comp order_iso_map_continuous.continuousOn (mapsTo_preimage _ _), fun _ ht => h.2.2 _ ht⟩

private lemma pushforward_via_projection {R : structure_with_polynomial_data X 1} {O : Set ℂ} {τ : ℂ → X} (h : local_section_condition R O τ) :
    R.local_section ((fun ξ : complex_vector_main_multivariable_approximation 1 => ξ 0) ⁻¹' O) (fun ξ => τ (ξ 0)) :=
  ⟨h.1.preimage (continuous_apply 0), h.2.1.comp (continuous_apply 0).continuousOn (mapsTo_preimage _ _),
    fun ξ hξ => ⟨(h.2.2 _ hξ).1, (h.2.2 _ hξ).2.trans (order_iso_apply_zero ξ)⟩⟩

variable [Group G] [MulAction G Z]

private lemma group_action_sum_bound_order_weight_and_properties {π : Z → X} {Ω : Set X} (h : covering_group_action G π Ω) {s : Z → ℂ} {b : ℝ} {z : Z}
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

private lemma tsum_equals_orbit_sum {π : Z → X} {Ω : Set X} (h : covering_group_action G π Ω) (s : Z → ℂ) {z : Z}
    (hz : π z ∈ Ω) : fiber_norm_sum π s (π z) = ∑' g : G, ‖s (g⁻¹ • z)‖ ^ 2 := by
  have hbij : Function.Bijective fun g : G => (⟨g⁻¹ • z, h.inv _ _⟩ : π ⁻¹' {π z}) := by
    refine ⟨fun g k hgk => inv_injective ((h.trans z _ hz (h.inv _ _)).unique rfl (Subtype.ext_iff.1 hgk).symm),
      fun w => ?_⟩
    obtain ⟨u, hu, -⟩ := h.trans z w hz w.2
    exact ⟨u⁻¹, Subtype.ext (by simpa using hu)⟩
  exact ((Equiv.ofBijective _ hbij).tsum_eq fun w : π ⁻¹' {π z} => ‖s w‖ ^ 2).symm

theorem order_prop_seven : order_prop_7_order_weight_and_properties_3 := by
  intro f_is_additive frame X Z G _ _ _ _ C π hC hπ
  obtain ⟨hsplit, homogeneous_component_preserved_under_move, hcover, hlocal⟩ := frame 1 X Z G C π hC hπ
  obtain ⟨Q, hQ, aeval_height_bound_height_valuation_bounds⟩ := exists_nonzero_polynomial_for_discriminant hC.1
  refine ⟨⟨Q, hQ, aeval_height_bound_height_valuation_bounds⟩, finite_zero_set_from_polynomial hQ aeval_height_bound_height_valuation_bounds, ?_, ?_, ?_⟩
  · intro O hO hconv hroots
    obtain ⟨τ, hτ, hbij⟩ := hsplit ((fun ξ : complex_vector_main_multivariable_approximation 1 => ξ 0) ⁻¹' O) (hO.preimage (continuous_apply 0))
      (hconv.linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0))
      (fun ξ hξ => by simpa [discriminant_zero_set, order_iso_apply_zero] using hroots hξ)
    exact ⟨fun i => τ i ∘ frame_point_map, fun i => pullback_via (hτ i), fun t ht => hbij (frame_point_map t) ht⟩
  · intro z hz
    obtain ⟨O, σ, hσ, hO, h_sigma_cond⟩ := hcover z hz
    refine ⟨frame_point_map ⁻¹' O, σ ∘ frame_point_map, pullback_via hσ, ?_, ?_⟩
    · show frame_point_map (C.p (π z) 0) ∈ O
      rw [order_iso_apply_zero]
      exact hO
    · show σ (frame_point_map (C.p (π z) 0)) = z
      rw [order_iso_apply_zero]
      exact h_sigma_cond
  · intro O τ hτ
    have hσ := pushforward_via_projection hτ
    obtain ⟨hbase, hg, hloc⟩ := homogeneous_component_preserved_under_move _ _ hσ
    have hmem : ∀ w ∈ O, π (τ w) ∈ C.Ω := fun w hw => (hτ.2.2 w hw).1
    refine ⟨fun g => pullback_via (hg g),
      fun t ht => ⟨hloc (frame_point_map t) ht, (f_is_additive.lintegral_tsum_ite_eq_change_of_vars 1 X C hC).2.2.2.1 _ _ hbase (frame_point_map t) ht⟩, ?_, ?_⟩
    · intro O' τ' t hτ' ht ht' heq
      obtain ⟨g, hgt⟩ := hlocal _ _ _ _ (frame_point_map t) hσ (pushforward_via_projection hτ') ht ht' heq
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
