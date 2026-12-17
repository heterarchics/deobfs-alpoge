import Proofs.order_weight_cocycle_props

noncomputable section

open Filter Set Topology

namespace bounded_height_framework.height_bound_conjectures_2.Order
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

private theorem implies_valuation_dimension_and_covering_bounds {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} {L : X → ℝ}
    (hL : U.is_difference_of_basis_elements L) : U.HasGoodLimit L := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hL
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private theorem pullback_existence_bound (f_is_additive : entropy_admissibility) {n : ℕ} {X : Type} [TopologicalSpace X] {U : structure_with_polynomial_data X n}
    {L : X → ℝ} {K K' : Set (complex_vector_main_multivariable_approximation n)} {C₀ C₁ c : ℝ} (hU : U.connected_branch_chart) (hL : U.is_difference_of_basis_elements L)
    (hbound : ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ) (b : ℝ), U.degree_d_covering π e → 0 ≤ b →
      ∀ f ∈ (U.pull π).cauchy_bounded_distance (L ∘ π), (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).fiber_of_p ξ, ‖f z‖ ^ 2 ≤ b) →
        ∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C₀ * b * Real.exp (L x))
    (h_compact_support_exists : ∀ (X : Type) [TopologicalSpace X] (U' : structure_with_polynomial_data X n) (V : Submodule ℂ (X → ℂ)), U'.valid_branch_chart →
      U'.Δ = U.Δ → Module.Finite ℂ V → V ≠ ⊥ →
      (∀ f ∈ V, U'.holomorphic_on_chart f ∧ ((∀ x ∈ U'.Ω, U'.p x ∈ K → f x = 0) → f = 0)) → ∃ f ∈ V,
        (∀ ξ ∈ K, ∑ᶠ x ∈ U'.fiber_of_p ξ, ‖f x‖ ^ 2 ≤ 1) ∧
        ∃ x ∈ U'.Ω, U'.p x ∈ K' ∧ (Module.finrank ℂ V : ℝ) ≤ C₁ * U'.max_fiber_cardinality * ‖f x‖ ^ 2)
    {X' : Type} [TopologicalSpace X'] {π : X' → X} {e : ℕ} (he : 0 < e) (hπ : U.degree_d_covering π e) (hc : 0 < c)
    (hdim : c * e ≤ dim ((U.pull π).cauchy_bounded_distance (L ∘ π))) :
    ∃ f ∈ (U.pull π).cauchy_bounded_distance (L ∘ π), (∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C₀ * Real.exp (L x)) ∧
      ∃ w, π w ∈ U.Ω ∧ U.p (π w) ∈ K' ∧ c ≤ C₁ * U.max_fiber_cardinality * ‖f w‖ ^ 2 := by
  have hcov := f_is_additive.cover n X X' U π e hU.1 hπ
  have valid_branch_chart_2 : (U.pull π).valid_branch_chart := hcov.1
  have h_cong_lift : (U.pull π).HasGoodLimit (L ∘ π) := hcov.2.2.2.2.2.1 L (implies_valuation_dimension_and_covering_bounds hL)
  have hfin := ((f_is_additive.chart_growth_finiteness n X' (U.pull π) valid_branch_chart_2).2 (L ∘ π) h_cong_lift).2.1
  have h_deformation := (f_is_additive.mass n X' (U.pull π) valid_branch_chart_2).2.2.1 (L ∘ π)
  set V := Submodule.span ℂ ((U.pull π).cauchy_bounded_distance (L ∘ π)) with hV
  have hmem : ∀ f ∈ V, f ∈ (U.pull π).cauchy_bounded_distance (L ∘ π) := fun f hf => (Set.ext_iff.1 h_deformation f).1 hf
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ f ∈ (U.pull π).cauchy_bounded_distance (L ∘ π), (∀ x ∈ (U.pull π).Ω, (U.pull π).p x ∈ K → f x = 0) → f = 0 := by
    intro f hf h_homogeneous_in_set
    have h0 := hbound X' π e 0 hπ le_rfl f hf (fun ξ hξ => by
      refine le_of_eq (finsum_mem_eq_zero_of_forall_eq_zero fun z hz => ?_)
      have z_in_closed_ball : (U.pull π).p z ∈ K := (show (U.pull π).p z = ξ from hz.2) ▸ hξ
      simp [h_homogeneous_in_set z hz.1 z_in_closed_ball])
    funext z
    by_cases hz : π z ∈ U.Ω
    · have h1 := h0 (π z) hz {z} (by simp)
      simpa using h1
    · exact hf.2.1 z hz
  have hV0 : V ≠ ⊥ := by
    intro hbot
    have h1 : (dim ((U.pull π).cauchy_bounded_distance (L ∘ π)) : ℝ) = 0 := by
      simp [dim, ← hV, hbot]
    have h2 : 0 < c * e := mul_pos hc (Nat.cast_pos.2 he)
    linarith
  obtain ⟨f, h_f_property, hK1, w, hw, hw_rank, hrank⟩ := h_compact_support_exists X' (U.pull π) V valid_branch_chart_2 rfl hfin hV0
    fun f hf => ⟨(hmem f hf).1, house_zero_eq_zero_house_function_and_theta_polynomials f (hmem f hf)⟩
  have hfb := hmem f h_f_property
  refine ⟨f, hfb, fun x hx A hA => by simpa using hbound X' π e 1 hπ zero_le_one f hfb hK1 x hx A hA,
    w, hw, hw_rank, ?_⟩
  have total_coeff_degree : ((U.pull π).max_fiber_cardinality : ℝ) = e * U.max_fiber_cardinality := by rw [hcov.2.1]; push_cast; ring
  have h1 : (e : ℝ) * c ≤ e * (C₁ * U.max_fiber_cardinality * ‖f w‖ ^ 2) := by
    calc (e : ℝ) * c = c * e := by ring
      _ ≤ Module.finrank ℂ V := hdim
      _ ≤ C₁ * (U.pull π).max_fiber_cardinality * ‖f w‖ ^ 2 := hrank
      _ = e * (C₁ * U.max_fiber_cardinality * ‖f w‖ ^ 2) := by rw [total_coeff_degree]; ring
  exact le_of_mul_le_mul_left h1 (Nat.cast_pos.2 he)

theorem local_boundedness_implication_holds : order_prop_5_order_weight_and_properties_3 := by
  intro f_is_additive h_iterated_exp_prop h_dep_2 h_witness_26 h_intro_90 n d A X Z h_main_hypothesis_9 h_witness_69 alg_struct_morphism U y π ι L c hU hy hinj pullback_pos_def_instance hL hc delta_neighborhood
  classical
  obtain ⟨K, C₀, hK, hbound⟩ := h_dep_2 n X U L hU hL
  obtain ⟨K', C₁, hK', h_compact_support_exists⟩ := h_witness_26 n U.Δ K hK
  have hcover : ∀ j, U.degree_d_covering ((A.F j).proj y) (A.F j).deg := fun j => (h_iterated_exp_prop d X y hy hinj).1 (A.F j) n U
  have cone_witt_cond : ∀ j, ∃ f : (A.F j).Over y → ℂ, f ∈ (U.pull ((A.F j).proj y)).cauchy_bounded_distance (L ∘ (A.F j).proj y) ∧
      (∀ x ∈ U.Ω, ∀ B : Finset ((A.F j).Over y), (∀ z ∈ B, (A.F j).proj y z = x) →
        ∑ z ∈ B, ‖f z‖ ^ 2 ≤ max C₀ 0 * Real.exp (L x)) ∧
      (c * (A.F j).deg ≤ dim ((U.pull ((A.F j).proj y)).cauchy_bounded_distance (L ∘ (A.F j).proj y)) →
        ∃ w, (A.F j).proj y w ∈ U.Ω ∧ U.p ((A.F j).proj y w) ∈ K' ∧ c ≤ C₁ * U.max_fiber_cardinality * ‖f w‖ ^ 2) := by
    intro j
    by_cases hj : c * (A.F j).deg ≤ dim ((U.pull ((A.F j).proj y)).cauchy_bounded_distance (L ∘ (A.F j).proj y))
    · obtain ⟨f, hf, hb, hw⟩ :=
        pullback_existence_bound f_is_additive hU hL hbound h_compact_support_exists (A.F j).deg_pos (hcover j) hc hj
      exact ⟨f, hf, fun x hx B hB => (hb x hx B hB).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le), fun _ => hw⟩
    · refine ⟨0, ⟨fun O σ _ => differentiableOn_const 0, fun _ _ => rfl, 0, fun _ _ => by simp⟩,
        fun x _ B _ => by simpa using mul_nonneg (le_max_right C₀ 0) (Real.exp_pos (L x)).le,
        fun h => absurd h hj⟩
  choose f hfb choose_witness_4 h_choice_9 using cone_witt_cond
  have hq : ∀ j (z : Z), y (π z) = (A.F j).q (A.r j (ι z)) := fun j z => by
    rw [(A.quotient j).2.2.1 (ι z)]; exact (pullback_pos_def_instance.2.2.2 z).symm
  let φ : ∀ j, Z → (A.F j).Over y := fun j z => ⟨(π z, A.r j (ι z)), hq j z⟩
  let s : ℕ → Z → ℂ := fun j z => f j (φ j z)
  have assoc_prime_loc : covering_group_action A.G π U.Ω :=
    { covering := fun x _ => pullback_pos_def_instance.1.covering x (mem_univ x)
      cont := pullback_pos_def_instance.1.cont
      inv := pullback_pos_def_instance.1.inv
      surj := fun x _ => pullback_pos_def_instance.1.surj x (mem_univ x)
      trans := fun z z' _ h => pullback_pos_def_instance.1.trans z z' (mem_univ _) h }
  have h_quotient_eq_3 : Continuous π := continuousOn_univ.1 (by simpa using pullback_pos_def_instance.1.covering.continuousOn)
  have h_continuous_11 : ContinuousOn L U.Ω :=
    ((f_is_additive.weakly_differentiable_of_norm_bounded n X U hU.1).2.2.2.2.2.2.2.2 L (implies_valuation_dimension_and_covering_bounds hL)).1
  have non_splitting_chain : ∀ j, (U.pull π).holomorphic_on_chart (s j) := by
    intro j O σ hσ
    have hφ : Continuous (φ j) := (h_quotient_eq_3.prodMk ((A.quotient j).1.comp pullback_pos_def_instance.2.1)).subtype_mk (hq j)
    have threshold_bound_2 : (U.pull ((A.F j).proj y)).local_section O (φ j ∘ σ) :=
      ⟨hσ.1, hφ.comp_continuousOn hσ.2.1, fun ξ hξ => hσ.2.2 ξ hξ⟩
    exact (hfb j).1 O (φ j ∘ σ) threshold_bound_2
  have hsum : ∀ B : Finset A.G, ∀ᶠ j in atTop, ∀ (k : A.G) z, π z ∈ U.Ω →
      ∑ g ∈ B, ‖s j ((k * g) • z)‖ ^ 2 ≤ max C₀ 0 * Real.exp (L (π z)) := by
    intro B
    have h_lift_preserves_pair : ∀ p ∈ B ×ˢ B, ∀ᶠ j in atTop, p.1 ≠ p.2 → p.1 * p.2⁻¹ ∉ A.N j := by
      intro p _
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun _ h => absurd hp h
      · exact (A.residual.2 _ (by rwa [Ne, mul_inv_eq_one])).mono fun _ h _ => h
    filter_upwards [(eventually_all_finset _).2 h_lift_preserves_pair] with j hj k z hz
    have h_last_11 : Set.InjOn (fun g => φ j ((k * g) • z)) B := by
      intro g hg g' hg' heq
      by_contra kernel_nonzero
      refine hj (g, g') (Finset.mk_mem_product hg hg') kernel_nonzero ?_
      have h1 : A.r j (ι ((k * g) • z)) = A.r j (ι ((k * g') • z)) :=
        congrArg (fun w : (A.F j).Over y => w.1.2) heq
      simp only [pullback_pos_def_instance.2.2.1] at h1
      have h2 : A.r j (((k * g) * (k * g')⁻¹) • ((k * g') • ι z)) = A.r j ((k * g') • ι z) := by
        rw [smul_smul, inv_mul_cancel_right]; exact h1
      have h3 := (A.quotient j).2.2.2 _ _ h2
      have h4 := (A.residual.1 j).1.conj_mem _ h3 k⁻¹
      have h5 : g * g'⁻¹ = k⁻¹ * ((k * g) * (k * g')⁻¹) * k⁻¹⁻¹ := by group
      rw [h5]; exact h4
    have hB : ∀ w ∈ B.image (fun g => φ j ((k * g) • z)), (A.F j).proj y w = π z := by
      intro w hw
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hw
      exact pullback_pos_def_instance.1.inv _ _
    calc ∑ g ∈ B, ‖s j ((k * g) • z)‖ ^ 2 = ∑ w ∈ B.image (fun g => φ j ((k * g) • z)), ‖f j w‖ ^ 2 :=
          (Finset.sum_image (f := fun w => ‖f j w‖ ^ 2) h_last_11).symm
      _ ≤ max C₀ 0 * Real.exp (L (π z)) := choose_witness_4 j (π z) hz _ hB
  have hM : 0 < C₁ * U.max_fiber_cardinality := by
    obtain ⟨j, hj⟩ := delta_neighborhood.exists
    obtain ⟨w, -, -, hw⟩ := h_choice_9 j hj
    by_contra hneg
    have : C₁ * U.max_fiber_cardinality * ‖f j w‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (sq_nonneg _)
    linarith
  have hc' : 0 < Real.sqrt (c / (C₁ * U.max_fiber_cardinality)) := Real.sqrt_pos.2 (div_pos hc hM)
  have h_vanishing_graded : ∃ᶠ j in atTop, ∃ z, π z ∈ U.Ω ∧ U.p (π z) ∈ K' ∧ Real.sqrt (c / (C₁ * U.max_fiber_cardinality)) ≤ ‖s j z‖ := by
    refine delta_neighborhood.mono fun j hj => ?_
    obtain ⟨w, hf_witness_2, hwK, hwc⟩ := h_choice_9 j hj
    obtain ⟨z₀, hz₀⟩ := pullback_pos_def_instance.1.surj ((A.F j).proj y w) (mem_univ _)
    obtain ⟨e, he⟩ := (A.quotient j).2.1 w.1.2
    have h_approx_2 : A.q e = A.q (ι z₀) := by
      rw [← (A.quotient j).2.2.1 e, he, pullback_pos_def_instance.2.2.2 z₀, hz₀]; exact w.2.symm
    obtain ⟨g, hg, -⟩ := A.principal.trans (ι z₀) e (by rw [pullback_pos_def_instance.2.2.2 z₀]; exact hinj _) h_approx_2
    have hφw : φ j (g • z₀) = w := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · exact (pullback_pos_def_instance.1.inv g z₀).trans hz₀
      · change A.r j (ι (g • z₀)) = w.1.2
        rw [pullback_pos_def_instance.2.2.1, hg, he]
    refine ⟨g • z₀, ?_, ?_, ?_⟩
    · rw [pullback_pos_def_instance.1.inv]; rw [hz₀]; exact hf_witness_2
    · rw [pullback_pos_def_instance.1.inv]; rw [hz₀]; exact hwK
    · change Real.sqrt (c / (C₁ * U.max_fiber_cardinality)) ≤ ‖f j (φ j (g • z₀))‖
      rw [hφw]
      have hle : c / (C₁ * U.max_fiber_cardinality) ≤ ‖f j w‖ ^ 2 := by
        rw [div_le_iff₀ hM]; linarith
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg _))
  exact h_intro_90 n X Z A.G U π L K' (max C₀ 0) (Real.sqrt (c / (C₁ * U.max_fiber_cardinality))) s hU.1 assoc_prime_loc h_continuous_11 hK' hc' non_splitting_chain
    hsum h_vanishing_graded

end bounded_height_framework.height_bound_conjectures_2.Order
