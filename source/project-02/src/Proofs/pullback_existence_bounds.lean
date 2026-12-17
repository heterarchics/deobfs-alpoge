import Proofs.box_twist_implication_chain

noncomputable section

open Filter Set Topology bounded_height_framework.height_bound_conjectures_2.Order

namespace bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
open main_multivariable_approximation (lifting_data_valuation_ring_axioms)

private theorem implies_valuation_dimension_and_covering_bounds {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} {L : X → ℝ}
    (hL : U.is_difference_of_basis_elements L) : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation L := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hL
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private theorem pullback_existence_bound (f_is_additive : entropy_admissibility) {n : ℕ} {X : Type} [TopologicalSpace X] {U : structure_with_polynomial_data X n}
    {L : X → ℝ} {K K' : Set (lifting_data_valuation_ring_axioms n)} {C₀ C₁ c : ℝ} (hU : U.connected_branch_chart) (hL : U.is_difference_of_basis_elements L)
    (hbound : ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ) (b : ℝ), U.degree_d_covering π e → 0 ≤ b →
      ∀ f ∈ (U.pull π).bounded_function_subalgebra (L ∘ π), (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).fiber_of_p ξ, ‖f z‖ ^ 2 ≤ b) →
        ∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C₀ * b * Real.exp (L x))
    (h_compact_support_exists : ∀ (X : Type) [TopologicalSpace X] (U' : structure_with_polynomial_data X n) (V : Submodule ℂ (X → ℂ)), U'.valid_branch_chart →
      U'.Δ = U.Δ → Module.Finite ℂ V → V ≠ ⊥ →
      (∀ f ∈ V, U'.monodromy_around_circle f ∧ ((∀ x ∈ U'.Ω, U'.p x ∈ K → f x = 0) → f = 0)) → ∃ f ∈ V,
        (∀ ξ ∈ K, ∑ᶠ x ∈ U'.fiber_of_p ξ, ‖f x‖ ^ 2 ≤ 1) ∧
        ∃ x ∈ U'.Ω, U'.p x ∈ K' ∧ (Module.finrank ℂ V : ℝ) ≤ C₁ * U'.degree_2 * ‖f x‖ ^ 2)
    {X' : Type} [TopologicalSpace X'] {π : X' → X} {e : ℕ} (he : 0 < e) (hπ : U.degree_d_covering π e) (hc : 0 < c)
    (hdim : c * e ≤ dim ((U.pull π).bounded_function_subalgebra (L ∘ π))) :
    ∃ f ∈ (U.pull π).bounded_function_subalgebra (L ∘ π), (∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C₀ * Real.exp (L x)) ∧
      ∃ w, π w ∈ U.Ω ∧ U.p (π w) ∈ K' ∧ c ≤ C₁ * U.degree_2 * ‖f w‖ ^ 2 := by
  have hcov := f_is_additive.cover n X X' U π e hU.1 hπ
  have valid_branch_chart_2 : (U.pull π).valid_branch_chart := hcov.1
  have h_cong_lift : (U.pull π).finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (L ∘ π) := hcov.2.2.2.2.2.1 L (implies_valuation_dimension_and_covering_bounds hL)
  have hfin := ((f_is_additive.chart_growth_finiteness n X' (U.pull π) valid_branch_chart_2).2 (L ∘ π) h_cong_lift).2.1
  have h_deformation := (f_is_additive.mass n X' (U.pull π) valid_branch_chart_2).2.2.1 (L ∘ π)
  set V := Submodule.span ℂ ((U.pull π).bounded_function_subalgebra (L ∘ π)) with hV
  have hmem : ∀ f ∈ V, f ∈ (U.pull π).bounded_function_subalgebra (L ∘ π) := fun f hf => (Set.ext_iff.1 h_deformation f).1 hf
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ f ∈ (U.pull π).bounded_function_subalgebra (L ∘ π), (∀ x ∈ (U.pull π).Ω, (U.pull π).p x ∈ K → f x = 0) → f = 0 := by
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
    have h1 : (dim ((U.pull π).bounded_function_subalgebra (L ∘ π)) : ℝ) = 0 := by
      simp [dim, ← hV, hbot]
    have h2 : 0 < c * e := mul_pos hc (Nat.cast_pos.2 he)
    linarith
  obtain ⟨f, h_f_property, hK1, w, hw, hw_rank, hrank⟩ := h_compact_support_exists X' (U.pull π) V valid_branch_chart_2 rfl hfin hV0
    fun f hf => ⟨(hmem f hf).1, house_zero_eq_zero_house_function_and_theta_polynomials f (hmem f hf)⟩
  have hfb := hmem f h_f_property
  refine ⟨f, hfb, fun x hx A hA => by simpa using hbound X' π e 1 hπ zero_le_one f hfb hK1 x hx A hA,
    w, hw, hw_rank, ?_⟩
  have total_coeff_degree : ((U.pull π).degree_2 : ℝ) = e * U.degree_2 := by rw [hcov.2.1]; push_cast; ring
  have h1 : (e : ℝ) * c ≤ e * (C₁ * U.degree_2 * ‖f w‖ ^ 2) := by
    calc (e : ℝ) * c = c * e := by ring
      _ ≤ Module.finrank ℂ V := hdim
      _ ≤ C₁ * (U.pull π).degree_2 * ‖f w‖ ^ 2 := hrank
      _ = e * (C₁ * U.degree_2 * ‖f w‖ ^ 2) := by rw [total_coeff_degree]; ring
  exact le_of_mul_le_mul_left h1 (Nat.cast_pos.2 he)

theorem opaque_typeclass_implication_prop_6 : implication_prop_6 := by
  intro f_is_additive h_dep_2 h_witness_35 h_intro_130 h_reg_cond X h_main_hypothesis_15 A i k V L c hV hL hc delta_neighborhood
  classical
  obtain ⟨K, C₀, hK, hbound⟩ := h_dep_2 k (A.finite_intermediate_fields i) V L hV hL
  obtain ⟨K', C₁, hK', h_compact_support_exists⟩ := h_witness_35 k V.Δ K hK
  have hcover : ∀ j (h : i ≤ j), V.degree_d_covering (A.borel_step h) ((A.N j).relIndex (A.N i)) :=
    fun j h => ((h_reg_cond X A j).2.2.2.2.2 i h).2.2 k V
  have hrel : ∀ j, i ≤ j → 0 < (A.N j).relIndex (A.N i) ∧
      ((A.N j).relIndex (A.N i) : ℝ) ≤ (A.N j).index := by
    intro j h
    have hmul := Subgroup.relIndex_mul_index (A.anti h)
    have hj := (h_reg_cond X A j).1
    have hi := (h_reg_cond X A i).1
    refine ⟨Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hmul; omega, ?_⟩
    rw [← hmul]; exact_mod_cast Nat.le_mul_of_pos_right _ hi
  have cone_witt_cond : ∀ j, ∃ f : A.finite_intermediate_fields j → ℂ, (¬ i ≤ j → f = 0) ∧ ∀ h : i ≤ j,
      f ∈ (V.pull (A.borel_step h)).bounded_function_subalgebra (L ∘ A.borel_step h) ∧
      (∀ x ∈ V.Ω, ∀ B : Finset (A.finite_intermediate_fields j), (∀ w ∈ B, A.borel_step h w = x) →
        ∑ w ∈ B, ‖f w‖ ^ 2 ≤ max C₀ 0 * Real.exp (L x)) ∧
      (c * (A.N j).index ≤ dim ((V.pull (A.borel_step h)).bounded_function_subalgebra (L ∘ A.borel_step h)) →
        ∃ w, A.borel_step h w ∈ V.Ω ∧ V.p (A.borel_step h w) ∈ K' ∧ c ≤ C₁ * V.degree_2 * ‖f w‖ ^ 2) := by
    intro j
    by_cases hj : ∃ h : i ≤ j, c * (A.N j).index ≤ dim ((V.pull (A.borel_step h)).bounded_function_subalgebra (L ∘ A.borel_step h))
    · obtain ⟨h, hdim⟩ := hj
      obtain ⟨he, hle⟩ := hrel j h
      obtain ⟨f, hf, hb, hw⟩ := pullback_existence_bound f_is_additive hV hL hbound h_compact_support_exists he (hcover j h) hc
        ((mul_le_mul_of_nonneg_left hle hc.le).trans hdim)
      exact ⟨f, fun hn => absurd h hn, fun _ => ⟨hf, fun x hx B hB => (hb x hx B hB).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le), fun _ => hw⟩⟩
    · refine ⟨0, fun _ => rfl, fun h => ⟨⟨fun O σ _ => differentiableOn_const 0, fun _ _ => rfl, 0, fun _ _ => by simp⟩,
        fun x _ B _ => by simpa using mul_nonneg (le_max_right C₀ 0) (Real.exp_pos (L x)).le,
        fun hd => absurd ⟨h, hd⟩ hj⟩⟩
  choose f rational_in_zmultiples_implies_zero hf using cone_witt_cond
  let s : ℕ → A.Z → ℂ := fun j z => f j (Quotient.mk'' z)
  have h_inner_bound_2 := (h_reg_cond X A i).2.2.2.1
  have assoc_prime_loc : valid_polarization_structure (A.N i) (Quotient.mk'' : A.Z → A.finite_intermediate_fields i) V.Ω :=
    { covering := fun x _ => h_inner_bound_2.covering x (mem_univ x)
      cont := h_inner_bound_2.cont
      inv := h_inner_bound_2.inv
      surj := fun x _ => h_inner_bound_2.surj x (mem_univ x)
      trans := fun z z' _ h => h_inner_bound_2.trans z z' (mem_univ _) h }
  have h_continuous_8 : ContinuousOn L V.Ω :=
    ((f_is_additive.weakly_differentiable_of_norm_bounded k (A.finite_intermediate_fields i) V hV.1).2.2.2.2.2.2.2.2 L (implies_valuation_dimension_and_covering_bounds hL)).1
  have non_splitting_chain : ∀ j, (V.pull (Quotient.mk'' : A.Z → A.finite_intermediate_fields i)).monodromy_around_circle (s j) := by
    intro j O σ hσ
    by_cases hij : i ≤ j
    · have main_conjunction_third_group_holds : Continuous (Quotient.mk'' : A.Z → A.finite_intermediate_fields j) := continuous_quotient_mk'
      have threshold_bound_2 : (V.pull (A.borel_step hij)).local_section O ((Quotient.mk'' : A.Z → A.finite_intermediate_fields j) ∘ σ) :=
        ⟨hσ.1, main_conjunction_third_group_holds.comp_continuousOn hσ.2.1, fun ξ hξ => hσ.2.2 ξ hξ⟩
      exact ((hf j hij).1).1 O _ threshold_bound_2
    · have h0 : s j = 0 := funext fun z => by simp [s, rational_in_zmultiples_implies_zero j hij]
      rw [h0]; exact differentiableOn_const 0
  have hsum : ∀ B : Finset (A.N i), ∀ᶠ j in atTop, ∀ (a : A.N i) z, (Quotient.mk'' z : A.finite_intermediate_fields i) ∈ V.Ω →
      ∑ g ∈ B, ‖s j ((a * g) • z)‖ ^ 2 ≤ max C₀ 0 * Real.exp (L (Quotient.mk'' z)) := by
    intro B
    have h_lift_preserves_pair : ∀ p ∈ B ×ˢ B, ∀ᶠ j in atTop, p.1 ≠ p.2 → (p.1 : A.G) * (p.2 : A.G)⁻¹ ∉ A.N j := by
      intro p _
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun _ h => absurd hp h
      · refine (A.residual.2 _ ?_).mono fun _ h _ => h
        rw [Ne, mul_inv_eq_one]; exact fun h => hp (Subtype.ext h)
    filter_upwards [eventually_ge_atTop i, (eventually_all_finset _).2 h_lift_preserves_pair] with j hij hj a z hz
    have h_last_20 : Set.InjOn (fun g : A.N i => (Quotient.mk'' ((a * g) • z) : A.finite_intermediate_fields j)) B := by
      intro g hg g' hg' heq
      by_contra kernel_nonzero
      refine hj (g, g') (Finset.mk_mem_product hg hg') kernel_nonzero ?_
      obtain ⟨m, hm⟩ := Quotient.exact heq
      have h1 : ((m : A.G) * ((a * g' : A.N i) : A.G)) • z = ((a * g : A.N i) : A.G) • z := by
        rw [mul_smul]; exact hm
      have h2 := (A.principal.trans z (((a * g : A.N i) : A.G) • z) (mem_univ _)
        (A.principal.inv _ z)).unique h1 rfl
      have h3 : (m : A.G) = (a : A.G) * ((g : A.G) * (g' : A.G)⁻¹) * (a : A.G)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq.2 h2, Subgroup.coe_mul, Subgroup.coe_mul]; group
      have h4 := (A.residual.1 j).1.conj_mem _ (h3 ▸ m.2) (a : A.G)⁻¹
      simpa [mul_assoc] using h4
    have hB : ∀ w ∈ B.image (fun g : A.N i => (Quotient.mk'' ((a * g) • z) : A.finite_intermediate_fields j)),
        A.borel_step hij w = Quotient.mk'' z := by
      intro w hw
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hw
      exact h_inner_bound_2.inv _ _
    calc ∑ g ∈ B, ‖s j ((a * g) • z)‖ ^ 2
          = ∑ w ∈ B.image (fun g : A.N i => (Quotient.mk'' ((a * g) • z) : A.finite_intermediate_fields j)), ‖f j w‖ ^ 2 :=
          (Finset.sum_image (f := fun w => ‖f j w‖ ^ 2) h_last_20).symm
      _ ≤ max C₀ 0 * Real.exp (L (Quotient.mk'' z)) := ((hf j hij).2.1) _ hz _ hB
  have hM : 0 < C₁ * V.degree_2 := by
    obtain ⟨j, h, hd⟩ := delta_neighborhood.exists
    obtain ⟨w, -, -, hw⟩ := (hf j h).2.2 hd
    by_contra hneg
    have : C₁ * V.degree_2 * ‖f j w‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (sq_nonneg _)
    linarith
  have hc' : 0 < Real.sqrt (c / (C₁ * V.degree_2)) := Real.sqrt_pos.2 (div_pos hc hM)
  have h_vanishing_graded : ∃ᶠ j in atTop, ∃ z, (Quotient.mk'' z : A.finite_intermediate_fields i) ∈ V.Ω ∧ V.p (Quotient.mk'' z) ∈ K' ∧
      Real.sqrt (c / (C₁ * V.degree_2)) ≤ ‖s j z‖ := by
    refine delta_neighborhood.mono fun j ⟨h, hd⟩ => ?_
    obtain ⟨w, hf_witness_2, hwK, hwc⟩ := (hf j h).2.2 hd
    obtain ⟨z, rfl⟩ := Quotient.mk''_surjective w
    refine ⟨z, hf_witness_2, hwK, ?_⟩
    have hle : c / (C₁ * V.degree_2) ≤ ‖f j (Quotient.mk'' z)‖ ^ 2 := by
      rw [div_le_iff₀ hM]; linarith
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg _))
  exact h_intro_130 k (A.finite_intermediate_fields i) A.Z (A.N i) V Quotient.mk'' L K' (max C₀ 0) (Real.sqrt (c / (C₁ * V.degree_2))) s hV.1
    assoc_prime_loc h_continuous_8 hK' hc' non_splitting_chain hsum h_vanishing_graded

end bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
