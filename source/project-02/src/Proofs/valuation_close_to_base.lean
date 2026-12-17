import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace valuation_close_to_base

open bounded_height_framework.height_bound_conjectures_2.Field (field_membership_via_valuation_subring)

theorem val_algebraMap_eq_id {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (c : F) (hc : c ≠ 0) :
    W.valuation (algebraMap F K c) = 1 := by
  have hu : IsUnit (⟨algebraMap F K c, hW c⟩ : W) := by
    refine ⟨⟨⟨_, hW c⟩, ⟨_, hW c⁻¹⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      change algebraMap F K c * algebraMap F K c⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    · apply Subtype.ext
      change algebraMap F K c⁻¹ * algebraMap F K c = 1
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  exact (W.valuation_eq_one_iff _).mp hu

theorem derivative_approximates_val {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c : F) (hc : c ≠ 0)
    (h : W.valuation (s - algebraMap F K c) < 1) : W.valuation s = 1 := by
  have h1 := val_algebraMap_eq_id W hW c hc
  have h2 := Valuation.map_add_eq_of_lt_right (v := W.valuation) (x := s - algebraMap F K c)
    (y := algebraMap F K c) (by rwa [h1])
  rwa [sub_add_cancel, h1] at h2

theorem mem_valuation_subring_of_close_to_base {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c : F)
    (h : W.valuation (s - algebraMap F K c) < 1) : s ∈ W := by
  have := add_mem ((W.valuation_le_one_iff _).1 h.le) (hW c)
  rwa [sub_add_cancel] at this

theorem close_to_base_unique {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c d : F)
    (hc : W.valuation (s - algebraMap F K c) < 1)
    (hd : W.valuation (s - algebraMap F K d) < 1) : c = d := by
  by_contra kernel_nonzero
  have h := Valuation.map_sub_lt W.valuation hd hc
  have e : s - algebraMap F K d - (s - algebraMap F K c) = algebraMap F K (c - d) := by
    rw [map_sub]; ring
  rw [e, val_algebraMap_eq_id W hW _ (sub_ne_zero.mpr kernel_nonzero)] at h
  exact lt_irrefl _ h

theorem approximation_ratio_close {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s g : K) (a b : F) (ha : a ≠ 0)
    (hs : W.valuation s = 1) (hsa : W.valuation (s - algebraMap F K a) < 1)
    (quadratic_form_bound_by_rank : W.valuation (s * g - algebraMap F K b) < 1) :
    W.valuation (g - algebraMap F K (b / a)) < 1 := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have ha' : algebraMap F K a ≠ 0 := (map_ne_zero _).mpr ha
  have key : g - algebraMap F K (b / a) = s⁻¹ * ((s * g - algebraMap F K b) -
      algebraMap F K (b / a) * (s - algebraMap F K a)) := by
    rw [map_div₀]; field_simp; ring
  rw [key, map_mul, map_inv₀, hs, inv_one, one_mul]
  refine Valuation.map_sub_lt _ quadratic_form_bound_by_rank ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le ((W.valuation_le_one_iff _).2 (hW _))).trans_lt hsa

end valuation_close_to_base

theorem valuation_close_to_base : implies_multi_hypothesis_d := by
  intro hB h_weighted_bound_6 hV F _ _ C x j hx
  classical
  obtain ⟨h_le_hi, -, hG, e0, he0⟩ := hB.words' F C
  have h_prob : transcendental_extension_field_extension_valuation F C.field := h_le_hi.1
  have ht : ∃ t, (j t).order = 1 := hx.1
  have hPL := (hB.main_hypotheses_bundle F C.field C.genus_2 j hG ht).1
  obtain ⟨residual_vector, hy0, h_residual_vector⟩ := hB.has_neg_order_element F C.field C.genus_2 j hG ht
  obtain ⟨n, hn, quadratic_form_real_part_nonnegativity⟩ : ∃ n : ℕ, (j residual_vector).order = -(n : ℤ) ∧ 0 < n :=
    ⟨(-(j residual_vector).order).toNat, by omega, by omega⟩
  obtain ⟨pred_trace, -, hA⟩ := h_weighted_bound_6 F C.field C.genus_2 j hG ht residual_vector n hy0 hn quadratic_form_real_part_nonnegativity
  have h_periodic_affine := (hB.transcendental_valuation F C.field h_prob residual_vector pred_trace).1.1
  have h_second_intro := hB.valuation_props C.field (convex_closure F residual_vector).toSubring h_periodic_affine.is_dedekind_domain_2 h_periodic_affine.fraction
  have ring_hom_to_complex_injective : Function.Injective j := j.toRingHom.injective
  have mem : ∀ f, Field.field_membership_via_valuation_subring j f → j f ∈ valuation_adjoin_subalgebra j :=
    fun f hf => Algebra.subset_adjoin ⟨f, hf, rfl⟩
  have off : ∀ f (a : valuation_adjoin_subalgebra j), j f = a.1 → Field.field_membership_via_valuation_subring j f := by
    intro f a h
    obtain ⟨f', hf', h'⟩ := (hPL a.1).1 a.2
    rwa [ring_hom_to_complex_injective (h'.trans h.symm)] at hf'
  have hPx : ∀ f, f ∈ (e0 x).1 ↔ 0 ≤ (j f).order := by
    intro f
    rw [hx.2 f, ← he0 x]
    rfl
  have residual_vector_prop : residual_vector ∉ (e0 x).1 := by rw [hPx]; exact not_le.mpr h_residual_vector
  have r_ne_top : ∀ W ∈ nonempty_extension_existence_valuation_ideal_multiplicative_properties F C.field, W ≠ ⊤ := by
    rintro W ⟨-, inv_decomp_hypotheses⟩ rfl
    obtain ⟨c, hc⟩ := inv_decomp_hypotheses residual_vector (ValuationSubring.mem_top _)
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hc
    rcases hc with hc | hc
    · rw [sub_eq_zero] at hc
      rw [hc] at residual_vector_prop
      exact residual_vector_prop ((e0 x).2.1 c)
    · exact hc (ValuationSubring.mem_top _)
  have key : ∀ W : ValuationSubring C.field, (∀ f, Field.field_membership_via_valuation_subring j f → f ∈ W) →
      ∀ g ∈ W, ∃ s, Field.field_membership_via_valuation_subring j s ∧ W.valuation s = 1 ∧ Field.field_membership_via_valuation_subring j (s * g) := by
    intro W hW g hg
    obtain ⟨s, hs, hs1, hsg⟩ :=
      (h_second_intro.2.2 W (fun f hf => hW f ((hA f).1 hf))).1 g hg
    exact ⟨s, (hA s).1 hs, hs1, (hA _).1 hsg⟩
  have complex_sign_to_zmod2 : ∀ (y : C.pointed_stalk_hom) (χ : valuation_adjoin_subalgebra j →ₐ[F] F), is_homogeneous_value j y χ ↔
      ∀ f (hf : Field.field_membership_via_valuation_subring j f),
        (e0 y).1.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1 := by
    intro y χ
    have frame_derivative_formula := (hV F C y.sequence_term (e0 y).1 (he0 y)).1
    constructor
    · intro h f hf
      exact (frame_derivative_formula _).1 (h f ⟨j f, mem f hf⟩ rfl)
    · intro h f a bilinear_form_add_left_pointwise_product_bilinear_shift
      have hf := off f a bilinear_form_add_left_pointwise_product_bilinear_shift
      obtain rfl : a = ⟨j f, mem f hf⟩ := Subtype.ext bilinear_form_add_left_pointwise_product_bilinear_shift.symm
      exact (frame_derivative_formula _).2 (h f hf)
  have independent_set_extension_defect_element : ∀ (y : C.pointed_stalk_hom) (χ χ' : valuation_adjoin_subalgebra j →ₐ[F] F),
      is_homogeneous_value j y χ → is_homogeneous_value j y χ' → χ = χ' := by
    intro y χ χ' h h'
    rw [complex_sign_to_zmod2] at h h'
    refine AlgHom.ext fun a => ?_
    obtain ⟨f, hf, bilinear_form_add_left_pointwise_product_bilinear_shift⟩ := (hPL a.1).1 a.2
    obtain rfl : a = ⟨j f, mem f hf⟩ := Subtype.ext bilinear_form_add_left_pointwise_product_bilinear_shift.symm
    exact valuation_close_to_base.close_to_base_unique _ (e0 y).2.1 f _ _ (h f hf) (h' f hf)
  have le_of_log_le_log : ∀ (W W' : ValuationSubring C.field) (χ : valuation_adjoin_subalgebra j →ₐ[F] F),
      (∀ c : F, algebraMap F _ c ∈ W) → (∀ c : F, algebraMap F _ c ∈ W') →
      (∀ f (hf : Field.field_membership_via_valuation_subring j f), W.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1) →
      (∀ f (hf : Field.field_membership_via_valuation_subring j f), W'.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1) →
      W ≤ W' := by
    intro W W' χ hW hW' h h' g hg
    obtain ⟨s, hs, hs1, hsg⟩ :=
      key W (fun f hf => valuation_close_to_base.mem_valuation_subring_of_close_to_base W hW f _ (h f hf)) g hg
    have ha : χ ⟨j s, mem s hs⟩ ≠ 0 := by
      intro h0
      have := h s hs
      rw [h0, map_zero, sub_zero, hs1] at this
      exact lt_irrefl _ this
    have h_s1_ne_zero := valuation_close_to_base.derivative_approximates_val W' hW' s _ ha (h' s hs)
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs1
    have sg_in_submodule : s * g ∈ W' := valuation_close_to_base.mem_valuation_subring_of_close_to_base W' hW' _ _ (h' _ hsg)
    rw [← W'.valuation_le_one_iff] at sg_in_submodule ⊢
    have e : g = s * g * s⁻¹ := by
      rw [mul_comm s g, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [e, map_mul, map_inv₀, h_s1_ne_zero, inv_one, mul_one]
    exact sg_in_submodule
  let ψ : convex_closure F residual_vector →ₐ[F] valuation_adjoin_subalgebra j :=
    (j.comp (convex_closure F residual_vector).val).codRestrict (valuation_adjoin_subalgebra j)
      (fun a => mem a.1 ((hA a.1).1 a.2))
  have h_sum_bound_3 : Function.Bijective ψ := by
    refine ⟨fun a b h => Subtype.ext (ring_hom_to_complex_injective (a₁ := a.1) (a₂ := b.1) (congrArg Subtype.val h)),
      fun a => ?_⟩
    obtain ⟨f, hf, bilinear_form_add_left_pointwise_product_bilinear_shift⟩ := (hPL a.1).1 a.2
    exact ⟨⟨f, (hA f).2 hf⟩, Subtype.ext bilinear_form_add_left_pointwise_product_bilinear_shift⟩
  let alg_equiv_2 := AlgEquiv.ofBijective ψ h_sum_bound_3
  have weighted_finsupp_sum_def : ∀ y : C.pointed_stalk_hom, y ≠ x → ∃ χ, is_homogeneous_value j y χ := by
    intro y hyx
    have h_is_open_w : ∀ c : F, algebraMap F _ c ∈ (e0 y).1 := (e0 y).2.1
    have h_e0_snd := (e0 y).2.2
    have kernel_nonzero : (e0 y).1 ≠ (e0 x).1 := fun h => hyx (e0.injective (Subtype.ext h))
    have co_intertwining := ((hB.ramification_filtration F C.field h_prob).2.2.2 (e0 y).1 h_is_open_w).1 (r_ne_top _ (e0 y).2)
    have hnle : ¬ (e0 y).1 ≤ (e0 x).1 :=
      fun h => r_ne_top _ (e0 x).2 (co_intertwining.2.2 _ (lt_of_le_of_ne h kernel_nonzero))
    obtain ⟨z, h_witness_141, hzx⟩ := SetLike.not_le_iff_exists.mp hnle
    have hz : (j z).order < 0 := by rw [hPx] at hzx; exact not_le.mp hzx
    have hsub : ∀ f, Field.field_membership_via_valuation_subring j f → f ∈ (e0 y).1 := fun f hf => hf _ h_is_open_w ⟨z, h_witness_141, hz⟩
    let W := (e0 y).1
    let ι : F →+* W := (algebraMap F C.field).codRestrict W h_is_open_w
    let r := IsLocalRing.residue W
    have hbij : Function.Bijective (r.comp ι) := by
      refine ⟨(r.comp ι).injective, fun q => ?_⟩
      obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective q
      obtain ⟨c, hc⟩ := h_e0_snd w.1 w.2
      refine ⟨c, Ideal.Quotient.eq.2 ?_⟩
      rw [W.valuation_lt_one_iff]
      change W.valuation (algebraMap F _ c - w.1) < 1
      rw [Valuation.map_sub_swap]
      exact hc
    let σ := RingEquiv.ofBijective (r.comp ι) hbij
    let ρ : W →+* F := σ.symm.toRingHom.comp r
    have hρ : ∀ w : W, W.valuation (w.1 - algebraMap F _ (ρ w)) < 1 := by
      intro w
      have h1 : r (ι (ρ w)) = r w := σ.apply_symm_apply (r w)
      have h2 := (W.valuation_lt_one_iff _).1 (Ideal.Quotient.eq.1 h1)
      rw [Valuation.map_sub_swap]
      exact h2
    let inc : convex_closure F residual_vector →+* W :=
      ((convex_closure F residual_vector).val : convex_closure F residual_vector →+* C.field).codRestrict W
        (fun a => hsub a.1 ((hA a.1).1 a.2))
    let tau_comp_chi : valuation_adjoin_subalgebra j →+* F := ρ.comp (inc.comp alg_equiv_2.symm.toAlgHom.toRingHom)
    let χ : valuation_adjoin_subalgebra j →ₐ[F] F :=
      { tau_comp_chi with
        commutes' := fun c => by
          change ρ (inc (alg_equiv_2.symm (algebraMap F _ c))) = c
          rw [AlgEquiv.commutes]
          exact σ.symm_apply_apply c }
    refine ⟨χ, (complex_sign_to_zmod2 y χ).2 fun f hf => ?_⟩
    have e : alg_equiv_2.symm ⟨j f, mem f hf⟩ = ⟨f, (hA f).2 hf⟩ := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    change W.valuation (f - algebraMap F _ (ρ (inc (alg_equiv_2.symm ⟨j f, mem f hf⟩)))) < 1
    rw [e]
    exact hρ ⟨f, hsub f hf⟩
  have E2 : ∀ χ : valuation_adjoin_subalgebra j →ₐ[F] F, ∃ y : C.pointed_stalk_hom, y ≠ x ∧ is_homogeneous_value j y χ := by
    intro χ
    let h_mult_submult : convex_closure F residual_vector →ₐ[F] F := χ.comp ψ
    obtain ⟨B, hAB, h_zero_locus_prop⟩ := Ideal.image_subset_nonunits_valuationSubring
      (A := (convex_closure F residual_vector).toSubring) (RingHom.ker (h_mult_submult : convex_closure F residual_vector →+* F))
      (RingHom.ker_ne_top _)
    have h_ball_open : ∀ c : F, algebraMap F _ c ∈ B :=
      fun c => hAB ((convex_closure F residual_vector).algebraMap_mem c)
    have box_extension_bound : ∀ f (hf : Field.field_membership_via_valuation_subring j f),
        B.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1 := by
      intro f hf
      rw [← ValuationSubring.mem_nonunits_iff]
      refine h_zero_locus_prop ⟨(⟨f, (hA f).2 hf⟩ - algebraMap F (convex_closure F residual_vector) (χ ⟨j f, mem f hf⟩) :
        convex_closure F residual_vector), ?_, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub]
      change h_mult_submult ⟨f, _⟩ - h_mult_submult (algebraMap F _ _) = 0
      rw [AlgHom.commutes, sub_eq_zero]
      rfl
    have valuation_lt_one_5 : ∀ g ∈ B, ∃ c : F, B.valuation (g - algebraMap F _ c) < 1 := by
      intro g hg
      obtain ⟨s, hs, hs1, hsg⟩ :=
        key B (fun f hf => valuation_close_to_base.mem_valuation_subring_of_close_to_base B h_ball_open f _ (box_extension_bound f hf)) g hg
      have ha : χ ⟨j s, mem s hs⟩ ≠ 0 := by
        intro h0
        have := box_extension_bound s hs
        rw [h0, map_zero, sub_zero, hs1] at this
        exact lt_irrefl _ this
      exact ⟨_, valuation_close_to_base.approximation_ratio_close B h_ball_open s g _ _ ha hs1 (box_extension_bound s hs) (box_extension_bound _ hsg)⟩
    let y := e0.symm ⟨B, h_ball_open, valuation_lt_one_5⟩
    have hy : (e0 y).1 = B := by simp [y]
    refine ⟨y, fun h => ?_, (complex_sign_to_zmod2 y χ).2 (by rw [hy]; exact box_extension_bound)⟩
    have : residual_vector ∈ (e0 x).1 := by
      rw [← h, hy]; exact hAB ((hA residual_vector).2 hy0)
    exact residual_vector_prop this
  have derivation_integrality : ∀ (y y' : C.pointed_stalk_hom) (χ : valuation_adjoin_subalgebra j →ₐ[F] F),
      is_homogeneous_value j y χ → is_homogeneous_value j y' χ → y = y' := by
    intro y y' χ h h'
    rw [complex_sign_to_zmod2] at h h'
    exact e0.injective (Subtype.ext (le_antisymm (le_of_log_le_log _ _ χ (e0 y).2.1 (e0 y').2.1 h h')
      (le_of_log_le_log _ _ χ (e0 y').2.1 (e0 y).2.1 h' h)))
  choose fwd h_remaining_cond using fun y : {y : C.pointed_stalk_hom // y ≠ x} => weighted_finsupp_sum_def y.1 y.2
  refine ⟨Equiv.ofBijective fwd ⟨fun a b hab => Subtype.ext
    (derivation_integrality _ _ _ (h_remaining_cond a) (by rw [hab]; exact h_remaining_cond b)), fun χ => ?_⟩,
    fun y χ => ⟨fun h => independent_set_extension_defect_element _ _ _ h (h_remaining_cond y), fun h => by rw [h]; exact h_remaining_cond y⟩⟩
  obtain ⟨y, hyx, hy⟩ := E2 χ
  exact ⟨⟨y, hyx⟩, independent_set_extension_defect_element _ _ _ (h_remaining_cond _) hy⟩

end bounded_height_framework.smooth_proper_integral_curve
