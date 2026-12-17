import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace opaque_implication_g_holds

theorem laurent_series_equiv_order_leading_coeff {F : Type} [Field F] {μ : Fˣ} {Φ : LaurentSeries F ≃ₐ[F] LaurentSeries F}
    (hΦ : integral_covering_and_lifting.graded_automorphism μ Φ) (y : LaurentSeries F) :
    (Φ y).order = y.order ∧ (Φ y).leadingCoeff = (μ : F) ^ y.order * y.leadingCoeff := by
  by_cases hy : y = 0
  · subst hy
    simp
  have h := hΦ y.order y (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
  have hc : y.coeff y.order ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_eq]
    exact fun h0 => hy (HahnSeries.leadingCoeff_eq_zero.1 h0)
  have forall_degree_cond : (Φ y).coeff y.order ≠ 0 := by
    rw [h.2]
    exact mul_ne_zero (Units.ne_zero _) hc
  have kernel_nonzero : Φ y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero forall_degree_cond
  have add_order_eq_n : (Φ y).order = y.order := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero forall_degree_cond) ?_
    by_contra hlt
    have h0 := h.1 _ (not_le.1 hlt)
    rw [← HahnSeries.leadingCoeff_eq] at h0
    exact kernel_nonzero (HahnSeries.leadingCoeff_eq_zero.1 h0)
  refine ⟨add_order_eq_n, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, add_order_eq_n, h.2, HahnSeries.leadingCoeff_eq, Units.val_zpow_eq_zpow_val]

end opaque_implication_g_holds

theorem opaque_implication_g_holds : prop_implication_g_field_extension_valuation_2 := by
  intro hB hA hK hF F K _ _ _ _ g w O j hO hG ht T I hI hW
  obtain ⟨V, φ, hfoc, J, left_kernel_of_one_minus_eps, hfin, h_product_bound_7⟩ := hW
  have h_weyl_norm : pairwise_condition_abbreviation g w.1 φ := hfoc.1
  obtain ⟨μ, Φ, hΦ, h_measure_exists, hex⟩ := hA F K g w O j hO hG ht V φ h_weyl_norm
  have hf_first_component := (hF F K g w O j hO hG ht V φ hfoc).1
  have aeval_homogeneous_scaling_span_integrality_transcendence := (hK F K g w O j hO hG ht V φ h_weyl_norm φ.1 (by simp)).1
  have hPL := (hB.main_hypotheses_bundle F K g j hG ht).1
  have hoff : ∀ f, bounded_height_framework.height_bound_conjectures_2.Field.field_membership_via_valuation_subring j f → j f ∈ valuation_adjoin_subalgebra j :=
    fun f hf => Algebra.subset_adjoin ⟨f, hf, rfl⟩
  let e0 : convex_closure O φ.1 →ₐ[O] valuation_adjoin_subalgebra j :=
    { toFun := fun c => ⟨j c.1, hoff _ ((hf_first_component c.1).1 c.2).1⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp
      commutes' := fun r => Subtype.ext (j.commutes (r : F)) }
  have he0 : ∀ c, ((e0 c : valuation_adjoin_subalgebra j) : LaurentSeries F) = j c.1 := fun c => rfl
  have hinj : Function.Injective e0 := fun a b h =>
    Subtype.ext ((j : K →+* LaurentSeries F).injective (show j a.1 = j b.1 by rw [← he0, ← he0, h]))
  let e := AlgEquiv.ofInjective e0 hinj
  have he : ∀ c, ((e c : valuation_adjoin_subalgebra j) : LaurentSeries F) = j c.1 := fun c => rfl
  let ι : valuation_adjoin_subalgebra j →ₐ[F] LaurentSeries F :=
    (Φ : LaurentSeries F →ₐ[F] LaurentSeries F).comp (valuation_adjoin_subalgebra j).val
  have hι : ∀ a, ι a = Φ a.1 := fun a => rfl
  have h_exists_7 : ∀ a : valuation_adjoin_subalgebra j, a ∈ e0.range ↔ ∀ m, w.1 ((ι a).coeff m) ≤ 1 := by
    intro a
    obtain ⟨f, hf, bilinear_form_add_left_pointwise_product_bilinear_shift⟩ := (hPL a.1).1 a.2
    rw [AlgHom.mem_range, hι, ← bilinear_form_add_left_pointwise_product_bilinear_shift]
    constructor
    · rintro ⟨c, hc⟩
      have hcf : c.1 = f :=
        (j : K →+* LaurentSeries F).injective (show j c.1 = j f by rw [← he0, hc, bilinear_form_add_left_pointwise_product_bilinear_shift])
      exact (h_measure_exists f hf).1 (hcf ▸ ((hf_first_component c.1).1 c.2).2)
    · intro hb
      exact ⟨⟨f, (hf_first_component f).2 ⟨hf, (h_measure_exists f hf).2 hb⟩⟩, Subtype.ext bilinear_form_add_left_pointwise_product_bilinear_shift⟩

  have hIJ : I.comap e0.range.val = J.map (e : convex_closure O φ.1 →+* e0.range) := by
    have key : ∀ c, e c ∈ I.comap e0.range.val ↔ c ∈ J := fun c => by
      rw [Ideal.mem_comap, left_kernel_of_one_minus_eps]
      exact hI c.1 _ (he c).symm
    refine le_antisymm (fun b hb => ?_) (Ideal.map_le_iff_le_comap.2 fun c hc => (key c).2 hc)
    have hb' : e (e.symm b) ∈ I.comap e0.range.val := by rwa [e.apply_symm_apply]
    have := Ideal.mem_map_of_mem (e : convex_closure O φ.1 →+* e0.range) ((key _).1 hb')
    simpa using this
  let q := Ideal.quotientEquivAlg J (I.comap e0.range.val) e hIJ
  have h_deformation : Submodule.span F (e0.range : Set (valuation_adjoin_subalgebra j)) = ⊤ := by
    refine eq_top_iff.2 fun a _ => ?_
    obtain ⟨f, hf, bilinear_form_add_left_pointwise_product_bilinear_shift⟩ := (hPL a.1).1 a.2
    by_cases rational_in_zmultiples_implies_zero : f = 0
    · have : a = 0 := Subtype.ext (by rw [← bilinear_form_add_left_pointwise_product_bilinear_shift, rational_in_zmultiples_implies_zero, map_zero]; rfl)
      rw [this]
      exact Submodule.zero_mem _
    obtain ⟨κ, L, _, _, _, ρ, hV, h_normal_form, hcon, hgen, hnr, hfr⟩ := h_weyl_norm
    let D : bounded_height_framework.height_bound_conjectures_2.Field.extension_data_valuation_ring_integral_closure F K g :=
      { w := w, O := O.toSubring, V := V, κ := κ, L := L, ρ := ρ, φ := φ,
        mem := fun a => ⟨hO a, hV a⟩, surjective_cover := h_normal_form, constants := hcon, genus_2 := ⟨hG, hgen⟩,
        regular := ⟨hnr, hfr⟩ }
    obtain ⟨c, hc⟩ := (hB.regular F K g D).2.2.1 f
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, Valuation.zero_iff] at hc
      exact rational_in_zmultiples_implies_zero hc
    have hf' : bounded_height_framework.height_bound_conjectures_2.Field.field_membership_via_valuation_subring j (algebraMap F K c⁻¹ * f) := fun P hP hy =>
      mul_mem (hP _) (hf P hP hy)
    have hV' : algebraMap F K c⁻¹ * f ∈ V := by
      rw [← ValuationSubring.valuation_le_one_iff, map_mul]
      rw [hc, ← map_mul, ← map_mul, inv_mul_cancel₀ hc0, map_one, map_one]
    have hx : e0 ⟨algebraMap F K c⁻¹ * f, (hf_first_component _).2 ⟨hf', hV'⟩⟩ ∈ e0.range := ⟨_, rfl⟩
    have hax : a = c • e0 ⟨algebraMap F K c⁻¹ * f, (hf_first_component _).2 ⟨hf', hV'⟩⟩ := by
      rw [Algebra.smul_def]
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, he0, map_mul, j.commutes, ← mul_assoc,
        ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul, bilinear_form_add_left_pointwise_product_bilinear_shift]
    rw [hax]
    exact Submodule.smul_mem _ c (Submodule.subset_span hx)
  have := aeval_homogeneous_scaling_span_integrality_transcendence
  refine ⟨ι, μ, O.toSubring, e0.range, ⟨μ.ne_zero, fun f => ?_, fun k hk => ?_⟩, hO, h_exists_7, h_deformation,
    Algebra.Smooth.of_equiv e, Module.Finite.equiv q.toLinearEquiv,
    Algebra.FormallyUnramified.of_equiv q⟩
  · rw [hι, (opaque_implication_g_holds.laurent_series_equiv_order_leading_coeff hΦ f.1).1, (opaque_implication_g_holds.laurent_series_equiv_order_leading_coeff hΦ f.1).2]
    simp
  · obtain ⟨f, hf, add_order_eq_n, hlc, -⟩ := hex k hk.1
    exact ⟨Φ (j f.1), Submodule.subset_span ⟨⟨j f.1, hoff _ hf⟩, rfl⟩, add_order_eq_n, hlc,
      (h_measure_exists f.1 hf).1 f.2⟩

end bounded_height_framework.smooth_proper_integral_curve
