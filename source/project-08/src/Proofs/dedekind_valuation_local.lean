import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace curve_valuation_bijection

open CategoryTheory AlgebraicGeometry Topology IntermediateField

variable {F : Type} [Field F] (C : smooth_proper_integral_curve F)

lemma adjoin_subalgebra (h_etale_field : etal_specialization_property) (h_c0_le_n : noetherian_integrally_closed_transcendental) (e_le_c : derivation_jacobian_etale) (x : C.X) :
    ∃ (U : C.X.Opens) (B : Subalgebra F C.field) (z : C.field), x ∈ U ∧
      (B : Set C.field) = automorphic_product_span U ∧ IsDedekindDomain B ∧ IsFractionRing B C.field ∧
      Transcendental F z ∧ FiniteDimensional F⟮z⟯ C.field := by
  obtain ⟨U, B, z, hx, -, hB, hc⟩ :=
    e_le_c F C.field C.X C.hom (RingEquiv.refl _) (fun _ => rfl) x
  have h_field_bound := h_c0_le_n F C.field B z hc
  obtain ⟨hfr, hz, het⟩ := hc
  have base_change_fiber : IsFractionRing B.val.range C.field := by rw [Subalgebra.range_val]; exact hfr
  obtain ⟨normalized_ratio_eq_p, hsep, hfin, -⟩ := h_etale_field F B C.field ⟨z, hz⟩ B.val het h_field_bound.2.2.2 base_change_fiber
  have h_valuation_elem := normalized_ratio_eq_p.is_dedekind_domain
  rw [Subalgebra.range_val] at h_valuation_elem
  refine ⟨U, B, z, hx, ?_, h_valuation_elem, hfr, hsep.1, hfin⟩
  rw [hB]
  ext f
  simp

lemma valuation_monotone_on_specialization {x y : C.X} (h : x ⤳ y) : stalk_subring_function_field y ≤ stalk_subring_function_field x := by
  rintro f ⟨a, rfl⟩
  refine ⟨(C.X.presheaf.stalkSpecializes h).hom a, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra]
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]

lemma valuation_at_generic_point_is_top : stalk_subring_function_field (genericPoint C.X) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  refine ⟨f, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra, TopCat.Presheaf.stalkSpecializes_refl]
  rfl

lemma valuation_subring_characterization_dedekind_valuation_local_properties (hO : dedekind_valuation_properties) (h_etale_field : etal_specialization_property) (h_c0_le_n : noetherian_integrally_closed_transcendental) (hS : generic_point_open_characterization)
    (e_le_c : derivation_jacobian_etale) (x : C.X) (W : ValuationSubring C.field) (hW : unit_closed_subset W (stalk_subring_function_field x)) :
    W.toSubring = stalk_subring_function_field x ∧ (W ≠ ⊤ → IsCoatom W) := by
  obtain ⟨U, B, z, hx, hB, h_valuation_elem, hfr, -, -⟩ := adjoin_subalgebra C h_etale_field h_c0_le_n e_le_c x
  have hgen : genericPoint C.X ∈ U :=
    ((genericPoint_spec C.X).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩
  have hb_ne_zero : ∀ f ∈ B, f ∈ stalk_subring_function_field x := fun f hf =>
    ((hS F C.X C.hom U hgen).2.1 f).1 (hB ▸ hf) x hx
  have h_is_dedekind : IsDedekindDomain B.toSubring := h_valuation_elem
  have base_change_fiber : IsFractionRing B.toSubring C.field := hfr
  have h_wronskian_vanish : ((B.toSubring : Subring C.field) : Set C.field) ⊆ W := fun f hf => hW.1 (hb_ne_zero f hf)
  obtain ⟨hunit, h_unit_property⟩ := (hO C.field B.toSubring h_is_dedekind base_change_fiber).2.2 W h_wronskian_vanish
  refine ⟨?_, fun kernel_nonzero => (h_unit_property kernel_nonzero).2⟩
  ext f
  constructor
  · intro hf
    obtain ⟨s, hs, boolean_component_weight, approximation_bound_transfer⟩ := hunit f hf
    have hs0 : s ≠ 0 := by rintro rfl; simp at boolean_component_weight
    have hinv : s⁻¹ ∈ stalk_subring_function_field x := hW.2 s (hb_ne_zero s hs) boolean_component_weight
    have : f = s⁻¹ * (s * f) := by field_simp
    rw [this]
    exact (stalk_subring_function_field x).mul_mem hinv (hb_ne_zero _ approximation_bound_transfer)
  · intro hf
    exact hW.1 hf

lemma existence_valuation_subring_over (hS : generic_point_open_characterization) (x : C.X) :
    ∃ W : ValuationSubring C.field, unit_closed_subset W (stalk_subring_function_field x) ∧ Over F W := by
  obtain ⟨W, hle, hloc⟩ :=
    (LocalSubring.range (algebraMap (C.X.presheaf.stalk x) C.field)).exists_le_valuationSubring
  have hdom : unit_closed_subset W (stalk_subring_function_field x) := by
    refine ⟨fun f hf => hle hf, fun f hf boolean_component_weight => ?_⟩
    have hu : IsUnit (Subring.inclusion hle ⟨f, hf⟩) :=
      (ValuationSubring.valuation_eq_one_iff W _).mpr boolean_component_weight
    obtain ⟨b, hb⟩ := (hloc.map_nonunit _ hu).exists_right_inv
    have hb' : f * (b : C.field) = 1 := congrArg Subtype.val hb
    rw [← eq_inv_of_mul_eq_one_right hb']
    exact b.2
  refine ⟨W, hdom, fun c => hdom.1 ?_⟩
  have h1 := (hS F C.X C.hom ⊤ trivial).1 c
  exact ((hS F C.X C.hom ⊤ trivial).2.1 _).1 h1 x trivial

end curve_valuation_bijection

theorem main_result_20 : valuation_chain_six_hypotheses := by
  intro hO h_etale_field h_c0_le_n hCe hS e_le_c F _ C
  refine ⟨?_, ?_⟩
  · obtain ⟨-, -, z, -, -, -, -, hz, hfin⟩ :=
      curve_valuation_bijection.adjoin_subalgebra C h_etale_field h_c0_le_n e_le_c (genericPoint C.X)
    exact ⟨z, hz, hfin⟩
  choose h_valuation_2 hWx over_field using curve_valuation_bijection.existence_valuation_subring_over C hS
  have heq : ∀ x, (h_valuation_2 x).toSubring = stalk_subring_function_field x := fun x =>
    (curve_valuation_bijection.valuation_subring_characterization_dedekind_valuation_local_properties C hO h_etale_field h_c0_le_n hS e_le_c x (h_valuation_2 x) (hWx x)).1
  let g : C.X → {W : ValuationSubring C.field // Over F W} := fun x => ⟨h_valuation_2 x, over_field x⟩
  have hinj : Function.Injective g := by
    intro x y hxy
    have h_eval_eq : h_valuation_2 x = h_valuation_2 y := congrArg Subtype.val hxy
    refine (hCe F C.X C.hom (h_valuation_2 x) (over_field x)).unique (hWx x) ?_
    rw [h_eval_eq]
    exact hWx y
  have hsurj : Function.Surjective g := by
    rintro ⟨W, hW⟩
    obtain ⟨x, hx, -⟩ := hCe F C.X C.hom W hW
    refine ⟨x, Subtype.ext (ValuationSubring.toSubring_injective ?_)⟩
    rw [heq, (curve_valuation_bijection.valuation_subring_characterization_dedekind_valuation_local_properties C hO h_etale_field h_c0_le_n hS e_le_c x W hx).1]
  refine ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, fun x => ⟨heq x, fun kernel_nonzero => ?_⟩⟩
  change h_valuation_2 x ≠ ⊤ at kernel_nonzero
  refine ⟨?_, ?_⟩
  · rw [← closure_subset_iff_isClosed]
    intro y hy
    rw [← specializes_iff_mem_closure] at hy
    have hle : h_valuation_2 y ≤ h_valuation_2 x := by
      intro f hf
      have hf' : f ∈ stalk_subring_function_field y := by rw [← heq]; exact hf
      have := curve_valuation_bijection.valuation_monotone_on_specialization C hy hf'
      rw [← heq] at this
      exact this
    have h_smul_eq_2 : h_valuation_2 y ≠ ⊤ := fun h => kernel_nonzero (top_le_iff.mp (h ▸ hle))
    have h_subring_char := (curve_valuation_bijection.valuation_subring_characterization_dedekind_valuation_local_properties C hO h_etale_field h_c0_le_n hS e_le_c y (h_valuation_2 y) (hWx y)).2 h_smul_eq_2
    have : h_valuation_2 y = h_valuation_2 x := by
      rcases hle.lt_or_eq with hlt | h
      · exact absurd (h_subring_char.2 _ hlt) kernel_nonzero
      · exact h
    exact hinj (Subtype.ext this)
  · rintro rfl
    apply kernel_nonzero
    apply ValuationSubring.toSubring_injective
    rw [heq, curve_valuation_bijection.valuation_at_generic_point_is_top]
    rfl

end bounded_height_framework.smooth_proper_integral_curve
