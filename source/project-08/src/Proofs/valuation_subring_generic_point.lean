import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace implication_chain_l_main

open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {F : Type} [Field F] (C : smooth_proper_integral_curve F)


lemma valuation_subring_antisymmetry_valuation_subring_generic_point_topology {K : Type} [Field K] {V W : ValuationSubring K}
    (h : unit_closed_subset W (V : Set K)) : V = W := by
  refine le_antisymm (fun f hf => h.1 hf) (fun f hf => ?_)
  rcases V.mem_or_inv_mem f with hV | hV
  · exact hV
  · by_cases h0 : f = 0
    · rw [h0]; exact V.zero_mem
    have hW : f⁻¹ ∈ W := h.1 hV
    have hu : IsUnit (⟨f⁻¹, hW⟩ : W) :=
      ⟨⟨⟨f⁻¹, hW⟩, ⟨f, hf⟩, Subtype.ext (inv_mul_cancel₀ h0),
        Subtype.ext (mul_inv_cancel₀ h0)⟩, rfl⟩
    have h1 := (W.valuation_eq_one_iff _).1 hu
    simpa using h.2 f⁻¹ hV h1


lemma generic_point_in_open_iff_nonempty (U : C.X.Opens) : genericPoint C.X ∈ U ↔ (U : Set C.X).Nonempty := by
  rw [← SetLike.mem_coe, (genericPoint_spec C.X).mem_open_set_iff U.isOpen, Set.univ_inter]

lemma field_element_in_image_of_generic_point (hL : curve_valuation_bijection) (f : C.field) :
    f ∈ stalk_subring_function_field (genericPoint C.X) := by
  obtain ⟨-, e, he⟩ := hL F C
  have htop : (e (genericPoint C.X)).1 = ⊤ := by
    by_contra h
    exact ((he _).2 h).2 rfl
  rw [← (he _).1, htop]
  exact ValuationSubring.mem_top f

lemma valuation_subring_lifted_to_point (hL : curve_valuation_bijection) (W : ValuationSubring C.field) (hW : Over F W) :
    ∃ x, stalk_subring_function_field x = W.toSubring := by
  obtain ⟨-, e, he⟩ := hL F C
  refine ⟨e.symm ⟨W, hW⟩, ?_⟩
  rw [← (he _).1, Equiv.apply_symm_apply]

lemma injective_valuation_subring_generic_point_topology (hL : curve_valuation_bijection) :
    Function.Injective (stalk_subring_function_field : C.X → Subring C.field) := by
  intro x y h
  obtain ⟨-, e, he⟩ := hL F C
  apply e.injective
  apply Subtype.ext
  apply ValuationSubring.ext
  intro f
  have h1 := congrArg (f ∈ ·) ((he x).1.trans (h.trans (he y).1.symm))
  exact Iff.of_eq h1

lemma valuation_subring_realized_in_open (hL : curve_valuation_bijection) (hS : generic_point_open_characterization) (U : C.X.Opens) (hU : IsAffineOpen U)
    (hg : genericPoint C.X ∈ U) (W : ValuationSubring C.field) (hW : automorphic_product_span U ⊆ W) :
    ∃ x ∈ U, stalk_subring_function_field x = W.toSubring := by
  obtain ⟨x, hx, hd⟩ := ((hS F C.X C.hom U hg).2.2 hU).2 W hW
  obtain ⟨-, e, he⟩ := hL F C
  refine ⟨x, hx, ?_⟩
  rw [← (he x).1] at hd ⊢
  rw [valuation_subring_antisymmetry_valuation_subring_generic_point_topology hd]

lemma clearing_denominator_single (hL : curve_valuation_bijection) (hS : generic_point_open_characterization) (U : C.X.Opens) (hU : IsAffineOpen U)
    (hg : genericPoint C.X ∈ U) (f : C.field) :
    ∃ s ∈ automorphic_product_span U, s ≠ 0 ∧ s * f ∈ automorphic_product_span U := by
  obtain ⟨s, hs, hs0, -, approximation_bound_transfer⟩ :=
    ((hS F C.X C.hom U hg).2.2 hU).1 _ hg f (field_element_in_image_of_generic_point C hL f)
  exact ⟨s, hs, hs0, approximation_bound_transfer⟩

def ring (hS : generic_point_open_characterization) (U : C.X.Opens) (hg : genericPoint C.X ∈ U) :
    Subalgebra F C.field where
  carrier := automorphic_product_span U
  mul_mem' {a b} ha hb := by
    have h := (hS F C.X C.hom U hg).2.1
    exact (h _).2 fun x hx => mul_mem ((h a).1 ha x hx) ((h b).1 hb x hx)
  add_mem' {a b} ha hb := by
    have h := (hS F C.X C.hom U hg).2.1
    exact (h _).2 fun x hx => add_mem ((h a).1 ha x hx) ((h b).1 hb x hx)
  algebraMap_mem' c := (hS F C.X C.hom U hg).1 c

lemma ring_membership_iff_pointwise (hS : generic_point_open_characterization) (U : C.X.Opens) (hg : genericPoint C.X ∈ U) (f : C.field) :
    f ∈ ring C hS U hg ↔ ∀ x ∈ U, f ∈ stalk_subring_function_field x :=
  (hS F C.X C.hom U hg).2.1 f

lemma equals_ring_submodule (hS : generic_point_open_characterization) (U : C.X.Opens) (hg : genericPoint C.X ∈ U) :
    C.section_space_on_open U = (ring C hS U hg).toSubmodule :=
  Submodule.span_eq (ring C hS U hg).toSubmodule




lemma ring_finite_type_over_field (hS : generic_point_open_characterization) (U : C.X.Opens) (hU : IsAffineOpen U)
    (hg : genericPoint C.X ∈ U) : Algebra.FiniteType F (ring C hS U hg) := by
  have e : U ≤ C.hom ⁻¹ᵁ ⊤ := fun x _ => trivial
  have h1 := C.hom.finiteType_appLE (isAffineOpen_top (Spec (.of F))) hU e
  have hiso : Function.Surjective (Scheme.ΓSpecIso (.of F)).inv.hom :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of F)).inv).2
  have h2 := h1.comp (RingHom.FiniteType.of_surjective _ hiso)
  let ψ : Γ(C.X, U) →+* ring C hS U hg :=
    (C.X.presheaf.germ U _ hg).hom.codRestrict (ring C hS U hg) (fun a => ⟨hg, a, rfl⟩)
  have hψ : Function.Surjective ψ := by
    rintro ⟨f, -, a, rfl⟩
    exact ⟨a, rfl⟩
  have h3 := h2.comp_surjective hψ
  have heq : algebraMap F (ring C hS U hg) = ψ.comp ((C.hom.appLE ⊤ U e).hom.comp
      (Scheme.ΓSpecIso (.of F)).inv.hom) := by
    ext c
    change kernel_derivation_subfield C.hom c = C.X.presheaf.germ U _ hg
      ((C.hom.app ⊤ ≫ C.X.presheaf.map (homOfLE e).op) ((Scheme.ΓSpecIso (.of F)).inv c))
    rw [CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
    rfl
  rw [← RingHom.finiteType_algebraMap, heq]
  exact h3

lemma localization_adjoin_instance (hL : curve_valuation_bijection) (hS : generic_point_open_characterization) (U : C.X.Opens) (hU : IsAffineOpen U)
    (hg : genericPoint C.X ∈ U) : IsFractionRing (ring C hS U hg) C.field := by
  refine IsFractionRing.of_field (R := ring C hS U hg) (K := C.field) fun z => ?_
  obtain ⟨s, hs, hs0, log_height_upper_bound_height_bounds_and_monotonicity⟩ := clearing_denominator_single C hL hS U hU hg z
  refine ⟨⟨s * z, log_height_upper_bound_height_bounds_and_monotonicity⟩, ⟨s, hs⟩, ?_⟩
  change z = s * z / s
  field_simp




lemma ring_is_dedekind_domain_valuation_subring_generic_point_topology [PerfectField F] (hP : ramification_filtration) (hL : curve_valuation_bijection) (hS : generic_point_open_characterization)
    (U : C.X.Opens) (hU : IsAffineOpen U) (hg : genericPoint C.X ∈ U) :
    IsDedekindDomain (ring C hS U hg) := by
  set A := ring C hS U hg with hA
  have := ring_finite_type_over_field C hS U hU hg
  have hN : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing F A
  refine isDedekindDomain_iff_isDiscreteValuationRing_atPrime.2 ⟨hN, fun P hP0 hPp => ?_⟩
  let B : Subring C.field := A.toSubring
  let P' : Ideal B := P
  have : P'.IsPrime := hPp
  let L := LocalSubring.ofPrime B P'
  obtain ⟨W, three_div_sqrt_t⟩ := L.exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := three_div_sqrt_t
  have h_w_bound_4 : ∀ a : A, (a : C.field) ∈ W := fun a => hle (LocalSubring.le_ofPrime _ _ a.2)
  have hunit : ∀ a : B, a ∉ P' → (a : C.field)⁻¹ ∈ W := by
    intro a ha
    obtain ⟨u, hu⟩ := IsLocalization.map_units (R := B) (M := P'.primeCompl) L.toSubring
      ⟨a, ha⟩
    have h2 : ((u⁻¹ : Units _) : L.toSubring).1 * (a : C.field) = 1 := by
      have := congrArg Subtype.val u.inv_mul
      rw [Subring.coe_mul, hu] at this
      exact this
    rw [inv_eq_of_mul_eq_one_left h2]
    exact hle ((u⁻¹ : Units _) : L.toSubring).2
  have hnon : ∀ a : B, a ∈ P' → W.valuation (a : C.field) < 1 := by
    intro a ha
    by_contra h
    have h1 : W.valuation (a : C.field) = 1 :=
      le_antisymm ((W.valuation_le_one_iff _).2 (h_w_bound_4 a)) (not_lt.1 h)
    have ha0 : (a : C.field) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hinv : (a : C.field)⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one])
    have hu : IsUnit (Subring.inclusion hle (algebraMap B L.toSubring a)) :=
      ⟨⟨_, ⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0), Subtype.ext (inv_mul_cancel₀ ha0)⟩, rfl⟩
    have hu' := (isUnit_map_iff (Subring.inclusion hle) _).1 hu
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (R := B) L.toSubring P' a).1 hu' ha
  obtain ⟨h_prob, -⟩ := hL F C
  have h_second_intro : Over F W := fun c => h_w_bound_4 (algebraMap F A c)
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have w_ne_top : W ≠ ⊤ := by
    rintro rfl
    have := (ValuationSubring.mem_nonunits_iff (A := ⊤)).2 (hnon p hp)
    rcases (ValuationSubring.mem_nonunits_iff_or _).1 this with h | h
    · exact hp0 (Subtype.ext h)
    · exact h (ValuationSubring.mem_top _)
  have h_component := (((hP F C.field h_prob).2.2.2 W h_second_intro).1 w_ne_top).1
  obtain ⟨x, hx, hxW⟩ := valuation_subring_realized_in_open C hL hS U hU hg W (fun f hf => h_w_bound_4 ⟨f, hf⟩)
  let φ : A →+* W := A.val.toRingHom.codRestrict W (fun a => h_w_bound_4 a)
  let _ : Algebra A W := φ.toAlgebra
  have hp_existence : IsLocalization P.primeCompl W := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      have hs0 : (s : C.field) ≠ 0 := by
        intro h0
        exact hs ((Subtype.ext h0 : s = 0) ▸ P.zero_mem)
      exact ⟨⟨_, ⟨_, hunit s hs⟩, Subtype.ext (mul_inv_cancel₀ hs0),
        Subtype.ext (inv_mul_cancel₀ hs0)⟩, rfl⟩
    · rintro ⟨z, hz⟩
      have hzx : z ∈ stalk_subring_function_field x := by rw [hxW]; exact hz
      obtain ⟨s, hs, hs0, hsi, log_height_upper_bound_height_bounds_and_monotonicity⟩ := ((hS F C.X C.hom U hg).2.2 hU).1 x hx z hzx
      have hsP : (⟨s, hs⟩ : A) ∉ P := by
        intro h
        have := hnon _ h
        rw [← ValuationSubring.mem_nonunits_iff] at this
        rcases (ValuationSubring.mem_nonunits_iff_or _).1 this with h' | h'
        · exact hs0 h'
        · rw [hxW] at hsi; exact h' hsi
      refine ⟨(⟨s * z, log_height_upper_bound_height_bounds_and_monotonicity⟩, ⟨⟨s, hs⟩, hsP⟩), ?_⟩
      apply Subtype.ext
      change z * s = s * z
      exact mul_comm z s
    · intro a b h
      have h' : ((algebraMap A W a : W) : C.field) = (algebraMap A W b : W) :=
        congrArg Subtype.val h
      have : a = b := Subtype.ext h'
      exact ⟨1, by rw [this]⟩
  have e := IsLocalization.algEquiv P.primeCompl W (Localization.AtPrime P)
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e




lemma generic_point_in_cover_component [PerfectField F] (hP : ramification_filtration) (hL : curve_valuation_bijection) (hS : generic_point_open_characterization)
    (U V : C.X.Opens) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤) : genericPoint C.X ∈ U := by
  by_contra hgU
  have hempty : ∀ x, x ∉ U := fun x hx => hgU ((generic_point_in_open_iff_nonempty C U).2 ⟨x, hx⟩)
  have all_in_v : ∀ x, x ∈ V := fun x => by
    have : x ∈ U ⊔ V := by rw [hUV]; trivial
    exact (Opens.mem_sup.1 this).resolve_left (hempty x)
  obtain ⟨h_prob, -⟩ := hL F C
  obtain ⟨t, ht, -⟩ := h_prob
  have hgV := all_in_v (genericPoint C.X)
  have halg : ∀ f ∈ automorphic_product_span V, IsAlgebraic F f := by
    intro f hf
    refine ((hP F C.field (hL F C).1).2.1 f).1 fun W hW => ?_
    obtain ⟨x, hx⟩ := valuation_subring_lifted_to_point C hL W hW
    have := (ring_membership_iff_pointwise C hS V hgV f).1 hf x (all_in_v x)
    rw [hx] at this
    exact this
  obtain ⟨s, hs, hs0, hst⟩ := clearing_denominator_single C hL hS V hV hgV t
  apply ht
  have h1 := mem_algebraicClosure_iff.2 (halg _ hst)
  have h2 := mem_algebraicClosure_iff.2 (halg _ hs)
  have h3 := mul_mem h1 (inv_mem h2)
  rw [mul_comm s t, mul_assoc, mul_inv_cancel₀ hs0, mul_one] at h3
  exact mem_algebraicClosure_iff.1 h3

end implication_chain_l_main

theorem implication_chain_l_main : dedekind_valuation_chain_to_subalgebra_decomposition := by
  intro hO hP hS hL F _ _ C U V hC
  obtain ⟨hU, hV, hUV⟩ := hC
  have hgU := implication_chain_l_main.generic_point_in_cover_component C hP hL hS U V hV hUV
  have hgV := implication_chain_l_main.generic_point_in_cover_component C hP hL hS V U hU (by rw [sup_comm]; exact hUV)
  have h_generic_point_in_intersection : genericPoint C.X ∈ U ⊓ V := ⟨hgU, hgV⟩
  have h_periodic_affine : ∀ (O : C.X.Opens) (hO : AlgebraicGeometry.IsAffineOpen O) (hg : genericPoint C.X ∈ O),
      dedekind_fraction_ring_structure (implication_chain_l_main.ring C hS O hg) := fun O hO hg =>
    ⟨implication_chain_l_main.ring_finite_type_over_field C hS O hO hg,
      implication_chain_l_main.ring_is_dedekind_domain_valuation_subring_generic_point_topology C hP hL hS O hO hg,
      implication_chain_l_main.localization_adjoin_instance C hL hS O hO hg⟩
  set A := implication_chain_l_main.ring C hS U hgU with hA
  set B := implication_chain_l_main.ring C hS V hgV with hB
  have hcov : ∀ W : ValuationSubring C.field, Over F W →
      (A : Set C.field) ⊆ W ∨ (B : Set C.field) ⊆ W := by
    intro W hW
    obtain ⟨x, hx⟩ := implication_chain_l_main.valuation_subring_lifted_to_point C hL W hW
    have : x ∈ U ⊔ V := by rw [hUV]; trivial
    rcases TopologicalSpace.Opens.mem_sup.1 this with h | h
    · left
      intro f hf
      have := (implication_chain_l_main.ring_membership_iff_pointwise C hS U hgU f).1 hf x h
      rw [hx] at this
      exact this
    · right
      intro f hf
      have := (implication_chain_l_main.ring_membership_iff_pointwise C hS V hgV f).1 hf x h
      rw [hx] at this
      exact this
  refine ⟨A, B, ⟨h_periodic_affine U hU hgU, h_periodic_affine V hV hgV, hcov⟩, implication_chain_l_main.equals_ring_submodule C hS U hgU,
    implication_chain_l_main.equals_ring_submodule C hS V hgV, ?_⟩
  rw [implication_chain_l_main.equals_ring_submodule C hS (U ⊓ V) h_generic_point_in_intersection]
  congr 1
  apply le_antisymm
  · intro f hf
    have hAD : IsDedekindDomain A.toSubring := (h_periodic_affine U hU hgU).is_dedekind_domain
    have hAF : IsFractionRing A.toSubring C.field := (h_periodic_affine U hU hgU).fraction
    refine (hO C.field A.toSubring hAD hAF).1 (A ⊔ B).toSubring
      (fun a ha => (le_sup_left : A ≤ A ⊔ B) ha) f fun W hW => ?_
    obtain ⟨x, hxU, hx⟩ := implication_chain_l_main.valuation_subring_realized_in_open C hL hS U hU hgU W
      (fun g hg => hW ((le_sup_left : A ≤ A ⊔ B) hg))
    obtain ⟨y, hyV, hy⟩ := implication_chain_l_main.valuation_subring_realized_in_open C hL hS V hV hgV W
      (fun g hg => hW ((le_sup_right : B ≤ A ⊔ B) hg))
    have hxy : x = y := implication_chain_l_main.injective_valuation_subring_generic_point_topology C hL (hx.trans hy.symm)
    have := (implication_chain_l_main.ring_membership_iff_pointwise C hS (U ⊓ V) h_generic_point_in_intersection f).1 hf x ⟨hxU, hxy ▸ hyV⟩
    rw [hx] at this
    exact this
  · refine sup_le (fun f hf => ?_) (fun f hf => ?_)
    · exact (implication_chain_l_main.ring_membership_iff_pointwise C hS (U ⊓ V) h_generic_point_in_intersection f).2
        fun x hx => (implication_chain_l_main.ring_membership_iff_pointwise C hS U hgU f).1 hf x hx.1
    · exact (implication_chain_l_main.ring_membership_iff_pointwise C hS (U ⊓ V) h_generic_point_in_intersection f).2
        fun x hx => (implication_chain_l_main.ring_membership_iff_pointwise C hS V hgV f).1 hf x hx.2

end bounded_height_framework.smooth_proper_integral_curve
