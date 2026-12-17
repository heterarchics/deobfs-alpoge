import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace generic_point_regular_function_valuation

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

variable {X : Scheme.{0}} [IsIntegral X]

lemma generic_point_in_cover_component {V : X.Opens} {x : X} (hx : x ∈ V) : genericPoint X ∈ V :=
  ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr ⟨x, trivial, hx⟩

lemma stalk_to_function_field_germ_compat {V : X.Opens} {x : X} (hx : x ∈ V) (hη : genericPoint X ∈ V)
    (a : Γ(X, V)) : algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ V x hx a) =
      X.presheaf.germ V _ hη a := by
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  exact Scheme.algebraMap_germ_eq_germToFunctionField X hx a

lemma nonzero_section_nonzero_germ {V : X.Opens} (hη : genericPoint X ∈ V) (y : PrimeSpectrum Γ(X, V))
    (s : Γ(X, V)) (hs : s ∉ y.asIdeal) : X.presheaf.germ V _ hη s ≠ 0 := by
  intro h0
  apply hs
  have : s = 0 := germ_injective_of_isIntegral X _ hη (by rw [h0, map_zero])
  rw [this]
  exact y.asIdeal.zero_mem

omit [IsIntegral X] in
lemma from_spec_maps_into_open {V : X.Opens} (hV : IsAffineOpen V) (y : PrimeSpectrum Γ(X, V)) :
    hV.fromSpec y ∈ V := by
  show _ ∈ (V : Set X)
  rw [← hV.range_fromSpec]
  exact ⟨y, rfl⟩

lemma function_field_characterization_on_affine_open {V : X.Opens} (hV : IsAffineOpen V) (hη : genericPoint X ∈ V)
    (y : PrimeSpectrum Γ(X, V)) (hy : hV.fromSpec y ∈ V) (g : X.functionField) :
    g ∈ stalk_subring_function_field (hV.fromSpec y) ↔ ∃ a s : Γ(X, V), s ∉ y.asIdeal ∧
      g = X.presheaf.germ V _ hη a * (X.presheaf.germ V _ hη s)⁻¹ := by
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨hV.fromSpec y, hy⟩ : V)
  have : IsLocalization y.asIdeal.primeCompl (X.presheaf.stalk (hV.fromSpec y)) :=
    hV.isLocalization_stalk' y hy
  have key : ∀ a : Γ(X, V), algebraMap (X.presheaf.stalk (hV.fromSpec y)) X.functionField
      (algebraMap Γ(X, V) _ a) = X.presheaf.germ V _ hη a := fun a => stalk_to_function_field_germ_compat hy hη a
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.asIdeal.primeCompl z
    refine ⟨a, s, s.2, ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (nonzero_section_nonzero_germ hη y s s.2), ← key, ← key, ← map_mul,
      IsLocalization.mk'_spec]
  · rintro ⟨a, s, hs, rfl⟩
    refine ⟨IsLocalization.mk' _ a (⟨s, hs⟩ : y.asIdeal.primeCompl), ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (nonzero_section_nonzero_germ hη y s hs), ← key, ← key, ← map_mul,
      IsLocalization.mk'_spec]

lemma globally_regular_function_is_section {V : X.Opens} (hV : IsAffineOpen V) (hη : genericPoint X ∈ V)
    (f : X.functionField) (hf : ∀ x ∈ V, f ∈ stalk_subring_function_field x) :
    ∃ a : Γ(X, V), X.presheaf.germ V _ hη a = f := by
  have : Nonempty V := ⟨⟨_, hη⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X V hV
  have hbot := PrimeSpectrum.iInf_localization_eq_bot Γ(X, V) X.functionField
  have : f ∈ (⊥ : Subalgebra Γ(X, V) X.functionField) := by
    rw [← hbot, Algebra.mem_iInf]
    intro y
    obtain ⟨a, s, hs, rfl⟩ := (function_field_characterization_on_affine_open hV hη y (from_spec_maps_into_open hV y) f).1
      (hf _ (from_spec_maps_into_open hV y))
    exact ⟨a, s, hs, rfl⟩
  obtain ⟨a, ha⟩ := Algebra.mem_bot.1 this
  exact ⟨a, ha⟩

lemma piSum_of_families {U : X.Opens} (hη : genericPoint X ∈ U) (f : X.functionField)
    (hf : ∀ x ∈ U, f ∈ stalk_subring_function_field x) : f ∈ automorphic_product_span U := by
  have hV : ∀ x : U, ∃ V : X.Opens, IsAffineOpen V ∧ x.1 ∈ V ∧ V ≤ U := by
    intro x
    obtain ⟨_, ⟨A, hA, rfl⟩, hxA, hAU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open x.2 U.isOpen
    exact ⟨A, hA, hxA, hAU⟩
  choose V main_result_instance_witt_vector_weight_filtration hxV hVU using hV
  have h_eta_in_v : ∀ x, genericPoint X ∈ V x := fun x => generic_point_in_cover_component (hxV x)
  have ha : ∀ x, ∃ a : Γ(X, V x), X.presheaf.germ (V x) _ (h_eta_in_v x) a = f := fun x =>
    globally_regular_function_is_section (main_result_instance_witt_vector_weight_filtration x) (h_eta_in_v x) f (fun z hz => hf z (hVU x hz))
  choose a ha using ha
  have hcover : U ≤ iSup V := fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxV _⟩
  have compat : TopCat.Presheaf.IsCompatible X.sheaf.1 V a := by
    intro i j
    have hij : genericPoint X ∈ V i ⊓ V j := Opens.mem_inf.2 ⟨h_eta_in_v i, h_eta_in_v j⟩
    apply germ_injective_of_isIntegral X (genericPoint X) hij
    exact ((X.presheaf.germ_res_apply _ _ hij (a i)).trans (ha i)).trans
      ((X.presheaf.germ_res_apply _ _ hij (a j)).trans (ha j)).symm
  obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing' V U (fun x => homOfLE (hVU x)) hcover a
    compat
  let x₀ : U := ⟨_, hη⟩
  refine ⟨hη, s, ?_⟩
  exact (X.presheaf.germ_res_apply (homOfLE (hVU x₀)) _ (h_eta_in_v x₀) s).symm.trans
    ((congrArg (fun z => X.presheaf.germ (V x₀) _ (h_eta_in_v x₀) z) (hs x₀)).trans (ha x₀))

lemma clear_denominator_on_affine_open {U : X.Opens} (hU : IsAffineOpen U) (hη : genericPoint X ∈ U) (x : X)
    (hx : x ∈ U) (f : X.functionField) (hf : f ∈ stalk_subring_function_field x) :
    ∃ s ∈ automorphic_product_span U, s ≠ 0 ∧ s⁻¹ ∈ stalk_subring_function_field x ∧ s * f ∈ automorphic_product_span U := by
  have hp : hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩) = x := hU.fromSpec_primeIdealOf ⟨x, hx⟩
  rw [← hp] at hf
  obtain ⟨a, s, hs, rfl⟩ := (function_field_characterization_on_affine_open hU hη _ (from_spec_maps_into_open hU _) f).1 hf
  have hs0 := nonzero_section_nonzero_germ hη _ s hs
  refine ⟨X.presheaf.germ U _ hη s, ⟨hη, s, rfl⟩, hs0, ?_, ?_⟩
  · rw [← hp]
    exact (function_field_characterization_on_affine_open hU hη _ (from_spec_maps_into_open hU _) _).2 ⟨1, s, hs, by rw [map_one, one_mul]⟩
  · refine ⟨hη, a, ?_⟩
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]

lemma valuation_subring_contains_local_ring {U : X.Opens} (hU : IsAffineOpen U) (hη : genericPoint X ∈ U)
    (W : ValuationSubring X.functionField) (hW : automorphic_product_span U ⊆ W) :
    ∃ x ∈ U, unit_closed_subset W (stalk_subring_function_field x : Set X.functionField) := by
  let φ : Γ(X, U) →+* W :=
    (X.presheaf.germ U _ hη).hom.codRestrict W (fun a => hW ⟨hη, a, rfl⟩)
  let y : PrimeSpectrum Γ(X, U) := ⟨(IsLocalRing.maximalIdeal W).comap φ, inferInstance⟩
  have boolean_component_weight : ∀ a : Γ(X, U), a ∈ y.asIdeal ↔ W.valuation (X.presheaf.germ U _ hη a) < 1 :=
    fun a => W.valuation_lt_one_iff (φ a)
  have hle : ∀ a : Γ(X, U), W.valuation (X.presheaf.germ U _ hη a) ≤ 1 :=
    fun a => (W.valuation_le_one_iff _).2 (hW ⟨hη, a, rfl⟩)
  have hv1 : ∀ s : Γ(X, U), s ∉ y.asIdeal → W.valuation (X.presheaf.germ U _ hη s) = 1 :=
    fun s hs => le_antisymm (hle s) (not_lt.1 (fun h => hs ((boolean_component_weight s).2 h)))
  refine ⟨hU.fromSpec y, from_spec_maps_into_open hU y, ?_, ?_⟩
  · intro g hg
    obtain ⟨a, s, hs, rfl⟩ := (function_field_characterization_on_affine_open hU hη y (from_spec_maps_into_open hU y) g).1 hg
    show _ ∈ W
    rw [← W.valuation_le_one_iff, map_mul, map_inv₀, hv1 s hs, inv_one, mul_one]
    exact hle a
  · intro g hg h1
    obtain ⟨a, s, hs, rfl⟩ := (function_field_characterization_on_affine_open hU hη y (from_spec_maps_into_open hU y) g).1 hg
    rw [map_mul, map_inv₀, hv1 s hs, inv_one, mul_one] at h1
    refine (function_field_characterization_on_affine_open hU hη y (from_spec_maps_into_open hU y) _).2 ⟨s, a, fun ha => ?_, ?_⟩
    · exact absurd h1 ((boolean_component_weight a).1 ha).ne
    · rw [mul_inv, inv_inv, mul_comm]

lemma spec_morphism_image_in_valuation_subring {R : Type} [CommRing R] (t : X ⟶ Spec (.of R)) {U : X.Opens}
    (hη : genericPoint X ∈ U) (a : R) : kernel_derivation_subfield t a ∈ automorphic_product_span U :=
  ⟨hη, X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op (t.appTop ((Scheme.ΓSpecIso (.of R)).inv a)),
    (X.presheaf.germ_res_apply (homOfLE le_top : U ⟶ ⊤) _ hη _).trans rfl⟩

end generic_point_regular_function_valuation

theorem generic_point_regular_function_valuation : generic_point_open_characterization := by
  intro R _ X _ t U hη
  refine ⟨generic_point_regular_function_valuation.spec_morphism_image_in_valuation_subring t hη, fun f => ⟨?_, generic_point_regular_function_valuation.piSum_of_families hη f⟩,
    fun hU => ⟨fun x hx f hf => generic_point_regular_function_valuation.clear_denominator_on_affine_open hU hη x hx f hf,
      fun W hW => generic_point_regular_function_valuation.valuation_subring_contains_local_ring hU hη W hW⟩⟩
  rintro ⟨h, a, rfl⟩ x hx
  exact ⟨X.presheaf.germ U x hx a, generic_point_regular_function_valuation.stalk_to_function_field_germ_compat hx h a⟩

end bounded_height_framework.smooth_proper_integral_curve
