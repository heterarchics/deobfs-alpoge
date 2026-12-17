module
public import Proofs.wronskian_valuation_extension_2

@[expose] public section

namespace bounded_height_framework.distance_completeness
open AlgebraicGeometry CategoryTheory bounded_height_framework.V.extended_scheme_height_properties

section Scheme
variable {X : Scheme.{0}} [IsIntegral X]

noncomputable def stalk_image_subring (x : X) : Subring X.functionField := (algebraMap (X.presheaf.stalk x) X.functionField).range

theorem stalk_image_membership_iff {x : X} {f : X.functionField} : f ∈ stalk_image_subring x ↔ formally_rational_at_point x f := Iff.rfl

theorem stalk_to_function_field_injective_valuation_wronskian_derivation_main (x : X) : Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
  IsFractionRing.injective _ _

theorem generic_point_defined_everywhere (f : X.functionField) : formally_rational_at_point (genericPoint X) f := by
  refine ⟨f, ?_⟩
  change (X.presheaf.stalkSpecializes _).hom f = f
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

theorem generic_point_in_nonempty_open {U : X.Opens} {x : X} (hx : x ∈ U) : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨x, trivial, hx⟩

theorem definedness_locally_persistent {x : X} {f : X.functionField} (hf : formally_rational_at_point x f) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ y ∈ U, formally_rational_at_point y f := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨U, hU, s, rfl⟩ := X.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  exact ⟨U, hU, fun y hy => ⟨X.presheaf.germ U y hy s, (Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hy s).trans
    (Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hU s).symm⟩⟩

omit [IsIntegral X] in
theorem affine_open_from_spec_mem {U : X.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

theorem affine_open_definedness_iff {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (p : PrimeSpectrum Γ(X, U))
    (y : X.functionField) : formally_rational_at_point (hU.fromSpec p) y ↔
      ∃ s ∉ p.asIdeal, X.germToFunctionField U s * y ∈ Set.range (X.germToFunctionField U) := by
  have hx : hU.fromSpec p ∈ U := affine_open_from_spec_mem hU p
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hx⟩
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hx
  have hcomp : ∀ f : Γ(X, U), algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField
      (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) f) = X.germToFunctionField U f :=
    fun f ↦ Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl z
    refine ⟨s, s.2, a, ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s)
    rw [map_mul, hcomp, hcomp] at h
    rw [mul_comm, h]
  · rintro ⟨s, hs, a, ha⟩
    let s' : p.asIdeal.primeCompl := ⟨s, hs⟩
    refine ⟨IsLocalization.mk' (X.presheaf.stalk (hU.fromSpec p)) a s', ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s')
    rw [map_mul, hcomp, hcomp] at h
    have hs0 : X.germToFunctionField U s ≠ 0 := by
      intro h0
      apply hs
      rw [(Scheme.germToFunctionField_injective X U).eq_iff' (map_zero _)] at h0
      rw [h0]
      exact p.asIdeal.zero_mem
    apply mul_right_cancel₀ hs0
    rw [h, ha, mul_comm]

theorem range_membership_iff_pointwise_condition {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (y : X.functionField) :
    y ∈ Set.range (X.germToFunctionField U) ↔ ∀ x ∈ U, formally_rational_at_point x y := by
  constructor
  · rintro ⟨f, rfl⟩ x hx
    exact ⟨X.presheaf.germ U x hx f,
      Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f⟩
  · intro hy
    let I : Ideal Γ(X, U) :=
      { carrier := {a | X.germToFunctionField U a * y ∈ Set.range (X.germToFunctionField U)}
        add_mem' := by
          rintro a c ⟨a', ha⟩ ⟨c', hc⟩
          exact ⟨a' + c', by simp only [map_add, ha, hc, add_mul]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c a ⟨a', ha⟩
          exact ⟨c * a', by simp only [smul_eq_mul, map_mul, ha, mul_assoc]⟩ }
    have hI : I = ⊤ := by
      by_contra kernel_nonzero
      obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I kernel_nonzero
      obtain ⟨s, hs, hsy⟩ := (affine_open_definedness_iff hU ⟨m, hm.isPrime⟩ y).1
        (hy _ (affine_open_from_spec_mem hU _))
      exact hs (hIm hsy)
    obtain ⟨c, hc⟩ : (1 : Γ(X, U)) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨c, by simpa using hc⟩

end Scheme

namespace proper_integral_group_object_etale_derivations_galois_spectrum
variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {x : V.X} {f g : V.K}

theorem valuation_on_constants (x : V.X) (c : k) : formally_rational_at_point x (algebraMap k V.K c) := by
  have : Nonempty (⊤ : V.X.Opens) := ⟨⟨x, trivial⟩⟩
  rw [V.algebraMap_eq]
  exact ⟨V.X.presheaf.germ ⊤ x trivial (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop).hom c),
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) (U := ⊤) trivial _⟩

theorem adjoin_definedness_preservation {s : Set V.K} (hs : ∀ y ∈ s, formally_rational_at_point x y) (hf : f ∈ Algebra.adjoin k s) :
    formally_rational_at_point x f := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy => exact hs y hy
  | algebraMap c => exact valuation_on_constants x c
  | add _ _ _ _ ha hb => exact (stalk_image_subring x).add_mem ha hb
  | mul _ _ _ _ ha hb => exact (stalk_image_subring x).mul_mem ha hb

theorem is_unit_iff_val_eq_zero {a : V.X.presheaf.stalk x} : regular_and_invertible x (algebraMap _ V.K a) ↔ IsUnit a := by
  constructor
  · rintro ⟨h₀, -, b, hb⟩
    exact IsUnit.of_mul_eq_one b (stalk_to_function_field_injective_valuation_wronskian_derivation_main x (by rw [map_mul, hb, mul_inv_cancel₀ h₀, map_one]))
  · rintro ⟨u, rfl⟩
    exact ⟨(u.isUnit.map _).ne_zero, ⟨_, rfl⟩, ↑u⁻¹, by simp⟩

theorem regular_and_invertible.mul (hf : regular_and_invertible x f) (hg : regular_and_invertible x g) : regular_and_invertible x (f * g) :=
  ⟨mul_ne_zero hf.1 hg.1, (stalk_image_subring x).mul_mem hf.2.1 hg.2.1, mul_inv f g ▸ (stalk_image_subring x).mul_mem hf.2.2 hg.2.2⟩

theorem regular_and_invertible.mem_inv_x (hf : regular_and_invertible x f) : regular_and_invertible x f⁻¹ := ⟨inv_ne_zero hf.1, hf.2.2, (inv_inv f).symm ▸ hf.2.1⟩

theorem divisor_data.divisor_eqn_nonzero (D : V.divisor_data) (x : V.X) : D.eqn x ≠ 0 := by
  obtain ⟨U, hx, h⟩ := D.locally x
  exact fun h₀ => (h x hx).1 (by rw [h₀, zero_div])

namespace pointed_stalk_hom
variable {F : Type} [Field F] [Algebra k F] (P : V.pointed_stalk_hom F)

theorem evaluation_agrees_with_map_on_stalk (a : V.X.presheaf.stalk P.pt) : P.gen_element_of_index_schanuel_main_existence (algebraMap _ V.K a) = P.eval a :=
  (stalk_to_function_field_injective_valuation_wronskian_derivation_main P.pt).extend_apply _ _ a

theorem evaluation_on_constants (c : k) : P.gen_element_of_index_schanuel_main_existence (algebraMap k V.K c) = algebraMap k F c := by
  obtain ⟨a, ha⟩ := valuation_on_constants P.pt c
  rw [← ha, evaluation_agrees_with_map_on_stalk, P.eval_const c a ha]

theorem derivation_map_add (hf : formally_rational_at_point P.pt f) (hg : formally_rational_at_point P.pt g) : P.gen_element_of_index_schanuel_main_existence (f + g) = P.gen_element_of_index_schanuel_main_existence f + P.gen_element_of_index_schanuel_main_existence g := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hf hg
  rw [← map_add, evaluation_agrees_with_map_on_stalk, evaluation_agrees_with_map_on_stalk, evaluation_agrees_with_map_on_stalk, map_add]

theorem evaluation_multiplicative_quadratic_form_evaluation_properties (hf : formally_rational_at_point P.pt f) (hg : formally_rational_at_point P.pt g) : P.gen_element_of_index_schanuel_main_existence (f * g) = P.gen_element_of_index_schanuel_main_existence f * P.gen_element_of_index_schanuel_main_existence g := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hf hg
  rw [← map_mul, evaluation_agrees_with_map_on_stalk, evaluation_agrees_with_map_on_stalk, evaluation_agrees_with_map_on_stalk, map_mul]

theorem evaluation_nonzero_iff_valuation : P.gen_element_of_index_schanuel_main_existence f ≠ 0 ↔ regular_and_invertible P.pt f := by
  by_cases hf : formally_rational_at_point P.pt f
  · obtain ⟨a, rfl⟩ := hf
    have := P.isLocalHom
    rw [evaluation_agrees_with_map_on_stalk, is_unit_iff_val_eq_zero, ← isUnit_iff_ne_zero, isUnit_map_iff]
  · exact ⟨fun h => absurd (Function.extend_apply' _ _ _ hf) h, fun h => absurd h.2.1 hf⟩

theorem evaluation_inv (hf : regular_and_invertible P.pt f) : P.gen_element_of_index_schanuel_main_existence f⁻¹ = (P.gen_element_of_index_schanuel_main_existence f)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← P.evaluation_multiplicative_quadratic_form_evaluation_properties hf.2.2 hf.2.1, inv_mul_cancel₀ hf.1, ← map_one (algebraMap k V.K), evaluation_on_constants, map_one]
end pointed_stalk_hom
end proper_integral_group_object_etale_derivations_galois_spectrum

theorem rationals_and_elements_in_valuation_subring.adjoin_subset_intermediate_field {k K ι : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    {O : ValuationSubring K} {t : ι → K} (h : rationals_and_elements_in_valuation_subring O t) {f : K} (hf : f ∈ Algebra.adjoin k (Set.range t)) :
    f ∈ O := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨j, rfl⟩ := hy; exact h.2 j
  | algebraMap c =>
    let ρ : ℚ →+* O := ((algebraMap k K).comp (algebraMap ℚ k)).codRestrict O fun q => by simpa using h.1 q
    have hc : IsIntegral O (algebraMap k K c) :=
      (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ρ (algebraMap k K) (RingHom.ext fun _ => rfl)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hc
    exact hy ▸ y.2
  | add _ _ _ _ ha hb => exact O.add_mem _ _ ha hb
  | mul _ _ _ _ ha hb => exact O.mul_mem _ _ ha hb

end bounded_height_framework.distance_completeness
