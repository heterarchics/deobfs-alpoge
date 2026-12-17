import Proofs.height_transfer_valuation
import Proofs.alg_hom_count_graded_section
import Proofs.valuation_base_change
import Proofs.valuation_inertia_separation
import Proofs.different_discriminant_height

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data.genus_ge_two_main_implication_2
open CategoryTheory Limits AlgebraicGeometry Module NumberField CommRingCat

theorem closed_immersion_point_lift {Ω : Type} [Field Ω] {Z Y : Scheme.{0}} (z : Z ⟶ Y) [IsClosedImmersion z] (q : Spec (.of Ω) ⟶ Y)
    (h : q default ∈ Set.range z) : ∃ r, r ≫ z = q := by
  have : Surjective (pullback.snd z q) := ⟨fun x => (Scheme.Pullback.range_snd z q).ge (Subsingleton.elim default x ▸ h)⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd z q)
  exact ⟨inv (pullback.snd z q) ≫ pullback.fst z q, by simp [pullback.condition]⟩

theorem surjective_cover {Y : Scheme.{0}} {c : Y} {R : Type} [Field R] (i : R →+* Y.residueField c) (Q : Spec (.of R) ⟶ Y)
    (h : Spec.map (ofHom i) ≫ Q = Y.fromSpecResidueField c) : Function.Surjective i := by
  obtain ⟨⟨x, φ⟩, rfl⟩ := (Scheme.SpecToEquivOfField R Y).symm.surjective Q
  obtain rfl : x = c := (Y.fromSpecResidueField_apply x _).symm.trans
    ((congrArg (· default) h).trans (Y.fromSpecResidueField_apply c _))
  change _ ≫ Spec.map φ ≫ Y.fromSpecResidueField x = _ at h
  rw [← Category.assoc, cancel_mono_id, ← Spec.map_comp, ← Spec.map_id] at h
  exact fun f => ⟨φ f, ConcreteCategory.congr_hom (Spec.map_injective h) f⟩

variable {F κ : Type} [Field F] [Field κ] [Algebra F κ] {C : smooth_proper_integral_curve F}

theorem stalk_ring_hom_compatibility (h : derivation_interpolation_data.curve_over_field_axiom) (c : C.X) : ∃ j : F →+* C.X.presheaf.stalk c,
    (∀ a, algebraMap _ C.field (j a) = algebraMap F C.field a) ∧ C.X.fromSpecStalk c ≫ C.hom = Spec.map (ofHom j) := by
  obtain ⟨j, e⟩ := Spec.map_surjective (C.X.fromSpecStalk c ≫ C.hom)
  have : Spec.map (j ≫ C.X.presheaf.stalkSpecializes (genericPoint_specializes c)) = _ := Eq.trans (by
    rw [Spec.map_comp, e, Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
    rfl) (h F C).1
  exact ⟨j.hom, ConcreteCategory.congr_hom (Spec.map_injective this), e.symm⟩

variable {q : Spec (.of κ) ⟶ C.X} (base : q ≫ C.hom = Spec.map (ofHom (algebraMap F κ))) [FiniteDimensional F κ]
include base

theorem order (min : ∀ (R : IntermediateField F κ) Q, Spec.map (ofHom (algebraMap R κ)) ≫ Q = q → R = ⊤) {T : Set C.X}
    (m : q default ∈ T) {O : ValuationSubring F} (h : C.smooth_proper_model_condition T O) : ∃ B : Subalgebra O.toSubring κ,
      Submodule.span F (B : Set κ) = ⊤ ∧ Module.Finite O.toSubring B ∧ Algebra.FormallyUnramified O.toSubring B := by
  obtain ⟨Y, Z, t, i, z, -, _, pb, _, _, rfl⟩ := h
  obtain ⟨r, hr⟩ := closed_immersion_point_lift z (q ≫ i) m
  have : LocallyQuasiFinite (z ≫ t) := ⟨fun {U} hU {V} hV e => by
    have := (z ≫ t).finiteType_appLE hU hV e
    have := (z ≫ t).formallyUnramified_appLE hU hV e
    algebraize [((z ≫ t).appLE U V e).hom]
    exact inferInstanceAs (Algebra.QuasiFinite _ _)⟩
  have : IsFinite (z ≫ t) := .of_isProper_of_locallyQuasiFinite _
  have := isAffine_of_isAffineHom (z ≫ t)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (Z.isoSpec.inv ≫ z ≫ t)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (r ≫ Z.isoSpec.hom)
  have e : φ ≫ ψ = ofHom O.subtype ≫ ofHom (algebraMap F κ) := Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_comp, hφ, hψ, ← base, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hr, pb.w,
      Category.assoc])
  let : Algebra O.toSubring Γ(Z, ⊤) := φ.hom.toAlgebra
  have : Module.Finite O.toSubring Γ(Z, ⊤) := (IsFinite.SpecMap_iff φ).1 (hφ ▸ inferInstance)
  have : Algebra.FormallyUnramified O.toSubring Γ(Z, ⊤) :=
    (HasRingHomProperty.Spec_iff (P := @FormallyUnramified) (φ := φ)).1 (hφ ▸ inferInstance)
  let f : Γ(Z, ⊤) →ₐ[O.toSubring] κ := ⟨ψ.hom, ConcreteCategory.congr_hom e⟩
  refine ⟨f.range, ?_, .of_surjective f.rangeRestrict.toLinearMap f.rangeRestrict_surjective,
    .of_surjective _ f.rangeRestrict_surjective⟩
  let R := IntermediateField.adjoin F (f.range : Set κ)
  let g : Γ(Z, ⊤) ⟶ .of R := ofHom (ψ.hom.codRestrict R fun b => IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)
  have := min R (pb.lift (Spec.map g ≫ Z.isoSpec.inv ≫ z) (Spec.map (ofHom (algebraMap F R))) (by
    rw [Category.assoc, Category.assoc, ← hφ, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a
    exact ConcreteCategory.congr_hom e a)) (pb.hom_ext (by
      rw [Category.assoc, pb.lift_fst, ← Spec.map_comp_assoc, show g ≫ ofHom (algebraMap R κ) = ψ from rfl, hψ,
        Category.assoc, Iso.hom_inv_id_assoc, hr]) (by rw [Category.assoc, pb.lift_snd, base, ← Spec.map_comp]; rfl))
  have top : Algebra.adjoin F (f.range : Set κ) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x _ => .of_finite F x]
    exact congrArg IntermediateField.toSubalgebra this
  rw [← Algebra.top_toSubmodule, ← top, Algebra.adjoin_eq_span]
  exact congrArg (fun S : Submonoid κ => Submodule.span F (S : Set κ)) f.range.toSubmonoid.closure_eq.symm

theorem frame_degree [CharZero F] [Mono q] {E : Type} [Field E] [Algebra F E] {D : smooth_proper_integral_curve E} {p : D.X ⟶ C.X}
    (pb : scheme_pullback_condition p) {n : ℕ} (y : Fin n → D.pointed_stalk_hom) (h : ∀ w, p w = q default → ∃ j, (y j).sequence_term = w) :
    finrank F κ ≤ n := by
  let Ω := AlgebraicClosure E
  let l (τ : κ →ₐ[F] Ω) : Spec (.of Ω) ⟶ D.X := pb.lift (Spec.map (ofHom τ.toRingHom) ≫ q)
    (Spec.map (ofHom (algebraMap E Ω))) (by
      rw [Category.assoc, base, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext a
      exact τ.commutes a)
  have l1 (τ) : l τ ≫ p = Spec.map (ofHom τ.toRingHom) ≫ q := pb.lift_fst ..
  have k (τ) : ∃ j, l τ = Spec.map (ofHom (algebraMap E Ω)) ≫ (y j).1 := by
    obtain ⟨j, e⟩ := h (l τ default) ((congrArg (· default) (l1 τ)).trans (congrArg q (Subsingleton.elim _ _)))
    have := isClosedImmersion_of_comp_eq_id _ _ (y j).2
    obtain ⟨r, hr⟩ := closed_immersion_point_lift (y j).1 (l τ) ⟨_, e⟩
    have w : l τ ≫ D.hom = _ := pb.lift_snd ..
    exact ⟨j, by rw [← w, ← hr, Category.assoc r, (y j).2, Category.comp_id]⟩
  choose j hj using k
  rw [← AlgHom.card F κ Ω]
  refine (Fintype.card_le_of_injective j fun τ τ' e => AlgHom.ext (ConcreteCategory.congr_hom (Spec.map_injective
    ((cancel_mono q).1 ((l1 τ).symm.trans (.trans ?_ (l1 τ'))))))).trans_eq (Fintype.card_fin n)
  rw [hj, hj, e]

open height_bound_conjectures_2 resolution_approximation_system.divisor_data in
omit base in
theorem field [NumberField F] (ring : valuation_subring_membership_iff_finite_place_le_one_field_extension_valuation_2) (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (h : ∀ l ∉ S, ∃ B : Subalgebra (l.valuation F).valuationSubring.toSubring κ, Submodule.span F (B : Set κ) = ⊤ ∧
      Module.Finite (l.valuation F).valuationSubring.toSubring B ∧
        Algebra.FormallyUnramified (l.valuation F).valuationSubring.toSubring B) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : κ →ₐ[F] L), finrank F L ≤ (finrank F κ).factorial ∧
      Real.log |(discr L : ℝ)| ≤ finrank F L * (Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        finrank ℚ F * Real.log (finrank F L)) := by
  obtain ⟨L, _, _, _, χ, _, deg, inj, kernel_intersection_below_degree, act⟩ := graded_section_existence_via_main_theorem F κ ⊥ Ideal.isRadical_bot inferInstance
  have e := (AlgEquiv.quotientBot F κ).toLinearEquiv.finrank_eq
  let T := S.map FinitePlace.equivHeightOneSpectrum.symm.toEmbedding
  have key := adelic_structure.different_ideal_norm_divisibility adelic_structure.derivative_of_minimal_polynomial adelic_structure.main_result_140 F L T T.finite_toSet fun w n => by
    obtain ⟨l, rfl⟩ := FinitePlace.equivHeightOneSpectrum.symm.surjective w
    obtain ⟨B, a, _, _⟩ := h l fun m => n (Finset.mem_map_of_mem _ m)
    exact unramified_from_galois_separation_valuation_base_change_3 F L κ _ χ B _ act fun v m => formally_unramified_separation_by_valuation F L κ _ ⊥ χ v _ B
      (fun x o => (adelic_structure.place_extension_unit_iff _ v m x).1.2 ((ring F l x).1 o)) a inferInstance inferInstance inj kernel_intersection_below_degree
  have sum : sum_log_abs_norm_places (T : Set (FinitePlace F)) = ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [sum_log_abs_norm_places, finsum_mem_coe_finset, Finset.sum_map]
    exact Finset.sum_congr rfl fun l _ => congrArg (fun t : IsDedekindDomain.HeightOneSpectrum (𝓞 F) =>
      Real.log (Ideal.absNorm t.asIdeal)) (FinitePlace.maximalIdeal_mk l)
  rw [sum, ← finrank_mul_finrank ℚ F L, Nat.cast_mul] at key
  exact ⟨L, ‹_›, ‹_›, ‹_›, χ ⟨0, finrank_pos.trans_eq e.symm⟩, e ▸ deg, by
    linarith [(adelic_structure.main_result_140.1 L (adelic_structure.gen_set_at_j L (T : Set (FinitePlace F))) ∅).1]⟩

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data.genus_ge_two_main_implication_2
