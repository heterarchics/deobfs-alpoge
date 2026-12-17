import Proofs.algebraic_independence_lindelof

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve



namespace main_zariski_theorem
open CategoryTheory AlgebraicGeometry

variable {F : Type} [Field F] (C : smooth_proper_integral_curve F)

lemma spec_point_is_prime (z : Spec (CommRingCat.of F)) : z.asIdeal.IsPrime := PrimeSpectrum.isPrime z

attribute [local instance] spec_point_is_prime

def φ (y : C.X) : CommRingCat.of F ⟶ C.X.residueField y :=
  Spec.preimage (C.X.fromSpecResidueField y ≫ C.hom)

lemma phi_spec_map_eq_composition (y : C.X) : Spec.map (φ C y) = C.X.fromSpecResidueField y ≫ C.hom :=
  Spec.map_preimage _

lemma phi_factorization (y : C.X) : φ C y = CommRingCat.ofHom (algebraMap F (C.hom y).asIdeal.ResidueField) ≫
    (Scheme.Spec.residueFieldIso _ (C.hom y)).inv ≫ C.hom.residueFieldMap y := by
  apply Spec.map_injective
  rw [phi_spec_map_eq_composition, Spec.map_comp, Spec.map_comp, Category.assoc,
    Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]

lemma phi_partial_surjectivity (y : C.X) : Function.Surjective
    (CommRingCat.ofHom (algebraMap F (C.hom y).asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso _ (C.hom y)).inv) := by
  have : (C.hom y).asIdeal.IsMaximal := by
    simpa [(C.hom y).asIdeal.eq_bot_of_prime] using Ideal.bot_isMaximal
  have h1 := (C.hom y).asIdeal.algebraMap_residueField_surjective
  have h2 : Function.Surjective (Scheme.Spec.residueFieldIso _ (C.hom y)).inv :=
    ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).2
  exact h2.comp h1

lemma residue_degree_one_iff_residue_field_map_surjective (y : C.X) :
    C.hom.residueDegree y = 1 ↔ Function.Surjective (C.hom.residueFieldMap y) := by
  let := (C.hom.residueFieldMap y).hom.toAlgebra
  unfold Scheme.Hom.residueDegree
  rw [← Subalgebra.bot_eq_top_iff_finrank_eq_one, Algebra.eq_top_iff]
  simp only [Algebra.mem_bot, Set.mem_range]
  exact Iff.rfl

lemma residue_degree_one_iff_phi_surjective (y : C.X) :
    C.hom.residueDegree y = 1 ↔ Function.Surjective (φ C y) := by
  rw [residue_degree_one_iff_residue_field_map_surjective, phi_factorization]
  constructor
  · intro h
    exact h.comp (phi_partial_surjectivity C y)
  · intro h b
    obtain ⟨a, ha⟩ := h b
    exact ⟨(CommRingCat.ofHom (algebraMap F (C.hom y).asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso _ (C.hom y)).inv) a, by rw [← ha]; rfl⟩

lemma closed_point_positive_residue_degree (y : C.X) (hy : IsClosed {y}) : 0 < C.hom.residueDegree y := by
  have : IsFinite (C.X.fromSpecResidueField y ≫ C.hom) := by
    have := isClosed_singleton_iff_isClosedImmersion.mp hy
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  rw [← phi_spec_map_eq_composition, IsFinite.SpecMap_iff, phi_factorization] at this
  have hψ : (C.hom.residueFieldMap y).hom.Finite :=
    RingHom.Finite.of_comp_finite (f := (CommRingCat.Hom.hom
      (Scheme.Spec.residueFieldIso _ (C.hom y)).inv).comp (algebraMap F _)) this
  let := (C.hom.residueFieldMap y).hom.toAlgebra
  have : Module.Finite _ _ := hψ
  exact Module.finrank_pos

lemma iso_phi_characterization (p : C.pointed_stalk_hom) : IsIso (φ C (p.1 (IsLocalRing.closedPoint ↑(CommRingCat.of F)))) ∧
    ∀ _ : IsIso (φ C (p.1 (IsLocalRing.closedPoint ↑(CommRingCat.of F)))),
      p.1 = Spec.map (inv (φ C (p.1 (IsLocalRing.closedPoint ↑(CommRingCat.of F))))) ≫
        C.X.fromSpecResidueField (p.1 (IsLocalRing.closedPoint ↑(CommRingCat.of F))) := by
  have hp := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField F C.X p.1
  set τ := C.X.descResidueField (Scheme.stalkClosedPointTo p.1)
  have h1 : φ C (p.1 (IsLocalRing.closedPoint ↑(CommRingCat.of F))) ≫ τ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, phi_spec_map_eq_composition, Spec.map_id, ← Category.assoc, hp, p.2]
  have hτ : IsIso τ := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨RingHom.injective τ.hom, fun a => ⟨φ C _ a, ?_⟩⟩
    change (φ C _ ≫ τ) a = a
    rw [h1]; rfl
  have h2 : φ C _ = inv τ := IsIso.eq_inv_of_inv_hom_id h1
  refine ⟨by rw [h2]; infer_instance, fun _ => ?_⟩
  have h3 : inv (φ C _) = τ := by simp [h2]
  rw [h3]
  exact hp.symm

lemma spec_iso_factorization (p : C.pointed_stalk_hom) : IsIso (φ C p.sequence_term) ∧
    ∀ _ : IsIso (φ C p.sequence_term),
      p.1 = Spec.map (inv (φ C p.sequence_term)) ≫ C.X.fromSpecResidueField p.sequence_term :=
  iso_phi_characterization C p

lemma surjective_implies_iso (y : C.X) (h : Function.Surjective (φ C y)) : IsIso (φ C y) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨RingHom.injective _, h⟩

def mk_point_from_iso (y : C.X) (h : IsIso (φ C y)) : C.pointed_stalk_hom :=
  ⟨Spec.map (inv (φ C y)) ≫ C.X.fromSpecResidueField y, by
    rw [Category.assoc, ← phi_spec_map_eq_composition, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id]⟩

lemma mk_point_from_iso_left_inv (y : C.X) (h : IsIso (φ C y)) : (mk_point_from_iso C y h).sequence_term = y := by
  show C.X.fromSpecResidueField y
    ((Spec.map (inv (φ C y))) (IsLocalRing.closedPoint ↑(CommRingCat.of F))) = y
  exact Scheme.fromSpecResidueField_apply y _

lemma iso_factorization_respects_eq {y z : C.X} (h : y = z) (hy : IsIso (φ C y)) (hz : IsIso (φ C z)) :
    Spec.map (inv (φ C y)) ≫ C.X.fromSpecResidueField y =
      Spec.map (inv (φ C z)) ≫ C.X.fromSpecResidueField z := by
  subst h
  rfl

lemma point_underlying_injective : Function.Injective (pointed_stalk_hom.sequence_term (C := C)) := by
  intro p q h
  obtain ⟨hp, hp'⟩ := spec_iso_factorization C p
  obtain ⟨hq, hq'⟩ := spec_iso_factorization C q
  exact Subtype.ext ((hp' hp).trans ((iso_factorization_respects_eq C h hp hq).trans (hq' hq).symm))

end main_zariski_theorem

theorem main_zariski_theorem : algebraic_independence_implies_pair_cardinality_injectivity := by
  classical
  intro _ F _ P n
  refine ⟨main_zariski_theorem.point_underlying_injective P.C, ?_⟩
  constructor
  · rintro ⟨hcard, total_coeff_degree⟩
    have hle : ∀ y ∈ P.Δ, (fun _ => 1) y ≤ P.C.hom.residueDegree y :=
      fun y hy => main_zariski_theorem.closed_point_positive_residue_degree P.C y (P.closed y hy)
    have hsum : ∑ y ∈ P.Δ, (fun _ => 1) y = ∑ y ∈ P.Δ, P.C.hom.residueDegree y := by
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      rw [hcard]
      exact total_coeff_degree.symm
    have hiso : ∀ y : P.Δ, CategoryTheory.IsIso (main_zariski_theorem.φ P.C y.1) := fun y =>
      main_zariski_theorem.surjective_implies_iso P.C _
        ((main_zariski_theorem.residue_degree_one_iff_phi_surjective P.C _).mp
          ((Finset.sum_eq_sum_iff_of_le hle).mp hsum y.1 y.2).symm)
    let e : Fin n ≃ P.Δ := (finCongr hcard.symm).trans P.Δ.equivFin.symm
    refine ⟨fun i => main_zariski_theorem.mk_point_from_iso P.C (e i).1 (hiso (e i)), ?_, ?_⟩
    · intro i j hij
      have := congrArg pointed_stalk_hom.sequence_term hij
      simp only [main_zariski_theorem.mk_point_from_iso_left_inv] at this
      exact e.injective (Subtype.ext this)
    · ext y
      simp only [Finset.mem_coe, Set.mem_range, main_zariski_theorem.mk_point_from_iso_left_inv]
      constructor
      · intro hy
        exact ⟨e.symm ⟨y, hy⟩, by simp⟩
      · rintro ⟨i, rfl⟩
        exact (e i).2
  · rintro ⟨y, hy, hΔ⟩
    have hinj : Function.Injective fun i => (y i).sequence_term :=
      (main_zariski_theorem.point_underlying_injective P.C).comp hy
    have delta_ne_zero_4 : P.Δ = Finset.univ.image (fun i => (y i).sequence_term) := by
      apply Finset.coe_injective
      rw [hΔ]
      simp
    have hcard : P.Δ.card = n := by
      rw [delta_ne_zero_4, Finset.card_image_of_injective _ hinj]
      simp
    refine ⟨hcard, ?_⟩
    unfold Pair.frame_degree
    rw [Finset.sum_congr rfl (g := fun _ => 1), Finset.sum_const, hcard, smul_eq_mul, mul_one]
    intro z hz
    have hz' : z ∈ Set.range fun i => (y i).sequence_term := by
      rw [← hΔ]
      exact hz
    obtain ⟨i, rfl⟩ := hz'
    obtain ⟨h1, -⟩ := main_zariski_theorem.spec_iso_factorization P.C (y i)
    exact (main_zariski_theorem.residue_degree_one_iff_phi_surjective P.C _).mpr
      ((CategoryTheory.ConcreteCategory.isIso_iff_bijective _).mp h1).2

end bounded_height_framework.smooth_proper_integral_curve
