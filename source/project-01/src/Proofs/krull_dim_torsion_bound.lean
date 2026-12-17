import Proofs.abelian_torsion_cardinality

namespace matrix_quadratic_forms_2

open CategoryTheory AlgebraicGeometry galois_stabilizer_spec Limits

private theorem prime_ideal_dim_bound {F : Type} [Field F] (A : proper_integral_group_object_galois_stabilizer_arithmetic F) {g : ℕ} (hg : topologicalKrullDim A.X.left ≤ g) : dim A ≤ g := by
  unfold dim
  generalize topologicalKrullDim A.X.left = k at hg
  induction k using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
    have : k ≤ (g : ℕ∞) := by exact_mod_cast hg
    simpa using ENat.toNat_le_of_le_natCast this

private theorem dim_invariant_under_field_iso {F K : Type} [Field F] [Field K] (φ : F ≃+* K) (A : proper_integral_group_object_galois_stabilizer_arithmetic F) :
    dim (pullback_algebra_construction φ.toRingHom A) = dim A := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  have e : topologicalKrullDim (pullback A.X.hom (spec_map_of_ring_hom_abelian_variety_classification φ.toRingHom) : Scheme) = topologicalKrullDim A.X.left :=
    IsHomeomorph.topologicalKrullDim_eq _
      (Scheme.homeoOfIso (asIso (pullback.fst A.X.hom (spec_map_of_ring_hom_abelian_variety_classification φ.toRingHom)))).isHomeomorph
  exact congrArg (fun k : WithBot ℕ∞ => (k.unbotD 0).toNat) e

private theorem injective_add_hom_torsion_encard_le {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (inj : Function.Injective f) :
    {P : G | IsOfFinAddOrder P}.encard ≤ {P : H | IsOfFinAddOrder P}.encard := by
  rw [← inj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact AddMonoidHom.isOfFinAddOrder _ hP

private theorem epi_field_hom_torsion_encard_le {F K : Type} [Field F] [Field K] (j : F →+* K) [Epi (spec_map_of_ring_hom_abelian_variety_classification j)] (A : proper_integral_group_object_galois_stabilizer_arithmetic F) :
    {P : valuation_ring_structure A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : valuation_ring_structure (pullback_algebra_construction j A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  obtain ⟨u, -⟩ := additive_equiv_compatible_with_pullback_projection j A (RingHom.id K)
  refine le_trans (injective_add_hom_torsion_encard_le
    (valuation_ring_structure.map A (i := RingHom.id F) (i' := (RingHom.id K).comp j) j (RingHom.ext fun _ => rfl))
    fun P Q e => valuation_ring_structure.ext ?_) (injective_add_hom_torsion_encard_le u.toAddMonoidHom u.injective)
  have k : spec_map_of_ring_hom_abelian_variety_classification j ≫ P.additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification j ≫ Q.additive_spec_hom_left_component := congrArg valuation_ring_structure.additive_spec_hom_left_component e
  exact (cancel_epi _).1 k

private theorem field_iso_torsion_encard_le {F K : Type} [Field F] [Field K] (φ : F ≃+* K) (A : proper_integral_group_object_galois_stabilizer_arithmetic F) :
    {P : valuation_ring_structure A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : valuation_ring_structure (pullback_algebra_construction φ.toRingHom A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  exact epi_field_hom_torsion_encard_le φ.toRingHom A

theorem bounded_torsion_points_matrix_quadratic_forms_2.injection_card_bound {g d t : ℕ} (h : bounded_torsion_points_matrix_quadratic_forms_2 g d t) (F : Type) [Field F] [NumberField F] (A : proper_integral_group_object_galois_stabilizer_arithmetic F)
    (hd : Module.finrank ℚ F ≤ d) (hg : topologicalKrullDim A.X.left ≤ g) :
    {P : valuation_ring_structure A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤ t := by
  have := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨K, ⟨φ⟩⟩ : ∃ K : field_structure_def, Nonempty (F ≃ₐ[ℚ] K) :=
    ⟨(IsAlgClosed.lift : F →ₐ[ℚ] algebraic_closure_Q_galois_stabilizer_arithmetic).fieldRange, ⟨AlgEquiv.ofInjectiveField (IsAlgClosed.lift : F →ₐ[ℚ] algebraic_closure_Q_galois_stabilizer_arithmetic)⟩⟩
  have fin : FiniteDimensional ℚ K := φ.toLinearEquiv.finiteDimensional
  have : NumberField K := {}
  have hK : Module.finrank ℚ K ≤ d := φ.toLinearEquiv.finrank_eq.symm.trans_le hd
  exact (field_iso_torsion_encard_le φ.toRingEquiv A).trans
    (h K _ hK ((dim_invariant_under_field_iso φ.toRingEquiv A).trans_le (prime_ideal_dim_bound A hg))).1

end matrix_quadratic_forms_2
