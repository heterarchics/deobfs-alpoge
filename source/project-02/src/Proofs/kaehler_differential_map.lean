import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

namespace kaehler_differential_galois_maps

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

private def pair_symm (φ : FieldIsomorphism k F F') : FieldIsomorphism k F' F where
  σ := φ.σ.symm
  τ := φ.τ.symm
  comm c := by
    apply φ.σ.injective
    rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]

private def target_module (_φ : FieldIsomorphism k F F') : Type := Ω[F'⁄k]

noncomputable local instance (φ : FieldIsomorphism k F F') : AddCommGroup (target_module φ) :=
  inferInstanceAs (AddCommGroup Ω[F'⁄k])

noncomputable local instance (φ : FieldIsomorphism k F F') : Module F (target_module φ) :=
  Module.compHom Ω[F'⁄k] φ.σ.toRingHom

noncomputable local instance (φ : FieldIsomorphism k F F') : Module k (target_module φ) :=
  Module.compHom Ω[F'⁄k] φ.τ.toRingHom

local instance (φ : FieldIsomorphism k F F') : IsScalarTower k F (target_module φ) where
  smul_assoc c a := by
    show ∀ m : Ω[F'⁄k], φ.σ (c • a) • m = φ.τ c • (φ.σ a • m)
    intro m
    rw [Algebra.smul_def, map_mul, φ.comm, mul_smul, algebraMap_smul]

private noncomputable def kaehler_lift_derivation (φ : FieldIsomorphism k F F') : Derivation k F (target_module φ) where
  toFun a := (KaehlerDifferential.D k F' (φ.σ a) : Ω[F'⁄k])
  map_add' a b := by
    show (KaehlerDifferential.D k F' (φ.σ (a + b)) : Ω[F'⁄k]) =
      KaehlerDifferential.D k F' (φ.σ a) + KaehlerDifferential.D k F' (φ.σ b)
    rw [map_add, map_add]
  map_smul' c a := by
    show (KaehlerDifferential.D k F' (φ.σ (c • a)) : Ω[F'⁄k]) =
      φ.τ c • KaehlerDifferential.D k F' (φ.σ a)
    rw [Algebra.smul_def, map_mul, φ.comm, ← Algebra.smul_def, Derivation.map_smul]
  map_one_eq_zero' := by
    show (KaehlerDifferential.D k F' (φ.σ 1) : Ω[F'⁄k]) = 0
    rw [map_one, Derivation.map_one_eq_zero]
  leibniz' a b := by
    show (KaehlerDifferential.D k F' (φ.σ (a * b)) : Ω[F'⁄k]) =
      φ.σ a • KaehlerDifferential.D k F' (φ.σ b) + φ.σ b • KaehlerDifferential.D k F' (φ.σ a)
    rw [map_mul, Derivation.leibniz]

private noncomputable def kaehler_map (φ : FieldIsomorphism k F F') (ω : Ω[F⁄k]) : Ω[F'⁄k] :=
  (kaehler_lift_derivation φ).liftKaehlerDifferential ω

private theorem kaehler_map_commutes_with_d (φ : FieldIsomorphism k F F') (s : F) :
    kaehler_map φ (KaehlerDifferential.D k F s) = KaehlerDifferential.D k F' (φ.σ s) :=
  (kaehler_lift_derivation φ).liftKaehlerDifferential_comp_D s

private theorem kaehler_map_preserves_zero (φ : FieldIsomorphism k F F') : kaehler_map φ 0 = 0 :=
  map_zero (kaehler_lift_derivation φ).liftKaehlerDifferential

private theorem kaehler_map_additive (φ : FieldIsomorphism k F F') (ω η : Ω[F⁄k]) :
    kaehler_map φ (ω + η) = kaehler_map φ ω + kaehler_map φ η :=
  map_add (kaehler_lift_derivation φ).liftKaehlerDifferential ω η

private theorem kaehler_map_smul_F (φ : FieldIsomorphism k F F') (a : F) (ω : Ω[F⁄k]) :
    kaehler_map φ (a • ω) = φ.σ a • kaehler_map φ ω :=
  (kaehler_lift_derivation φ).liftKaehlerDifferential.map_smul a ω

private theorem kaehler_map_smul_k (φ : FieldIsomorphism k F F') (c : k) (ω : Ω[F⁄k]) :
    kaehler_map φ (c • ω) = φ.τ c • kaehler_map φ ω := by
  rw [← algebraMap_smul F c ω, kaehler_map_smul_F, φ.comm, algebraMap_smul]

private theorem kaehler_map_inverse (φ : FieldIsomorphism k F F') (ψ : FieldIsomorphism k F' F)
    (h : ∀ a, ψ.σ (φ.σ a) = a) (ω : Ω[F⁄k]) : kaehler_map ψ (kaehler_map φ ω) = ω := by
  have hω : ω ∈ Submodule.span F (Set.range (KaehlerDifferential.D k F)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rw [kaehler_map_commutes_with_d, kaehler_map_commutes_with_d, h]
  | zero => rw [kaehler_map_preserves_zero, kaehler_map_preserves_zero]
  | add x y _ _ hx hy => rw [kaehler_map_additive, kaehler_map_additive, hx, hy]
  | smul a x _ hx => rw [kaehler_map_smul_F, kaehler_map_smul_F, h, hx]

private def kaehler_span_set (k F : Type) [Field k] [Field F] [Algebra k F] : Set (Ω[F⁄k]) :=
  {ω | ∀ P : valuation_subring_data_reduced_basis_valuation k F, ω ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s}}

private theorem kaehler_map_preserves_span (φ : FieldIsomorphism k F F') {ω : Ω[F⁄k]}
    (hω : ω ∈ kaehler_span_set k F) : kaehler_map φ ω ∈ kaehler_span_set k F' := by
  intro P'
  have hR : ∀ r : F, r ∈ (P'.map_3 (pair_symm φ)).R → φ.σ r ∈ P'.R := by
    intro r hr
    rw [valuation_subring_data_reduced_basis_valuation.map_3, ValuationSubring.mem_comap] at hr
    simpa [pair_symm] using hr
  refine AddSubmonoid.closure_induction (motive := fun x _ => kaehler_map φ x ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P'.R, ∃ s ∈ P'.R, η = r • KaehlerDifferential.D k F' s}) ?_ ?_ ?_
    (hω (P'.map_3 (pair_symm φ)))
  · rintro x ⟨r, hr, s, hs, rfl⟩
    rw [kaehler_map_smul_F, kaehler_map_commutes_with_d]
    exact AddSubmonoid.subset_closure ⟨φ.σ r, hR r hr, φ.σ s, hR s hs, rfl⟩
  · rw [kaehler_map_preserves_zero]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [kaehler_map_additive]
    exact add_mem hx hy

private theorem galois_automorphism_preserves_fixed_field (φ : FieldIsomorphism k F F') {ω : Ω[F⁄k]}
    (hω : ω ∈ kaehler_submodule k F) : kaehler_map φ ω ∈ kaehler_submodule k F' := by
  induction hω using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (kaehler_map_preserves_span φ hx)
  | zero => rw [kaehler_map_preserves_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [kaehler_map_additive]; exact add_mem hx hy
  | smul c x _ hx => rw [kaehler_map_smul_k]; exact Submodule.smul_mem _ _ hx

private noncomputable def galois_fixed_field_equiv (φ : FieldIsomorphism k F F') : kaehler_submodule k F ≃+ kaehler_submodule k F' where
  toFun ω := ⟨kaehler_map φ ω, galois_automorphism_preserves_fixed_field φ ω.2⟩
  invFun η := ⟨kaehler_map (pair_symm φ) η, galois_automorphism_preserves_fixed_field (pair_symm φ) η.2⟩
  left_inv ω := Subtype.ext (kaehler_map_inverse φ (pair_symm φ) φ.σ.symm_apply_apply ω)
  right_inv η := Subtype.ext (kaehler_map_inverse (pair_symm φ) φ φ.σ.apply_symm_apply η)
  map_add' ω η := Subtype.ext (kaehler_map_additive φ ω η)

private theorem v_rank_eq_g (φ : FieldIsomorphism k F F') : genus_2 k F' = genus_2 k F := by
  unfold genus_2
  rw [Module.finrank, Module.finrank,
    rank_eq_of_equiv_equiv φ.τ (galois_fixed_field_equiv φ) φ.τ.bijective fun c ω => Subtype.ext
      (kaehler_map_smul_k φ c ω)]

private theorem adjoin_image_under_ring_hom (φ : FieldIsomorphism k F F') (x : F) {a : F}
    (ha : a ∈ IntermediateField.adjoin k {x}) :
    φ.σ a ∈ IntermediateField.adjoin k {φ.σ x} := by
  let L : IntermediateField k F :=
    ((IntermediateField.adjoin k {φ.σ x}).toSubfield.comap φ.σ.toRingHom).toIntermediateField
      fun c => by
        show φ.σ (algebraMap k F c) ∈ IntermediateField.adjoin k {φ.σ x}
        rw [φ.comm]
        exact IntermediateField.algebraMap_mem _ _
  have hle : IntermediateField.adjoin k {x} ≤ L := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.subset_adjoin k {φ.σ x} (Set.mem_singleton _)
  exact hle ha

private theorem transcendental_map_equiv (φ : FieldIsomorphism k F F') {x : F} (hx : Transcendental k x) :
    Transcendental k (φ.σ x) := by
  rintro ⟨p, hp, hpx⟩
  apply hx
  refine ⟨p.map φ.τ.symm.toRingHom, (Polynomial.map_ne_zero_iff φ.τ.symm.injective).mpr hp, ?_⟩
  apply φ.σ.injective
  have hcomp : φ.σ.toRingHom.comp ((algebraMap k F).comp φ.τ.symm.toRingHom) = algebraMap k F' := by
    ext c
    simp [φ.comm]
  change φ.σ.toRingHom (Polynomial.aeval x (p.map φ.τ.symm.toRingHom)) = φ.σ 0
  rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, hcomp,
    ← Polynomial.aeval_def]
  exact hpx

private theorem galois_extension_is_normal_separable [hF : alg_closed_char_zero_with_transcendental_ext k F] (φ : FieldIsomorphism k F F') : alg_closed_char_zero_with_transcendental_ext k F' := by
  obtain ⟨x, hx, hfin⟩ := hF.finite_type_integral_finitely_generated
  refine ⟨hF.h_alg_closed, hF.char_zero_k, φ.σ x, transcendental_map_equiv φ hx, ?_⟩
  have h_rk_apply : ∀ b ∈ IntermediateField.adjoin k {φ.σ x},
      φ.σ.symm b ∈ IntermediateField.adjoin k {x} := fun b hb => by
    have := adjoin_image_under_ring_hom (pair_symm φ) (φ.σ x) hb
    simpa [pair_symm] using this
  let restr : IntermediateField.adjoin k {x} →+* IntermediateField.adjoin k {φ.σ x} :=
    φ.σ.toRingHom.restrict _ _ fun a ha => adjoin_image_under_ring_hom φ x ha
  have hbij : Function.Bijective restr := by
    refine ⟨fun a b hab => Subtype.ext (φ.σ.injective (congrArg Subtype.val hab)), fun b => ?_⟩
    exact ⟨⟨φ.σ.symm b, h_rk_apply b b.2⟩, Subtype.ext (φ.σ.apply_symm_apply b)⟩
  have hrank := rank_eq_of_equiv_equiv restr φ.σ.toAddEquiv hbij fun a m => by
    show φ.σ ((a : F) * m) = φ.σ (a : F) * φ.σ m
    exact map_mul φ.σ (a : F) m
  have hlt : Module.rank (IntermediateField.adjoin k {x}) F < Cardinal.aleph0 :=
    Module.rank_lt_aleph0_iff.mpr hfin
  rw [hrank] at hlt
  exact Module.rank_lt_aleph0_iff.mp hlt

end kaehler_differential_galois_maps

theorem frame_transcendental_implication : implication_chain_f_reduced_basis_valuation := by
  intro _ _ k F F' _ _ _ _ _ _ φ
  exact ⟨kaehler_differential_galois_maps.galois_extension_is_normal_separable φ, kaehler_differential_galois_maps.v_rank_eq_g φ⟩

end bounded_height_framework.reduced_basis_valuation
