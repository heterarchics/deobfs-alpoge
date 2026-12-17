import Proofs.valuation_wronskian_implications

namespace bounded_height_framework_2.schneider_transcendence_height

namespace kahler_differential_map

variable {k A B : Type} [Field k] [Field A] [Field B] [Algebra k A] [Algebra k B] [Algebra A B]
  [IsScalarTower k A B]

theorem kaehler_differential_map_commutes_with_algebra_map (x : A) :
    KaehlerDifferential.map k k A B (log_derivatives k x) = log_derivatives k (algebraMap A B x) := by
  rw [log_derivatives, log_derivatives, LinearMap.map_smul, KaehlerDifferential.map_D, ← map_inv₀, algebraMap_smul]

theorem kaehler_differential_map_preserves_membership (O : ValuationSubring A) {S T : Set A} {ω : Ω[A⁄k]}
    (hω : ω ∈ kahler_span k O S) (h : ∀ s ∈ S, log_derivatives k s ∈ kahler_span k O T) : ω ∈ kahler_span k O T :=
  Submodule.span_le.2 (by rintro _ ⟨s, hs, rfl⟩; exact h s hs) hω

theorem kaehler_differential_map_comap_membership (O : ValuationSubring B) (S : Set A) {ω : Ω[A⁄k]}
    (hω : ω ∈ kahler_span k (O.comap (algebraMap A B)) S) :
    KaehlerDifferential.map k k A B ω ∈ kahler_span k O (algebraMap A B '' S) := by
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    rw [kaehler_differential_map_commutes_with_algebra_map]
    exact Submodule.subset_span ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have hc : algebraMap A B c ∈ O := ValuationSubring.mem_comap.1 c.2
    have h1 : c • x = (c : A) • x := (algebraMap_smul A c x).symm
    have h2 : ∀ η : Ω[B⁄k], (⟨algebraMap A B c, hc⟩ : O) • η = algebraMap A B c • η :=
      fun η => (algebraMap_smul B (⟨algebraMap A B c, hc⟩ : O) η).symm
    rw [h1, LinearMap.map_smul, ← algebraMap_smul B, ← h2]
    exact Submodule.smul_mem _ _ hx

end kahler_differential_map

open kahler_differential_map IntermediateField in
theorem galois_invariant_implies_alg_closed_kahler_schneider_transcendence_height : opaque_prop_2 := by
  intro h_frobenius_defect_eq hinv k L _ _ _ _ _ O E y hk hy
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  set p := minpoly E y
  set F : IntermediateField E L := adjoin E (p.rootSet L)
  have : Polynomial.IsSplittingField E F p := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional E F := Polynomial.IsSplittingField.finiteDimensional F p
  have : IsGalois E F :=
    IsGalois.of_separable_splitting_field (p := p) (minpoly.irreducible hy.isIntegral).separable
  have primitive_recursive_primitive_recursive_approximation_3 : y ∈ F := subset_adjoin _ _
    (Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero hy.isIntegral, minpoly.aeval E y⟩)
  have : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set valuation_subring_2 := O.comap (algebraMap F L)
  have h_norm_ne_zero : ∀ a : k, algebraMap k F a ∈ valuation_subring_2 := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hk a
  let D : Subgroup (F ≃ₐ[E] F) :=
    { carrier := {σ | ∀ x, σ x ∈ valuation_subring_2 ↔ x ∈ valuation_subring_2}
      mul_mem' := fun {σ τ} hσ hτ x => (hσ (τ x)).trans (hτ x)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {σ} hσ x => by
        rw [← hσ (σ⁻¹ x)]
        simp }
  set Z : IntermediateField E F := fixedField D
  have : IsScalarTower k Z F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hpres : ∀ (σ : F ≃ₐ[Z] F) x, σ x ∈ valuation_subring_2 ↔ x ∈ valuation_subring_2 := by
    intro σ
    have hmem : σ.restrictScalars E ∈ Z.fixingSubgroup :=
      (mem_fixingSubgroup_iff _ _).2 fun z hz => σ.commutes ⟨z, hz⟩
    rw [fixingSubgroup_fixedField] at hmem
    exact hmem
  have h1 := hinv k Z F valuation_subring_2 h_norm_ne_zero hpres ⟨y, primitive_recursive_primitive_recursive_approximation_3⟩
  have h2 := kaehler_differential_map_preserves_membership valuation_subring_2 h1 (T := Set.range (algebraMap E F)) (by
    rintro _ ⟨z, rfl⟩
    exact h_frobenius_defect_eq k E F valuation_subring_2 h_norm_ne_zero _ fun σ hσ => (mem_fixedField_iff D _).1 z.2 σ hσ)
  have h3 := kaehler_differential_map_comap_membership O _ h2
  rw [kaehler_differential_map_commutes_with_algebra_map] at h3
  refine Submodule.span_mono (Set.image_mono ?_) h3
  rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
  exact e.2

end bounded_height_framework_2.schneider_transcendence_height
