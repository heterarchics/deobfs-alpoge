module

public import Proofs.hensel_embedding_extension

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.quadratic_field_height_bounds

open Polynomial IntermediateField valuation_height_bounds_4.heights_valuations_kahler

section section_name_26

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K]

private theorem top_intermediate_field_map_eq_adjoin_X :
    (⊤ : IntermediateField k (RatFunc k)).map (IsScalarTower.toAlgHom k (RatFunc k) K) =
      k⟮algebraMap (RatFunc k) K RatFunc.X⟯ := by
  rw [← RatFunc.adjoin_X, adjoin_map, Set.image_singleton]
  rfl

private theorem tensor_element_in_adjoin_range (c : RatFunc k) :
    algebraMap (RatFunc k) K c ∈ k⟮algebraMap (RatFunc k) K RatFunc.X⟯ := by
  rw [← top_intermediate_field_map_eq_adjoin_X]
  exact ⟨c, trivial, rfl⟩

private theorem finrank_adjoin_X_eq_finrank :
    Module.finrank k⟮algebraMap (RatFunc k) K RatFunc.X⟯ K = Module.finrank (RatFunc k) K := by
  let i : RatFunc k ≃ₐ[k] k⟮algebraMap (RatFunc k) K RatFunc.X⟯ :=
    topEquiv.symm.trans ((equivMap ⊤ (IsScalarTower.toAlgHom k (RatFunc k) K)).trans
      (equivOfEq top_intermediate_field_map_eq_adjoin_X))
  refine (Algebra.finrank_eq_of_equiv_equiv i.toRingEquiv (RingEquiv.refl K) ?_).symm
  ext c
  rfl

end section_name_26

theorem open_immersion_integral_property_quadratic_field_height_bounds : existence_of_special_pair := by
  intro k _ G hG total_coeff_degree
  set G' := G.map (algebraMap k[X] (RatFunc k)) with bind_result
  have hG' : Irreducible G' :=
    ((hG.isPrimitive total_coeff_degree.ne').irreducible_iff_irreducible_map_fraction_map
      (K := RatFunc k)).mp hG
  have : Fact (Irreducible G') := ⟨hG'⟩
  set t := algebraMap (RatFunc k) (AdjoinRoot G') RatFunc.X
  have hcomp : (aeval t : k[X] →ₐ[k] AdjoinRoot G').toRingHom =
      (algebraMap (RatFunc k) (AdjoinRoot G')).comp (algebraMap k[X] (RatFunc k)) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [IsScalarTower.algebraMap_apply k (RatFunc k) (AdjoinRoot G')]
    · simp [t, RatFunc.algebraMap_X]
  refine ⟨AdjoinRoot G', inferInstance, inferInstance, t, AdjoinRoot.root G', ?_⟩
  refine ⟨(transcendental_algebraMap_iff (algebraMap (RatFunc k) _).injective).mpr
    RatFunc.transcendental_X, ?_, ?_, total_coeff_degree, ?_⟩
  · rw [eq_top_iff]
    intro z _
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    have hy : AdjoinRoot.root G' ∈ k⟮t, AdjoinRoot.root G'⟯ :=
      subset_adjoin k {t, AdjoinRoot.root G'} (Set.mem_insert_of_mem t (Set.mem_singleton _))
    have hle : k⟮t⟯ ≤ k⟮t, AdjoinRoot.root G'⟯ :=
      adjoin.mono k {t} {t, AdjoinRoot.root G'} (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    exact mul_mem (hle (tensor_element_in_adjoin_range (p.coeff i))) (pow_mem hy i)
  · rw [hcomp, ← eval₂_map, AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.eval₂_root G'
  · rw [finrank_adjoin_X_eq_finrank, (AdjoinRoot.powerBasis hG'.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim, bind_result,
      natDegree_map_eq_of_injective (IsFractionRing.injective k[X] (RatFunc k))]

end valuation_height_bounds_4.quadratic_field_height_bounds
