module
public import Proofs.height_scaling_laws

public section

noncomputable section
namespace bounded_height_framework.height_bound_conjectures.Frame.measure_minkowski_constructions
open NumberField Module Finset

namespace infinite_place_embedding_counts

theorem sum_infinite_places_mult_weighted_eq_sum_embeddings (K : Type) [Field K] [NumberField K] (g : InfinitePlace K → ℝ) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * g w = ∑ ψ : K →+* ℂ, g (InfinitePlace.mk ψ) := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun ψ : K →+* ℂ => InfinitePlace.mk ψ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2], Finset.sum_const,
    nsmul_eq_mul, InfinitePlace.card_filter_mk_eq]

theorem card_embeddings_lying_over_sigma_eq_finrank (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (σ : F →+* ℂ) [DecidablePred fun ψ : L →+* ℂ => ψ.comp (algebraMap F L) = σ] :
    #{ψ : L →+* ℂ | ψ.comp (algebraMap F L) = σ} = finrank F L := by
  let : Algebra F ℂ := σ.toAlgebra
  rw [← AlgHom.card F L ℂ, ← Finset.card_univ]
  symm
  refine Finset.card_nbij (fun f => (f : L →+* ℂ)) (fun f _ => ?_) AlgHom.coe_ringHom_injective.injOn
    (fun ψ hψ => ?_)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    ext x
    simp [RingHom.algebraMap_toAlgebra]
  · have hψ' : ψ.comp (algebraMap F L) = σ := by simpa using hψ
    exact ⟨⟨ψ, fun x => by simp [RingHom.algebraMap_toAlgebra, ← hψ']⟩, by simp, rfl⟩

end infinite_place_embedding_counts

open infinite_place_embedding_counts in
theorem infinite_place_sum_scaling_holds : infinite_place_embedding_counts := by
  intro F L _ _ _ _ _ φ
  classical
  rw [sum_infinite_places_mult_weighted_eq_sum_embeddings L, sum_infinite_places_mult_weighted_eq_sum_embeddings F, Finset.mul_sum]
  simp_rw [InfinitePlace.comap_mk]
  rw [← Finset.univ.sum_fiberwise (fun ψ : L →+* ℂ => ψ.comp (algebraMap F L))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_congr rfl fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2], Finset.sum_const,
    nsmul_eq_mul, card_embeddings_lying_over_sigma_eq_finrank F L σ]

end bounded_height_framework.height_bound_conjectures.Frame.measure_minkowski_constructions
