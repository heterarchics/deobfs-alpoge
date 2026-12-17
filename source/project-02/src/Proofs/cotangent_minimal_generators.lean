module
public import Proofs.arithmetic_equidistribution_2
public import Proofs.stalk_definedness_generic_point
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

noncomputable section

open IsLocalRing

namespace bounded_height_framework.distance_completeness.cotangent_minimal_generators

variable {S : Type} [CommRing S] [IsLocalRing S]

private theorem cotangent_span_is_top {n : ℕ} (y : Fin n → S)
    (hmem : ∀ i, y i ∈ maximalIdeal S) (hy : Ideal.span (Set.range y) = maximalIdeal S) :
    Submodule.span (ResidueField S)
      (Set.range fun i => (maximalIdeal S).toCotangent ⟨y i, hmem i⟩) = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  obtain ⟨⟨a, ha⟩, rfl⟩ := Ideal.toCotangent_surjective _ v
  have ha' : a ∈ Submodule.span S (Set.range y) := by
    change a ∈ Ideal.span (Set.range y)
    rwa [hy]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp ha'
  have hsum : (⟨a, ha⟩ : maximalIdeal S) = ∑ i, c i • (⟨y i, hmem i⟩ : maximalIdeal S) :=
    Subtype.ext (by simp [← hc])
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul, ← algebraMap_smul (ResidueField S)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem cotangent_linear_independent {n : ℕ} (y : Fin n → S)
    (hmem : ∀ i, y i ∈ maximalIdeal S) (hy : Ideal.span (Set.range y) = maximalIdeal S)
    (hn : (maximalIdeal S).spanFinrank = n) :
    LinearIndependent (ResidueField S)
      (fun i => (maximalIdeal S).toCotangent ⟨y i, hmem i⟩ : Fin n → CotangentSpace S) := by
  classical
  have fg : (maximalIdeal S).FG := ⟨Finset.univ.image y, by simpa using hy⟩
  refine linearIndependent_of_top_le_span_of_card_eq_finrank
    (cotangent_span_is_top y hmem hy).ge ?_
  rw [Fintype.card_fin, ← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace_of_fg fg, hn]

private theorem linear_independent_cotangent_implies_minimal_generators {r : ℕ} (z : Fin r → S)
    (hmem : ∀ i, z i ∈ maximalIdeal S)
    (hli : LinearIndependent (ResidueField S)
      (fun i => (maximalIdeal S).toCotangent ⟨z i, hmem i⟩ : Fin r → CotangentSpace S)) :
    minimal_generators_mod_sq z := by
  refine ⟨hmem, fun c hc i => ?_⟩
  have hs : ∑ j, c j * z j ∈ maximalIdeal S :=
    Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hmem j)
  have h0 : (maximalIdeal S).toCotangent ⟨_, hs⟩ = 0 := (Ideal.toCotangent_eq_zero _ _).mpr hc
  have hsum : (⟨_, hs⟩ : maximalIdeal S) = ∑ j, c j • (⟨z j, hmem j⟩ : maximalIdeal S) :=
    Subtype.ext (by simp)
  rw [hsum, map_sum] at h0
  simp_rw [map_smul, ← algebraMap_smul (ResidueField S) (c _)] at h0
  have := Fintype.linearIndependent_iff.mp hli (fun j => algebraMap S (ResidueField S) (c j)) h0 i
  exact (residue_eq_zero_iff _).mp this

end bounded_height_framework.distance_completeness.cotangent_minimal_generators

namespace bounded_height_framework.distance_completeness

open bounded_height_framework.distance_completeness.cotangent_minimal_generators

theorem main_result_regular_local_ring_associated : cotangent_minimal_generators := by
  intro A _ _ h n y J hdim hy h_final_property
  have hmem : ∀ i, y i ∈ maximalIdeal (AdicCompletion (maximalIdeal A) A) :=
    fun i => hy ▸ Ideal.subset_span ⟨i, rfl⟩
  have hn : (maximalIdeal (AdicCompletion (maximalIdeal A) A)).spanFinrank = n := by
    have h1 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)
    rw [← hdim, ← AdicCompletion.spanFinrank_maximalIdeal_eq] at h1
    exact_mod_cast h1
  have hli := cotangent_linear_independent y hmem hy hn
  let e : Fin J.card ≃ J := J.equivFin.symm
  let f : Fin J.card → Fin n := fun i => (e i : Fin n)
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  refine ⟨A, inferInstance, inferInstance, inferInstance, Algebra.id A, Module.Flat.self,
    inferInstance, by simp, J.card, y ∘ f,
    linear_independent_cotangent_implies_minimal_generators _ (fun i => hmem (f i)) (hli.comp f hf), ?_⟩
  have H_product_rule : ∏ i, (y ∘ f) i = ∏ i ∈ J, y i := by
    simp only [Function.comp_apply, f]
    rw [e.prod_comp (fun j : J => y j), Finset.prod_coe_sort]
  rw [H_product_rule]
  exact h_final_property

end bounded_height_framework.distance_completeness
