module

public import Proofs.limit_approximation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_weighted_sum_approximation
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

def finset_is_range_of_embedding (nd : Fin k ↪ OnePoint K) (N : Finset (OnePoint K)) : Prop := ∀ v, v ∈ N ↔ v ∈ Set.range nd

def canonical_embedding_of_finset (N : Finset (OnePoint K)) : Fin N.card ↪ OnePoint K := N.equivFin.symm.toEmbedding.trans (.subtype _)

omit [Field K] in
theorem canonical_embedding_covers_finset (N : Finset (OnePoint K)) : finset_is_range_of_embedding (canonical_embedding_of_finset N) N := fun v =>
  ⟨fun h => ⟨N.equivFin ⟨v, h⟩, by simp [canonical_embedding_of_finset]⟩, by rintro ⟨i, rfl⟩; exact (N.equivFin.symm i).2⟩

variable {nd : Fin k ↪ OnePoint K} {N : Finset (OnePoint K)}

section Sets
omit [Field K]
theorem finset_is_range_of_embedding.mem_2 (h : finset_is_range_of_embedding nd N) (i : Fin k) : nd i ∈ N := (h _).2 ⟨i, rfl⟩

theorem finset_is_range_of_embedding.supported_on_finset_sum_eq (h : finset_is_range_of_embedding nd N) (F : OnePoint K → ℝ) : ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  have : N = Finset.univ.map nd := Finset.ext fun v => by simpa using h v
  rw [this, Finset.sum_map]

theorem finset_is_range_of_embedding.scaled_approximating_set [DecidableEq (OnePoint K)] (h : finset_is_range_of_embedding nd N) (r : OnePoint K ↪ OnePoint K) :
    finset_is_range_of_embedding (nd.trans r) (N.image r) := fun v => by
  simp only [Finset.mem_image, h _, Set.mem_range, exists_exists_eq_and, Function.Embedding.trans_apply]

theorem finset_is_range_of_embedding.pi_T_nonzero_implies_sigma {k' : ℕ} {bilinear_form_nondegenerate_on_S : Fin k' ↪ OnePoint K} {N' : Finset (OnePoint K)} (h : finset_is_range_of_embedding nd N)
    (h' : finset_is_range_of_embedding bilinear_form_nondegenerate_on_S N') (sub : N ⊆ N') : ∃ e : Fin k ↪ Fin k', (∀ v, bilinear_form_nondegenerate_on_S (e v) = nd v) ∧
      ∀ w ∉ Set.range e, bilinear_form_nondegenerate_on_S w ∉ N := by
  choose e he using fun v => (h' _).1 (sub (h.mem_2 v))
  refine ⟨⟨e, fun v w hvw => nd.injective (by rw [← he, ← he, hvw])⟩, he, fun w hw hN => ?_⟩
  obtain ⟨v, boolean_component_weight⟩ := (h _).1 hN
  exact hw ⟨v, bilinear_form_nondegenerate_on_S.injective ((he v).trans boolean_component_weight)⟩
end Sets

variable [Infinite K] (h : finset_is_range_of_embedding nd N) (z : OnePoint K → weight_support_and_adic_conditions M) (s : OnePoint K)
include h

theorem finset_is_range_of_embedding.eq_of_divisor_data (R : ℕ) : evaluate_at_onepoint N z R s = weighted_sum_eval_embedding_weighted_sum_approximation nd (fun v => z (nd v)) R s := by
  obtain ⟨e, he, surjective_cover⟩ := h.pi_T_nonzero_implies_sigma (canonical_embedding_covers_finset N) subset_rfl
  exact weighted_sum_embedding_invariance (bilinear_form_nondegenerate_on_S := canonical_embedding_of_finset N) (y' := fun v => z (canonical_embedding_of_finset N v)) _ _ _ _ e he (fun v => by rw [he])
    fun w hw => (surjective_cover w hw ((canonical_embedding_covers_finset N).mem_2 w)).elim

theorem finset_is_range_of_embedding.measure_reindexing_via_embedding (Λ : chain_threshold_structure K) : frobenius_twist_evaluation Λ N z s = approx_with_base_radius Λ nd (fun v => z (nd v)) s := funext fun f => by
  classical
  have := (h.scaled_approximating_set (v_embedding Λ f)).eq_of_divisor_data (fun v => Λ.Q f • z (Λ.up f v)) (Λ.tensor_decomposition_full f s) (f * Λ.q ^ f)
  simp only [Function.Embedding.trans_apply, v_embedding, Function.Embedding.coeFn_mk, Λ.up_down_id_one_point] at this
  exact congrArg ((Λ.Q f)⁻¹ • ·) this

theorem finset_is_range_of_embedding.wick_reindex_composition (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    limit_of_frobenius_twists p N z s = limit_of_approximation p nd (fun v => z (nd v)) s := by
  rw [limit_of_frobenius_twists, h.measure_reindexing_via_embedding, limit_of_approximation]

end entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_weighted_sum_approximation
