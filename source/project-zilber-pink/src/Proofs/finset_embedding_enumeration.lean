module
public import Proofs.infinite_sum_embedding_invariance

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_weighted_sum_approximation
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

def finset_is_range_of_embedding (nd : Fin k ↪ OnePoint K) (N : Finset (OnePoint K)) : Prop := ∀ v, v ∈ N ↔ v ∈ Set.range nd

def combined_index_equiv_fin (N : Finset (OnePoint K)) : Fin N.card ↪ OnePoint K := N.equivFin.symm.toEmbedding.trans (.subtype _)

omit [Field K] in
theorem enumeration_exists_embedding_weighted_sum_approximation (N : Finset (OnePoint K)) : finset_is_range_of_embedding (combined_index_equiv_fin N) N := fun v =>
  ⟨fun boolean_component_weight => ⟨N.equivFin ⟨v, boolean_component_weight⟩, by simp [combined_index_equiv_fin]⟩, fun ⟨i, hi⟩ => hi ▸ (N.equivFin.symm i).2⟩

variable {nd : Fin k ↪ OnePoint K} {N : Finset (OnePoint K)}

section Sets
omit [Field K]
theorem finset_is_range_of_embedding.lift_zero_mem (h : finset_is_range_of_embedding nd N) (i : Fin k) : nd i ∈ N := (h _).2 ⟨i, rfl⟩

theorem finset_is_range_of_embedding.sum_over_enumeration (h : finset_is_range_of_embedding nd N) (F : OnePoint K → ℝ) : ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  rw [show N = Finset.univ.map nd from Finset.ext fun v => by simp [h v], Finset.sum_map]

theorem finset_is_range_of_embedding.scaled_approximating_set [DecidableEq (OnePoint K)] (h : finset_is_range_of_embedding nd N) (r : OnePoint K ↪ OnePoint K) :
    finset_is_range_of_embedding (nd.trans r) (N.image r) := by
  intro v
  simp [h _]

theorem finset_is_range_of_embedding.bundle_T_nonzero_surjective {k' : ℕ} {bilinear_form_nondegenerate_on_S : Fin k' ↪ OnePoint K} {N' : Finset (OnePoint K)} (h : finset_is_range_of_embedding nd N)
    (h' : finset_is_range_of_embedding bilinear_form_nondegenerate_on_S N') (sub : N ⊆ N') : ∃ e : Fin k ↪ Fin k', (∀ v, bilinear_form_nondegenerate_on_S (e v) = nd v) ∧
      ∀ w ∉ Set.range e, bilinear_form_nondegenerate_on_S w ∉ N := by
  have hx : ∀ v, ∃ w, bilinear_form_nondegenerate_on_S w = nd v := fun v => (h' (nd v)).1 (sub (h.lift_zero_mem v))
  choose f hf using hx
  refine ⟨⟨f, fun a b hab => nd.injective (by rw [← hf a, ← hf b, hab])⟩, hf, ?_⟩
  intro w hw hN
  obtain ⟨i, hi⟩ := (h _).1 hN
  exact hw ⟨i, bilinear_form_nondegenerate_on_S.injective ((hf i).trans hi)⟩
end Sets

variable [Infinite K] (h : finset_is_range_of_embedding nd N) (z : OnePoint K → filtration_structure_filtration_weight_decomposition M) (s : OnePoint K)
include h

theorem finset_is_range_of_embedding.weighted_sum_via_enumeration (R : ℕ) : evaluate_at_onepoint N z R s = weighted_sum_eval_embedding_weighted_sum_approximation nd (fun v => z (nd v)) R s := by
  obtain ⟨e, he, hout⟩ := h.bundle_T_nonzero_surjective (enumeration_exists_embedding_weighted_sum_approximation N) subset_rfl
  refine (diagram_sum_eval_eq (combined_index_equiv_fin N) (fun v => z (combined_index_equiv_fin N v)) R s (construct_structured_object_probabilistic_independence_bounds N z R)
    (fun v => constructed_data_vanishes (combined_index_equiv_fin N) (fun v => z (combined_index_equiv_fin N v)) R v) fun _ => rfl).trans ?_
  refine sum_invariant_under_embedding nd _ R s e he (fun v => by simp only [he]) fun w hw => ?_
  exact absurd ((enumeration_exists_embedding_weighted_sum_approximation N).lift_zero_mem w) (hout w hw)

theorem finset_is_range_of_embedding.lattice_sum_via_enumeration (Λ : chain_threshold_structure K) : frobenius_twist_evaluation Λ N z s = approx_with_base_radius Λ nd (fun v => z (nd v)) s := by
  classical
  funext f
  have key := (h.scaled_approximating_set (embedding_embedding_weighted_sum_approximation Λ f)).weighted_sum_via_enumeration (fun v => Λ.Q f • z (Λ.up f v)) (Λ.factorization_exponent_stability_result f s) (f * Λ.q ^ f)
  refine congrArg (fun x => (Λ.Q f)⁻¹ • x) (key.trans (congrArg
    (fun y => weighted_sum_eval_embedding_weighted_sum_approximation (nd.trans (embedding_embedding_weighted_sum_approximation Λ f)) y (f * Λ.q ^ f) (Λ.factorization_exponent_stability_result f s)) (funext fun v => ?_)))
  show Λ.Q f • z (Λ.up f (Λ.factorization_exponent_stability_result f (nd v))) = Λ.Q f • z (nd v)
  rw [Λ.up_then_down_is_id]

theorem finset_is_range_of_embedding.P_equals_G_nonzero_q (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    limit_of_frobenius_twists p N z s = limit_of_approximation p nd (fun v => z (nd v)) s := by
  unfold limit_of_frobenius_twists limit_of_approximation
  rw [h.lattice_sum_via_enumeration z s]

end entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_weighted_sum_approximation
