module

public import Proofs.cone_decomposition_slices
public import Proofs.cone_mollifier_construction
public import Proofs.perm_homomorphism_commutes
public import Proofs.modular_assignment_setup
public import Proofs.sieve_parameter_context
public import Proofs.finset_sum_pairing_identities
public import Proofs.finset_sum_pair_ops

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem Cone.cone_invariant_under_reindexing {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}
    (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, decreasing_truncated_sequence_prop n (a k)) {F : saturation_set → κ → ZMod (p ^ n)} (hF : proper_analytic_action_data F) :
    Cone.cone_module_from_family S n (fun i => a (e i)) (fun ω i => F ω (e i)) = Cone.cone_module_from_family S n a F := by
  have hU := (indep_pi_iff (E := fun k ω => F ω k)).1 hF
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family hU.2 (x := fun k => mollifier_function_construction S n (a k) fun ω => F ω k) fun k =>
    ⟨(Cone.cone_construction_is_cone S (ha k)).valid_implies_well_formed _ (hU.1 k), (Cone.cone_construction_is_cone S (ha k)).eqv.span_implies (hU.1 k)⟩
  have h := cone_indep_bounds.sum_embedding_map e.toEmbedding (t := Finset.univ) (u := fun k => mollifier_function_construction S n (a k) fun ω => F ω k)
    fun i _ => hmem _
  rw [Finset.map_univ_equiv] at h
  exact h.symm

theorem main_construction_data_additive_combinatorics_sieve.cone_invariant_under_reindexing (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (n : ℕ) {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, decreasing_truncated_sequence_prop n (a k))
    {E : κ → saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data fun ω k => E k ω) :
    w.cone_module_from_family P n (fun i => a (e i)) (fun i => E (e i)) = w.cone_module_from_family P n a E := by
  by_cases hP : 7 ≤ (P : ℕ)
  · unfold main_construction_data_additive_combinatorics_sieve.cone_module_from_family main_construction_data_additive_combinatorics_sieve.span_membership_set
    simp only [dif_pos hP]
    rw [← core_linear_map, ← core_linear_map]
    congr 1
    exact Cone.cone_invariant_under_reindexing (w.sys P hP) e ha hE
  · unfold main_construction_data_additive_combinatorics_sieve.cone_module_from_family main_construction_data_additive_combinatorics_sieve.span_membership_set
    simp only [dif_neg hP]
    rw [modular_pair_constructions.finset_sum_zero (fun _ _ => rfl), modular_pair_constructions.finset_sum_zero (fun _ _ => rfl)]

theorem main_construction_data_additive_combinatorics_sieve.good_reduction_element.indep_family_reindex {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} {V : κ → saturation_set → ℤ} {x : w.A.M.F}
    (ha : ∀ k, decreasing_truncated_sequence_prop sc.n (a k)) (h : w.good_reduction_element sc a V x) :
    w.good_reduction_element sc (fun i => a (e i)) (fun i => V (e i)) x := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, ?_⟩
  unfold prime_weight_structure.weight_exception_sum_bound at h2 ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) h2
  intro P hP
  simp only [Finset.mem_filter] at hP ⊢
  refine ⟨hP.1, fun hQ => hP.2 ?_⟩
  intro E hE h_sum_bound_4
  have h_k_exists_3 : proper_analytic_action_data fun ω k => E (e.symm k) ω := by
    have := independent_family_measure.equiv_preserves_valid_config hE (Equiv.arrowCongr e (Equiv.refl _))
    convert this using 1
    funext ω k
    rfl
  have h_sum_bound_14 : ∀ k, probability_x (fun ω => E (e.symm k) ω ≠ real_span_lie _ (V k) ω) ≤ sc.τ := by
    intro k
    simpa [Equiv.apply_symm_apply] using h_sum_bound_4 (e.symm k)
  have key := hQ (fun k => E (e.symm k)) h_k_exists_3 h_sum_bound_14
  have hasFDeriv_re_of_hasDerivAt := w.cone_invariant_under_reindexing P sc.n e ha (E := fun k => E (e.symm k)) h_k_exists_3
  simp only [Equiv.symm_apply_apply] at hasFDeriv_re_of_hasDerivAt
  unfold main_construction_data_additive_combinatorics_sieve.cone_module_from_family at hasFDeriv_re_of_hasDerivAt
  rw [hasFDeriv_re_of_hasDerivAt]
  exact key

end additive_combinatorics_sieve
