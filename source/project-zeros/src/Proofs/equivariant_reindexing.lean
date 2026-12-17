module
public import Proofs.field_sieve_construction
public import Proofs.sieve_weight_properties

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem good_reduction_element.equiv_reindex {sc : sieve_parameter_context} (hω : w.tendsto_to_zero_transverse_tendsto sc.ω) {ν ν' : Type} [Fintype ν] [DecidableEq ν]
    [Fintype ν'] [DecidableEq ν'] (e : ν ≃ ν') {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : ∀ i, decreasing_truncated_sequence_prop sc.n (a i)) {V : ν → product_finite_type → 𝓞 L} {x : w.W.M.F} (h : w.good_reduction_element sc a V x) :
    w.good_reduction_element sc (fun i => a (e.symm i.1, i.2)) (fun β => V (e.symm β)) x := by
  classical
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, prime_weight_structure.weight_exception_sum_bound.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E hE
  obtain ⟨trunc_error_bound, h_trunc_error_bound⟩ := hE
  let e' : ν' × (L ≃ₐ[ℚ] L) ≃ ν × (L ≃ₐ[ℚ] L) := Equiv.prodCongr e.symm (Equiv.refl _)
  have h_k_exists_2 : uniform_random_variable fun o k => E (e'.symm k) o := uniform_random_variable.equiv_reindex (by convert trunc_error_bound) e'.symm.injective
  have hp' : ∀ α τ', probability_x (fun o => E (e'.symm (α, τ')) o ≠ w.sieve_map_definition P sc.n (τ' • V α o)) ≤ sc.τ := by
    intro α τ'
    have := h_trunc_error_bound (e α) τ'
    simpa [e', Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e'.symm k)) ⟨by convert h_k_exists_2, hp'⟩
  have hb := additive_combinatorics_sieve.sieve_weight_properties.sum_invariant_under_equiv w.omega_is_good P sc.n e' hs h_k_exists_2
  simp only [Equiv.symm_apply_apply] at hb
  have hb' : (span_of_finset_pairwise Finset.univ fun i : ν' × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P sc.n (a (e.symm i.1, i.2)) (E i)) =
      span_of_finset_pairwise Finset.univ fun k => w.omega_is_good.parallel_set P sc.n (a k) (E (e'.symm k)) := hb
  exact (congrArg (dist (w.residual_map P x)) hb').le.trans hd

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
