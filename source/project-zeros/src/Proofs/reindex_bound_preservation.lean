module
public import Proofs.large_sieve_condition
public import Proofs.bilinear_form_independence_2
public import Proofs.finite_sum_convex_fubini
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.independent_family_props

@[expose] public section

noncomputable section
namespace spectral_character_approximation.prime_sum_bounded_measurable.reindex_preserves_large_sieve_bound

open additive_combinatorics_sieve additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve.Field
open scoped NNReal

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem reindex_preserves_bound {w : main_construction_data_additive_combinatorics_sieve L} {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (e : σ ≃ τ) {sc : sieve_parameter_context} {q : τ → ℕ} [∀ β, NeZero (q β)] {a : τ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ β, w.valuation_lifting sc (q β) (a β)) {R D ε : ℝ} (h : large_sieve_condition w (fun α => J (e α)) R D ε) :
    large_sieve_condition w J R D ε := by
  classical
  intro X hX
  have hX' : uniform_random_variable fun o (α : σ) => X (e α) o :=
    indep_equiv_map hX (Equiv.piCongrLeft' (fun β => vec_mod_q w.D (q β)) e.symm)
  have h_build_mf_eq : w.product_over_indexed_galois_families J X = w.product_over_indexed_galois_families (fun α => J (e α)) (fun α => X (e α)) := by
    have : w.W.IsDense := w.toExt.is_dense_field_ext
    obtain ⟨h_det_unit, hXI⟩ := (indep_pi_iff (E := X)).mp hX
    have center_eq_comap := main_construction_data_additive_combinatorics_sieve.conditional_expectation_measurable_field_galois_approximation w J X h_det_unit
    obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family hXI (x := fun β => w.product_over_galois_family (J β) (X β))
      fun β => ⟨(center_eq_comap.1 β).2, (center_eq_comap.1 β).1⟩
    have is_unit_preserved_under_ring_map := finite_sum_embedding_map hK e.toEmbedding Finset.univ
      (u := fun β => w.product_over_galois_family (J β) (X β)) fun i _ => hmem i
    rw [Finset.map_univ_equiv] at is_unit_preserved_under_ring_map
    unfold main_construction_data_additive_combinatorics_sieve.product_over_indexed_galois_families
    exact is_unit_preserved_under_ring_map
  rw [h_build_mf_eq, ← Fintype.card_congr e]
  exact h _ hX'

end spectral_character_approximation.prime_sum_bounded_measurable.reindex_preserves_large_sieve_bound
