module

public import Proofs.automorphism_energy
import Proofs.product_metric_space_dist
import Proofs.probabilistic_independence_bounds_4
import Proofs.good_regime_eventual_bounds
import Proofs.independent_family_props
import Proofs.event_probability_bounds
import Proofs.finset_sum_pairing_identities

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L}

theorem product_invariant_under_equiv {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, product_finite_type → Γ i} (hX : uniform_random_variable (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, is_nonpositive_on_special_set (y i)) (hf : ∀ i, stabilizer_of_coloring (X i) (y i))
    {ν' : Type} [Fintype ν'] (e : ν' ≃ ν) : span_of_finset_pairwise Finset.univ (y ∘ e) = span_of_finset_pairwise Finset.univ y := by
  have hI : mutually_independent X := (indep_pi_iff.mp hX).2
  haveI := w.toExt.is_dense_field_ext
  obtain ⟨K, hK, y_hyp, -⟩ := exists_normed_set_containing_family (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hm := hK.sum_embedding_map e.toEmbedding (t := Finset.univ) (u := y) (fun i _ => y_hyp (e i))
  rw [Finset.map_univ_equiv] at hm
  exact hm.symm


theorem pairing_with_sum {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, product_finite_type → Γ i} (hX : uniform_random_variable (fun o i => X i o)) (y y' : ν → w.W.M.F) (hy : ∀ i, is_nonpositive_on_special_set (y i)) (hy' : ∀ i, is_nonpositive_on_special_set (y' i))
    (hf : ∀ i, stabilizer_of_coloring (X i) (y i)) (hf' : ∀ i, stabilizer_of_coloring (X i) (y' i)) :
    inner_product_form (span_of_finset_pairwise Finset.univ y) (span_of_finset_pairwise Finset.univ y') = ∑ i, inner_product_form (y i) (y' i) := by
  have hI : mutually_independent X := (indep_pi_iff.mp hX).2
  haveI := w.toExt.is_dense_field_ext
  obtain ⟨-, -, hip, -⟩ := full_fold_box_metric_identities (W := w.W) (Z' := fun _ : product_finite_type => ()) hI
    (modular_update_probability.indep_trivial (Loc.iInf_mem_x hI.1)) (fun i => additive_combinatorics_sieve.Field.field_galois_approximation.constrained_set_product_distance.nonempty_constrained_set w.tomasking_structure (X i))
    (fun i x hx => ⟨hx.2, hx.1⟩) (x := y) (x' := y') (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf' i, hy' i⟩)
    (y := 0) (y' := 0) (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _) (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _)
  simpa [inner_product_form] using hip


theorem product_dist_squared_equals_sum_dist_squared {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, product_finite_type → Γ i} (hX : uniform_random_variable (fun o i => X i o)) (y y' : ν → w.W.M.F) (hy : ∀ i, is_nonpositive_on_special_set (y i)) (hy' : ∀ i, is_nonpositive_on_special_set (y' i))
    (hf : ∀ i, stabilizer_of_coloring (X i) (y i)) (hf' : ∀ i, stabilizer_of_coloring (X i) (y' i)) :
    dist (span_of_finset_pairwise Finset.univ y) (span_of_finset_pairwise Finset.univ y') ^ 2 = ∑ i, dist (y i) (y' i) ^ 2 :=
  additive_combinatorics_sieve.Field.field_galois_approximation.product_distance_squared w.tomasking_structure (indep_pi_iff.mp hX).2 y y' (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf' i, hy' i⟩)


end spectral_character_approximation.sieve_data_structure_spectral_character_approximation
