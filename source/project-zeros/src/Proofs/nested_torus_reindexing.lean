module
public import Proofs.spectral_frame_parameters
public import Proofs.product_equivariance_map
public import Proofs.finset_sum_cone_lemmas
public import Proofs.finset_sum_pairing_identities
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.independent_family_props

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.nested_torus_reindexing_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

theorem nested_torus_reindexing {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ}
    [∀ α, NeZero (q α)] (N : ℕ) {a : τ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (q α) (a α))
    (X : product_finite_type → ∀ k : τ × Fin N, ZMod (q k.1)) (hX : uniform_random_variable X) :
    (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o i α => X o (α, i)) =
      w.build_mf_from_j_x N J (fun k ω => X ω k) := by
  obtain ⟨hU, hI⟩ := (indep_pi_iff (E := fun k ω => X ω k)).mp hX
  have hx : ∀ k : τ × Fin N, is_nonpositive_on_special_set ((J k.1).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y fun ω => X ω k) ∧
      stabilizer_of_coloring (fun ω => X ω k) ((J k.1).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y fun ω => X ω k) := fun k =>
    ⟨zero_implies_vanishing_under_hypothesis w.A.prod ((J k.1).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.mean _ (hU k)), (J k.1).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.fix _ (hU k)⟩
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family hI hx
  have hp := hK.finset_sum_fubini hmem
  have hc := hK.sum_commute (s := Finset.univ) (t := Finset.univ)
    (u := fun (α : τ) (i : Fin N) => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y fun ω => X ω (α, i))
    (fun α _ i _ => hmem (α, i))
  exact (hp.trans hc).symm

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.nested_torus_reindexing_2

end
