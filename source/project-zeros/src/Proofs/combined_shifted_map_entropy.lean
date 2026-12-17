module

public import Proofs.spectral_approximation_main

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.main_structure_spectral_character_approximation

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : main_structure_spectral_character_approximation L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def combined_shifted_map (block_diagonal_matrix_house_bound_infrastructure : κ → ι) {q q' : ℕ} (X : κ → product_finite_type → vec_mod_q E.w.D q) (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q') :
    κ → product_finite_type → vec_mod_q E.w.D q :=
  fun k => E.w.elementary_row_map 1 (X k) fun o => -E.w.twisted_module_map 1 (full_theorem_hypotheses_bundle (block_diagonal_matrix_house_bound_infrastructure k)) o

def combined_mf_from_families (block_diagonal_matrix_house_bound_infrastructure : κ → ι) {q q' : ℕ} (X : κ → product_finite_type → vec_mod_q E.w.D q) (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q') :
    E.w.W.M.F :=
  kernel_quotient_path_construction E.w.W fun o => fun k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o

def combined_mf_with_pair (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (N : ℕ) {q q' : ℕ} (X : κ → product_finite_type → vec_mod_q E.w.D q) (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q') :
    E.w.W.M.F :=
  kernel_quotient_path_construction E.w.W fun o => ((fun b => basis_repr_to_zmod (E.w.basis_poly_term 1) N (E.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o)), fun k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o)

def entropy_bound_diophantine_approximation_main_10 (κ : Type) [Fintype κ] (q : ℕ) : ℝ := Fintype.card κ * Fintype.card E.w.D * Real.log q

def weighted_sum_mf (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (Θ : ι → bounded_measurable_function L) (s : ℝ) {q q' : ℕ} [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q)
    (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q') : E.w.W.M.F :=
  span_of_finset_pairwise Finset.univ (fun b => E.A • E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) ⊞₂ s.toNNReal • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle

def parameter_constraints_diophantine_approximation_main_10 (infinite_place_coefficient_data : ℕ) (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q)
    (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q') : Prop :=
  1 ≤ m ∧ (m : ℝ) ≤ E.Z ∧ uniform_random_variable (fun o => ((fun k => X k o), fun b => full_theorem_hypotheses_bundle b o)) ∧
    (Fintype.card ι : ℝ) ≤ E.Z ^ infinite_place_coefficient_data ∧ (Fintype.card κ : ℝ) ≤ E.Z ^ infinite_place_coefficient_data ∧
    E.entropy_bound_diophantine_approximation_main_10 κ q ≤ E.Z ^ infinite_place_coefficient_data ∧ E.entropy_bound_diophantine_approximation_main_10 ι q' ≤ E.Z ^ infinite_place_coefficient_data ∧ is_admissible_packing E.w E.sc m q ∧ is_admissible_packing E.w E.sc m q' ∧
    (Fintype.card E.w.D : ℝ) * q' ≤ E.sc.τ * q / 32 ∧ q * E.Υ ≤ E.top ∧ q' * E.Υ ≤ E.top

end spectral_character_approximation.main_structure_spectral_character_approximation

end
