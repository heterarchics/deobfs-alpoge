module

public import Proofs.reindex_box_product
public import Proofs.tower_approximation_symmetry
public import Proofs.nested_torus_reindexing
public import Proofs.zeta_approximation_sieve
public import Proofs.approximation_transfer_2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.sqrt_sum_approximation_error

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem sqrt_sum_simplified (N M : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) = a * Real.sqrt ((M * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (a ^ 2 * M) = a ^ 2 * ((M * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem sqrt_sum_const_times_sqrt_card (τ : Type) [Fintype τ] {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _α : τ, a ^ 2) = a * Real.sqrt (Fintype.card τ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg a), Real.sqrt_sq ha, mul_comm]

theorem approximation_error_bound_sqrt_sum_approximation_error {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ]
    {P : τ → grid_function_type} {e : ℕ} {D R o ε : ℝ} (N : ℕ) (s : approximation_data_admissible_function_sieve w sc h η P (fun _ => 2 ^ e) D R o ε) (hε0 : 0 ≤ ε)
    (hq : Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.field_sieve_data sc Q ((P α).iterative_join h η)))
    (J : ∀ α, w.field_sieve_data sc (2 ^ e) ((P α).iterative_join h η)) (X : product_finite_type → ∀ _k : τ × Fin N, ZMod (2 ^ e)) (hX : uniform_random_variable X) :
    dist ((reindex_box_product.reindex_boxed_vector N s.y).Y X) (w.build_mf_from_j_x N J fun k ω => X ω k) ≤
      (ε + 2 / sc.T) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by
  have valuation_subring_integral : 0 ≤ 2 / sc.T := div_nonneg (by norm_num) (by linarith [sc.sc_T_lower_bound])
  have h_move_eq_2 : corner_distance_structure (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction)
      (2 / sc.T * Real.sqrt (Fintype.card τ)) := by
    have := corner_distance_structure.iInf_mem_x fun α => (iterative_zeta_approximation_assembly.tower_approximation_symmetry hT hq (hQ α) (s.ζ α) (J α)).2
    rwa [sqrt_sum_const_times_sqrt_card τ valuation_subring_integral] at this
  let V : product_finite_type → Fin N → ∀ α : τ, ZMod (2 ^ e) := fun o i α => X o (α, i)
  have hV : uniform_random_variable V :=
    composition_preserves_property_predicate_height_bounds (box_finite_product_slice_is_valid N (q := fun _ : τ => 2 ^ e)) _
      (composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (reindex_box_product.swap_pi_equiv N τ (2 ^ e))) X hX)
  have h1 : dist ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => s.y).Y V)
      ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (ε * Real.sqrt (Fintype.card τ)) ^ 2) :=
    corner_distance_structure.iInf_mem_x (fun _ : Fin N => s.Z_satisfies_relation) V hV
  have h2 : dist ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y V)
      ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (2 / sc.T * Real.sqrt (Fintype.card τ)) ^ 2) :=
    corner_distance_structure.iInf_mem_x (fun _ : Fin N => h_move_eq_2) V hV
  have h3 := main_sieve_estimate.diophantine_sieve_existence.nested_torus_reindexing_2.nested_torus_reindexing (q := fun _ : τ => 2 ^ e) N J X hX
  rw [sqrt_sum_simplified N _ hε0] at h1
  rw [sqrt_sum_simplified N _ valuation_subring_integral] at h2
  change dist ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => s.y).Y V) _ ≤ _
  rw [← h3]
  have ht := dist_triangle ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => s.y).Y V)
    ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction).Y V)
    ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y V)
  rw [dist_comm ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction).Y V)] at ht
  have e' : (ε + 2 / sc.T) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) =
      ε * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) + 2 / sc.T * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by ring
  rw [e']
  exact ht.trans (add_le_add h1 h2)

end spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.sqrt_sum_approximation_error
