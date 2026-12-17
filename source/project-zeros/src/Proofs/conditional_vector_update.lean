module

public import Proofs.elliptic_crt_lift
public import Proofs.finset_shift_equiv
public import Proofs.index_reconstruction_distance
public import Proofs.operator_norm_and_concentration
public import Proofs.cone_box_approximation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.conditional_update_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation.elliptic_crt_lift

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def conditional_vector_update (E : main_structure_spectral_character_approximation L) {μ : Type} [DecidableEq μ] {q : Option μ → ℕ} (S : Finset μ)
    (V : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)
  | none => V none
  | some k => if k ∈ S then E.add_mod_q (V (some k)) (V none) else V (some k)

theorem conditional_update_distance_bound (E : main_structure_spectral_character_approximation L) {μ : Type} [Fintype μ] [DecidableEq μ] {m r e : ℕ} {s : bounded_measurable_function L}
    {q : Option μ → ℕ} [∀ i, NeZero (q i)] (V : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (hc : 1 ≤ E.nat_matrix_to_real)
    (hnone : q none = E.P ^ e) (hsome : ∀ k, q (some k) = E.P ^ e * E.Υ ^ 2)
    (hcard : 2 * (Fintype.card (Option μ) : ℝ) ≤ E.sc.T) (h_good_regime : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m s (q i))
    (depth_bound_hypothesis : ∀ i, E.good_norm_condition m r (q i)) (hV : E.family_independence V) (S : Finset μ) (k : μ) (hk : k ∉ S)
    (h_discrepancy_bound : probability_x (fun o => E.w.twisted_module_map 1 (E.add_mod_q (V (some k)) (V none)) o ≠
      E.w.twisted_module_map 1 (V (some k)) o + E.w.twisted_module_map 1 (V none) o) ≤ E.sc.τ / 8) :
    dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q (conditional_vector_update E (insert k S) V)))
      (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q (conditional_vector_update E S V))) ≤ E.sc.e * E.sc.T ^ 2 := by
  have left_kernel_of_one_minus_eps : ∀ T : Finset μ, E.family_independence (conditional_vector_update E T V) := by
    intro T
    have h := independent_family_measure.indep_equiv_map hV (finset_shift_equivalence.shift_by_finset_equiv E.w.D T q)
    have he : (fun o i => conditional_vector_update E T V i o) =
        fun o => finset_shift_equivalence.shift_by_finset_equiv E.w.D T q (fun i => V i o) := by
      funext o i
      cases i with
      | none => rfl
      | some j =>
        by_cases hj : j ∈ T
        · simp only [conditional_vector_update, finset_shift_equivalence.shift_by_finset_equiv, finset_shift_equivalence.shift_by_finset_add, Equiv.coe_fn_mk,
            hj, ↓reduceIte]
          rfl
        · simp only [conditional_vector_update, finset_shift_equivalence.shift_by_finset_equiv, finset_shift_equivalence.shift_by_finset_add, Equiv.coe_fn_mk,
            hj, ↓reduceIte]
    unfold main_structure_spectral_character_approximation.family_independence
    rw [he]
    exact h
  have kernel_nonzero_2 : (some k : Option μ) ≠ none := Option.some_ne_none k
  have hsplit : ∀ T : Finset μ, E.product_construction_diophantine_approximation_main_10 (fun _ => s) q (conditional_vector_update E T V) =
      (E.ℛ.sieve_map_definition s (q (some k)) (conditional_vector_update E T V (some k)) ⊞₂ E.ℛ.sieve_map_definition s (q none) (V none)) ⊞₂
        span_of_finset_pairwise ((Finset.univ.erase (some k)).erase none) (fun i => E.ℛ.sieve_map_definition s (q i) (conditional_vector_update E T V i)) := by
    intro T
    unfold main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10
    exact (finset_shift_equivalence.reduction_modulus_product_bound E (fun _ => s) q (conditional_vector_update E T V) h_good_regime (left_kernel_of_one_minus_eps T)).finprod_erase_two
      (Finset.mem_univ _) (Finset.mem_univ _) kernel_nonzero_2
  have h_prod_bound : span_of_finset_pairwise ((Finset.univ.erase (some k)).erase none)
        (fun i => E.ℛ.sieve_map_definition s (q i) (conditional_vector_update E (insert k S) V i)) =
      span_of_finset_pairwise ((Finset.univ.erase (some k)).erase none) (fun i => E.ℛ.sieve_map_definition s (q i) (conditional_vector_update E S V i)) := by
    apply conditional_lift_independence.finset_sum_congr_modular_pair_constructions
    intro i hi
    rcases i with _ | j
    · simp at hi
    · have hjk : j ≠ k := by
        rintro rfl
        simp at hi
      have h1 : conditional_vector_update E (insert k S) V (some j) = conditional_vector_update E S V (some j) := by
        by_cases hj : j ∈ S <;> simp [conditional_vector_update, hj, hjk]
      rw [h1]
  have from_membership : conditional_vector_update E (insert k S) V (some k) = E.add_mod_q (V (some k)) (V none) := by
    simp [conditional_vector_update]
  have transition_matrix_existence : conditional_vector_update E S V (some k) = V (some k) := by
    simp [conditional_vector_update, hk]
  rw [hsplit (insert k S), hsplit S, h_prod_bound, from_membership, transition_matrix_existence]
  refine (spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.operator_nonexpansive E.S _ _).trans ?_
  refine (additive_combinatorics_sieve.box_op_nonexpansive_second_arg _ _ _).trans ?_
  have hXY : uniform_random_variable (shifted_pair (V (some k)) (V none)) :=
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.independent_family_pair_2.independent_family_pair V hV kernel_nonzero_2
  have hX' : uniform_random_variable (E.add_mod_q (V (some k)) (V none)) :=
    (hXY.add_shift (fun y j => (((y j).val : ℕ) : ZMod (q (some k))))).fst_2
  have ht := option_indexed_families.energy_form_bound E (h_good_regime (some k))
  exact E.ℛ.dist_bound_two_constructions hc ht ht (fun _ _ _ => le_rfl) (h_good_regime (some k)).2.2.2.2 (h_good_regime none).2.2.2.2
    (h_good_regime (some k)).2.2.2.2 hXY hX' 1 (Or.inl rfl) (by simpa only [one_mul] using h_discrepancy_bound)

end spectral_character_approximation.main_structure_spectral_character_approximation.conditional_update_bounds

end
