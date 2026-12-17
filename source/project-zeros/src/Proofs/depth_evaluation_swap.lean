module

public import Proofs.special_embedding_existence
public import Proofs.torsion_update_bounds
public import Proofs.automorphism_energy
public import Proofs.equivariant_reindexing
public import Proofs.interpolation_group_action
public import Proofs.basis_repr_measure_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.structured_embedding_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : main_structure_spectral_character_approximation L)

theorem depth_evaluation_bound {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} (a : ν → bounded_measurable_function L) (q : ν → ℕ)
    [∀ i, NeZero (q i)] (Y : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (hcard : (Fintype.card ν : ℝ) ≤ E.sc.T)
    (h_good_regime : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) (hY : ∀ i, uniform_random_variable (Y i)) :
    E.w.good_reduction_element (sieve_parameter_context.depth E.sc m) (fun p => a p.1 p.2) (fun i => E.w.twisted_module_map 1 (Y i)) (E.product_construction_diophantine_approximation_main_10 a q Y) := by
  have hT : ∀ i, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (a i) := fun i =>
    ⟨(h_good_regime i).1, (h_good_regime i).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (h_good_regime i).2.2.2.1⟩
  have h := E.ℛ.h_main_bound_8 m a q Y (fun _ => 1) hcard hT (fun i => (h_good_regime i).2.2.2.2) hY (fun _ => le_rfl)
  simp only [one_smul] at h
  exact h

theorem swap_index_invariance {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ E.sc.n)
    {x y : ι} (hxy : x ≠ y) (a : ι → bounded_measurable_function L) (h_main_implication_2 : ∀ z, bounded_measurable_function.is_pull_family E.g m (a z)) {V : ι → product_finite_type → 𝓞 L}
    {z : E.w.W.M.F} (h : E.w.good_reduction_element (sieve_parameter_context.depth E.sc m) (fun p => a p.1 p.2) V z) :
    E.w.good_reduction_element (sieve_parameter_context.depth E.sc m) (fun i => a (decode_node x y hxy i.1) i.2)
      (fun β => V (decode_node x y hxy β)) z := by
  have hω : E.w.tendsto_to_zero_transverse_tendsto (sieve_parameter_context.depth E.sc m).ω := E.beta_T_bounds.2.2.1.omega_is_valid
  have hs : ∀ i : ι × (L ≃ₐ[ℚ] L), decreasing_truncated_sequence_prop (sieve_parameter_context.depth E.sc m).n (a i.1 i.2) := by
    intro i
    rw [sieve_parameter_context.depth_n_equals_m hm hmn]
    exact ((h_main_implication_2 i.1) i.2).1
  have h2 := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.good_reduction_element.equiv_reindex E.w hω (decode_node x y hxy).symm hs h
  simpa only [Equiv.symm_symm] using h2

theorem add_group_shift_preserves_property {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)]
    {X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)} (hX : E.family_independence X) {x y : ι} (hxy : x ≠ y) (u : 𝓞 L) :
    ∀ z, uniform_random_variable (Function.update X x (E.w.elementary_row_map 1 (X x) fun o => u * E.w.twisted_module_map 1 (X y) o) z) := by
  obtain ⟨g, hg1, -⟩ := swap_structure.interpolation_group_action.exists_gluon_element E.w X hX hxy u
  intro z
  by_cases hz : z = x
  · subst hz
    rw [Function.update_self, ← hg1]
    exact uniform_random_variable.loc_action (swap_structure.interpolation_group_action.value_independence E.w X hX z) g
  · rw [Function.update_of_ne hz]
    exact swap_structure.interpolation_group_action.value_independence E.w X hX z

end spectral_character_approximation.structured_embedding_approximation

end
