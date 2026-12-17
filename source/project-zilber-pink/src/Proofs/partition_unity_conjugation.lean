import Proofs.lie_exp_nilpotent_group
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.graded_operator_exponential_and_filtration
open Matrix Finset almost_complex_lattice_automorphic.L pure_shimura_bounds_composite_structure valuation_filtration_and_conjugate_bounds
section
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K] {v : Val K} {x y y' z h : vec_2 n K} {g g' : GL (Fin n) K} {c : ℕ}
  {i k : ℤ} {r r' b : ℝ}
omit [CharZero K]
end
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t g : degree_bound_transfer n l} (d : bounded_valuation_data L l c a β B δ w t)
  {y : vec_2 n ℚ_[l]}
theorem partition_of_unity_idempotent [fast_growing_bounds_algebraic.T.Sc] (diag_weight_shift : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.axiom_set_for_main_theorem) (c : ℕ) : fast_growing_bounds_algebraic.T.root_system_parameters (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds c) (fast_growing_bounds_algebraic.T.tower_10_pow_100 1) fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds fun C : ℕ => ∀ {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
    (d : bounded_valuation_data L l c a β B δ w t), ∃ π : ℤ → sq_matrix n ℚ_[l], ∑ k ∈ Icc (-2) 2, π k = 1 ∧ ∀ k, lifting_condition_integrality_embedding_bounded (p_adic_val l) (l ^ (C * β)) (π k) ∧ ∀ y,
      π k *ᵥ y ∈ wt L d.x k ∧ (d.e *ᵥ y = y → d.e *ᵥ π k *ᵥ y = π k *ᵥ y) ∧ ∀ i, y ∈ wt L d.h i → π k *ᵥ y ∈ wt L d.h i := by
  obtain ⟨C, diag_weight_shift⟩ := diag_weight_shift c
  refine ⟨C, fun {n L l _ a β B δ w t} d => ?_⟩
  have z := d.ty.1.level_c_preservation.2.1
  choose π p1 p2 two_pow_le_ack_three using fun k => diag_weight_shift _ L _ _ _ d.ok.1 d.x (bounded_weight_widen z (by have := d.ok.1.1; omega)) (d.extract_witness_from_existential_bounded_field_degree_framework.1 _ (by simp)) {k}
  refine ⟨π, c_vertex_element z fun i m y q => ?_, fun k => ⟨pow_mul' (l : ℝ) C β ▸ p2 k, fun y => ⟨weight_space_determination_of_homomorphism z (π k *ᵥ · ∈ _)
    (by simp) (fun x y p q => mulVec_add (π k) x y ▸ add_mem p q) (fun j _ y q => ?_) y, fun m => by
      rw [mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (idempotent_commutes_with_ad d)).eq, ← mulVec_mulVec, m],
    fun i => intertwiner_preserves_weight_space (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (sub_eq_zero.1 (by
      rw [← ad_antisymmetry_lie_algebra_adjoint_properties, weight_space_iff_ad_eigenvalue.1 d.ty.1.level_c_preservation.2.2.1, Int.cast_zero, zero_smul, ad_zero_simultaneous_diagonalization_lie]))).eq.symm⟩⟩⟩
  · rw [sum_mulVec, sum_eq_single i (fun k _ o => (two_pow_le_ack_three k i y q).2 o.symm) fun o => (o (mem_Icc.2 (by simpa using m))).elim,
      (two_pow_le_ack_three i i y q).1 rfl, one_mulVec]
  · by_cases o : j = k
    · rwa [(two_pow_le_ack_three k j y q).1 o, ← o]
    · rw [(two_pow_le_ack_three k j y q).2 o]; exact zero_mem _
theorem conjugation_and_level_preservation [fast_growing_bounds_algebraic.T.Sc] (surjectivity_onto_X : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.unipotent_surjection_statement) (c : ℕ) : fast_growing_bounds_algebraic.T.root_system_parameters (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds c) (fast_growing_bounds_algebraic.T.tower_10_pow_100 1) fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds fun C : ℕ => ∀ {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {β : ℕ}, base_change_data L (p_adic_val l) c (l ^ β) →
    (∀ y g, ∀ k ∈ G L ℚ_[l], root_system_parameters L y g → root_system_parameters L (k⁻¹.1 *ᵥ y) (k⁻¹ * g * k)) ∧
    ∀ y g (j : ℕ), root_system_parameters L y g → OpSubgroupStructure (p_adic_val l) (l ^ (C * β + j))⁻¹ y → g ∈ bounded_kernel_set L (p_adic_val l) (l ^ j)⁻¹ := by
  obtain ⟨C, surjectivity_onto_X⟩ := surjectivity_onto_X c
  refine ⟨C, fun {n L l _ β} o => ⟨fun y g k m e => (surjectivity_onto_X _ L _ _ _ o).2.1 y g k⁻¹ e (group_G_membership.1 (inv_mem m)).1, fun y g j e p => ?_⟩⟩
  have k : ∀ y g, root_system_parameters L y g → OpSubgroupStructure (p_adic_val l) (l ^ (C * β + j))⁻¹ y → root_system_parameters L (-y) g⁻¹ ∧ lifting_condition_integrality_embedding_bounded (p_adic_val l) (l ^ j)⁻¹ (g.1 - 1) ∧ lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 g.1 :=
    fun y g e p => by
      obtain ⟨g, e', a, b⟩ := (surjectivity_onto_X _ L _ _ _ o).2.2 y e.1
      obtain rfl := ex_eq_ad_exp e e'
      have := b _ (by positivity) ((inv_le_one_of_one_le₀ (one_le_pow_2 _)).trans (one_le_pow_2 β)) p
      rw [pow_add, mul_inv, ← pow_mul', mul_inv_cancel_left₀ (one_pos.trans_le (one_le_pow_2 _)).ne'] at this
      exact ⟨a, this, by simpa using (valuation_rank_monotone this (inv_le_one_of_one_le₀ (one_le_pow_2 j))).add identity_matrix_degree_zero⟩
  exact (group_membership_valuation_characterization (by positivity)).2 ⟨exp_maps_into_group e, ⟨(k y g e p).2.2, (k _ _ (k y g e p).1 (ball_neg p)).2.2⟩, (k y g e p).2.1⟩
end almost_complex_lattice_automorphic.weight_decomposition_proximity.graded_operator_exponential_and_filtration
