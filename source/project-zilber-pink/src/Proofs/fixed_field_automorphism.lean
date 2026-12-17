import Proofs.idempotent_bounded_entries
import Proofs.theta_evaluation_transfer

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.algebraic_integrality_bounds
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K
theorem adjoin_fixed_by_automorphism (σ : ℂ ≃+* ℂ) {S : Set ℂ} (h : ∀ z ∈ S, σ z = z) {z} (m : z ∈ IntermediateField.adjoin ℚ S) : σ z = z := by
  induction m using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact map_ratCast σ x
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]
theorem prime_ideal_principal {b : ℕ} (h : growth_param_conditions b) : ∃ ζ, vanishing_ideal_cone_geometry (A 1 b) ζ ∧ IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ ↔ symplectic_structure b σ := by
  obtain ⟨-, -, ζ, a, i, e, -⟩ := holds_free_lattice_evaluation.pair_action_identity b {z | vanishing_ideal_cone_geometry b z} h fun _ => id
  exact ⟨ζ, a, (i.tower_top (A := ℚ)).isAlgebraic, fun σ => ⟨fun s z m => adjoin_fixed_by_automorphism σ (S := {ζ}) (fun x (q : x = ζ) => q ▸ s)
    (e.ge (IntermediateField.subset_adjoin _ _ m)), fun s => adjoin_fixed_by_automorphism σ s (e.le (IntermediateField.mem_adjoin_simple_self _ _))⟩⟩
theorem lift_factorization_existence (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (cast_to_complex : galois_descent_framework.trivial_spectrum) (over_matrix_identity : galois_descent_framework.jet_bundle_axioms) (it : galois_descent_framework.analytic_function_axioms) (property_B_monotone_in_R : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (c2 : almost_complex_lattice_automorphic.F.main_rank_bound) (un : galois_descent_framework.nilpotent_matrix_statement) (fintype_index : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering)
    (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (field_descent_valuation_3 : almost_complex_lattice_automorphic.F.field_descent_valuation) (field_special_element_in_closure : almost_complex_lattice_automorphic.F.special_element_in_closure) (extract_witness_from_existential_bounded_field_degree_framework : galois_descent_framework.special_submodule_idempotent.orbit_boundedness) (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (central_idempotent_axioms_conclusion : galois_descent_framework.central_idempotent_axioms) (el : galois_descent_framework.group_action_closure_axioms) (fx : galois_descent_framework.unique_fixed_point_nearby)
    (iterated_power_tower_bounded_height_finiteness : galois_descent_framework.idempotent_commutation_property_galois_descent_framework) (p_lifts_to_ring : galois_descent_framework.local_jet_extension_axioms) (mul_e2_eq_self : galois_descent_framework.contractible_trace_balls_covering) (shifted_finsupp_construction : galois_descent_framework.neighborhood_property) (hk : galois_descent_framework.equivalence_under_conjugation_subgroup_valuation_equivalence) {F : ℕ → ℕ} (g : fast_growing_structure F) : valuation_agreement_on_range F := fun D R q K Y T => by
  obtain ⟨e, he, -⟩ := term_soudpy D
  obtain ⟨N₀, n0, n1, mk⟩ := existence_bounded_exponent le_H_plus_one_times_pi extract_witness_from_existential_bounded_field_degree_framework term_soudpy central_idempotent_axioms_conclusion el fx iterated_power_tower_bounded_height_finiteness field_descent_valuation_3 field_special_element_in_closure (contracted_sum_monotone_in_ring q.sd (eval_le_constant_bound g R))
    (q.gen R le_rfl 3 ⟨three_pos, dvd_rfl, le_trans (by norm_num) q.sd.1⟩) he
  have fr : ∀ M, F R ≤ F (max R (N₀ * M)) := fun M => g.mono (le_max_left _ _)
  choose ζ integer_matrix_one total_scale power_p_minus_one_in_closure using fun M => prime_ideal_principal (b := F (max R (N₀ * M))) (q.sd.1.trans ((eval_le_constant_bound g R).trans (fr M)))
  obtain ⟨C, c1, abs_le_one_cases, main_result_step_three, linear_bound_coefficient⟩ := galois_descent_framework.special_element_closure_congruence.approximation_property.main_construction_theorem_theta_evaluation_matrix_construction (K := K) (Y := Y) cn cast_to_complex over_matrix_identity it property_B_monotone_in_R c2 un fintype_index le_H_plus_one_times_pi extract_witness_from_existential_bounded_field_degree_framework term_soudpy central_idempotent_axioms_conclusion el p_lifts_to_ring mul_e2_eq_self shifted_finsupp_construction hk he n0 mk ζ
    fun M a b => ⟨total_scale M, fun σ s => have f := (power_p_minus_one_in_closure M σ).1 s
      ⟨(power_p_minus_one_in_closure 3 σ).2 fun z m => f z (elem_pred_monotone m (g.mono (max_le_max_left _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd a b))))),
        fun i j => f _ (elem_pred_monotone (P.algebraic_element_preserved_forward Complex.ofRealHom (idempotent_entries_bounded_over_field q.sd Complex.ofRealHom (galois_descent_framework.convergent_subalgebra_idempotent.e_is central_idempotent_axioms_conclusion he) i j))
          (((ackermann_level_ordering (by omega) R).trans (g.le R)).trans (fr M))),
        T _ (le_max_left _ _) _ ⟨mul_pos n0 a, b.mul_left _, le_max_right _ _⟩ σ f⟩⟩
  refine ⟨C, c1, abs_le_one_cases, fun B l M m => ⟨main_result_step_three ▸ elem_pred_monotone (integer_matrix_one M) ?_, linear_bound_coefficient M m.1 m.2.1⟩⟩
  have a1 : ∀ x, A 1 x ≤ F x := fun x => (ackermann_level_ordering (by omega) x).trans (g.le x)
  have a2 : N₀ ≤ F (F B) := n1.trans (((ackermann_level_ordering (by omega) _).trans (g.le _)).trans (g.mono (g.mono l)))
  have a3 : B ≤ F (F B) := (eval_le_constant_bound g _).trans (eval_le_constant_bound g _)
  have a_le_t_minus_invR_times_J_with_Q : F (F B) * F (F B) ≤ F (F (F B)) := le_trans (by
    rw [← sq]; exact (Nat.pow_le_pow_left (Nat.le_add_right _ 3) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))) ((construct_submodule_family _).trans (a1 _))
  exact (a1 _).trans ((g.mono (g.mono (max_le (l.trans (a3.trans (eval_le_constant_bound g _))) ((Nat.mul_le_mul a2 (m.2.2.trans a3)).trans a_le_t_minus_invR_times_J_with_Q)))).trans
    (iterate_monotone_in_steps g (j := 5) (k := 99) (by omega) B))

end fast_growing_bounds_algebraic.irreducible_triple_structure.algebraic_integrality_bounds
