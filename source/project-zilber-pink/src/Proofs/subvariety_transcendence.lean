import Proofs.monotone_in_bound
import Proofs.ominimal_definability
import Proofs.orbit_lie_algebra
import Proofs.seminorm_approximation
import Proofs.lie_algebra_intertwining

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.inverse_square_sum_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix K
variable {F : ℕ → ℕ}

theorem subadditivity_of_sequence {R : ℕ} (b : growth_param_conditions R) (i j : ℕ) : A i ((sc_from_ack_two b).tower_10_pow_100 j) ≤ (sc_from_ack_two b).tower_10_pow_100 (i + j) := (Function.iterate_add_apply _ _ _ _).ge
theorem existence_of_dense_element (D : data_bundle_almost_complex_lattice_automorphic) {R : ℕ} (b : growth_param_conditions R) (l : choice_admissibility D.L R) : ∃ z ∈ D.X, coordinate_integrality ℝ (A 65 R) z := by
  have := holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two.sc_from_ack_two b
  have : bounded_by_s_class (sc_from_ack_two b) D.L 0 := ⟨l⟩
  obtain ⟨⟨y, k, a⟩, -⟩ := cardinality_bound_real (β := vec_2 D.n ℝ) ((sc_from_ack_two b).f_preserves_bound 30) (count_in_set (sc_from_ack_two b) _ 30) (S := fun y => y ∈ special_mu_set D.L) (predicate_approximation_truncation (sc_from_ack_two b) 30) D.mem
  have : K.algebraic_element ℝ (sc_from_ack_two b) y 35 := ⟨valuation_bound_monotone_in_radius a (subadditivity_of_sequence b 5 30)⟩
  obtain ⟨Y, -, z, k', t, e⟩ := eval_shift_hom k D.mem
  have m : D.y₀ ∈ affine_set D.L z := (congrArg (· ∈ affine_set D.L z) e).mpr ((exp_ad_preserves_data_structure ⟨D.n, D.L, z, k'⟩ Y).2 z (mem_connectedComponentIn k'))
  exact ⟨z, (connectedComponentIn_eq m).le (mem_connectedComponentIn k'), valuation_bound_monotone_in_radius ((cardinality_bound_real (β := vec_2 D.n ℝ) ((sc_from_ack_two b).f_preserves_bound 60) (count_in_set (sc_from_ack_two b) _ 60)
    (S := fun z => z ∈ special_mu_set D.L ∧ N.coefficient_true_branch D z = N.coefficient_true_branch D y) (predicate_approximation_truncation (sc_from_ack_two b) 60) ⟨k', t⟩).2 (almost_complex_lattice_automorphic.R.card_zmod_prime k).countable).1 (subadditivity_of_sequence b 5 60)⟩
theorem y0_in_domain_X (g : fast_growing_structure F) : covering_property_fast_growing_bounds_algebraic (iterate_99 F) := fun n L R b l J m =>
  (existence_of_dense_element ⟨n, L, J, m⟩ b l).imp fun _ h => ⟨h.1, valuation_bound_monotone_in_radius h.2 (infl_bound_via_A g (n := 99) (by omega) R)⟩

theorem bounded_index_implies_property {D : data_bundle_almost_complex_lattice_automorphic} {R b : ℕ} (s : bounded_integral_element_bounded_integrality D R) (l : A 86 R ≤ b) : trivial_vanishing_point D b := by
  have := holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two.sc_from_ack_two s.1
  have : diophantine_approx_class (sc_from_ack_two s.1) D 0 := ⟨s⟩
  obtain ⟨c, -, Z⟩ := separation_and_homogeneous_bound_structure.weight_ker_subgroup D.n
  have o : {v | c * matrix_determinant_diophantine_approximation.coercion_difference D D.y₀ v < 1} ∈ nhds D.y₀ :=
    (isOpen_lt (by unfold matrix_determinant_diophantine_approximation.coercion_difference matrix_determinant_diophantine_approximation.evaluation_norm_bound; fun_prop) continuous_const).mem_nhds (by simp [matrix_determinant_diophantine_approximation.coercion_difference, matrix_determinant_diophantine_approximation.evaluation_norm_bound])
  obtain ⟨q, a, h⟩ := holds_free_lattice_evaluation.cocycle_ray_open (Fin D.n) _ (fun v => ∃ x ∈ D.X, ad D.L ℝ v *ᵥ x = 0 ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x *ᵥ w = 0)
    ((sc_from_ack_two s.1).f_preserves_bound 60) (count_in_set (sc_from_ack_two s.1) _ 60) (predicate_approximation_truncation (sc_from_ack_two s.1) 60) ⟨D.y₀, mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset o fun v o =>
      (Z D le_rfl _ (mem_connectedComponentIn D.mem) v (le_of_lt o)).imp fun x k => ⟨k.1, (k.2.2.1 x k.1).2 rfl, k.2.2.2⟩)⟩
  have : K.algebraic_element ℚ (sc_from_ack_two s.1) q 65 := ⟨fun y => tower_exp_and_integral_bounds.denominator_monotone (a y.1) (subadditivity_of_sequence s.1 5 60)⟩
  obtain ⟨x, hx⟩ := h (int_to_rat_coe q) ((dist_self _).trans_le (by positivity))
  obtain ⟨⟨z, ⟨m, e, u⟩, a'⟩, -⟩ := cardinality_bound_real (β := vec_2 D.n ℝ) ((sc_from_ack_two s.1).f_preserves_bound 80) (count_in_set (sc_from_ack_two s.1) _ 80) (S := fun x => x ∈ D.X ∧
    ad D.L ℝ (int_to_rat_coe q) *ᵥ x = 0 ∧ ∀ w, ad D.L ℝ (int_to_rat_coe q) *ᵥ w = 0 → ad D.L ℝ x *ᵥ w = 0) (predicate_approximation_truncation (sc_from_ack_two s.1) 80) hx
  replace a' := valuation_bound_monotone_in_radius a' (subadditivity_of_sequence s.1 5 80)
  replace l := (count_in_set (sc_from_ack_two s.1) ((sc_from_ack_two s.1).tower_10_pow_100 (5 + 80) + 1) 86).trans l
  refine ⟨z, ⟨m, (pi_norm_le_iff_of_nonneg b.cast_nonneg).2 fun i => (Complex.norm_real _).ge.trans
    ((holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (P.algebraic_element_preserved_forward Complex.ofRealHom (a' (i, ())))).1.trans (by exact_mod_cast l))⟩, valuation_bound_monotone_in_radius a' (Nat.le_of_succ_le l),
    Top.U.bot_iff.2 fun φ ψ => ?_⟩
  have k : ∀ (φ : ℝ →ₗ[ℚ] ℚ) x, ad D.L ℝ (int_to_rat_coe x) *ᵥ z = 0 → ad D.L ℚ x *ᵥ (φ ∘ z) = 0 := fun φ x h => by
    rw [← qlinear_map_matrix_vecMul_commute, ← ad_real_commutes_with_coe, h, Top.U.epsilon_lift_property]
  refine k ψ _ ?_
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, u _ ((ad_real_mulVec_coe _ _).trans ((congrArg int_to_rat_coe (k φ q e)).trans (funext fun _ => Rat.cast_zero))), neg_zero]
theorem monotone_sub (g : fast_growing_structure F) : matrix_entrywise_bounded_analytic (iterate_99 F) := fun _ R _ s l => bounded_index_implies_property s ((infl_bound_via_A g (n := 99) (by omega) R).trans l)

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.inverse_square_sum_bounds
