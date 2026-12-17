import Proofs.growth_bound_predicates_2
import Proofs.sl2_triple_solution_bound
import Proofs.nilpotent_exponential_norm
import Proofs.bounded_complex_properties_2

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 80000
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.p_adic_complete_regular fast_growing_bounds_algebraic fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber
variable [Sc] {D : data_bundle_almost_complex_lattice_automorphic}
omit [Sc] in
theorem le_A_V_K {R : ℕ} (s : (theta_function_properties_trace_identities_and_valuation_bounds D.L).p R) (i j k) : |D.L.c i j k| ≤ R := Int.natCast_natAbs _ ▸ Int.ofNat_le.2 (s.2 i j k)
theorem prime_existence_with_integral_bound (h : exists_good_structure_data D) :
    flat_instance_indexed_norm_entropy_fiber.root_system_parameters (theta_function_properties_trace_identities_and_valuation_bounds D.L) 76 theta_function_properties_trace_identities_and_valuation_bounds fun r : ℕ => ∃ _ : Fact r.Prime, 16 ≤ r ∧ ∃ Z, irreducible_triple_structure D (K := ℚ_[r]) Z ∧ ∀ i j, ‖Z i j‖ ≤ 1 := by
  have p := fun R => fast_growing_bounds_algebraic.W.prime_field_solution_existence (D := D) (R := R) K.holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance K.holds_free_lattice_evaluation.main_K_tensor_ranking_instance K.holds_free_lattice_evaluation.bounded_field_operations_property_holds K.holds_free_lattice_evaluation.pair_action_identity K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality
  refine root_system_parameters.search_step_with_A (j := 74) ?_ fun R b s => p R b s.1 (le_A_V_K s) h
  obtain ⟨H, e⟩ := (Set.finite_range fun p : _ × _ × _ => (D.L.c p.1 p.2.1 p.2.2).natAbs).bddAbove
  exact (p (65536 + D.n + H) (by unfold fast_growing_bounds_algebraic.growth_param_conditions; omega) (by omega)
    (le_A_V_K ⟨show D.n ≤ _ by omega, fun i j k => le_add_left (e ⟨(i, j, k), rfl⟩)⟩) h).imp fun _ => And.right
theorem factorial_power_inequality_sl2_triple_approximation {n r R : ℕ} (a : n ≤ R) (b : r ≤ R) : fast_growing_bounds_algebraic.W.bound_n_H n R + n * n + n.factorial * r ^ n ≤ integral_matrix 99 R := by
  have x : ∀ {m}, m ≤ R → shift_le_out (theta_function_properties_trace_identities_and_valuation_bounds R) (theta_function_properties_trace_identities_and_valuation_bounds m) 0 := fun l => ⟨fun _ e => l.trans e⟩
  have p := fun {a b i j} x y => @shift_le_out.add (theta_function_properties_trace_identities_and_valuation_bounds R) i j a b _ x y
  have m := fun {a b i j} x y => @shift_le_out.mul (theta_function_properties_trace_identities_and_valuation_bounds R) i j a b _ x y
  have w := fun {a b i j} x y => @shift_le_out.pow (theta_function_properties_trace_identities_and_valuation_bounds R) i j a b _ x y
  have s := fun {a i} x => @shift_le_out.bounded_succ_instance (theta_function_properties_trace_identities_and_valuation_bounds R) i a _ x
  have f := fun {a i} x => @shift_le_out.bounded_factorial_instance (theta_function_properties_trace_identities_and_valuation_bounds R) i a _ x
  have q := m (x a) (x a)
  have u := w (s (m (x a) (x le_rfl))) q
  exact le_trans ((p (p (m (f q) (w (s (m q (m u u))) q)) q) (m (f (x a)) (w (x b) (x a)))).le R le_rfl) (tower_index_monotone (by decide) le_rfl)
theorem valuation_existence_with_norm_bound_sl2_triple_approximation {r : ℕ} [Fact r.Prime] {Z₀} (h₀ : irreducible_triple_structure D (K := ℚ_[r]) Z₀) (hz : ∀ i j, ‖Z₀ i j‖ ≤ 1) :
    flat_instance_indexed_norm_entropy_fiber.root_system_parameters ((theta_function_properties_trace_identities_and_valuation_bounds D.L).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds r)) 99 theta_function_properties_trace_identities_and_valuation_bounds fun c : ℕ => ∀ D' ι (X : ℕ), W.theta_functoriality D D' ι X X → ∃ (Z : _) (ν : sq_matrix D'.n ℚ_[r] → ℝ → Prop),
    irreducible_triple_structure D' (K := ℚ_[r]) Z ∧ ν 1 1 ∧ (∀ g a k b, ν g a → ν k b → ν (g * k) (a * b)) ∧
    (∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (root_group_element D' (t • Z i j)) (2 ^ c)) ∧ ∀ g a, ν g a → ‖g‖ ≤ a * (X + 2) ^ c :=
  .of_exists_and_bound (toAffine_a3_eq_phi_a3 h₀) fun R s => (fast_growing_bounds_algebraic.W.toAffine_a3_eq_phi_a3 h₀ (le_A_V_K s.1) hz).imp fun c h => ⟨h.1.trans (factorial_power_inequality_sl2_triple_approximation s.1.1 s.2), h.2⟩
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
