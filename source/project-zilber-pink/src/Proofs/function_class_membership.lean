import Proofs.fibonacci_growth_bounds
import Proofs.bounded_equivalence_classes

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.zeta_theta_valuation_subring
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex MvPolynomial almost_complex_lattice_automorphic.cell_lifting_data.T
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {A : Subgroup T.G} {ι : Type} {F : T.X → ℂ} {j p : ℕ}
open fast_growing_bounds_algebraic.K in
theorem function_class_membership {ℱ : ℕ → ℕ} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) : fast_growing_bounds_algebraic.M.m_def_8 ℱ := fun T m R h p hp lt V v k z => by
  obtain ⟨x, n⟩ := not_forall.1 (mt (fun e : ∀ x, T.ev x (m.z k) = 0 => (ev_eq_implies_f_eq_f fun x => (e x).trans (map_zero (T.ev x)).symm : m.z k = 0)) z)
  have b := h.1
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card m.κ) 0 := ⟨h.2.1⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) h.2.2.2.2.2).comp
  have c : fast_growing_bounds_algebraic.to_lex_ordering ℂ (m.κ → ℂ) ≤ R := by simpa [fast_growing_bounds_algebraic.to_lex_ordering, fast_growing_bounds_algebraic.derivation_basis_structure.ι] using h.2.1
  have u : ∀ j, fast_growing_bounds_algebraic.to_lex_ordering ℂ Unit ≤ j := fun j => by simp [fast_growing_bounds_algebraic.to_lex_ordering, fast_growing_bounds_algebraic.derivation_basis_structure.ι]
  obtain ⟨_, ⟨⟨y, rfl⟩, n⟩, r⟩ := (holds_free_lattice_evaluation.main_K_tensor_ranking_instance Unit _ _ (fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound (j := 5) b) (u _) (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer c)
    (fun _ q => q.2 ∈ Set.range (fast_growing_bounds_algebraic.M.variable_radius_two m) ∧ q.2 k ≠ 0) (bounded_equivalence_monotone (sc_from_ack_two b) 5) () () _ ⟨⟨x, rfl⟩, n⟩).1
  rw [fast_growing_bounds_algebraic.gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at r
  have xs := holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 Unit _ _ (fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound b) (u _) (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer c) () _ (·.elim) r
  rw [fast_growing_bounds_algebraic.gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at xs
  replace xs : fast_growing_bounds_algebraic.M.is_bounded_element_bounded_integer_matrix_constructions m (ℱ R) y := fast_growing_bounds_algebraic.M.valuation_bound_monotone_in_radius xs isomorphism_property_F.A_j_le_F
  exact ⟨y, xs.scaled_y0 p hp lt V v, fast_growing_bounds_algebraic.M.ab_valuation_eq_one (xs.property_z_monotone_in_R k) n p hp lt V v⟩
end almost_complex_lattice_automorphic.integral_extension_automorphism.zeta_theta_valuation_subring
