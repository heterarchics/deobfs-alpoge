import Proofs.intertwining_lattice_divisibility
import Proofs.valuation_property_template
import Proofs.ad_map_centralizer
import Proofs.commutant_matrix_bound

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.pairing_with_nu_definition
open Matrix
open L (ad_antisymmetric_simultaneous_diagonalization_lie M_nonsingular matrix_bilinear_form_injective one_over_E_positive)
open LT (rational_to_complex_matrix_embedding sigma_symm_inverse ad_rational_lift ad_product_commutes_with_embedding tensor_product_smul_compat sigma_preserves_nonzero_lie_subalgebra_classification)
open E.centralizer_idempotent_matrix_embedding (compose_single mem_centralizer_iff_commute_eigenspace_valuation_conjugation rational_centralizer_maps_to_R centralizer_bilinear_form_symmetry val_adjugate)
open lie_adjugation_intertwining (closure_transfer_across_spans paired_relation_structure circuit_element is_integer_matrix_integer_matrix_properties)
open lie_adjugation_intertwining.R (idempotent_projection_properties bounded_sum_inductive commutator_x fixed_subfield_def eigenvalue_equiv_extended_module from_simple_lie_algebra_realization adjoint_characterization span_le_of_mem U_subset_extended_module extended_closed_under_scalar span_le_iff map_le_map_mulVecLin bracket_span_closure set_Q_membership rational_matrix_complexification_compat col_mulVec_multiplicative rational_matrix_fixed_by_sigma span_closed_under_sigma property_from_galois_invariance)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
section
variable {n n' : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac n'} {S : Submodule ℂ (vec_2 n ℂ)} {e : sq_matrix n ℂ} {e' : sq_matrix n' ℂ}
  {ψ : Matrix (Fin n') (Fin n) ℂ}
end
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {U' : nat_le_mul_class D'.n} {β : lie_adjugation_intertwining.compatible_embedding_structure D D'} {e : sq_matrix D.n ℂ} {e' : sq_matrix D'.n ℂ} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ}
variable (t : paired_relation_structure ψ U U' β e e')
include t
omit t
theorem exists_bounded_integer_spanning_subalgebra (D : data_bundle_almost_complex_lattice_automorphic) : ∃ y : Fin D.n × Fin D.n → sq_matrix D.n ℤ, (∀ j a b, |y j a b| ≤ ((D.n * D.n).factorial *
    (D.n * (D.n * D.n) * ((fast_growing_bounds_algebraic.X.monotone_sub D + fast_growing_bounds_algebraic.X.monotone_sub D) * (fast_growing_bounds_algebraic.X.monotone_sub D + fast_growing_bounds_algebraic.X.monotone_sub D)) + 1) ^ (D.n * D.n) : ℕ)) ∧
    Submodule.span ℚ (Set.range fun j => (y j).map ((↑) : ℤ → ℚ)) = Subalgebra.toSubmodule (compose_single D.L ℚ) :=
  (fast_growing_bounds_algebraic.X.exists_commute D.L.c (le_A_V_K D)).imp fun _ h => ⟨h.1, Submodule.ext fun ω => (h.2 ω).trans (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.trans padic_centralizer_bound.centralizer_iff_commutes_with_coefficients).symm⟩
theorem finite_dim_adjoin_real_integral_closed (S : Set ℂ) (f : S.Finite) (h : ∀ z ∈ S, IsIntegral ℚ z ∧ star z = z ∧ ∀ σ : ℂ ≃+* ℂ, σ z ∈ S) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) ∧ ∀ z ∈ IntermediateField.adjoin ℚ S, ∀ σ : ℂ ≃+* ℂ,
      σ z ∈ IntermediateField.adjoin ℚ S ∧ star z = z := by
  have := f.to_subtype
  refine ⟨IntermediateField.finiteDimensional_adjoin fun z m => (h z m).1, fun z m σ => ?_⟩
  induction m using IntermediateField.adjoin_induction with
  | mem z m => exact ⟨IntermediateField.subset_adjoin _ _ ((h z m).2.2 σ), (h z m).2.1⟩
  | algebraMap a => simp
  | add a b _ _ p q => exact ⟨by rw [map_add]; exact add_mem p.1 q.1, by rw [star_add, p.2, q.2]⟩
  | inv a _ p => exact ⟨by rw [map_inv₀]; exact inv_mem p.1, by rw [star_inv₀, p.2]⟩
  | mul a b _ _ p q => exact ⟨by rw [map_mul]; exact mul_mem p.1 q.1, by rw [star_mul', p.2, q.2]⟩
theorem dependent_index_selector [fast_growing_bounds_algebraic.T.Sc] [fast_growing_bounds_algebraic.T.has_bound_predicate data_bundle_almost_complex_lattice_automorphic] [h_structure] (mod_p_ring_hom : main_theorem_statement_weight_decomposition_proximity) (field_descent_valuation_3 : F.field_descent_valuation) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.extension_step_statement := fun D D' => by
  obtain ⟨Y, right_gap_positive_part_langlands_T_sequence_bounds, hT⟩ := exists_bounded_integer_spanning_subalgebra D'
  have matrix_conjugate : ∀ (ω : sq_matrix D'.n ℚ) (σ : ℂ ≃+* ℂ), ∀ z ∈ spectrum ℂ (map_ofReal_formula ω), σ z ∈ spectrum ℂ (map_ofReal_formula ω) := fun ω σ z m => by
    obtain ⟨x, d, e⟩ := eigenvalue_iff_charpoly_root.1 m
    exact eigenvalue_iff_charpoly_root.2 ⟨σ ∘ x, sigma_preserves_nonzero_lie_subalgebra_classification σ d, by rw [← rational_matrix_fixed_by_sigma σ, ← col_mulVec_multiplicative, e, tensor_product_smul_compat]⟩
  have prime_bound := fun j => ev ((Y j).map (↑)) fun a b => (Int.cast_abs.ge.trans (Int.cast_le.2 (right_gap_positive_part_langlands_T_sequence_bounds j a b))).trans_eq (Int.cast_natCast _)
  obtain ⟨f1, f2⟩ := finite_dim_adjoin_real_integral_closed (⋃ j, spectrum ℂ (map_ofReal_formula ((Y j).map (↑)))) (Set.finite_iUnion fun _ => finite_spectrum _) fun z m => by
    obtain ⟨j, m⟩ := Set.mem_iUnion.1 m
    exact ⟨eval_eq_aeval_int (map_algebra_map_commutes _) m, exp_action_on_X (hT.le (Submodule.subset_span ⟨j, rfl⟩)) m, fun σ => Set.mem_iUnion.2 ⟨j, matrix_conjugate _ σ z m⟩⟩
  have g := combined_gauge_map (a := D'.n * D'.n * D'.n) ((Set.encard_iUnion_le_of_fintype _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ =>
    (prime_bound j).1).trans_eq (by simp))) fun z m => (Set.mem_iUnion.1 m).elim fun j m => ⟨eval_eq_aeval_int (by
      convert map_algebra_map_commutes (Y j) using 1; ext; simp) m, ((prime_bound j).2 z m).1, fun σ => ((prime_bound j).2 _ (matrix_conjugate _ σ z m)).2⟩
  have mk_derivative_from_leibniz : ∀ D : data_bundle_almost_complex_lattice_automorphic, 0 < (transpose_relation D.L ℤ).det.natAbs := fun D => Int.natAbs_pos.2 fun z => M_nonsingular (R := ℚ) D.mem (by
    rw [show transpose_relation D.L ℚ = (transpose_relation D.L ℤ).map (Int.cast : ℤ → ℚ) from Matrix.ext fun i j => by simp [transpose_relation], ← Int.cast_det, z, Int.cast_zero])
  refine ⟨(4 * D.n).factorial * ((transpose_relation D.L ℤ).det.natAbs * (transpose_relation D'.L ℤ).det.natAbs), _, _, g, f1, f2,
    fun y y' U U' β e e' ψ N N' h h' t d d' => ?_⟩
  have s := from_simple_lie_algebra_realization field_descent_valuation_3 h
  have s' := from_simple_lie_algebra_realization field_descent_valuation_3 h'
  have p := injective_map_reflects t h.1.2.1 s s'
  refine ⟨p, fun σ a b => p_adic_main_theorem t h.1.2.1 s s' σ b hT fun ω ⟨j, u⟩ z m => a z (IntermediateField.subset_adjoin _ _
    (Set.mem_iUnion.2 ⟨j, by subst u; exact m⟩)), fun T R sl =>
    ⟨mul_pos (Nat.factorial_pos _) (mul_pos (mk_derivative_from_leibniz D) (mk_derivative_from_leibniz D')), ?_, ?_⟩⟩
  · obtain ⟨-, ⟨q, q', q0, q_bracket_bound, -, -, k⟩, -⟩ := mod_p_ring_hom _ _ _ _ ℂ T R e e e (M_nonsingular D.mem) (M_nonsingular D.mem) (identity_intertwining p.1) sl
    exact divisibility_from_intertwining_data (identity_intertwining p.1) (eigenvalue_equiv_extended_module.1 t.fac.1) s d k (mul_dvd_mul (Nat.dvd_factorial q0 q_bracket_bound) (dvd_mul_right _ _))
  · obtain ⟨-, ⟨q, q', q0, q_bracket_bound, -, -, k⟩, -⟩ := mod_p_ring_hom _ _ _ _ ℂ T R e e' ψ (M_nonsingular D.mem) (M_nonsingular D'.mem) p sl
    exact divisibility_from_intertwining_data p (eigenvalue_equiv_extended_module.1 t.fac.2) s' d' k (mul_dvd_mul (Nat.dvd_factorial q0 q_bracket_bound) (dvd_mul_left _ _))
end almost_complex_lattice_automorphic.weight_decomposition_proximity.pairing_with_nu_definition
