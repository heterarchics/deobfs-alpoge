import Proofs.bounded_type_annihilators
import Proofs.growth_bound_predicates_2
import Proofs.orthogonality_approximation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.J
open Matrix Complex Filter Topology Metric automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.transfer_structure_congruence.Ab almost_complex_lattice_automorphic.transcendence_flatness_framework.P
open almost_complex_lattice_automorphic.W (prime_span_is_prime derivation_as_end Int is_good_basis irreducibility_and_nonzero theta_functoriality commutant_of_lie_element cartan_matrix_condition embedding_data_automorphic_transfer_framework p_adic_norm_formula section_data compatible_subring_structure symplectic_structure isomorphism_intertwining number_field_height_bounds_2 integrality_conditions_main over_morphism_component_properties denominators_bounded_by)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.transfer_structure_congruence.polynomial_vanishing_transfer (cons_vector_def eval_pair_in)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (analytic_at_subalgebra_matrix_regularity_and_sqrt)
open MvPolynomial (eval aeval IsHomogeneous)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
variable {D : data_bundle_almost_complex_lattice_automorphic} {w k c δ Y : ℕ} {s : vec_2 D.n ℝ → Fin (derivation_as_end D + 1) → ℂ} {f g : vec_2 D.n ℝ → ℂ} {Γ : Subgroup (gl_int D.n)}
section
variable {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra (contraction_like_map D) B] [IsScalarTower ℂ (contraction_like_map D) B] [Algebra.IsIntegral (contraction_like_map D) B]
  [FaithfulSMul (contraction_like_map D) B] {ev : D.X → ℂ → B →ₐ[ℂ] ℂ} (e1 : ∀ a b, (∀ x t, ev x t a = ev x t b) → a = b)
  (e2 : ∀ Q x t, ev x t (algebraMap (contraction_like_map D) B Q) = eval (t ^ w • s x) Q) (w_is_grade_zero : 0 < w)
  (g_inverse_lipschitz : ∀ k f, poly_degree_bound_structure D Γ 1 k f → ∃ b, ∀ x t, ev x t b = t ^ k * f x) (l : filtration_pair D Γ Y)
include e1 e2 w_is_grade_zero g_inverse_lipschitz l
end
theorem property_derivation_bounded_type_annihilators (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (witt_trunc_lift : transcendence_flatness_framework.monic_polynomial_separation) (mul_e2_eq_self : divisibility_base_property) (bp : conjecture_exponent_40_approximation) (fs : descent_approximation_framework.matrix_interpolation_property_descent_approximation_framework) (j_sigma_mul_epsilon_sigma : conjecture_exponent_16_extension)
    (d0 : schwarz_lemma_bound_hypothesis) (h0 : E.quotient_ker_one_minus_sigma_mod_range) : linear_independence_bound_exponent_48 := by
  intro D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := j_sigma_mul_epsilon_sigma n
  obtain ⟨c₃, H₃⟩ := d0 D₀ s₀ n
  obtain ⟨e, he⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rho_structure fun W => W ^ c₃ * ((W + 3) ^ c₁ * (c₂ + n) + 1) ^ (2 * n + 1) := .of_exists_and_bound <| show rho_structure _ from by pb
  refine ⟨e, fun D ι X Γ Y k j f s_iota_equals_s_e_iota hn quarter_min l a li => ?_⟩
  obtain ⟨w, r, w_is_grade_zero, w_of_EE_identity, z, f₁, b₁⟩ := H₁ D X hn s_iota_equals_s_e_iota quarter_min.2.2.2.2.1 3 three_pos dvd_rfl
  obtain ⟨s, s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := main_interpolation_existence lv fs three_pos dvd_rfl w_is_grade_zero f₁ b₁
  obtain ⟨B, _, _, _, _, _, _, _, ev, e1, e2, g_inverse_lipschitz⟩ := existence_of_integral_extension_with_evaluation le_H_plus_one_times_pi w_is_grade_zero (fun i => (s1 i).1) s2
  replace g_inverse_lipschitz := fun k f (q : poly_degree_bound_structure D Γ 1 k f) => g_inverse_lipschitz k f (equivariant_function_characterization_filtered_ring_approximation.1 q).1 (cancellation_mod_three Γ Y k _ l (power_of_bounded_function_bounded_type_annihilators q w))
  have dg := fun f => @minpoly_degree_bound_main D w k _ Y s f Γ B _ _ _ _ _ _ _ ev e1 e2 w_is_grade_zero g_inverse_lipschitz l lv cn matrix_entry_bound_conjTranspose mul_e2_eq_self witt_trunc_lift s1 (box_sum_over_finite_set e1 e2 w_is_grade_zero g_inverse_lipschitz l (c := c₂) (fun y m =>
    (H₂ D X hn s_iota_equals_s_e_iota quarter_min.2.2.2.2.1 3 w s three_pos dvd_rfl w_is_grade_zero s1 (fun k f => existence_bound_nat_param 3 k f three_pos) _ (mul_comm _ _).le y m _
      ((symplectic_family_condition D).one_mem).1).imp fun _ q => ⟨q.1, q.2.2.1, q.2.2.2.2⟩) fun _ => existence_of_annihilating_polynomial_bounded_type_annihilators s1 (fun k j f => H₃ D ι X k j f s_iota_equals_s_e_iota hn quarter_min) rfl)
  have en : derivation_as_end D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  rcases j.eq_zero_or_pos with rfl | ring_int_embedding
  · exact Nat.zero_le _
  have a' : ∀ i, poly_degree_bound_structure D Γ 1 (w * k) fun x => f i x * f ⟨0, ring_int_embedding⟩ x ^ (w - 1) := fun i => by
    rw [mul_decompose_succ w_is_grade_zero]; exact product_of_bounded_functions_bounded_type_annihilators (a i) (power_of_bounded_function_bounded_type_annihilators (a _) _)
  choose b hb using fun i => g_inverse_lipschitz _ _ (a' i)
  have prime_bound : ∀ (u : Fin j → ℂ) x t, ev x t (∑ i, u i • b i) = t ^ (w * k) * ∑ i, u i * (f i x * f ⟨0, ring_int_embedding⟩ x ^ (w - 1)) := fun u x t => by
    simp only [map_sum, map_smul, hb, smul_eq_mul, Finset.mul_sum, mul_left_comm (u _)]
  refine (rank_bounded_by_card h0 (x := b) (k := k) (Fintype.linearIndependent_iff.2 fun u q => Fintype.linearIndependent_iff.1 li u (funext fun x =>
    (Finset.sum_apply _ _ _).trans ((divisor_x_is_variable le_H_plus_one_times_pi _ (equivariant_function_characterization_filtered_ring_approximation.1 (linear_combination_of_bounded_functions a u)).1 _ (equivariant_function_characterization_filtered_ring_approximation.1 (power_of_bounded_function_bounded_type_annihilators (a ⟨0, ring_int_embedding⟩) (w - 1))).1 fun y m => by
      simpa [q, Finset.sum_mul, mul_assoc] using (prime_bound u ⟨y, m⟩ 1).symm).resolve_right (fun z => li.ne_zero ⟨0, ring_int_embedding⟩
        (funext fun y => pow_eq_zero_iff'.1 (z _ y.2) |>.1)) _ x.2))) fun u => ⟨?_, dg _ (linear_combination_of_bounded_functions a' u) (prime_bound u)⟩).trans
    (Nat.mul_le_mul_right _ ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul (w_of_EE_identity.trans_eq (by ring)) (by omega))) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))) (he (X + 2) (by omega))))))
  obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := cancellation_mod_three Γ Y k _ l (linear_combination_of_bounded_functions a' u)
  have := e1 _ 0 fun x t => (aeval_evaluation_formula (f := fun x => ∑ i, u i * (f i x * f ⟨0, ring_int_embedding⟩ x ^ (w - 1))) e2 (prime_bound u) P x t).trans
    ((eval2_U_j_scaling (fun m => (p2 m).1) _ _ _).trans
    ((mul_eq_zero_of_right _ (two_pow_le_ack_three x x.2)).trans (map_zero _).symm))
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul, add_comm,
    Finset.sum_range] at this
  exact ⟨_, fun i => P.coeff i, fun i => mul_comm k _ ▸ (p2 i).1, this⟩
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.J
