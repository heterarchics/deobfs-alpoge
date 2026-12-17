import Proofs.graded_ring_approx
import Proofs.growth_bound_predicates_2
import Proofs.diophantine_approx_transfer_2
import Proofs.factorization_bound_construct
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
local instance (priority := 500) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.inst_indexed_norm_entropy {Sₜ shift_le_out_inst} {h_index_type : Type} {h_weight_fn : h_index_type → ℝ} {w : h_index_type → ℕ} {h : h_index_type → ℕ} {a : h_index_type → ℕ} {κ : h_index_type → ℕ} [shift_le_inst : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_commuting_family h_weight_fn fun flat_instance_shift => delta% almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation.countable_alg_closed (w flat_instance_shift) (h flat_instance_shift) (a flat_instance_shift) (κ flat_instance_shift)) shift_le_out_inst] : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_commuting_family h_weight_fn fun flat_instance_shift => almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation.countable_alg_closed (w flat_instance_shift) (h flat_instance_shift) (a flat_instance_shift) (κ flat_instance_shift)) shift_le_out_inst := shift_le_inst
local instance fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.h_shift_le_out_3 {Sₜ shift_le_out_inst} {w : ℕ} {h : ℕ} {a : ℕ} {κ : ℕ} [shift_le_inst : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (delta% almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation.countable_alg_closed w h a κ)) shift_le_out_inst] : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation.countable_alg_closed w h a κ)) shift_le_out_inst := shift_le_inst
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters section_data multiplicative_submultiplicative symplectic_structure p_adic_norm_formula height_growth_structure derivation_as_end Int is_good_basis nonvanishing_up_to_scalar bounded_integral_element_conjecture_hypothesis_coercions)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level inner_product_of_Z_up image_density_property)
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {k : ℕ}
section
variable (D Γ) (y₀ : vec_2 D.n ℝ) (t : Fin 2 → sq_matrix D.n ℚ) (η : ℝ) (B T : ℕ)
variable {D Γ y₀ t η B T}
end
theorem main_result_under_opaque_hypotheses_filtered_ring_approximation (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_span : opaque_definition) (conclusion_from_hypotheses_matrix_norm_approximation : conjecture_exponent_40_approximation) (fs : matrix_interpolation_property_descent_approximation_framework) (inverse_determinant_scalar : linear_independence_bound_exponent_48) (bounded_vanishing_extends : conjecture_vanishing_exponent_56) (low : growth_bound_condition_descent_approximation_framework) (tangent_closure : hypothesis_d_descent_approximation_framework)
    (exists_beta_product_norm_inequality : holomorphic_division_lemma_descent_approximation_framework_2) : hypothesis_e_descent_approximation_framework := fun η eta_pos D₀ y₀ t₀ C n => by
  obtain ⟨c₀, _, -, h0⟩ := galois_span D₀ y₀ t₀ C n
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := conclusion_from_hypotheses_matrix_norm_approximation n, inverse_determinant_scalar D₀ C.exists_decomposition.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, ⟨c₄, _, -, h4⟩, h_witness_32, _, -, h5⟩ := bounded_vanishing_extends D₀ y₀ t₀ C n, low D₀ y₀ t₀ C n, tangent_closure η eta_pos D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rho_structure fun W => n.factorial * (W ^ c₂ * W) * (5 * (W + 3) ^ c₁ * W ^ (c₄ + h_witness_32)) ^ n + 1 := .of_exists_and_bound <| show rho_structure _ from by pb
  obtain ⟨a₂, p2⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rho_structure fun W => (W + 3) ^ c₁ * (n.factorial * (W ^ c₂ * W) * (2 * (W + 3) ^ c₁) ^ n * W ^ a₁) := .of_exists_and_bound <| show rho_structure _ from by pb
  obtain ⟨a₃, two_pow_le_ack_three⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rho_structure fun W => countable_alg_closed ((W + 3) ^ c₁) (W ^ (c₄ + h_witness_32)) (W ^ a₁) (W * W ^ a₂) +
    (W ^ a₂ + 1) * countable_alg_closed ((W + 3) ^ c₁) (W ^ (c₄ + h_witness_32)) (W ^ a₁) W := .of_exists_and_bound <| show rho_structure _ from by unfold countable_alg_closed; pb
  obtain ⟨a₄, pow_four_le_two_pow⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rho_structure fun W => (W + 2 * W ^ a₃) ^ (c₃ + h_witness_32 + 1) := .of_exists_and_bound <| show rho_structure _ from by pb
  beta_reduce at p1 p2 two_pow_le_ack_three pow_four_le_two_pow
  refine ⟨a₄ + h_witness_32, (), trivial, fun D ι X t s hn b E Γ Y B L k f hB hf => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = X + Y + k + 2 := ⟨_, rfl⟩
  rw [← hS] at hB ⊢
  have extended_structure_polynomial_ring_hom_triangulation : 2 ≤ S := by omega
  have q_bracket_bound := (pow_four_le_two_pow S extended_structure_polynomial_ring_hom_triangulation).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a₄ h_witness_32))
  have pm_identity : ∀ x c, x ≤ S + 2 * S ^ a₃ → c ≤ c₃ + h_witness_32 + 1 → x ^ c ≤ B := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (q_bracket_bound.trans hB))
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  have ir := divisor_x_is_variable le_H_plus_one_times_pi D
  haveI := affine_set ir
  obtain ⟨w, r, w_is_grade_zero, w_of_EE_identity, z, integer_matrix_one, total_scale⟩ := h1 D X hn s b.2.2.2.2.1 3 three_pos dvd_rfl
  replace w_of_EE_identity : w ≤ (S + 3) ^ c₁ := w_of_EE_identity.trans (Nat.pow_le_pow_left (by omega) _)
  have G : ∃ (σ : vec_2 D.n ℝ → Fin (derivation_as_end D + 1) → ℂ) (h : ∀ i, poly_degree_bound_structure D Γ 1 w (σ · i)), hypothesis_structure_nonzero_weights (unitary_embedding D Γ) (fun i => mk (h i)) w (S ^ c₂ * S) := by
    obtain ⟨A, a1, a2⟩ := fs D 3 w r z three_pos dvd_rfl w_is_grade_zero integer_matrix_one total_scale
    refine ⟨fun x => A *ᵥ z x, fun i => equivariant_function_characterization_filtered_ring_approximation.2 ⟨sum_preserves_S Finset.univ fun j => (symplectic_family_condition D).smul_mem (integer_matrix_one j).1 (A i j), fun γ q y m => ?_⟩,
      h_mu_property L.1 w_is_grade_zero _ a1 (fun k f => a2 Γ Y k f L) fun k j f u v => (h2 D ι X Γ Y k j f s hn b L u v).trans (by gcongr <;> omega)⟩
    beta_reduce
    rw [show z (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ w • z y from funext fun j => (integer_matrix_one j).2 γ (L.1 q) y m, mulVec_smul]; rfl
  obtain ⟨e, he⟩ := degree_succ_decomposition s
  have en := he ▸ le_dim.trans hn
  rw [he] at G
  obtain ⟨σ, hσ, G⟩ := G
  have kappa_injective : ∀ x c, x ≤ S → c ≤ c₄ + h_witness_32 → x ^ c ≤ w * S ^ (c₄ + h_witness_32) := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (Nat.le_mul_of_pos_left _ w_is_grade_zero))
  obtain ⟨u₀, ⟨u1, y₁, one_le_y_x, y2⟩, -, triple_product_of_t_minus_one_is_zero⟩ := h4 D ι X t s hn b E B _ (kappa_injective _ _ (by omega) (by omega))
  replace u1 : poly_degree_bound_structure D Γ 1 _ u₀ := ⟨u1.1, fun γ g => u1.2 γ (L.1 g)⟩
  obtain ⟨𝓛, -, o⟩ := h0 D ι X t s hn b E Γ Y B L
  have H : symplectic_change_of_basis (unitary_embedding D Γ) (spectral_decomposition_core D Γ (integrality_conditions_main ι y₀) t η B (B ^ (a₄ + h_witness_32))) (first_coord_increases D t B) (mk u1) (w * S ^ (c₄ + h_witness_32)) (S ^ a₃) := {
    mul := graded_piece_mul
    res := alg_hom_maps_into_graded L.1
    mem := ⟨twist_elements_in_domain u1, fun z => y2 (congrArg (evaluation_alg_hom_at_point ⟨y₁, one_le_y_x⟩) z)⟩
    bounded_vanishing_extends := fun j l g m z => by
      obtain ⟨g, a, rfl⟩ := weight_element_surjection L.1 m
      exact Subtype.ext (funext fun y => h3 D ι X t s hn b E Γ Y j B g L (pm_identity _ _ (by omega) (by omega)) a
        (fun l y u v x => congrFun z ⟨(0, l, y), u, x.1.1, v⟩) y y.2)
    tangent_closure := fun j l g m i => by
      haveI := (G.dim (w * S ^ (c₄ + h_witness_32) + (w * S ^ (c₄ + h_witness_32) + j))).1
      obtain ⟨z, integer_matrix_one, -⟩ := basis_extension_to_span L.1 (Module.finBasis ℂ (unitary_embedding D Γ (w * S ^ (c₄ + h_witness_32) + (w * S ^ (c₄ + h_witness_32) + j))))
      choose g' g1 g2 using m
      have extract_witness_from_existential_bounded_field_degree_framework : ∀ x, ∃ (C : ℝ) (g'' : pair_nb_condition D), C ≠ 0 ∧ (bounded_commutator_data D (integrality_conditions_main ι y₀) t η Γ B (B ^ h_witness_32) _ g'' ∧ bounded_by_constant_descent_approximation_framework D t B _ g'' 1) ∧
          nat_literal_bound D t B g'' = (C : ℂ) • (first_coord_increases D t B (mk u1) * g x) := fun x => by
        choose! C hC using fun (p : Fin 2 × 𝓛) (m : morphism_data_spectral_diophantine_framework D B (t p.1) p.2) =>
          (triple_product_of_t_minus_one_is_zero Γ Y j _ 0 _ _ L m (bounded_coefficient_estimate_filtered_ring_approximation (g1 x) m (o _ _ m).1)).1
        obtain ⟨C', hC'⟩ := (Set.finite_range C).bddAbove
        have real_commutation_property := fourier_approximation_product_weight (g1 x) u1
        have C0 : 0 < |C'| + 1 := by positivity
        refine ⟨(|C'| + 1)⁻¹, _, (inv_pos.2 C0).ne', ⟨fourier_approximation_monotone_in_T (fourier_approximation_scaled_difference real_commutation_property zero_automorphic ((|C'| + 1)⁻¹ : ℝ))
          (Nat.pow_le_pow_right (pm_identity 1 0 (by omega) (by omega)) (by omega)), fun i l m y a => ?_⟩, by
            rw [← g2]; simp only [sub_zero]; rfl⟩
        obtain ⟨-, ⟨γ, v1, v2⟩, v3⟩ := o i l m
        rw [seminorm_scalar_multiplication, sub_zero, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 C0).le, inv_mul_le_iff₀ C0,
          ← equivariant_value_invariance cn (L.1 v1) a.1 ((real_commutation_property.1 i l m y a).2 γ v1)]
        linarith [hC (i, ⟨_, v2⟩) (v3 γ v1) _ (level3_conjugation_preserves_set (L.1 v1) a), hC' ⟨(i, ⟨_, v2⟩), rfl⟩, le_abs_self C']
      choose C g'' bound_iterated k_leq_R_bound card_le_two_pow_T using extract_witness_from_existential_bounded_field_degree_framework
      obtain ⟨a, a0, a1⟩ := h5 D ι X t s hn b E Γ Y B L _ _ _ z g'' (by have := kappa_injective 1 0 (by omega) (by omega); omega)
        (kappa_injective _ _ (by omega) (by omega)) (pm_identity _ _ (by omega) (by omega)) integer_matrix_one k_leq_R_bound
      refine a0 (funext fun x => (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 i (fun x => a x * C x) (funext fun p => ?_)
        x)).resolve_right (Complex.ofReal_ne_zero.2 (bound_iterated x)))
      simp only [mul_smul, ← card_le_two_pow_T, Finset.sum_apply]
      exact a1 _ _ p.2.1 _ p.2.2 }
  have f1 : ∀ x y, 1 ≤ y → x ≤ y → x ^ (e + 1) ≤ y ^ n := fun x y u v => (Nat.pow_le_pow_left v _).trans (Nat.pow_le_pow_right u en)
  obtain ⟨K, P, φ, R, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table, etale_lifting_2, invariant_poly_extension, valuation_growth_bound⟩ := homogeneous_poly_approximation_existence G H (by positivity) (a := S ^ a₁) (lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.factorial_le (by omega))) (f1 _ _ (Nat.succ_le_of_lt (by positivity)) (by gcongr))) (p1 S extended_structure_polynomial_ring_hom_triangulation))
    ⟨f, hf, rfl⟩ rfl (le_trans (by
      have := (Nat.mul_le_mul w_of_EE_identity (Nat.mul_le_mul_right (S ^ a₁) (Nat.mul_le_mul (Nat.mul_le_mul_right (S ^ c₂ * S)
        (Nat.factorial_le en)) (f1 (2 * w) _ (Nat.succ_le_of_lt (by positivity)) (Nat.mul_le_mul_left 2 w_of_EE_identity))))).trans (p2 S extended_structure_polynomial_ring_hom_triangulation)
      have : k ≤ S := by omega
      unfold countable_alg_closed
      generalize w * (_ * S ^ a₁) = N at *
      gcongr) (two_pow_le_ack_three S extended_structure_polynomial_ring_hom_triangulation))
  obtain ⟨φ, f2, rfl⟩ := weight_element_surjection L.1 fin24_to_fin4_integer_table
  obtain ⟨p, l_fixes_vector_c, g_inverse_lipschitz⟩ := weight_element_surjection L.1 (G.ev r2)
  have p0 : mk l_fixes_vector_c ≠ 0 := fun z => minimum_exponential_sum_implies_zero_derivative (G.ind _ _ r2 (g_inverse_lipschitz.trans z))
  obtain ⟨u, bracket_mul_vec_commute_phi, eventually_property_c_at_top⟩ := coeff_is_integral exists_beta_product_norm_inequality cn c ir L.1 (fun i => (equivariant_function_characterization_filtered_ring_approximation.1 (hσ i)).1) invariant_poly_extension w_is_grade_zero f2 l_fixes_vector_c
    (fun y m => (congrArg (evaluation_alg_hom_at_point ⟨y, m⟩) g_inverse_lipschitz).symm.trans (RingHom.congr_fun (eval_ring_hom_commutes_filtered_ring_approximation hσ ⟨y, m⟩) P))
    (fun z => p0 (Subtype.ext (funext fun y => z y y.2))) fun y m => by
      have := congrArg (evaluation_alg_hom_at_point ⟨y, m⟩).toRingHom valuation_growth_bound
      rwa [Polynomial.hom_eval₂, eval_ring_hom_commutes_filtered_ring_approximation, map_zero, map_pow] at this
  obtain ⟨v, bracket_c_a_zero, bounded_height_and_index_main_implication⟩ := weight_element_surjection L.1 (G.mul H.mem.1 (twist_elements_in_domain l_fixes_vector_c))
  refine ⟨u, _, v, bracket_mul_vec_commute_phi, r1.trans ((show _ ≤ S + 2 * S ^ a₃ by omega).trans ((Nat.le_self_pow (by omega) _).trans q_bracket_bound)),
    ⟨bracket_c_a_zero, by_contra fun z => mul_ne_zero H.mem.2 p0 (bounded_height_and_index_main_implication.trans (Subtype.ext (funext fun y => by_contra fun n => z ⟨y, y.2, n⟩)))⟩,
    fun i l m y a v0 => mul_left_cancel₀ v0 ?_⟩
  have nonzero_weight_existence_main_implication_chains_2 : u₀ y * p y = v y := congrArg (evaluation_alg_hom_at_point ⟨y, a.1⟩) bounded_height_and_index_main_implication
  have h_weight_2 : u₀ y * (p y * f i l y - φ y) = 0 := congrFun (g_inverse_lipschitz ▸ etale_lifting_2) ⟨(i, l, y), m, a⟩
  rw [← nonzero_weight_existence_main_implication_chains_2]
  linear_combination -h_weight_2 - u₀ y * eventually_property_c_at_top y a.1
end almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation
