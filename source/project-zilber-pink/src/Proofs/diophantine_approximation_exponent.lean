import Proofs.growth_bound_predicates
import Proofs.equiv_positive_definite

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.H.G
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.group_action_analytic_chart_data Matrix fast_growing_bounds_algebraic.K
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out)
variable {s : Sc} {i j n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic}
theorem three_p_pow_j_pos (z : Z s D) (y : vec_2 D.n ℝ) (B : ℝ) (b : 2 ≤ B) (q : ‖y‖ ≤ B) :
    shift_le_out (B ^ s.tower_10_pow_100 7) (D.real_quadratic_operator y) ∧ (y ∈ D.X → shift_le_out (B ^ s.tower_10_pow_100 7) (D.real_quadratic_operator y)⁻¹) := by
  have := z.q_nonneg
  have a : bounded_at_stage s (fun (y : vec_2 D.n ℝ) B => ‖y‖ ≤ B) 1 3 fun y => ad D.L ℝ y := .val_adjugate z fun _ _ _ => Or.inr
  have t : bounded_at_stage s (fun (y : vec_2 D.n ℝ) B => ‖y‖ ≤ B) 1 6 fun y => L.left_mult_conjugation D.L y := by
    simp only [L.left_mult_conjugation, pow_two]
    exact bounded_at_stage.one_2.add ((a.b_matrix_equality_from_gamma a).smul 2)
  have h := ((bounded_at_stage.const z.proj_second_component.1).b_matrix_equality_from_gamma t).neg_2 y B b q
  have h' := (t.b_matrix_equality_from_gamma (.const z.proj_second_component.2)).neg_2 y B b q
  rw [Pi.one_apply, abs_one, mul_one] at h h'
  exact ⟨h, fun m => Ab.inverse_of_conjugation_element m ▸ h'⟩
theorem posdef_entry_bound {M : sq_matrix n ℝ} (h : M.PosDef) (x : vec_2 n ℝ) (i : Fin n) : x i ^ 2 ≤ M⁻¹ i i * (x ⬝ᵥ M *ᵥ x) := by
  have e : M *ᵥ M⁻¹ *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have e' : (M⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ M *ᵥ x = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Mᵀ = M from h.1, e, single_one_dotProduct]
  rw [show M⁻¹ i i = (M⁻¹ *ᵥ Pi.single i 1) i by rw [mulVec_single_one]; rfl]
  generalize M⁻¹ *ᵥ Pi.single i 1 = u at e e'
  have := discrim_le_zero (a := u i) (b := 2 * x i) (c := x ⬝ᵥ M *ᵥ x) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    simp only [star_trivial, mulVec_add, mulVec_smul, e, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e',
      dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this
    exact this.trans_eq (by ring)
  rw [discrim] at this
  linarith
end fast_growing_bounds_algebraic.H.G

namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure
open Matrix Complex almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H Filter Topology Metric fast_growing_bounds_algebraic.H fast_growing_bounds_algebraic.H.G
open fast_growing_bounds_algebraic.K (Sc sc_reaches_class count_in_set)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out relation_path_of_length sub_module_closure_inductive relation_base_case_iff_equality relation_path_successor_decomposition relation_path_length_one_iff)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
open almost_complex_lattice_automorphic.N (is_good_transform)
open almost_complex_lattice_automorphic.L (gl_int_to_matrix_R)
variable {s : Sc} {D : data_bundle_almost_complex_lattice_automorphic}
theorem two_hypotheses_imply (z : Z s D) : root_system_parameters s 15 (h_apply_property_2 D) := by
  have := z.q_nonneg
  have lo : ∀ y ∈ D.X, ∀ B : ℝ, 2 ≤ B → ‖y‖ ≤ B → ∀ x i, x i ^ 2 ≤ B ^ s.tower_10_pow_100 7 * (x ⬝ᵥ D.real_quadratic_operator y *ᵥ x) := fun y m B b q x i =>
    (posdef_entry_bound (prime_span_is_prime m) x i).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((three_p_pow_j_pos z y B b q).2 m i i)) (twisted_form_nonneg m x))
  have en : ∀ a, is_good_transform D a → ∀ y, a *ᵥ y ∈ D.X → ∀ B : ℝ, 2 ≤ B → ‖y‖ ≤ B → ‖a *ᵥ y‖ ≤ B → ∀ i j, |a i j| ≤ B ^ s.tower_10_pow_100 7 :=
    fun a h y m B b q q' i j => by
      have := lo _ m B b q' (a *ᵥ Pi.single j 1) i
      rw [diag_inv_congruence h, (inv_mul_cancel_action h _).1, mulVec_single_one, mulVec_single_one, single_one_dotProduct] at this
      exact abs_le_of_sq_le_sq (this.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((three_p_pow_j_pos z y B b q).1 j j))
        (by positivity)).trans_eq (sq _).symm)) (by positivity)
  have kappa_injective := twisted_form_nonneg (D := D) group_action_analytic_solution.polynomial_data_structure.y0_in_X_adjoint_action_invariant_subspace D.y₀
  have y0_in_domain_X := fun i => (norm_le_pi_norm D.y₀ i).trans z.y0_in_domain_X
  obtain ⟨c, _, hc⟩ := sum_of_coefficients s (D.y₀ ⬝ᵥ D.real_quadratic_operator D.y₀ *ᵥ D.y₀) (D.n * (s.tower_10_pow_100 0 * (D.n * (s.tower_10_pow_100 0 ^ s.tower_10_pow_100 7 * s.tower_10_pow_100 0)))) (s.tower_10_pow_100 7 + 1)
    (by push_cast; exact (le_abs_self _).trans (dot_product_bound_derivation_property_equivalence y0_in_domain_X fun i => dot_product_bound_derivation_property_equivalence
      ((three_p_pow_j_pos z _ _ (by exact_mod_cast count_in_set s 2 0) z.y0_in_domain_X).1 i) y0_in_domain_X))
  refine ⟨(c + 1) * s.tower_10_pow_100 7, ⟨count_in_set s _ _⟩, fun y m => ⟨prime_span_is_prime m, fun y' m' => ⟨special_perm_commutes_with_product m m', fun κ e => ⟨fun γ h => equiv_invariant_under_rotation ⟨γ, h⟩ e,
    fun B h1 h2 h3 => ?_⟩⟩⟩⟩
  have bound_iterated : 1 ≤ B := one_le_two.trans h1
  have k_leq_R_bound := one_le_pow₀ bound_iterated (n := c + 1)
  have card_le_two_pow_T : B ≤ B ^ (c + 1) := le_self_pow₀ bound_iterated c.succ_ne_zero
  have n1 : ‖y'‖ ≤ B ^ (c + 1) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    obtain ⟨b, hb, rfl⟩ := transpose_2 m'
    have := (e (b *ᵥ D.y₀)).2
    rw [diag_inv_congruence hb.1, (inv_mul_cancel_action hb.1 _).1] at this
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ _ := lo y m B h1 h3 _ i
      _ ≤ B ^ s.tower_10_pow_100 7 * (B * (D.y₀ ⬝ᵥ D.real_quadratic_operator D.y₀ *ᵥ D.y₀)) :=
        mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_right h2 kappa_injective)) (by positivity)
      _ ≤ B ^ c := le_trans (le_of_eq (by ring)) (hc B h1)
      _ ≤ B ^ (c + 1) := pow_le_pow_right₀ bound_iterated c.le_succ
      _ ≤ _ := le_self_pow₀ k_leq_R_bound two_ne_zero
  rw [pow_mul]
  refine ⟨n1.trans (le_self_pow₀ k_leq_R_bound (Nat.one_le_iff_ne_zero.1 (count_in_set s 1 7))), fun γ h e' => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · subst e'
    exact en _ (rotation_is_orthogonal h).1 y m' _ (h1.trans card_le_two_pow_T) (h3.trans card_le_two_pow_T) n1 i j
  · have r : gl_int_to_matrix_R ℝ γ⁻¹ *ᵥ y' = y := e' ▸ action_inv_right γ y
    exact en _ (rotation_is_orthogonal (inv_mem h)).1 y' (r.symm ▸ m) _ (h1.trans card_le_two_pow_T) n1 (r.symm ▸ h3.trans card_le_two_pow_T) i j
end almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure

namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.Ab
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_approximation_properties Filter fast_growing_bounds_algebraic.H.G
open fast_growing_bounds_algebraic.K (Sc sc_reaches_class count_in_set)
open almost_complex_lattice_automorphic.bounded_lattice_approximation (embedding_mul_vec)
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G (bound_mono_real mul_closed_in entrywise_bound_add_group_action_estimates entrywise_bound_neg_group_action_estimates entrywise_bound_transpose_group_action_estimates entrywise_bound_int_cast_iff exists_nat_ceil_dominates_power bounded_matrix_trace_bound posSemidef_implies_symm zero_from_trace_condition trace_product_symm reindex_family_via_equiv_structure_transfer_via_reindexing commuting_element_trace_bound det_divisible_right_mul
  det_divisible_left_mul)
variable {s : Sc} {D : data_bundle_almost_complex_lattice_automorphic}
theorem ramsey_exists_extension (lv : F.theta_abelian_variety_heights) (z : Z s D) : root_system_parameters s 15 (valuation_bound_from_resultant_hom D) := by
  have := z.q_nonneg
  obtain ⟨k, _, hk⟩ := sum_of_coefficients s (Fintype.card (Fin D.n)) _ (s.tower_10_pow_100 7 * 2) le_rfl
  refine ⟨k, ⟨count_in_set s _ _⟩, fun U y N v o p => ⟨fun B b q => ?_, bilinear_form_vanishes_iff_adjoint_stability p o, fun γ m => predicate_preserved_under_conjugation (((lv D 3).1 γ).1 m).1 p⟩⟩
  refine bound_mono_real (entrywise_bound_int_cast_iff.1 ((commuting_element_trace_bound (bounded_lattice_approximation.posDef_bounded_lattice_approximation o.1) (zeta_eval_pair p) (pow_four_le_two_pow p o) (of_symm_c p o)).2 _ (three_p_pow_j_pos z y B b q).1
    ((three_p_pow_j_pos z y B b q).2 o.1))) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hk B b) (zeta_eval_pair p).le))
  ring
end almost_complex_lattice_automorphic.group_action_analytic_chart_data.Ab
