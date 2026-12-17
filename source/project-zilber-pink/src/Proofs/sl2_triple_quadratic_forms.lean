import Proofs.sl2_triple_bracket_identities
import Proofs.parametrized_independent_family
import Proofs.ackermann_growth_bounds
import Proofs.inverse_branch_analyticity
import Proofs.adjugate_matrix_idempotent
import Proofs.continuity_lie_algebra_maps
import Proofs.adjoint_nilpotent_bilinear

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.sl2_triple_quadratic_forms
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix Complex Filter Topology
open almost_complex_lattice_automorphic.N.A (cartan_involution_structure quasi_parallelogram_law)
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition)
open almost_complex_lattice_automorphic.N.special_point_condition (iterate_f_bound witt_vector_twist ad_kernel_isotropic_subspace twisted_bilinear_form_eval)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra analytic_at_subalgebra_matrix_regularity_and_sqrt analytic_at_iff_subalgebra_membership map_finset_sum_matrix)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.Y (inverse_branch_def inverse_branch_satisfies_equation co_exp_ad_eq_xi trace_via_single_entries hom_composition_action e2_at_zero_is_one real_inverse_unique grw map_ofReal_mul_vec_commutes determinant_of_identity_is_zero)
open scoped almost_complex_lattice_automorphic.N.special_point_condition
variable {D : data_bundle_almost_complex_lattice_automorphic} {x y e h f a b a' b' : vec_2 D.n ℝ} {t : ℝ}

abbrev Q (y : vec_2 D.n ℝ) := quasi_parallelogram_law (iterate_f_bound D) (witt_vector_twist D y)
theorem abs_le_one_cases {A : sq_matrix D.n ℝ} (m : ad D.L ℝ y ^ 3 = A) (u : vec_2 D.n ℝ) : ⁅y, ⁅y, ⁅y, u⁆⁆⁆ = A *ᵥ u := by
  rw [← m, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]; rfl
theorem scaled_y0 (m : y ∈ special_mu_set D.L) : triplet_structure (iterate_f_bound D) (witt_vector_twist D y) y := { ad_kernel_isotropic_subspace m with
  coefficient_true_branch := fun u => by
    show (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ u = u + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ u
    rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
  tuple_x := fun u => (abs_le_one_cases m.1 u).trans (neg_mulVec _ _) }
theorem sum_bounded_by_next_growth (T : principal_element_conditions e h f) : irreducible_triple_structure e h f := ⟨fun u => (abs_le_one_cases T.1 u).trans (zero_mulVec u), T.2.1, T.2.2.1, T.2.2.2.trans (neg_smul _ _).symm⟩
theorem q_bracket_bound (m : y ∈ special_mu_set D.L) (u : vec_2 D.n ℝ) : Q y ⁅y, u⁆ ⁅y, u⁆ ≤ Q y u u := by
  have P := scaled_y0 m
  have := P.twisted_form_nonneg (u + ⁅y, ⁅y, u⁆⁆)
  simp only [map_add, LinearMap.add_apply, P.pm_identity, P.twisted_form_symmetric ⁅y, ⁅y, u⁆⁆ u] at this
  linarith [P.pos_sqrt_matrix u ⁅y, u⁆, P.pos_sqrt_matrix ⁅y, u⁆ u, P.action_preserves_membership y u ⁅y, u⁆]
theorem q_triangle_inequalities (m : y ∈ special_mu_set D.L) (u v : vec_2 D.n ℝ) : Q y (u - v) (u - v) ≤ 2 * (Q y u u + Q y v v) ∧ 2 * Q y u v ≤ Q y u u + Q y v v := by
  have a := (scaled_y0 m).twisted_form_nonneg (u + v)
  have b := (scaled_y0 m).twisted_form_nonneg (u - v)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, (scaled_y0 m).twisted_form_symmetric v u] at a b ⊢
  constructor <;> linarith

def cast_to_complex (a b : vec_2 D.n ℝ) : vec_2 D.n ℂ := unit_conjugate a + I • unit_conjugate b
theorem square_neg_one_in_torus (v : vec_2 D.n ℂ) : ∃ a b, v = cast_to_complex a b := ⟨fun i => (v i).re, fun i => (v i).im, funext fun i => by simp [cast_to_complex, unit_conjugate, mul_comm I]⟩
theorem complex_lift_real_part : unit_conjugate a = cast_to_complex a 0 := funext fun i => by simp [cast_to_complex, unit_conjugate]
theorem complex_lift_injective (k : cast_to_complex a b = cast_to_complex a' b') : a = a' ∧ b = b' :=
  ⟨funext fun i => by simpa [cast_to_complex, unit_conjugate] using congrArg re (congrFun k i), funext fun i => by simpa [cast_to_complex, unit_conjugate] using congrArg im (congrFun k i)⟩
theorem complex_lift_i_action : I • cast_to_complex a b = cast_to_complex (-b) a := funext fun i => by apply Complex.ext <;> simp [cast_to_complex, unit_conjugate]
theorem complex_lift_linear_map_compat (M : sq_matrix D.n ℝ) : M.map ofReal *ᵥ cast_to_complex a b = cast_to_complex (M *ᵥ a) (M *ᵥ b) := by rw [cast_to_complex, mulVec_add, mulVec_smul, map_ofReal_mul_vec_commutes, map_ofReal_mul_vec_commutes, cast_to_complex]
theorem complex_lift_adjoint_compat : ad D.L ℂ (unit_conjugate y) *ᵥ cast_to_complex a b = cast_to_complex ⁅y, a⁆ ⁅y, b⁆ := by rw [ad_complex_lifts_real, complex_lift_linear_map_compat]; rfl
theorem q_inner_product_formula : (star (cast_to_complex a b) ⬝ᵥ (D.real_quadratic_operator y).map ofReal *ᵥ cast_to_complex a' b').re = Q y a a' + Q y b b' := by
  rw [complex_lift_linear_map_compat, twisted_bilinear_form_eval, twisted_bilinear_form_eval]
  generalize D.real_quadratic_operator y *ᵥ a' = c, D.real_quadratic_operator y *ᵥ b' = d
  simp [dotProduct, cast_to_complex, unit_conjugate, Finset.sum_add_distrib]
theorem quadratic_form_matrix_repr : prime_power_vanishing D y (unit_conjugate a) = Q y a a := by rw [complex_lift_real_part, prime_power_vanishing, q_inner_product_formula]; simp
theorem pm_action_on_bracket_decomposition (m : y ∈ special_mu_set D.L) : D.pm y *ᵥ cast_to_complex a b = cast_to_complex ((-2⁻¹ : ℝ) • ⁅y, ⁅y, a - ⁅y, b⁆⁆⁆) ((2⁻¹ : ℝ) • ⁅y, a - ⁅y, b⁆⁆) := by
  rw [data_bundle_almost_complex_lattice_automorphic.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, data_bundle_almost_complex_lattice_automorphic.embed_right_real, complex_lift_adjoint_compat, complex_lift_adjoint_compat, lie_sub, lie_sub, (scaled_y0 m).tuple_x]
  generalize ⁅y, ⁅y, a⁆⁆ = p, ⁅y, ⁅y, b⁆⁆ = q
  generalize ⁅y, a⁆ = r, ⁅y, b⁆ = s
  funext i
  apply Complex.ext <;> simp [cast_to_complex, unit_conjugate] <;> ring
theorem quadratic_form_pm_action_identity (m : y ∈ special_mu_set D.L) : prime_power_vanishing D y (D.pm y *ᵥ cast_to_complex a b) = Q y ⁅y, a - ⁅y, b⁆⁆ ⁅y, a - ⁅y, b⁆⁆ / 2 := by
  rw [pm_action_on_bracket_decomposition m, prime_power_vanishing, q_inner_product_formula]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, (scaled_y0 m).pm_identity]
  ring
theorem e2_exponential_action_formula : D.e2 ((I * t) • unit_conjugate e) *ᵥ cast_to_complex a b =
    cast_to_complex (a - (t ^ 2 / 2) • ⁅e, ⁅e, a⁆⁆ - t • ⁅e, b⁆) (b + t • ⁅e, a⁆ - (t ^ 2 / 2) • ⁅e, ⁅e, b⁆⁆) := by
  simp only [data_bundle_almost_complex_lattice_automorphic.e2, ad_smul_linear_bilinear_symplectic_bounds, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, complex_lift_adjoint_compat]
  generalize ⁅e, ⁅e, a⁆⁆ = p, ⁅e, ⁅e, b⁆⁆ = q
  generalize ⁅e, a⁆ = r, ⁅e, b⁆ = s
  funext i
  apply Complex.ext <;> simp [cast_to_complex, unit_conjugate] <;> ring
theorem abs_bound (m : y ∈ special_mu_set D.L) (r w : vec_2 D.n ℂ) : ‖star r ⬝ᵥ (D.real_quadratic_operator y).map ofReal *ᵥ w‖ ≤ (prime_power_vanishing D y r + prime_power_vanishing D y w) / 2 := by
  obtain ⟨c, c1, k⟩ := exists_norm_eq_mul_self (star r ⬝ᵥ (D.real_quadratic_operator y).map ofReal *ᵥ w)
  have g : prime_power_vanishing D y (c • w) = prime_power_vanishing D y w := by
    rw [prime_power_vanishing, prime_power_vanishing, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, star_def, conj_mul', c1]; simp
  rw [← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul] at k
  obtain ⟨a, b, rfl⟩ := square_neg_one_in_torus r
  obtain ⟨a', b', s⟩ := square_neg_one_in_torus (c • w)
  rw [← g, ← ofReal_re ‖_‖, k, s, prime_power_vanishing, prime_power_vanishing, q_inner_product_formula, q_inner_product_formula, q_inner_product_formula]
  linarith [(q_triangle_inequalities m a a').2, (q_triangle_inequalities m b b').2]

theorem gamma_in_level3_implies_L_property (c : ad D.L ℝ e ^ 3 = 0) (z : ℂ) : is_good_transform D (D.e2 (z • unit_conjugate e)) ∧ ∀ z', D.e2 ((z + z') • unit_conjugate e) = D.e2 (z • unit_conjugate e) * D.e2 (z' • unit_conjugate e) := by
  have k : ad D.L ℂ (unit_conjugate e) ^ 3 = 0 := by
    rw [ad_complex_lifts_real]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [c, map_zero])
  refine ⟨(eventual_algebraicity_holds D).1 _ (by rw [ad_smul_linear_bilinear_symplectic_bounds, smul_pow, k, smul_zero]), fun z' => ?_⟩
  rw [add_smul, data_bundle_almost_complex_lattice_automorphic.e2, ad_additive_adjoint_structure_constants]
  rw [pow_three'] at k
  exact truncated_expansion_additive (by simp [ad_smul_linear_bilinear_symplectic_bounds, smul_comm z]) (by simp [ad_smul_linear_bilinear_symplectic_bounds, k]) (by simp [ad_smul_linear_bilinear_symplectic_bounds, k])
def log2_color_count (e : vec_2 D.n ℝ) (s : ℝ) : sq_matrix D.n ℝ := 1 + s • ad D.L ℝ e + (s ^ 2 / 2) • (ad D.L ℝ e * ad D.L ℝ e)
theorem e2_equals_truncated_exponential (s : ℝ) : D.e2 ((s : ℂ) • unit_conjugate e) = (log2_color_count e s).map ofReal := by
  rw [data_bundle_almost_complex_lattice_automorphic.e2, ad_smul_linear_bilinear_symplectic_bounds, ad_complex_lifts_real, smul_pow, pow_two (Matrix.map _ _)]
  ext i j
  simp [log2_color_count, mul_apply, one_apply, apply_ite]
  ring
theorem group_element_preserves_bracket_and_form {g : sq_matrix D.n ℝ} (k : is_good_transform D (g.map ofReal)) : (∀ u v : vec_2 D.n ℝ, ⁅g *ᵥ u, g *ᵥ v⁆ = g *ᵥ ⁅u, v⁆) ∧
    ∀ y u v, Q (g *ᵥ y) (g *ᵥ u) (g *ᵥ v) = Q y u v := by
  have j : is_good_transform D g := ⟨isUnit_iff_ne_zero.2 fun z => k.1.ne_zero ((ofRealHom.map_det g).symm.trans (by rw [z, map_zero])), fun u =>
    Matrix.map_injective ofReal_injective ((Matrix.map_mul (f := ofRealHom)).trans (Eq.trans
      (by have := k.2 (unit_conjugate u); simp only [map_ofReal_mul_vec_commutes, ad_complex_lifts_real] at this; exact this) (Matrix.map_mul (f := ofRealHom)).symm))⟩
  refine ⟨fun u v => (parabolic_automorphism_structure.commutator_x j.2 u v).symm, fun y u v => ?_⟩
  rw [twisted_bilinear_form_eval, twisted_bilinear_form_eval, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.inverse_transform_action j, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec v,
    nonsing_inv_mul _ j.1, one_mulVec, one_mulVec]
theorem transpose_2 {g : sq_matrix D.n ℂ} (hx : x ∈ D.X) (k : is_good_transform D g) (T : is_fixed_point_condition D g x y) (v : vec_2 D.n ℂ) : (D.pm x *ᵥ v = 0 → D.pm y *ᵥ g *ᵥ v = 0) ∧
    (D.embed_right_real x *ᵥ v = I • v → D.embed_right_real y *ᵥ g *ᵥ v = I • g *ᵥ v) := by
  have i := mul_nonsing_inv g k.1
  have u : p_adic_field_data D.L (unit_conjugate y) (unit_conjugate y - g *ᵥ unit_conjugate x) := by have := T.2; rwa [via_exponential] at this
  have cayley_transform_cayley_transform_exponential := real_vector_in_range (X_mem_domain_of_L T.1)
  refine ⟨fun z => ?_, fun z => (matrix_eigenvalue_identity (X_mem_domain_of_L T.1)).1 ?_⟩
  · rw [pm_via_exponential, ← (to_module_map cayley_transform_cayley_transform_exponential (u.rel cayley_transform_cayley_transform_exponential)).1, parabolic_automorphism_structure.adjoin_matrix k.2 i, conjugation_equivariance_simultaneous_diagonalization_lie_2 (mul_eq_one_comm.1 i), ← pm_via_exponential D x, ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec v, mul_eq_one_comm.1 i, one_mulVec, ← mulVec_mulVec, z, mulVec_zero, mulVec_zero]
  · rw [← matrix_eigenvalue_identity (X_mem_domain_of_L hx)] at z
    rw [via_exponential] at z ⊢
    exact (u.joint_condition_transfer cayley_transform_cayley_transform_exponential (parabolic_automorphism_structure.tuple_x k.2 i (real_vector_in_range (X_mem_domain_of_L hx))) _).2 (parabolic_automorphism_structure.up k.2 i z)

theorem phragmen_lindelof_upper_half_plane {F : ℂ → ℂ} {A M : ℝ} {e : ℕ} (d : ∀ ζ : ℂ, 0 ≤ ζ.im → DifferentiableAt ℂ F ζ)
    (g : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖F ζ‖ ≤ A * (1 + ‖ζ‖) ^ e) (b : ∀ s : ℝ, ‖F s‖ ≤ M) : ‖F I‖ ≤ M := by
  have q : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im → 0 ≤ ((2⁻¹ : ℝ) * (w * w)).im := fun w a b => by
    rw [im_ofReal_mul, mul_im]; nlinarith [mul_nonneg a b]
  have := PhragmenLindelof.quadrant_I (f := fun w => F ((2⁻¹ : ℝ) * (w * w))) (C := M) (z := 1 + I)
    (DifferentiableOn.diffContOnCl fun w m => by
      rw [closure_reProdIm, closure_Ioi] at m
      exact ((d _ (q w m.1 m.2)).comp w (f := fun w : ℂ => (2⁻¹ : ℝ) * (w * w)) (by fun_prop)).differentiableWithinAt)
    ⟨1, one_lt_two, e, Asymptotics.IsBigO.of_bound |A| (eventually_inf_principal.2 (.of_forall fun w m => by
      rw [Real.rpow_one, Real.exp_nat_mul, Real.norm_of_nonneg (by positivity)]
      refine (g _ (q w (le_of_lt m.1) (le_of_lt m.2))).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) ?_ e)
        (by positivity) (abs_nonneg A))
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [Real.quadratic_le_exp_of_nonneg (norm_nonneg w), norm_nonneg w]))⟩
    (fun s _ => by simpa only [ofReal_mul] using b (2⁻¹ * (s * s)))
    (fun s _ => by
      rw [show ((2⁻¹ : ℝ) : ℂ) * (s * I * (s * I)) = (-(2⁻¹ * (s * s)) : ℝ) by push_cast; linear_combination 2⁻¹ * s * s * I_mul_I]
      exact b _) (by simp) (by simp)
  rwa [show ((2⁻¹ : ℝ) : ℂ) * ((1 + I) * (1 + I)) = I by push_cast; linear_combination 2⁻¹ * I_mul_I] at this

theorem main_norm_inequality_via_transport (galois_span : N.spectral_data_statement) (ch : good_tuple_structure_polynomial_representation_and_determinant_solvers.domain_topology_conditions) {R : ℝ} (pair_relation_def : 0 ≤ R) (c : ad D.L ℝ e ^ 3 = 0) (p : transcendence_setup_transcendence_approximation_main e) (t0 : 0 ≤ t) (hx : x ∈ D.X)
    (k : ∀ y ∈ D.X, ∀ v, prime_power_vanishing D D.y₀ (D.pm D.y₀ *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ v) ≤ R * prime_power_vanishing D y (D.pm y *ᵥ v))
    (T : D.structure_morphism_data ((I * t) • unit_conjugate e) x D.y₀) (v : vec_2 D.n ℂ) : prime_power_vanishing D D.y₀ (D.pm D.y₀ *ᵥ D.e2 ((I * t) • unit_conjugate e) *ᵥ v) ≤ R * prime_power_vanishing D x v := by
  generalize hr : D.pm D.y₀ *ᵥ D.e2 ((I * t) • unit_conjugate e) *ᵥ v = r
  have m0 : ∀ {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {z : X → ℂ}, z ∈ 𝓡 → matrix_entrywise_polynomial_growth_bound 𝓡 fun q => D.e2 ((z q * t) • unit_conjugate e) := fun {_ 𝓡 _} z =>
    is_polynomial_function_analytic_geometry_and_lie_algebra.e2 fun i => mul_mem (mul_mem z (𝓡.algebraMap_mem t)) (𝓡.algebraMap_mem (e i))
  have m1 : ∀ {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {z : X → ℂ} {ξ : X → vec_2 D.n ℂ}, z ∈ 𝓡 → is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 ξ → (fun q => star r ⬝ᵥ
      (D.real_quadratic_operator D.y₀).map ofReal *ᵥ D.pm D.y₀ *ᵥ D.e2 (-ξ q) *ᵥ D.e2 ((z q * t) • unit_conjugate e) *ᵥ v) ∈ 𝓡 := fun z ξ =>
    map_finset_sum_matrix (is_polynomial_function_analytic_geometry_and_lie_algebra.const _) ((matrix_entrywise_polynomial_growth_bound.const _).map_submodule_by_linear ((matrix_entrywise_polynomial_growth_bound.const _).map_submodule_by_linear (ξ.neg_2.e2.map_submodule_by_linear ((m0 z).map_submodule_by_linear (is_polynomial_function_analytic_geometry_and_lie_algebra.const v)))))
  have o : ∀ z : ℂ, 0 ≤ z.im → is_fixed_point_condition D _ x (inverse_branch_def x (D.e2 ((z * t) • unit_conjugate e))) := fun z i => inverse_branch_satisfies_equation (p _ (by simpa using mul_nonneg i t0) x hx)
  obtain ⟨B, hB⟩ := (ch D).2.1.exists_norm_le
  obtain ⟨C, j, -, g⟩ := m1 (𝓡 := grw (fun q : {z : ℂ // 0 ≤ z.im} => 1 + ‖q.1‖) fun q => le_add_of_nonneg_right (norm_nonneg _))
    (z := (·.1)) (ξ := fun q => D.co D.y₀ (inverse_branch_def x (D.e2 ((q.1 * t) • unit_conjugate e)))) ⟨1, 1, one_pos.le, fun q => by simp⟩ fun i =>
      ⟨|B|, 0, abs_nonneg B, fun q => (norm_le_pi_norm _ i).trans ((hB _ ⟨_, (o _ q.2).1, rfl⟩).trans (by simp [le_abs_self]))⟩
  have := phragmen_lindelof_upper_half_plane (M := (prime_power_vanishing D D.y₀ r + R * prime_power_vanishing D x v) / 2) (fun z i => AnalyticAt.differentiableAt (m1 (𝓡 := analytic_at_subalgebra_matrix_regularity_and_sqrt z) analyticAt_id
    (analytic_at_iff_subalgebra_membership.2 (co_exp_ad_eq_xi eventual_algebraicity_holds galois_span hx (m0 analyticAt_id) (fun q => (gamma_in_level3_implies_L_property c _).1) (o z i)).2.2))) (fun z i => g ⟨z, i⟩) fun s =>
      (abs_bound D.mem _ _).trans (by
        have u := o s (ofReal_im s).ge
        refine div_le_div_of_nonneg_right (add_le_add_right ((k _ u.1 _).trans (mul_le_mul_of_nonneg_left ?_ pair_relation_def)) _) two_pos.le
        have w := (gamma_in_level3_implies_L_property c (s * t)).1
        obtain ⟨a, b, rfl⟩ := square_neg_one_in_torus v
        rw [id, ← ofReal_mul, e2_equals_truncated_exponential] at *
        rw [complex_lift_linear_map_compat, quadratic_form_pm_action_identity (X_mem_domain_of_L u.1), real_inverse_unique u, (group_element_preserves_bracket_and_form w).1, ← mulVec_sub, (group_element_preserves_bracket_and_form w).1, (group_element_preserves_bracket_and_form w).2, prime_power_vanishing, q_inner_product_formula, lie_sub]
        linarith [(q_triangle_inequalities (X_mem_domain_of_L hx) ⁅x, a⁆ ⁅x, ⁅x, b⁆⁆).1, q_bracket_bound (X_mem_domain_of_L hx) a, q_bracket_bound (X_mem_domain_of_L hx) b, (scaled_y0 (X_mem_domain_of_L hx)).pm_identity b])
  rw [id, trace_via_single_entries eventual_algebraicity_holds hx (gamma_in_level3_implies_L_property c _).1 T, determinant_of_identity_is_zero, neg_zero, e2_at_zero_is_one, one_mulVec, hr] at this
  have z : prime_power_vanishing D D.y₀ r ≤ _ := (re_le_norm _).trans this
  linarith

theorem matrix_right_inverse (galois_span : N.spectral_data_statement) (ch : good_tuple_structure_polynomial_representation_and_determinant_solvers.domain_topology_conditions) : adjoin_range_T := fun D R e G c p t t0 x hx y T => by
  have X := on_X_is_X T.1
  refine ⟨main_norm_inequality_via_transport (D := ⟨D.n, D.L, y, X_mem_domain_of_L T.1⟩) galois_span ch R.cast_nonneg c (fun w i z m => (p w i z (X.le m)).imp fun _ k => ⟨X.ge k.1, k.2⟩) t0
    (X.ge hx) (fun z m => G.hensel_lemma_holds z (X.le m) y T.1) ⟨X.ge T.1, T.2⟩, ?_⟩
  rcases t0.eq_or_lt with rfl | t1
  · simp
  have o : ∀ z ∈ Metric.ball (0 : ℂ) t, is_fixed_point_condition D _ y (inverse_branch_def y (D.e2 (z • unit_conjugate e))) := fun z i => inverse_branch_satisfies_equation ((p (z + I * t) (by
    have := (abs_le.1 (abs_im_le_norm z)).1
    rw [mem_ball_zero_iff] at i
    simp; linarith) x hx).imp fun _ k => (hom_composition_action eventual_algebraicity_holds hx (gamma_in_level3_implies_L_property c _).1 T (gamma_in_level3_implies_L_property c _).1).2 (by rwa [← (gamma_in_level3_implies_L_property c _).2]))
  have s := G.scalar_form_under_central_commutation _ 0 t (fun z i => (o z i).1) fun z i => (co_exp_ad_eq_xi eventual_algebraicity_holds galois_span T.1
    (is_polynomial_function_analytic_geometry_and_lie_algebra.e2 fun j => mul_mem (S := Subalgebra ℂ (ℂ → ℂ)) analyticAt_id ((analytic_at_subalgebra_matrix_regularity_and_sqrt z).algebraMap_mem (e j))) (fun q => (gamma_in_level3_implies_L_property c _).1) (o z i)).2.2
  have k : ∀ s : ℝ, |s| = t / 2 → ∀ v, Q y (log2_color_count e s *ᵥ v) (log2_color_count e s *ᵥ v) ≤ 2 ^ R * Q y v v := fun r i v => by
    have m : (r : ℂ) ∈ Metric.ball (0 : ℂ) t := by simp [i, t1]
    have u := o r m
    have w := (gamma_in_level3_implies_L_property c r).1
    have := (s r m (log2_color_count e r *ᵥ v)).2
    rw [e2_equals_truncated_exponential] at u w this
    rwa [real_inverse_unique u, zero_smul, e2_at_zero_is_one, trace_via_single_entries eventual_algebraicity_holds T.1 N.matrix_regularity_and_sqrt.one_is_in_domain (N.matrix_regularity_and_sqrt.unit_one_diagonal T.1), ← twisted_bilinear_form_eval, ← twisted_bilinear_form_eval, (group_element_preserves_bracket_and_form w).2, sub_zero,
      norm_real, Real.norm_eq_abs, i, sub_half, div_div_cancel₀ t1.ne'] at this
  have := quadratic_form_bound_by_rank (ad_kernel_isotropic_subspace (X_mem_domain_of_L T.1)) (u := t • e) (B := 4 * 2 ^ R) fun v => by
    rw [show ⁅t • e, v⁆ = log2_color_count e (t / 2) *ᵥ v - log2_color_count e (-(t / 2)) *ᵥ v by
      rw [← sub_mulVec]; exact congrArg (· *ᵥ v) (by rw [ad_smul_linear_bilinear_symplectic_bounds, log2_color_count, log2_color_count]; module)]
    linarith [(q_triangle_inequalities (X_mem_domain_of_L T.1) (log2_color_count e (t / 2) *ᵥ v) (log2_color_count e (-(t / 2)) *ᵥ v)).1, k _ (abs_of_pos (half_pos t1)) v,
      k _ ((abs_neg _).trans (abs_of_pos (half_pos t1))) v]
  have n : D.n * (4 * 2 ^ R) ≤ A 1 R := by
    have b : 65536 ≤ R := G.submatrix_2.1
    refine le_trans ?_ ((Nat.pow_le_pow_left (show 2 * (4 * 2) ≤ R by omega) R).trans (gl_scaling_invariance.approx_star R))
    rw [mul_pow, mul_pow]
    exact Nat.mul_le_mul (G.submatrix_2.2.1.trans Nat.lt_two_pow_self.le) (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 4))
  rw [Module.finrank_fin_fun, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two, ← quadratic_form_matrix_repr] at this
  exact this.trans (by exact_mod_cast n)

theorem sum_beta_bound {n : ℕ} {φ : Fin n → ℝ} {B R : ℝ} (l : n ≤ R) (e_base_sequence : 0 ≤ B) (k : ∀ i, |φ i| ≤ B) : |∑ i, φ i| ≤ R * B :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun i _ => k i).trans (by simp; gcongr))
theorem submatrix_2 {R : ℕ} (s : choice_admissibility D.L R) (a : vec_2 D.n ℝ) : (∀ b : vec_2 D.n ℝ, ‖ad D.L ℝ a *ᵥ b‖ ≤ R ^ 3 * (‖a‖ * ‖b‖)) ∧
    ∀ b, |a ⬝ᵥ transpose_relation D.L ℝ *ᵥ b| ≤ R ^ 6 * (‖a‖ * ‖b‖) := by
  have l : (D.n : ℝ) ≤ R := by exact_mod_cast s.1
  have k : ∀ (a : vec_2 D.n ℝ) i j, |ad D.L ℝ a i j| ≤ R * (‖a‖ * R) := fun a i j => by
    rw [ad, Matrix.sum_apply]
    exact sum_beta_bound l (by positivity) fun m => (abs_mul _ _).trans_le
      (mul_le_mul (norm_le_pi_norm a m) (by rw [map_apply]; exact_mod_cast s.2 m i j) (abs_nonneg _) (norm_nonneg _))
  refine ⟨fun b => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (sum_beta_bound l (by positivity) fun j => (abs_mul _ _).trans_le
    (mul_le_mul (k a i j) (norm_le_pi_norm b j) (abs_nonneg _) (by positivity))).trans_eq (by ring), fun b => ?_⟩
  rw [ad_trace_bilinear_form]
  exact (sum_beta_bound l (by positivity) fun i => sum_beta_bound l (by positivity) fun j => (abs_mul _ _).trans_le
    (mul_le_mul (k a i j) (k b j i) (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem Q_a_le_J : zero_block_matrix := fun D R e h f y t B s m T ne _ product_sum_eval t0 k l w a => by
  have b : 65536 ≤ R := B
  have r : (2 : ℝ) ≤ R := by exact_mod_cast le_trans (by norm_num) b
  have monomial_to_poly : ∀ {i j : ℕ}, i ≤ j → (R : ℝ) ^ i ≤ R ^ j := pow_le_pow_right₀ (by linarith)
  have n : 200 * (R ^ 4) ^ 10 ≤ iterated_power_tower_bounded_height_finiteness 4 R := by
    have i : ∀ z : ℕ, z ≤ 2 ^ z := fun _ => Nat.lt_two_pow_self.le
    calc _ ≤ R ^ 41 := by rw [← pow_mul, pow_succ' R 40]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2 ^ R) ^ R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.pow_le_pow_left (i R) R)
      _ ≤ 2 ^ (2 ^ R * 2 ^ R) := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul (i R) (i R))
      _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ R := by
        rw [← pow_add, ← two_mul]
        exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ((Nat.mul_le_pow (by norm_num) R).trans (i _)))
  have o : ∀ {e : vec_2 D.n ℝ}, ‖e‖ ≤ R → ∀ u : vec_2 D.n ℝ, ‖ad D.L ℝ e *ᵥ u‖ ≤ R ^ 4 * ‖u‖ := fun ne u =>
    ((submatrix_2 s _).1 u).trans (by rw [pow_succ _ 3, mul_assoc]; gcongr)
  rw [quadratic_form_matrix_repr]
  refine (weighted_growth_inequality (scaled_y0 m) (sum_bounded_by_next_growth T) (normSeminorm ℝ _) (c := R ^ 4) (one_le_pow₀ (by linarith)) t0
    (fun a b => ((submatrix_2 s a).1 b).trans (mul_le_mul_of_nonneg_right (monomial_to_poly (by norm_num)) (by positivity))) (fun a => ?_) ?_ (o ne) (o product_sum_eval)
    (fun u z i => ?_) l a).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast n) (sq_nonneg _))
  · refine ((neg_le_abs _).trans ((submatrix_2 s a).2 a)).trans ?_
    rw [mul_pow, ← pow_mul, ← pow_two]
    exact mul_le_mul_of_nonneg_right (monomial_to_poly (by norm_num)) (sq_nonneg _)
  · refine (quadratic_form_bound_by_rank (ad_kernel_isotropic_subspace m) (B := 1) fun v => (q_bracket_bound m v).trans_eq (one_mul _).symm).trans ?_
    rw [Module.finrank_fin_fun, mul_one, ← pow_mul]
    exact le_trans (by exact_mod_cast s.1) (le_self_pow₀ (by linarith) (by norm_num))
  · have := k (unit_conjugate u)
    rw [show ‖unit_conjugate u‖ = ‖u‖ by simp [unit_conjugate, Pi.norm_def], complex_lift_real_part (a := u), e2_exponential_action_formula, quadratic_form_pm_action_identity m] at this
    simp only [lie_zero, smul_zero, sub_zero, zero_add, ← i] at this
    rw [mul_pow, ← pow_mul]
    exact (show _ ≤ (2 * R : ℝ) * ‖u‖ ^ 2 by linarith).trans
      (mul_le_mul_of_nonneg_right (le_trans (by nlinarith) (monomial_to_poly (i := 2) (by norm_num))) (sq_nonneg _))

theorem jet_universe_contains_special_set (matrix_right_inverse : adjoin_range_T) (g : eventually_good_tower_exists) (T : principal_element_conditions e h f) (p : transcendence_setup_transcendence_approximation_main e) (hx : x ∈ D.X) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ y,
    D.structure_morphism_data ((I * t) • unit_conjugate e) x y → ∀ l w, eigenvector_condition_analytic_diophantine_approximation h l w → Q y w w * (1 + t) ^ l ≤ C * ‖w‖ ^ 2 := by
  obtain ⟨_, g⟩ := g D
  obtain ⟨R₀, G₀, -⟩ := g.exists
  have u := fun z : ℝ => tendsto_natCast_atTop_atTop.eventually_ge_atTop z
  obtain ⟨R, ⟨G, -⟩, i, j, k, l⟩ := (g.and ((u ‖e‖).and ((u ‖h‖).and ((u ‖f‖).and (u (R₀ * ∑ i, ∑ j, |D.real_quadratic_operator x i j|)))))).exists
  refine ⟨_, Nat.cast_nonneg _, fun t t0 y z m w a => quadratic_form_matrix_repr (y := y) ▸ Q_a_le_J D R e h f y t G.submatrix_2.1 G.submatrix_2.2 (X_mem_domain_of_L z.1) T i j k t0 (fun v =>
    ((matrix_right_inverse D R₀ e G₀ T.1 p t t0 x hx y z).1 v).trans (le_trans ?_ (mul_le_mul_of_nonneg_right l (sq_nonneg _)))) m w a⟩
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((re_le_norm _).trans (norm_sum_le_of_le _ fun i _ => ?_)) R₀.cast_nonneg
  rw [norm_mul, pow_two, mul_left_comm, Finset.sum_mul]
  exact mul_le_mul (by simpa using norm_le_pi_norm v i) ((norm_sum_le Finset.univ fun j => (D.real_quadratic_operator x i j : ℂ) * v j).trans (Finset.sum_le_sum fun j _ => by
    simpa using mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _))) (norm_nonneg _) (norm_nonneg _)

theorem eval2_scaling_by_power (matrix_right_inverse : adjoin_range_T) (g : eventually_good_tower_exists) : group_action_analytic_chart_data := fun D e h f T p x hx => by
  obtain ⟨C, C0, o⟩ := jet_universe_contains_special_set matrix_right_inverse g T p hx
  have w_of_EE_identity : ∀ {u}, eigenvector_condition_analytic_diophantine_approximation h 1 u ↔ ⁅h, u⁆ = (1 : ℝ) • u := by simp only [eigenvector_condition_analytic_diophantine_approximation, Int.cast_one]; rfl
  have w_of_WEx_identity : ∀ {u}, eigenvector_condition_analytic_diophantine_approximation h 2 u ↔ ⁅h, u⁆ = (2 : ℝ) • u := by simp only [eigenvector_condition_analytic_diophantine_approximation, Int.cast_ofNat]; rfl
  have T' := sum_bounded_by_next_growth T
  obtain ⟨u, v, c, u1, v1, c1, k⟩ := (scaled_y0 (X_mem_domain_of_L hx)).star T' fun a m w i j n ε ε0 => by
    have t0 : 0 ≤ C * ‖w‖ ^ 2 / ε := by positivity
    obtain ⟨y, z⟩ := p (I * (C * ‖w‖ ^ 2 / ε : ℝ)) (by rwa [I_mul_im, ofReal_re]) x hx
    have b := o _ t0 y z 1 w (w_of_EE_identity.2 n)
    have d := (transpose_2 hx (gamma_in_level3_implies_L_property T.1 _).1 z (cast_to_complex a m)).2 (by rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, complex_lift_adjoint_compat, complex_lift_i_action, i, j])
    rw [e2_exponential_action_formula, data_bundle_almost_complex_lattice_automorphic.embed_right_real, complex_lift_adjoint_compat, complex_lift_i_action] at d
    refine ⟨C * ‖w‖ ^ 2 / ε, _, ad_kernel_isotropic_subspace (X_mem_domain_of_L z.1), le_of_mul_le_mul_right (a := 1 + C * ‖w‖ ^ 2 / ε) ?_ (by linarith), ?_⟩
    · rw [zpow_one] at b
      rw [mul_add ε, mul_div_cancel₀ _ ε0.ne']
      linarith
    · rw [(scaled_y0 (X_mem_domain_of_L z.1)).coefficient_true_branch, (complex_lift_injective d).2, (complex_lift_injective d).1]; module
  refine ⟨u, v, w_of_EE_identity.2 u1, w_of_WEx_identity.2 v1, fun z y integer_matrix_one r => ?_⟩
  rw [w_of_WEx_identity] at integer_matrix_one
  have power_p_minus_one_in_closure : ad D.L ℝ z ^ 3 = 0 := matrix_bilinear_form_injective fun _ q => congrArg _ (by
    obtain ⟨a, b, c, d, g, rfl, a1, bound_iterated, c1, d1, g1⟩ := T'.c_vertex_element q
    have := fun {l q} (m : ⁅h, q⁆ = (l : ℝ) • q) => T'.tower_one_lower_bound integer_matrix_one (N.A.bracket_eigenvalue_sum integer_matrix_one (N.A.bracket_eigenvalue_sum integer_matrix_one m))
    simp [← abs_le_one_cases rfl, this a1 (by norm_num), this bound_iterated (by norm_num), this c1 (by norm_num), this d1 (by norm_num), this g1 (by norm_num)])
  have d := (transpose_2 hx (gamma_in_level3_implies_L_property power_p_minus_one_in_closure I).1 r (cast_to_complex (h + u + v) c)).1 (by rw [pm_action_on_bracket_decomposition (X_mem_domain_of_L hx), k]; funext i; simp [cast_to_complex, unit_conjugate])
  have int_to_rat_matrix_ring_hom : ⁅z, h + u + v⁆ = (-2 : ℝ) • z := by
    rw [lie_add, lie_add, T'.tower_one_lower_bound integer_matrix_one u1 (by norm_num), T'.tower_one_lower_bound integer_matrix_one v1 (by norm_num), ← lie_skew, integer_matrix_one]; module
  rw [← mul_one I, ← ofReal_one, e2_exponential_action_formula, pm_action_on_bracket_decomposition (X_mem_domain_of_L r.1), show (0 : vec_2 D.n ℂ) = cast_to_complex 0 0 from funext fun i => by simp [cast_to_complex, unit_conjugate]] at d
  refine (scaled_y0 (X_mem_domain_of_L r.1)).neg_2 T' u1 v1 (c := c + (-2 : ℝ) • z) (by rw [lie_add, lie_smul, c1, integer_matrix_one]; module) ?_
  simpa only [int_to_rat_matrix_ring_hom, T'.tower_one_lower_bound integer_matrix_one c1 (by norm_num), lie_smul, lie_self, lie_zero, smul_zero, sub_zero, one_smul, smul_eq_zero, inv_eq_zero,
    two_ne_zero, false_or] using (complex_lift_injective d).2

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.sl2_triple_quadratic_forms
