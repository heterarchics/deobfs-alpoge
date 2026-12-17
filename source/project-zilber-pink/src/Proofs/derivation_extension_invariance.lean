import Proofs.matrix_factorization_valuation
import Proofs.iterated_transfer_main

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.C.J
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.evaluation_subspace
open K (sc_from_growth)
open arithmetic_galois_representation_data (structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is)
open M (variable_radius_two multiplicative_submultiplicative)
theorem valuation_ring_homomorphism_invariance (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {C : D.galois_descent_data_approximation_admissibility} {m : T.main_structure_graded_algebra_evaluation_complex} (is : Is o 1 C 3 m) {K : galois_descent_framework.matrix_inverse_data D} {μ : main_structure_frame_derivation_lift K}
    {ψ : T.F →+* μ.M} (span_of_algebra_map_image : frame_ring_homomorphism_structure μ o m ψ) {x : T.X} (f : T.F) (z : ℂ) (h : Val m.Γ x f z) : invariant_under_symmetry (ψ f) := fun γ hγ π p => by
  have k : ∀ γ ∈ D.tag_of 3, D.Hom D (int_vec_to_rat γ) := fun γ h => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  obtain ⟨g, e⟩ := (o.inj.2 (int_vec_to_rat γ)).2 ⟨1, one_pos, k γ hγ, int_vec_to_rat γ⁻¹, k _ (inv_mem hγ), (L.gl_int_to_matrix_R_inv γ).2, (L.gl_int_to_matrix_R_inv γ).1,
    fun i j => ⟨by simp [int_vec_to_rat], by simp [int_vec_to_rat]⟩⟩
  exact P.galois_fixes_psi_image span_of_algebra_map_image valuation_instance_unconditional_frame_derivation_lift ((is.tag_of g).2 ⟨γ, hγ, by rw [Matrix.one_mul, Matrix.mul_one, e]; rfl⟩) (e ▸ p) h
theorem directional_log_deriv_expansion {F : ℕ → ℕ} (H : good_element_structure_graded_factorization_step F) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (partial_in_weierstrass : M.h_prime_avoidance_finite_basis F) (en : M.main_conclusion_algebraic_characterization F) (maximal_minor_det : trivial_set_property F) (entropy_bound_function : bilinear_evaluation_property F) (zmod_multiplication_identity : lie_bound_existence) (gb : existence_of_special_p)
    (kl : morphism_scalar_multiple) : short_word_property_target (iterate_99 F) := by
  rintro T D o C m is R s E₀ K μ ψ a c submatrix_2 alternating_form span_of_algebra_map_image ⟨x₁, hx₁⟩ hc t_is_divisible_by_p v e v' e' l₁ l₂
  obtain ⟨bounded_of_succ, ms, x, g, fiber_norm_scaling, xs, log2_color_count⟩ := id submatrix_2
  obtain ⟨f, hf, matrix_compatibility_under_map⟩ := maximal_minor_det.1 T D o C m is R s E₀ K μ ψ a c submatrix_2 alternating_form span_of_algebra_map_image ⟨x₁, hx₁⟩ hc t_is_divisible_by_p v e v' e' l₁ l₂
  obtain ⟨a₀, hx⟩ := ((valuation_instance_unconditional_frame_derivation_lift T).2.2 m s.m).1 a.hn x
  obtain ⟨c₀, hc₀, h_val_ext_prop⟩ := span_of_algebra_map_image.co _ a₀
  obtain ⟨Q, w, b, ok, over_preserves_membership, re, -, hw⟩ := gb T D o m K μ ψ _ a₀ c₀ x (val_subring T m.Γ x) span_of_algebra_map_image hc₀ h_val_ext_prop hx (fun _ => mem_val_subring_iff) s E₀ alternating_form
  obtain ⟨ξ, hξ⟩ := (partial_in_weierstrass T m R ms.1).2.1
  obtain ⟨ε, gp⟩ := exists_compatible_epsilon hξ
  obtain ⟨π, pb, predicate_from_base_condition⟩ := valuation_equiv_under_group_action T g
  obtain ⟨π', pl, h_psi_compat⟩ := span_of_algebra_map_image.pull g π pb
  have analytic_closure : a₀.monotone_predicate_le ξ := one_smul T.G ξ ▸ membership_transfer_jacobson_ring_boundedness a₀ hξ hx 1
  obtain ⟨κ, h_triangular_struct, h_surj_val_kappa, hκ⟩ := entropy_bound_function T m R ms.1 ξ ε gp D o K μ ψ _ a₀ a₀ c₀ c₀ g π' span_of_algebra_map_image
    (fun b => ⟨(hc₀ b).1, (hc₀ b).1, fun f => ⟨(hc₀ b).2 f, (hc₀ b).2 f⟩⟩) pl log2_color_count analytic_closure analytic_closure
  choose j hj using fun (u : boolean_formula s.m) k => maximal_minor_det.1 T D o C m is R s E₀ K μ ψ a₀ c₀ submatrix_2 alternating_form span_of_algebra_map_image ⟨x, hx⟩ hc₀ h_val_ext_prop (log_ratio_expr u) u.2 (w k) (b k)
    ((List.length_filterMap_le _ _).trans_eq List.length_ofFn) (Nat.le_succ_of_le (hw k).1)
  obtain ⟨p, hp, h_j_is_prime⟩ := matrix_weight_support_gives_polynomial_representation (ms.2 a₀.I)
  have l : R ≤ F R := (tower_exp_and_integral_bounds.bound_A_monotone 9 R).trans (H.g.le R)
  have lam_eq : s.N ≤ R := (alternating_form.2.1.1.ge.trans (rank_le_width E₀)).trans bounded_of_succ
  have H_satisfies_conditions : a₀.monotone_predicate_le (g • x) := by
    obtain ⟨t, e⟩ := (o.im.2 x (g • x)).1 ((o.eqv g x).trans fiber_norm_scaling.1).symm
    rw [local_chart_structure_nonvanishing_interpolation.monotone_predicate_le, e, homogeneous_degree_char.1 (dependent_determinant_at_specific_degree a₀)]
    exact mul_ne_zero (pow_ne_zero _ t.ne_zero) hx
  have iso : D.matroid_isomorphism D (o.mat g) := by
    obtain ⟨d, -, hom, β, -, -, e1, -⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    exact ⟨P.right_inverse_implies_full_rank e1, rfl, hom⟩
  have hw' := fun i => And.intro (hw i).1 (hw i).2.1
  have r := small H span_of_algebra_map_image hc₀ pl h_psi_compat (j := of j) zmod_multiplication_identity (monotone_in_ring_extension ms.1 l) (lam_eq.trans l) gp iso fiber_norm_scaling (h_val_ext_prop x hx) hx (valuation_ring_homomorphism_invariance lv is span_of_algebra_map_image) pb predicate_from_base_condition
    (fun j => (hp j).imp fun _ h => ⟨tower_exp_and_integral_bounds.mv_poly_height_bound_mono h.1 l, h.2⟩) h_j_is_prime (fun j => tower_exp_and_integral_bounds.denominator_monotone (xs j) l)
    (sparse_quadratic_pointwise_iff.2 fun i => ((en T m R ms.1 _).2 (z_element_bounded_degree (fast_growing_bounds_algebraic.K.P.iterate_R_ge_two ms.1.1) i)).1 ξ)
    (sparse_quadratic_pointwise_iff.2 fun i => (congrArg _ ((eval_group_action g⁻¹ (m.z i) ξ).trans (by rw [inv_inv]; rfl))).mp (((en T m R ms.1 _).2 (log2_color_count i)).1 ξ))
    ok re hw' (Y := of fun i j => (Q.c i * Q.c j).trace) (kl D K μ _ c₀ _ _ Q _ _ re).1 hj h_triangular_struct (h_surj_val_kappa x hx H_satisfies_conditions) hκ
  have u := (sc_from_growth H.g (monotone_in_ring_extension ms.1 l).1).up (Nat.zero_le 28)
  have t := submodule_join_and_sequence.computable_list_tail H.g H.r1 en H.gamma_existence_2 entropy_bound_function kl ⟨monotone_in_ring_extension ms.1 (l.trans u), fun I => (ms.2 I).imp fun _ h =>
    ⟨tower_exp_and_integral_bounds.mv_poly_height_bound_mono h.1 (l.trans u), h.2⟩⟩ span_of_algebra_map_image gp hc₀ hc analytic_closure (one_smul T.G ξ ▸ membership_transfer_jacobson_ring_boundedness a hξ hx₁ 1) ((lam_eq.trans l).trans u) ok over_preserves_membership re hw' r l₁ l₂ hf
    (matrix_compatibility_under_map.imp fun _ h => ⟨h.1.trans u, h.2⟩)
  have z : F^[50] ((sc_from_growth H.g (monotone_in_ring_extension ms.1 l).1).tower_10_pow_100 28) ≤ iterate_99 F R :=
    (Function.iterate_add_apply F 50 29 R).ge.trans ((sc_from_growth H.g ms.1.1).up (i := 50 + 29) (j := 99))
  obtain ⟨d, le, Φ, fx, ⟨P', p1, p2⟩, q⟩ := t
  exact ⟨f, hf, d, le.trans z, Φ, fx, ⟨P', tower_exp_and_integral_bounds.mv_poly_height_bound_mono p1 z, p2⟩, q⟩
end fast_growing_bounds_algebraic.C.J
