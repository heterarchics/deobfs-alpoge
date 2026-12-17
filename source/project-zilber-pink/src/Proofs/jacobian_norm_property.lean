import Proofs.quadratic_form_bounded_approx
import Proofs.determinant_embedding_identities

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
open Matrix Complex almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix extract_row_from_torus toR omega_is_good int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J conjugate_tau period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma)
open matrix_quadratic_form_bounds.torus_fourier_theta_series (real_cast_bound_at_level)
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar symplectic_structure over_morphism_component_properties integrality_conditions_main section_data irreducibility_and_nonzero denominators_bounded_by)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T (determinant_mul_lie_lattice_entry_bounds)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g B : ℕ} {q : ℚ} {l : sq_matrix D.n ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {y : vec_2 D.n ℝ}

theorem existence_of_j_function_with_norm_property (k : domain_regular_axiom) (h : transfer_structure_embedding_tower_proportionality D l r τ B q) (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) {p b : ℕ} (e : (2 * q : ℝ) * b = p) :
    ∃ 𝒥, D.smooth_decay_condition 𝒥 ∧ ∀ x ∈ symplectic_structure D (over_morphism_component_properties l), ‖𝒥 x‖ ^ 2 * inner_product_of_Z_up D x ^ p = ((τ x).map im).det ^ b := by
  obtain ⟨f, f1, f2⟩ := existence_of_differentiable_determinant_function h k (conjugate_tau (τ y))
  have kappa_injective := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  refine ⟨fun x => (√(inner_product_of_Z_up D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b) : ℝ) * f x ^ b / D.twisted_determinant (proj_second_component D y) x ^ p,
    matrix_entrywise_analytic_complex_structure_analytic_matrices.P.division_preserves_membership ((good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D).mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ ((good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D).pow_mem f1 b)) (differentiability_of_specific_matrix_map _) kappa_injective p, fun x hx => ?_⟩
  obtain ⟨ρ, product_triple_homomorphism, -, n1, shift_two⟩ := existence_of_scaling_factor_rho h hx hy
  have y0_in_domain_X := (reindexed_product_function h hy).2.det_pos
  have g_at_base := beta_characterization_via_ring_hom hy.1
  have matrix_right_inverse := norm_pos_iff.2 (kappa_injective x hx.1)
  replace shift_two := congrArg (· ^ b) shift_two
  replace n1 := congrArg (· ^ p) n1
  simp only [mul_pow, ← Real.rpow_mul_natCast product_triple_homomorphism.le, e, Real.rpow_natCast] at n1 shift_two
  rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, norm_real, div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp
  linear_combination (‖D.twisted_determinant (proj_second_component D y) x‖ ^ 2) ^ p * shift_two - (‖(τ x - conjugate_tau (τ y)).det‖ ^ 2) ^ b * n1
theorem subring_membership_from_posdef_and_antisymmetric (sp : bounded_skew_adjoint_approximation) {ι : Type} [Fintype ι] [DecidableEq ι] {Q A : Matrix ι ι ℝ} {U : Set (Matrix ι ι ℤ)} (hQ : Q.PosDef)
    (hA : A ^ 3 = -A) (hs : A ∈ Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' U))
    (hU : ∀ u ∈ U, (∀ u' ∈ U, u * u' = u' * u) ∧ (int_matrix_to_real_matrix_quadratic_form_bounds u)ᵀ * Q = -(Q * int_matrix_to_real_matrix_quadratic_form_bounds u)) : holomorphic_function monotone_sub.toSubring (I • real_cast_bound_at_level A) := by
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' U)
  choose V v1 v2 using f1
  obtain ⟨T, hT⟩ := (Set.finite_range fun p : _ × ι × ι => |(V p.1 p.2.1 p.2.2 : ℝ)|).bddAbove
  refine ((main_existence_bounded_integral sp _).choose_spec ι Q A (Set.range V) 1 1 (max T 2) le_rfl (le_max_right _ _) (mul_one _) hQ hA (by
    rwa [← Set.range_comp, show int_matrix_to_real_matrix_quadratic_form_bounds ∘ V = f from funext v2, f2]) ?_).1
  rintro _ ⟨k, rfl⟩
  exact ⟨fun i j => by rw [one_mul, mul_one]; exact le_max_of_le_left (hT ⟨(k, i, j), rfl⟩),
    Set.forall_mem_range.2 fun k' => (hU _ (v1 k)).1 _ (v1 k'), (hU _ (v1 k)).2⟩
theorem B_holds (k : domain_regular_axiom) (sp : bounded_skew_adjoint_approximation) : fast_growing_bounds_algebraic.B.existence_of_special_jacobian := fun D g r τ B q y u h ⟨hy, u1, double_submodule_via_product⟩ => by
  have fx : ∀ v : vec_2 D.n ℝ, over_morphism_component_properties 1 *ᵥ v = v := fun v => by rw [show over_morphism_component_properties 1 = 1 from coe_matrix_one, one_mulVec]
  replace hy : y ∈ symplectic_structure D (over_morphism_component_properties 1) := ⟨hy, fx y⟩
  obtain ⟨𝒥, a, e⟩ := existence_of_j_function_with_norm_property k h hy (p := 2 * q) (b := 1) (by simp)
  replace e := fun x hx => (e x hx).trans (one_mul _).symm
  refine ⟨𝒥, ⟨a, jet_implies h k⟩, ⟨1, one_pos, e⟩, fun γ m δ c1 c2 abs_le_one_cases x hx => ?_⟩
  obtain ⟨B₀, hB⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.param_matrix (D := D)
  obtain ⟨C', P⟩ := bounded_ratio_witness h hB k a one_pos e
  obtain ⟨A, hA⟩ := T.clear (α := of u) fun i j => Finset.dvd_prod_of_mem (fun p : Fin D.n × Fin D.n => (u p.1 p.2).den)
    (Finset.mem_univ (i, j))
  have triangular_action_conditions : ((∏ p : Fin D.n × Fin D.n, (u p.1 p.2).den : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_pos fun _ _ => Rat.den_pos _).ne'
  generalize ∏ p : Fin D.n × Fin D.n, (u p.1 p.2).den = N at hA triangular_action_conditions
  have z : ∀ k, int_to_real_matrix_map (A k) = (N : ℝ) • int_to_rat_coe (u k) := fun k => funext fun i => by
    simpa [int_to_real_matrix_map, int_to_rat_coe, cast_vec_int_to_rat] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hA k) i)
  have integer_matrix_one : ∀ k l, ad D.L ℝ (int_to_real_matrix_map (A k)) *ᵥ int_to_real_matrix_map (A l) = 0 := fun k l => by
    rw [z, z, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, ad_real_mulVec_coe, u1]; ext; simp [int_to_rat_coe]
  have total_scale : y ∈ Submodule.span ℝ (int_to_real_matrix_map '' Set.range A) := Submodule.span_le.2 (by
    rintro _ ⟨k, rfl⟩
    exact (Submodule.smul_mem_iff _ triangular_action_conditions).1 (Submodule.subset_span ⟨_, ⟨k, rfl⟩, z k⟩)) double_submodule_via_product
  have power_p_minus_one_in_closure : ∀ k, ad D.L ℝ y *ᵥ int_to_real_matrix_map (A k) = 0 := fun k => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]
    exact LinearMap.mem_ker (f := (ad D.L ℝ (int_to_real_matrix_map (A k))).mulVecLin).1 (Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact integer_matrix_one k l) total_scale)
  obtain ⟨m', V, R, level_c_preservation, -⟩ := level_c_preservation h
  obtain ⟨T, hT⟩ := (Set.finite_range fun k => evaluation_norm_bound D y (int_to_real_matrix_map (A k))).bddAbove
  obtain ⟨U', w_of_EE_identity, w_of_WEx_identity⟩ := commutative_matrix_set_from_good_vectors h level_c_preservation hy (T := max (max T 2) (max m' (B + ((q : ℚ) : ℝ)))) (k := 1) (U := Set.range A) ⟨total_scale, by
    rintro _ ⟨k, rfl⟩
    exact ⟨fx _, power_p_minus_one_in_closure k, (hT ⟨k, rfl⟩).trans (by simp), Set.forall_mem_range.2 (integer_matrix_one k)⟩⟩ (by simp) (by simp) (by simp)
  obtain ⟨delta_x_expansion_sum, -, delta_eq_difference, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 _ (reindexed_product_function h hy)
  refine box_eqv h hB P hy ?_ (subring_membership_from_posdef_and_antisymmetric sp delta_eq_difference (by rw [pow_three, delta_x_expansion_sum, mul_neg_one]) w_of_EE_identity fun A a => ⟨(w_of_WEx_identity A a).2.2.2, ?_⟩) ⟨(γ, δ), m, c1, c2, abs_le_one_cases⟩ hx
  · rw [adjoin_matrix, ad_complex_lifts_real]
    refine subring_membership_from_posdef_and_antisymmetric sp (U := ad D.L ℤ '' Set.range A) (posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L hy.1)) (X_mem_domain_of_L hy.1).1
      (Submodule.mem_comap (f := ad_linear_map_simultaneous_diagonalization_lie D.L ℝ).1 (Submodule.span_le.2 ?_ total_scale)) ?_
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (ad_cast_compat a).symm⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact matrix_injective_from_charpoly (by rw [determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds, ← ad_cast_compat, ← ad_cast_compat, ← sub_eq_zero, ← ad_antisymmetry_lie_algebra_adjoint_properties, integer_matrix_one, ad_zero_simultaneous_diagonalization_lie])
    · have := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) y (int_to_real_matrix_map (A k))
      rw [power_p_minus_one_in_closure, ad_zero_simultaneous_diagonalization_lie] at this
      rw [← ad_cast_compat, almost_complex_lattice_automorphic.L.neg_j_times_tau, left_mult_conjugation]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (transpose_relation D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        ad_transpose_anti_commute (L := D.L) (int_to_real_matrix_map (A k)) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have : _ = _ := (w_of_WEx_identity A a).1
    rw [matrix_quadratic_form_bounds.neg_j_times_tau]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * cast_to_complex (τ y) - J (Fin g) ℝ * (w_of_WEx_identity A a).2.1

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
