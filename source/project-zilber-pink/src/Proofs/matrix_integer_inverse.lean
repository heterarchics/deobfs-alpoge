import Proofs.monotone_in_bound
import Proofs.finite_basis_decomposition
import Proofs.bordered_det_interpolation
import Proofs.integer_rational_matrix

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.matrix_integer_inverse_norm_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K
open transfer_data_structure_lie_adjugation_intertwining.Q (Z_satisfies_relation scaled_hom_implies_lattice_hom nonvanishing_and_multiplicativity normalized_evaluation_scaling_identity twist_valuation_invariance finite_twist_orbit_existence)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open frobenius_lift_framework (map_int_to_rat)
variable {D : data_bundle_almost_complex_lattice_automorphic} {R d k a b e K W L : ℕ} {α : sq_matrix D.n ℚ} {f : vec_2 D.n ℝ → ℂ} {x y : vec_2 D.n ℝ}

theorem one_point_case_split_teichmuller_lift_aggregation {ι : Type} (T : Finset ι) (u : ι → ℂ) : ∃ c ≤ T.card, ∀ t ∈ T, 1 ≤ ‖(2 * c : ℂ) - u t‖ := by
  by_contra! h
  have : Nonempty ι := ⟨(h 0 (Nat.zero_le _)).choose⟩
  choose! g g1 g2 using h
  obtain ⟨p, p1, q, q_bracket_bound, n, z⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (T.card + 1)) (t := T) (f := g)
    (by simp) fun c m => g1 c (Finset.mem_range_succ_iff.1 m)
  have u1 := g2 p (Finset.mem_range_succ_iff.1 p1)
  have double_submodule_via_product := g2 q (Finset.mem_range_succ_iff.1 q_bracket_bound)
  have := norm_sub_le_norm_sub_add_norm_sub (2 * p : ℂ) (u (g q)) (2 * q)
  rw [norm_sub_rev (u _), show (2 * p - 2 * q : ℂ) = ((2 * p - 2 * q : ℤ) : ℂ) by push_cast; rfl, Complex.norm_intCast] at this
  rw [z] at u1
  have w : |(2 * p - 2 * q : ℤ)| < 2 := by exact_mod_cast (by linarith : |((2 * p - 2 * q : ℤ) : ℝ)| < 2)
  rw [abs_lt] at w
  omega
theorem one_2 {ι : Type} {S : Finset ι} {w : ι → ℝ} {τ c : ℝ} (t : 0 < τ) (h : ∀ i ∈ S, τ ≤ w i) {i} (m : i ∈ S)
    (l : ∏ i ∈ S, w i ≤ c * τ ^ S.card) : w i ≤ c * τ := by
  classical
  rw [← Finset.mul_prod_erase _ _ m, ← Finset.card_erase_add_one m, pow_succ', ← mul_assoc] at l
  refine le_of_mul_le_mul_right (le_trans (mul_le_mul_of_nonneg_left ?_ (t.le.trans (h i m))) l) (pow_pos t _)
  exact (Finset.prod_const τ).ge.trans (Finset.prod_le_prod₀ (fun _ _ => t.le) fun j n => h j (Finset.mem_of_mem_erase n))
theorem unit_factor_two {E : Type} {s : Set E} {u : E → ℝ} (c : BddAbove (u '' s)) :
    (∀ p ∈ s, u p ≤ 0) ∨ ∃ q ∈ s, 0 < u q ∧ ∀ p ∈ s, u p ≤ 2 * u q := by
  refine or_iff_not_imp_left.2 fun h => ?_
  push Not at h
  obtain ⟨p, m, v⟩ := h
  have l := fun p (m : p ∈ s) => le_csSup c (Set.mem_image_of_mem u m)
  obtain ⟨_, ⟨q, n, rfl⟩, w⟩ := exists_lt_of_lt_csSup ⟨_, Set.mem_image_of_mem u m⟩ (half_lt_self (v.trans_le (l p m)))
  exact ⟨q, n, by linarith [l p m], fun p m => by linarith [l p m]⟩

theorem factorial_divisibility_preservation (B : growth_param_conditions R) (n : D.n ≤ R) (h : bounded_rational_scaling D R α) : (∀ i j, |(α i j : ℝ)| ≤ R + 1) ∧ ∃ d ≤ A 6 R, multiplier_structure D D d α := by
  have l := fun i j => fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality R _ (fast_growing_bounds_algebraic.K.P.algebraic_element_preserved_forward (Rat.castHom ℂ) (h.2 i j))
  have s : ∀ i j, |(α i j : ℝ)| ≤ R + 1 := fun i j => (Complex.norm_ratCast _).ge.trans (l i j).1
  obtain ⟨Z, z⟩ := (den_one_iff_int_mul (d := R.factorial) (α := α)).1 fun i j => by
    obtain ⟨k, e⟩ := Nat.dvd_factorial (α i j).den_pos ((l i j).2.2.2.2.2.2 (α i j) rfl).1
    rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  have u := almost_complex_lattice_automorphic.Z.OpSubgroupStructure.det_unit_of h.1
  have d0 : Z.det ≠ 0 := fun o => by
    have : (map_int_to_rat Z).det = 0 := (Int.cast_det Z).symm.trans (by rw [o, Int.cast_zero])
    rw [z, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 R.factorial_ne_zero)) u.ne_zero this
  have c : ((R.factorial * Z.det.natAbs ^ 2 : ℕ) : ℚ) = Z.det ^ 2 * R.factorial := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm]
  have submatrix_2 : ∀ (t : ℤ) (Y : sq_matrix D.n ℤ), map_int_to_rat (t • Y) = (t : ℚ) • map_int_to_rat Y := fun t Y => Matrix.ext fun _ _ => Int.cast_mul _ _
  have j : (R.factorial : ℚ) • map_int_to_rat Z.adjugate = (Z.det : ℚ) • α⁻¹ := by
    have := congrArg (α⁻¹ * map_int_to_rat ·) Z.mul_adjugate
    simp only [mul_integral_extension_automorphism_2, submatrix_2, norm_one_integral_extension_automorphism, z] at this
    rwa [smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_one, ← mul_assoc, nonsing_inv_mul _ u, one_mul] at this
  refine ⟨s, R.factorial * Z.det.natAbs ^ 2, ?_, iff_integral_extension_automorphism.2 ⟨mul_pos R.factorial_pos (pow_pos (Int.natAbs_pos.2 d0) 2),
    mul_nonsing_inv _ u, h.1.2.2, (almost_complex_lattice_automorphic.Z.OpSubgroupStructure.inv_unit_closed h.1).2.2, ⟨Z.det ^ 2 • Z, ?_⟩, (Z.det * R.factorial * R.factorial) • Z.adjugate, ?_⟩⟩
  · have f := gl_scaling_invariance.A_factorial_bound B (j := 0) le_rfl
    have t := det_le (A := Z) (abv := AbsoluteValue.abs) (x := (R.factorial * (R + 1) : ℕ)) fun i j => by
      have v : ((Z i j : ℤ) : ℝ) = R.factorial * (α i j : ℝ) := by exact_mod_cast (congrFun₂ z i j : ((Z i j : ℤ) : ℚ) = R.factorial * α i j)
      have w := mul_le_mul_of_nonneg_left (s i j) (Nat.cast_nonneg R.factorial)
      rw [← Nat.abs_cast R.factorial, ← abs_mul, ← v, Nat.abs_cast] at w
      rw [AbsoluteValue.abs_apply]
      exact_mod_cast w
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, Int.abs_eq_natAbs] at t
    exact gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.up f) (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (le_trans (by exact_mod_cast t) (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.up (gl_scaling_invariance.A_factorial_bound B (j := 0) n))
      (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (gl_scaling_invariance.filter_mul_step B f (gl_scaling_invariance.ad B (j := 0) le_rfl (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)))) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer n)))) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)))
  · rw [submatrix_2, z, c, smul_smul, Int.cast_pow]
  · rw [submatrix_2, c, Int.cast_mul, Int.cast_mul, Int.cast_natCast, mul_smul, j, smul_smul]
    congr 1
    ring
theorem matrix_vector_norm_bound_matrix_integer_inverse_norm_bounds (h : ∀ i j, |(α i j : ℝ)| ≤ e) (n : D.n ≤ e) : ‖transpose_2 (D' := D) α x‖ ≤ e ^ 2 * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le .univ fun j => (α i j : ℝ) * x j).trans
    ((Finset.sum_le_card_nsmul _ _ (e * ‖x‖) fun j _ => ?_).trans ?_)
  · exact (norm_mul _ _).trans_le (mul_le_mul (h i j) (norm_le_pi_norm x j) (norm_nonneg _) e.cast_nonneg)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two, mul_assoc]
    gcongr

variable (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property)
include cn
theorem to_onnf_abbrev (h : multiplier_structure D D d α) (m : x ∈ D.X) : inner_product_of_Z_up D (transpose_2 α x) * ‖D.twisted_determinant (le_pow_base_bound α) x‖ ^ 2 = inner_product_of_Z_up D x := by
  have a : N.is_good_transform D (map_to_real_x α) := ⟨isUnit_det_of_right_inverse (B := map_to_real_x α⁻¹) (by rw [← almost_complex_lattice_automorphic.L.rat_det_mul, right_inv_2 h, almost_complex_lattice_automorphic.L.coe_matrix_one]),
    almost_complex_lattice_automorphic.L.hom_equivariance_of_ad h.2.1⟩
  have u := (transfer_structure_congruence.Ab.map_ofReal_preserves_property a).1
  have := ((cn D).1 _ (transfer_structure_congruence.Ab.map_ofReal_preserves_property a) x m _ (((cn D).2.1 _ ⟨a, h.2.1.2⟩).2 x m)).2.2
  rw [show (map_to_real_x α).map Complex.ofReal = le_pow_base_bound α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this u
  rwa [show (le_pow_base_bound α).map star = le_pow_base_bound α from Matrix.ext fun i j => star_ratCast _, mul_assoc, nonsing_inv_mul _ u, mul_one] at this
variable (sl : transfer_structure_congruence.SL)
include sl
theorem diophantine_degree_scaling_under_inverse_pair (h : multiplier_structure D D d α) (w : D.symplectic_change_of_basis 3 k f) : D.symplectic_change_of_basis (3 * d ^ 2) k (transfer_data_structure_lie_adjugation_intertwining.Q.e_is_idempotent k α f) := by
  refine ⟨(((sl D _ (scaled_hom_implies_lattice_hom h)).1 3 three_pos).choose_spec.2 k f w).1, fun γ g y m => ?_⟩
  obtain ⟨Z, z⟩ := (iff_integral_extension_automorphism.1 h).2.2.2.2.1
  obtain ⟨δ, u, v⟩ := Z_satisfies_relation (M := 3) ((mul_one d).subst (motive := fun d => multiplier_structure D D d _) (mul_integral_extension_automorphism_3 h (unit_for g))) h (A := Z * γ.1)
    (by rw [mul_integral_extension_automorphism_2, z, smul_mul_assoc]; rfl) z fun i j => by
      rw [← mul_sub_one, mul_apply]
      exact Finset.dvd_sum fun l _ => ((mem_set_iff_norm_and_coprime.1 g).2 l j).mul_left _
  rw [← hom_group_action_equiv, normalized_evaluation_scaling_identity cn (unit_for g) m, v, twist_valuation_invariance cn w u h m, eq_int_cast_map]

theorem index_type_constructor (witt_trunc_lift : transcendence_flatness_framework.monic_polynomial_separation) {C : D.galois_descent_data_approximation_admissibility} (h : multiplier_structure D D d α) (s : ∀ i j, |(α i j : ℝ)| ≤ e) (n : D.n ≤ e) (bs : galois_descent_framework.cartan_matrix_condition 3 k (C.θ 3))
    (combined_gauge_map : bounded_group_generation D (3 * d ^ 2) b) (eqv_scaling : bounded_function_growth D b) (co : bounded_inner_product_and_group D b) (cm : homogeneous_poly_bound_diophantine_approximation_and_covering a e C) (l1 : b ≤ a) (choice_q_H_pi_bound : a ≤ e)
    (m_divisible_by_three : ((2 * b + 1) ^ D.n) ^ D.n ≤ a) (choice_cp_log_q_bound : (b * (1 + e ^ 5)) ^ b ≤ K) (le_H_plus_one_times_pi : K ^ (k + 1) ≤ W) (choice_H_plus_one_le_2_b : 2 * a ≤ W)
    (choice_b_le_T : e * (4 * W ^ 2) ^ a + W ≤ L) (m : y ∈ D.X) (i) : ‖transfer_data_structure_lie_adjugation_intertwining.Q.e_is_idempotent k α (C.θ 3 · i) y‖ ≤ L * ‖C.θ 3 y‖ := by
  classical
  obtain ⟨-, kappa_injective, theta_specialization, -, triple_y_one_one_y_inv⟩ := bs
  have : Nonempty _ := ⟨i⟩
  obtain ⟨o, max_bound_bounded_arithmetic_instances_3_2⟩ := Finite.exists_max fun i => ‖C.θ 3 y i‖
  have t : ‖C.θ 3 y‖ = ‖C.θ 3 y o‖ := ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 max_bound_bounded_arithmetic_instances_3_2).antisymm (norm_le_pi_norm _ o)
  have t0 : 0 < ‖C.θ 3 y o‖ := t ▸ norm_pos_iff.2 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
  obtain z | ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := unit_factor_two (s := closed_ball_in_X D b) (u := fun x => ‖C.θ 3 x‖) (by
    choose c p q using fun i => (theta_specialization i).1.2
    refine ⟨∑ i, |c i| * (1 + b) ^ p i, ?_⟩
    rintro _ ⟨x, v, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => le_trans ((q i x v.1).trans ?_)
      (Finset.single_le_sum (f := fun i => |c i| * (1 + b : ℝ) ^ p i) (fun _ _ => by positivity) (Finset.mem_univ i))
    have := v.2
    gcongr
    exact le_abs_self _)
  · exact absurd (eqv_scaling k _ 0 (theta_specialization o) (fun p v => (norm_le_pi_norm _ o).trans (z p v)) y m) (by rw [zero_mul]; exact t0.not_ge)
  let T := Fintype.piFinset fun _ : Fin D.n => Fintype.piFinset fun _ : Fin D.n => Finset.Icc (-(b : ℤ)) b
  have tau_condition : T.card ≤ a := by
    refine le_trans (le_of_eq ?_) m_divisible_by_three
    simp only [T, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 2
    omega
  obtain ⟨c, c1, c2⟩ := one_point_case_split_teichmuller_lift_aggregation T fun Z => transfer_data_structure_lie_adjugation_intertwining.Q.e_is_idempotent k (α * map_int_to_rat Z) (C.θ 3 · i) y / C.θ 3 y o
  have abs_le_one_cases : ‖(2 * c : ℂ)‖ ≤ W := by exact_mod_cast (by omega : 2 * c ≤ W)
  have spec_inclusion_to_invertible_subalgebra := diophantine_degree_scaling_under_inverse_pair cn sl h (theta_specialization i)
  have fg : D.symplectic_change_of_basis (3 * d ^ 2) k fun p => 2 * c * C.θ 3 p o - transfer_data_structure_lie_adjugation_intertwining.Q.e_is_idempotent k α (C.θ 3 · i) p :=
    have u := smoothness_elimination_density.K.bounded_fn_smul (2 * c) (smoothness_elimination_density.K.bound_monotone_in_modulus (theta_specialization o) (dvd_mul_right 3 (d ^ 2)))
    ⟨(matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).sub_mem u.1 spec_inclusion_to_invertible_subalgebra.1, fun γ g p v => (congrArg₂ (· - ·) (u.2 γ g p v) (spec_inclusion_to_invertible_subalgebra.2 γ g p v)).trans (mul_sub ..).symm⟩
  obtain ⟨S, s0, s1, s2⟩ := finite_twist_orbit_existence cn sl (mul_pos three_pos (pow_pos h.1 2)) fg
  obtain ⟨P, -, p1, p2, two_pow_le_ack_three⟩ := witt_trunc_lift D 3 k 1 _ _ S ⟨kappa_injective, fun j f => ⟨triple_y_one_one_y_inv j f, fun ⟨P, u, v⟩ => smoothness_elimination_density.K.bounded_fn_congr
    (smoothness_elimination_density.K.bounded_fn_weighted_homogeneous_eval (wt := 1) (fun o => (mul_one k).symm.subst (motive := fun k => D.symplectic_change_of_basis 3 k _) (theta_specialization o)) u) v⟩⟩ (by rw [mul_one]; exact s2)
  have perm_cond_apply : ∀ p : D.X, ‖MvPolynomial.eval (C.θ 3 p) (P.coeff 0)‖ = ∏ G ∈ S, ‖G p‖ := fun p => by
    rw [← Polynomial.eval₂_at_zero, two_pow_le_ack_three, norm_prod]
    simp only [zero_sub, norm_neg]
  have period_domain_implies_product_expansion : ∀ G ∈ S, ∃ Z ∈ T, multiplier_structure D D 1 (map_int_to_rat Z) ∧
      G = D.X.restrict fun p => 2 * c * C.θ 3 p o - transfer_data_structure_lie_adjugation_intertwining.Q.e_is_idempotent k (α * map_int_to_rat Z) (C.θ 3 · i) p := fun G v => by
    obtain ⟨γ, g, rfl⟩ := (s0 G).1 v
    obtain ⟨τ, u1, -, double_submodule_via_product⟩ := combined_gauge_map.2 γ⁻¹ (inv_mem (set_antitone_in_M (one_dvd 3) g))
    have triple_product_of_t_minus_one_is_zero : τ⁻¹ ∈ D.tag_of 3 := by simpa using mul_mem (set_antitone_in_M (dvd_mul_right 3 _) double_submodule_via_product) g
    refine ⟨τ⁻¹.1, Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 (abs_le.1 (u1 i j).2),
      unit_for triple_product_of_t_minus_one_is_zero, funext fun p => ?_⟩
    have u4 := twist_valuation_invariance cn fg (inv_mem double_submodule_via_product) (unit_for triple_product_of_t_minus_one_is_zero) p.2
    rw [← character_mul_homomorphism, show (τ⁻¹ * γ⁻¹)⁻¹ * τ⁻¹ = γ by group] at u4
    refine u4.trans ((div_eq_iff (pow_ne_zero _ (nonvanishing_and_multiplicativity cn (unit_for triple_product_of_t_minus_one_is_zero) p.2).1)).2 ?_)
    have h_snd_bound : C.θ 3 (multiplicative_action_instance τ⁻¹ p) o = _ * C.θ 3 p o := (theta_specialization o).2 _ triple_product_of_t_minus_one_is_zero p p.2
    beta_reduce
    rw [normalized_evaluation_scaling_identity cn (unit_for triple_product_of_t_minus_one_is_zero) p.2, hom_group_action_equiv, h_snd_bound, eq_int_cast_map]
    change _ = (2 * c * C.θ 3 p o - transfer_data_structure_lie_adjugation_intertwining.Q.e_is_idempotent k (α * int_vec_to_rat τ⁻¹) (C.θ 3 · i) p) * _
    ring
  have Sc : S.card ≤ a := (Finset.card_le_card fun G v => let ⟨Z, u, _, w⟩ := period_domain_implies_product_expansion G v
    Finset.mem_image.2 ⟨Z, u, w.symm⟩).trans (Finset.card_image_le.trans tau_condition)
  have e1 : 1 ≤ e := ((Nat.one_le_pow _ _ (by positivity)).trans m_divisible_by_three).trans choice_q_H_pi_bound
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ p ∈ D.X, ‖p‖ ≤ (e ^ 5 : ℕ) → filter_add_step b p ≤ K ∧ ∀ j, ‖C.θ 3 p j‖ ≤ 2 * ‖C.θ 3 x‖ * W := fun p v w =>
    ⟨tower_bounded_by_base_diophantine_approximation_and_covering w choice_cp_log_q_bound, fun j => (eqv_scaling k _ _ (theta_specialization j) (fun q u => (norm_le_pi_norm _ j).trans (n0_times_c0_cubed_bound q u)) p v).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ tower_positive_diophantine_approximation_and_covering.le (tower_bounded_by_base_diophantine_approximation_and_covering w choice_cp_log_q_bound) _).trans (by exact_mod_cast le_H_plus_one_times_pi)) (by positivity))⟩
  have := cm S.card Sc (P.coeff 0) ((4 * W ^ 2 * ‖C.θ 3 x‖) ^ S.card) (by simpa [p1] using p2 0) (fun p v => by
    refine (perm_cond_apply ⟨p, v.1⟩).trans_le ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun G u => ?_).trans_eq (Finset.prod_const _))
    obtain ⟨Z, u1, double_submodule_via_product, rfl⟩ := period_domain_implies_product_expansion G u
    have q := mul_integral_extension_automorphism_3 h double_submodule_via_product
    obtain ⟨bound_iterated, k_leq_R_bound⟩ := extract_witness_from_existential_bounded_field_degree_framework p v.1 (v.2.trans (Nat.cast_le.2 (Nat.le_self_pow (by decide) e)))
    have card_le_two_pow_T := (extract_witness_from_existential_bounded_field_degree_framework (transpose_2 (α * map_int_to_rat Z) p) (q.2.1.2 p v.1) (by
      rw [hom_composition_action]
      refine (matrix_vector_norm_bound_matrix_integer_inverse_norm_bounds s n).trans ((mul_le_mul_of_nonneg_left ((matrix_vector_norm_bound_matrix_integer_inverse_norm_bounds (fun i j => ?_) n).trans
        (mul_le_mul_of_nonneg_left v.2 (by positivity))) (by positivity)).trans_eq (by push_cast; ring))
      have := (abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 u1 i) j))).trans (Nat.cast_le.2 (l1.trans choice_q_H_pi_bound))
      change |(((Z i j : ℤ) : ℚ) : ℝ)| ≤ _
      exact_mod_cast this)).2 i
    obtain ⟨_, _, tuple_x, -⟩ := (cn D).2.2.2.2
    have g1 := to_onnf_abbrev cn q v.1
    have g2 := (tuple_x _ (q.2.1.2 p v.1)).2.1
    have eta2_over_eta3_cubed := (co.1 p v.1).2.1.trans (mul_le_mul_of_nonneg_right bound_iterated (tuple_x p v.1).1.le)
    have ring_int_embedding := norm_pos_iff.2 (nonvanishing_and_multiplicativity cn q v.1).1
    have K1 : (1 : ℝ) ≤ K := opaque_function_lower_bound_diophantine_approximation_and_covering.trans bound_iterated
    have analytic_zeta_polynomial_dependence_result : 1 ≤ W * ‖D.twisted_determinant (le_pow_base_bound (α * map_int_to_rat Z)) p‖ ^ k := by
      refine le_trans (le_trans (one_le_pow₀ ?_) (mul_pow _ _ _).le) (mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ K1 k.le_succ).trans (by exact_mod_cast le_H_plus_one_times_pi)) (by positivity))
      replace eta2_over_eta3_cubed := eta2_over_eta3_cubed.trans (mul_le_mul_of_nonneg_left (g1.ge.trans (mul_le_of_le_one_left (sq_nonneg _) g2)) K.cast_nonneg)
      by_contra! w
      nlinarith
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_mul _ _).trans_le (mul_le_mul abs_le_one_cases (k_leq_R_bound o) (norm_nonneg _) W.cast_nonneg))
      (show _ ≤ 2 * ‖C.θ 3 x‖ * W * W from ?_)).trans_eq (by ring))
    rw [transfer_data_structure_lie_adjugation_intertwining.Q.e_is_idempotent, norm_div, norm_pow, div_le_iff₀ (pow_pos ring_int_embedding k), mul_assoc]
    exact card_le_two_pow_T.trans (le_mul_of_one_le_right (by positivity) analytic_zeta_polynomial_dependence_result)) x (set_monotone_in_bound l1 x1) y m
  rw [perm_cond_apply ⟨y, m⟩, mul_pow, ← mul_assoc, mul_right_comm, t] at this
  have r := one_2 t0 (fun G u => by
    obtain ⟨Z, u1, -, rfl⟩ := period_domain_implies_product_expansion G u
    have := mul_le_mul_of_nonneg_right (c2 Z u1) t0.le
    rwa [one_mul, ← norm_mul, sub_mul, div_mul_cancel₀ _ (norm_pos_iff.1 t0)] at this) s1 (le_of_mul_le_mul_right this (pow_pos c0_prime_bound _))
  have ax_schining_main : 1 ≤ W := by have := (Nat.one_le_pow _ _ (by positivity)).trans m_divisible_by_three; omega
  have l : (e * (4 * W ^ 2) ^ S.card + W : ℝ) ≤ L := by
    exact_mod_cast le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left e (Nat.pow_le_pow_right (by positivity) Sc)) W) choice_b_le_T
  rw [t]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l t0.le)
  rw [add_mul, ← sub_sub_cancel (2 * c * C.θ 3 y o) (transfer_data_structure_lie_adjugation_intertwining.Q.e_is_idempotent ..), add_comm]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right abs_le_one_cases t0.le)) r)

theorem mul_preservation (witt_trunc_lift : transcendence_flatness_framework.monic_polynomial_separation) {F : ℕ → ℕ} {S : zeta_measure_structure} (g : fast_growing_structure F) (red : self_referential_property F) (co : image_density_property F) (eqv_scaling : step_two_norm_bound F) (cm : composition_compatibility F S) : tensor_extension_with_matrix_compatibility (iterate_99 F) S := by
  intro D R b s l α q k nat_abs_le_sup bs y m
  obtain ⟨a1, d, d1, h⟩ := factorial_divisibility_preservation s.1 s.2.1.1 q
  have B := (iterate_preserves_domain g s 4).1
  have etale_lifting := (iterate_preserves_domain g s 2).1
  have r : ∀ j, R ≤ F^[j] R := fun j => J.iterated_ack5_le_ack6 g j.zero_le R
  have shift_two : ∀ j, D.n ≤ A j (F^[2] R) := fun j => gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (s.2.1.1.trans (r 2))
  have block_matrix_assembly : ∀ j, F^[2] R ≤ A j (F^[4] R) := fun j => gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (J.iterated_ack5_le_ack6 g (by decide) R)
  have a_le_t_minus_invR_times_J_with_Q : ∀ j, F^[3] R ≤ A j (F^[4] R) := fun j => gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (J.iterated_ack5_le_ack6 g (by decide) R)
  have c := index_type_constructor cn sl witt_trunc_lift (K := A 4 (F^[4] R)) (W := A 5 (F^[4] R)) (L := A 10 (F^[4] R)) h
    (fun i j => (a1 i j).trans (by exact_mod_cast (gl_scaling_invariance.ad s.1 (j := 0) le_rfl (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements s.1 (by decide))).trans (A_9i_le_iterated_F g (i := 0) (k := 4) R)))
    (s.2.1.1.trans (r 4)) bs
    ((red D _ (iterate_preserves_domain g s 1)).2.2 _ (mul_pos three_pos (pow_pos h.1 2))
      ((gl_scaling_invariance.filter_mul_step s.1 (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements s.1 (by decide)) (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates s.1 d1 (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements s.1 (by decide)))).trans (A_9i_le_iterated_F g (i := 0) (k := 1) R)))
    (uniform_property_wrapper.at eqv_scaling g s 0 2) (uniform_property_wrapper.at co g s 0 2) (uniform_property_wrapper.at cm g s 3 4) (J.iterated_ack5_le_ack6 g (a := 2) (by decide) R) (a_le_t_minus_invR_times_J_with_Q 0)
    ((gl_scaling_invariance.nat_poly_bound_growth_bound_predicates etale_lifting (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates etale_lifting (gl_scaling_invariance.ad etale_lifting (gl_scaling_invariance.filter_mul_step etale_lifting (j := 0) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements etale_lifting (by decide)) le_rfl) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements etale_lifting (by decide))) (shift_two _)) (shift_two _)).trans
      (A_9i_le_iterated_F g (i := 2) (k := 3) R))
    (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (gl_scaling_invariance.filter_mul_step B (block_matrix_assembly _) (gl_scaling_invariance.ad B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (j := 0) le_rfl (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide))))) (block_matrix_assembly _))
    (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B le_rfl (gl_scaling_invariance.ad B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (nat_abs_le_sup.trans (r 4))) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)))) (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) (a_le_t_minus_invR_times_J_with_Q _))
    (gl_scaling_invariance.ad B (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B le_rfl (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)))) (a_le_t_minus_invR_times_J_with_Q _)))
      (gl_scaling_invariance.up le_rfl)) m
  have u : ((A 10 (F^[4] R) : ℕ) : ℝ) ^ 2 ≤ b := by
    exact_mod_cast ((gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B le_rfl (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide : 2 ≤ _))).trans (A_9i_le_iterated_F g (i := 4) (k := 6) R)).trans (iterate_bound_by_threshold g l)
  obtain ⟨_, _, tuple_x, -⟩ := (cn D).2.2.2.2
  have g_at_base := (tuple_x y m).1
  have g1 := (tuple_x _ (h.2.1.2 y m)).1
  have v : ‖(S.C D).θ 3 (transpose_2 α y)‖ ≤ A 10 (F^[4] R) * ‖(S.C D).θ 3 y‖ * ‖D.twisted_determinant (le_pow_base_bound α) y‖ ^ k :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      have := c i
      rwa [transfer_data_structure_lie_adjugation_intertwining.Q.e_is_idempotent, norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (nonvanishing_and_multiplicativity cn h m).1) k)] at this
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) v 2) (pow_pos g1 k).le).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right u (by positivity)))
  rw [← to_onnf_abbrev cn h m]
  change _ * inner_product_of_Z_up D (transpose_2 α y) ^ k = _
  ring

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.matrix_integer_inverse_norm_bounds
