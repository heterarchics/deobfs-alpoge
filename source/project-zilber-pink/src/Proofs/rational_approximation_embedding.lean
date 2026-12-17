import Proofs.galois_span_factorization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
open Matrix Complex Filter Topology Metric almost_complex_lattice_automorphic.L
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up)
open almost_complex_lattice_automorphic.H
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem measure_polynomial_expansion {c : D.cone_data_approximation_admissibility} (h : growth_data_exponential_sum_lattice_energy c) {ε : ℝ} (ε0 : 0 < ε) : ∃ (α : sq_matrix D.n ℚ) (B : ℝ), D.matroid_isomorphism D α ∧
    ∀ y ∈ c.set, ‖map_submodule_by_linear D α y‖ ≤ B + ε * ‖y‖ := by
  obtain ⟨π, p1, -, two_pow_le_ack_three, pow_four_le_two_pow⟩ := h
  obtain ⟨B, hB⟩ := c.extract_witness_from_existential_bounded_field_degree_framework
  obtain ⟨s, s0, s1⟩ := exists_rat_btwn (lt_min ε0 one_pos)
  have s2 : 0 < s := by exact_mod_cast s0
  have iso := pow_four_le_two_pow s⁻¹ (inv_pos.2 s2)
  have k : (∑ a : Fin 5, s⁻¹ ^ (2 - (a.val : ℤ)) • π a) * π 4 = (s * s) • π 4 := by
    rw [Finset.sum_mul, Finset.sum_eq_single 4 (fun b _ hb => by rw [smul_mul_assoc, two_pow_le_ack_three, if_neg hb, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), smul_mul_assoc, two_pow_le_ack_three, if_pos rfl,
      show (2 - ((4 : Fin 5).val : ℤ)) = -2 from rfl, _root_.inv_zpow', neg_neg, _root_.zpow_two]
  generalize (∑ a : Fin 5, s⁻¹ ^ (2 - (a.val : ℤ)) • π a) = α at iso k
  have matrix_right_inverse : ∀ j, map_to_real_x α *ᵥ (fun i => (c.N j i : ℝ)) = (s * s : ℝ) • fun i => (c.N j i : ℝ) := fun j => by
    have e : (fun i => (c.N j i : ℝ)) = int_to_rat_coe (cast_vec_int_to_rat (c.N j)) := funext fun i => (Rat.cast_intCast _).symm
    have e2 : α *ᵥ cast_vec_int_to_rat (c.N j) = (s * s) • cast_vec_int_to_rat (c.N j) := by
      rw [← p1 j, mulVec_mulVec, k, smul_mulVec]
    rw [e, coe_matrix_vecMul_commute, e2]
    exact funext fun i => by simp [int_to_rat_coe]
  obtain ⟨T, hT⟩ : ∃ T : vec_2 D.n ℝ →L[ℝ] vec_2 D.n ℝ, ∀ v, T v = map_to_real_x α *ᵥ v := ⟨LinearMap.toContinuousLinearMap (map_to_real_x α).mulVecLin, fun _ => rfl⟩
  refine ⟨α, ‖T‖ * B + ε * B, iso, fun y ⟨t, t0, x, hx, ht⟩ => ?_⟩
  have b := hB t t0 x hx y ht
  have matrix_left_inverse : T (∑ j, (t j / 2) • fun i => (c.N j i : ℝ)) = (s * s : ℝ) • ∑ j, (t j / 2) • fun i => (c.N j i : ℝ) := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hT, matrix_right_inverse, smul_comm]
  generalize (∑ j, (t j / 2) • fun i => (c.N j i : ℝ)) = S at b matrix_left_inverse
  have e1 : map_submodule_by_linear D α y = T (y + S) - (s * s : ℝ) • S := by rw [map_add, matrix_left_inverse, add_sub_cancel_right, hT]; rfl
  have e2 : ‖S‖ ≤ B + ‖y‖ := by
    have := norm_sub_le (y + S) y
    rw [add_sub_cancel_left] at this
    linarith
  have g_inverse_lipschitz : (s * s : ℝ) ≤ ε := (mul_le_of_le_one_left s0.le (lt_min_iff.1 s1).2.le).trans (lt_min_iff.1 s1).1.le
  have eventually_property_c_at_top := mul_le_mul g_inverse_lipschitz e2 (norm_nonneg _) ε0.le
  have bounded_height_and_index_main_implication := norm_sub_le (T (y + S)) ((s * s : ℝ) • S)
  rw [norm_smul, Real.norm_of_nonneg (mul_self_nonneg _)] at bounded_height_and_index_main_implication
  rw [e1]
  linarith [T.le_opNorm_of_le b]
theorem linear_action_on_integer_vector_matches_real_embedding (γ : gl_int D.n) : map_to_real_x (int_vec_to_rat γ) = gl_int_to_matrix_R ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem of_scalar_gamma (α : sq_matrix D.n ℚ) (γ : gl_int D.n) (y : vec_2 D.n ℝ) : map_submodule_by_linear D (α * int_vec_to_rat γ) y = map_submodule_by_linear D α (multiplicative_action_instance γ y) := by
  show map_to_real_x (α * int_vec_to_rat γ) *ᵥ y = map_to_real_x α *ᵥ gl_int_to_matrix_R ℝ γ *ᵥ y
  rw [rat_det_mul, linear_action_on_integer_vector_matches_real_embedding, mulVec_mulVec]
theorem integrality_preserved_under_embedding {q : ℕ} {α : sq_matrix D.n ℚ} (h : character_span_and_polynomial_separation D q α) {γ : gl_int D.n} (g : preserves_structure D.L D.y₀ γ) : character_span_and_polynomial_separation D q (α * int_vec_to_rat γ) := by
  refine ⟨⟨(rank_mul_eq_left_of_isUnit_det _ α (isUnit_det_of_right_inverse (gl_int_to_matrix_R_inv (R := ℚ) γ).1)).trans h.1.1, rfl,
    parabolic_automorphism_structure.mul h.1.2.2.1 (ad_int_equivariance g), fun y hy => ?_⟩, fun i j => ?_⟩
  · show map_submodule_by_linear D (α * int_vec_to_rat γ) y ∈ D.X
    rw [of_scalar_gamma]
    exact h.1.2.2.2 _ (group_action_analytic_solution.polynomial_data_structure.group_action_preserves_subset g hy)
  rw [mul_apply]
  refine Finset.sum_induction _ (fun x : ℚ => x.den ∣ q) (fun a b ha hb => (Rat.add_den_dvd_lcm a b).trans (Nat.lcm_dvd ha hb))
    (one_dvd q) fun k _ => (Rat.mul_den_dvd _ _).trans ?_
  rw [show (int_vec_to_rat γ k j).den = 1 from Rat.den_intCast _, mul_one]
  exact h.2 i k

end almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
