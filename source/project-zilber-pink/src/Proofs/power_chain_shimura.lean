import Proofs.shimura_motivic_growth_conditions
import Proofs.theta_function_bounds
import Proofs.inverse_branch_analyticity
import Proofs.bounded_function_subalgebra
import Proofs.approximation_covering
import Proofs.homogeneous_poly_inequalities

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.approximation_and_span_properties
open Matrix Complex almost_complex_lattice_automorphic automorphic_transfer_framework Filter
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up integer_cast_bound_at_level)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (vector_x symplectic_family_condition)

theorem rational_num_bound {ε J F A T G g C : ℝ} {j k : ℕ} (ring_int_embedding : j ≠ 0) (ε0 : 0 < ε) (eisenstein_lambert_series : 0 ≤ J) (g_at_base : 0 ≤ g) (germ_at_zero : 0 ≤ G) (h1 : ε * J ^ j ≤ F)
    (h2 : F ^ k ≤ A * T ^ j) (h3 : 1 ≤ G * (g * J ^ 2)) (h4 : 1 + G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 ≤ C) : 1 ≤ C * (T ^ 2 * g ^ k) := by
  have a := pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) h1 k).trans h2) 2
  have c : 1 ≤ G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 * (T ^ 2 * g ^ k) ^ j := by
    rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    calc (ε ^ k) ^ 2 ≤ (ε ^ k) ^ 2 * (G * (g * J ^ 2)) ^ (j * k) := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h3)
      _ = (G * g) ^ (j * k) * ((ε * J ^ j) ^ k) ^ 2 := by ring
      _ ≤ (G * g) ^ (j * k) * (A * T ^ j) ^ 2 := mul_le_mul_of_nonneg_left a (by positivity)
      _ = _ := by ring
  have triangular_action_conditions : 0 ≤ T ^ 2 * g ^ k := by positivity
  have K0 : 0 ≤ G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 := by positivity
  rcases le_total 1 (T ^ 2 * g ^ k) with n | n
  · exact one_le_mul_of_one_le_of_one_le (by linarith) n
  · exact c.trans (mul_le_mul (by linarith) (pow_le_of_le_one triangular_action_conditions n ring_int_embedding) (pow_nonneg triangular_action_conditions j) (by linarith))

theorem main_result (x : full_theorem_hypotheses) (matrix_map_subtype : matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.covering_condition_graded_module_integrality) {D : data_bundle_almost_complex_lattice_automorphic} {M k b r : ℕ} {θ : vec_2 D.n ℝ → Fin r → ℂ} (M0 : 0 < M) (ad_J_is_idempotent_cubed : 3 ∣ M) (bound_iterated : 1 ≤ b)
    (h : galois_descent_framework.cartan_matrix_condition M k θ) : direct_sum_decomposition.poly_degree_bound_structure D θ (D.tag_of M) 1 k b 1 := by
  obtain ⟨⟨𝒯, mul_e2_eq_self, one⟩, kappa_injective, theta_specialization, -, full⟩ := h
  have property_N : ∀ γ ∈ D.tag_of M, almost_complex_lattice_automorphic.preserves_structure D.L D.y₀ γ := fun γ u => (((x.lv D M).1 γ).1 u).1
  have ta : ∀ γ ∈ D.tag_of M, ∀ y ∈ D.X, θ (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k • θ y := fun γ u y v => funext fun i => (theta_specialization i).2 γ u y v
  obtain ⟨C₀, c, to_onnf_abbrev, -⟩ := (x.cone D).2.2.2.2
  refine ⟨⟨one_pos, kappa_injective, (one_mem (symplectic_family_condition D)).1, fun i => (mul_e2_eq_self.jet_implies i).1⟩, fun δ u => ⟨property_N δ u, fun y v => ⟨_, ta δ u y v, by simp⟩⟩, ?_,
    fun y₁ u => ?_⟩
  · obtain ⟨𝒞, proper_subgroup_existence, block_to_move_alt, H⟩ := matrix_map_subtype D M M0 ad_J_is_idempotent_cubed
    obtain ⟨C, hC⟩ := ((eventually_all_finite (l := atTop) (p := fun (a : D.cone_data_approximation_admissibility) (C : ℝ) => ∀ y ∈ a.set,
      1 ≤ C * (‖θ y‖ ^ 2 * inner_product_of_Z_up D y ^ k)) proper_subgroup_existence).2 fun a u => by
      obtain ⟨j, f, ring_int_embedding, d_dx2, ε, ε0, l⟩ := H a u
      obtain ⟨P, p, e⟩ := full j (f ^ k) ⟨(symplectic_family_condition D).pow_mem d_dx2.1 k, fun γ g y v => by
        rw [Pi.pow_apply, d_dx2.2 γ g y v, mul_pow, ← pow_mul, mul_comm j, Pi.pow_apply]⟩
      obtain ⟨A, -, hA⟩ := transfer_structure_congruence.homogeneous_polynomial_vanishing_and_lattice_decomposition.property_C_monotone p
      obtain ⟨R, hR⟩ := a.annihilator_is_zero.1.isBounded.exists_norm_le
      filter_upwards [eventually_ge_atTop (1 + (|C₀| * (1 + R) ^ c) ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2)] with C hC
      rintro y ⟨t, t0, z, m, tr⟩
      have hz := a.annihilator_is_zero.2 m
      have height_zero_real := (norm_nonneg z).trans (hR z m)
      have i : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
      exact rational_num_bound ring_int_embedding.ne' ε0 (norm_nonneg _) (to_onnf_abbrev y tr.1).1.le (by positivity) (l z m _ y i tr)
        (((norm_pow _ _).symm.trans (congrArg norm (e y tr.1))).trans_le (hA _)) ((to_onnf_abbrev z hz).2.2.2.1.trans (mul_le_mul (mul_le_mul
          (le_abs_self _) (pow_le_pow_left₀ (by positivity) (by linarith [hR z m]) c) (by positivity) (abs_nonneg _))
          (matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.low x.aut a x.cone i hz tr) (to_onnf_abbrev z hz).1.le (by positivity))) hC).exists
    refine ⟨C, fun y v => ?_⟩
    obtain ⟨γ, g, a, u, m⟩ := block_to_move_alt y v
    have := hC a u _ m
    rw [ta γ g y v, norm_smul, norm_pow] at this
    rw [← (vector_x x.cone (property_N γ g) v).2.2, Pi.one_apply, norm_one]
    exact this.trans_eq (by ring)
  · obtain ⟨T, t, n⟩ := mul_e2_eq_self.model.Z_F_family y₁ u
    obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.1 (one T t)
    refine ⟨1, bound_iterated, MvPolynomial.X i₀, MvPolynomial.isHomogeneous_X _ _, by simpa using n, fun m => ?_⟩
    choose C hC using fun i => good_tuple_structure_polynomial_representation_and_determinant_solvers.main_structure_graded_algebra_evaluation_complex.construct_lattice_data x.lv x.domain_topo (good_tuple_structure_polynomial_representation_and_determinant_solvers.rational_num_bound x.lv x.cone x.congruence_lift_step) M0 mul_e2_eq_self t (h := (θ · i) ^ m)
      ((good_tuple_structure_polynomial_representation_and_determinant_solvers.growth_subalgebra D.X ℂ).pow_mem (mul_e2_eq_self.jet_implies i).2 m) (w := k * (1 + m)) (f := fun y => θ y i₀ * θ y i ^ m)
      (fun γ g y v => by simp only [ta γ g y v, Pi.smul_apply, smul_eq_mul]; ring) fun _ => by simp
    refine ⟨∑ i, |C i|, fun y v => ?_⟩
    have : Nonempty (Fin r) := ⟨i₀⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖θ y i‖
    have := hC i y v
    rw [norm_mul, norm_pow] at this
    rw [MvPolynomial.eval_X, ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi).antisymm (norm_le_pi_norm _ i), Pi.one_apply, norm_one]
    exact le_of_eq_of_le (by ring) (this.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))))
end diophantine_approximation_bounds_7.approximation_and_span_properties
