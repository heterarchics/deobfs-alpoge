import Proofs.dual_lattice_height_bounds
import Proofs.matrix_quadratic_form_bound
import Proofs.field_degree_discriminant_bound
import Proofs.number_field_bracketing
import Proofs.local_trivialization_compatibility
import Proofs.discriminant_error_bound

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
open galois_stabilizer_arithmetic kz_exponential_property ring_automorphism_lifting.K vanishing_ideal_cone_geometry sigma_decomposition_and_lattice lattice_reindexing_linear_maps lattice_reindexing_linear_maps.galois_lattice_torsion NumberField Module Height discriminant_bound_number_field matrix_quadratic_forms

namespace dual_bound_inequality

theorem dual_bound_inequality_2 {G ε h D x w c c' d : ℝ} (hd : 1 ≤ d) (hG : 0 ≤ G) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hw : 0 ≤ w) (hc : 0 ≤ c) (hcc : c ≤ c') (h₁ : 2 * h ≤ (G + ε) * D + c) (h₂ : D / d ≤ x + w) :
    2 * h / d ≤ (G + ε) * x + ((G + 1) * w + c') := by
  have e₁ : 2 * h / d ≤ (G + ε) * (D / d) + c / d := by
    rw [mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right h₁ (by linarith)
  have e₂ : (G + ε) * (D / d) ≤ (G + ε) * (x + w) := mul_le_mul_of_nonneg_left h₂ (by linarith)
  have e₃ : c / d ≤ c := div_le_self hc hd
  have e₄ : (G + ε) * w ≤ (G + 1) * w := mul_le_mul_of_nonneg_right (by linarith) hw
  rw [mul_add] at e₂
  linarith

theorem matrix_bound_monotone_dual_bound_inequality {g R : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} {H H' : ℝ} (h : height_bound_property_dual_space_heights W R H) (le : H ≤ H') :
    height_bound_property_dual_space_heights W R H' := fun L _ _ i y hy => (h L i y hy).trans le

end dual_bound_inequality

open dual_bound_inequality in
theorem dual_main_result_dual_space_heights_5 : dual_bound_inequality := by
  intro h_intro_var_15 h_degree_bound_20 hAlg h_fast_growing h_covariance h_intro_var_42 M₁ R C hC hθ hR n K _ A
  let B : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  let e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ := (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ).toRingHom
  letI := e.toAlgebra
  obtain ⟨ε, hε⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
  obtain ⟨M, _, X, π, sc_iterate_predicate⟩ := number_field_bracketing_existence (g := A.dim) (pair_to_fin2 B) hε rfl
  obtain ⟨W, φ, l, z, lift, eval_succ_poly⟩ := h_degree_bound_20 K M (pair_to_fin2 B) e ε A.dim X π sc_iterate_predicate
  obtain ⟨m, u, m0, teichm_ller_lift, ker⟩ := h_fast_growing K M A ε A.dim X π sc_iterate_predicate
  obtain ⟨c, θ, half_dim_intersection, -⟩ := z.C_measure_equals
  obtain ⟨T, hT⟩ := h_covariance A.dim l X.Ω W π.ker φ u.ker X.half_dim_intersection.sg z.sg z.iso z.surjective_cover eval_succ_poly
    (fun w hw => teichm_ller_lift.low w hw) ker
  have theta_conditions : is_admissible_theta W := hAlg _ W c ε θ half_dim_intersection
  refine ⟨e.toAlgebra, X.Ω, m, u, W, T, m0, hAlg _ X.Ω X.c ε X.θ X.half_dim_intersection, theta_conditions, teichm_ller_lift, hT, fun S good => ?_⟩
  obtain ⟨mv_poly_ring_weighted_homogeneity_frobenius_approximation, z_sub_x_ne_zero, log_height_division_bound⟩ := hR A.dim n
  have dim_stabilizer_eq : galois_stabilizer_spec.dim B = A.dim := rfl
  obtain ⟨L, _, y, rfl, deg, le, galois_fixes_torsion_at_high_level_galois_lattice_torsion⟩ := number_field_extension_with_bounded_degree_number_field_discriminant_bounds_3 (A := B)
    (n := A.dim + R A.dim n + finrank ℚ K) (S := S) (Nat.le_add_left _ _) (by omega) mv_poly_ring_weighted_homogeneity_frobenius_approximation.ne' (by omega) z_sub_x_ne_zero
    (fun w hw γ ⟨F, h⟩ k Q nd => good w hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
      ⟨F.p, F.prime, F.e, F.above, fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ k Q
        fun c => nd ((Int.cast_natCast (R := 𝓞 K) k).symm ▸ c :)) z (by omega) one_ne_zero (by omega)
    fun γ a b => lift γ ⟨b, a⟩
  obtain ⟨v, boolean_component_weight, -⟩ := y.exists_same_logheight_preimage mv_poly_ring_weighted_homogeneity_frobenius_approximation.ne'
  have h₁ := (hθ (8 * A.dim) n).2 (R A.dim n) mv_poly_ring_weighted_homogeneity_frobenius_approximation log_height_division_bound y.Ω y.symm_implies _ y.i v boolean_component_weight
  have h₂ := discr_bound_field_extension K L _ S le deg galois_fixes_torsion_at_high_level_galois_lattice_torsion
  have kernel_nonzero : theta_series_zero_linear_term (R A.dim n) y.Ω ≠ 0 := fun h0 =>
    (h_intro_var_15 (8 * A.dim) (R A.dim n) mv_poly_ring_weighted_homogeneity_frobenius_approximation y.Ω (even_iff_two_dvd.2 (dvd_trans (by norm_num) z_sub_x_ne_zero)) theta_conditions).1 0 h0
  refine matrix_bound_monotone_dual_bound_inequality (h_intro_var_42 _ _ y.Ω _ y.i v kernel_nonzero boolean_component_weight) ?_
  have hd : (1 : ℝ) ≤ finrank ℚ L := Nat.one_le_cast.2 finrank_pos
  have index_membership := hC (show 8 * A.dim + n + R A.dim n + finrank ℚ L ≤
    8 * A.dim + n + R A.dim n + degree_bound_explicit (A.dim + R A.dim n + finrank ℚ K) by omega)
  have e₈ : ((8 * A.dim : ℕ) : ℝ) / 2 = 4 * A.dim := by push_cast; ring
  simp only [e₈] at h₁
  have key := dual_bound_inequality_2 hd (by positivity) (by positivity)
    (div_le_self zero_le_one (le_add_of_nonneg_left n.cast_nonneg)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_le.2 index_membership) h₁ h₂
  exact key.trans_eq (by simp only [dual_bound_expression]; push_cast; ring)

end bounded_height_framework.gaussian_theta_transformations.Dual
