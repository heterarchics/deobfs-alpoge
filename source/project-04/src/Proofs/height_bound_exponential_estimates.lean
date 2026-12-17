import Proofs.tower_height_bounds_2
import Proofs.weierstrass_torsion_bound
import Proofs.lattice_height_bound

namespace bounded_height_framework.prime_sum_bounded_measurable.height_bound_tower_estimates

open valuation_height_bounds_4 elliptic_torsion_conjecture elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.F Module

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K} [W.IsElliptic] {N : ℕ}

theorem height_bound_polynomial_exponent (hW : cm_by_integer_multiplication W) (hst : has_galois_stable_order W N) {l : AlgebraicClosure K} (h_witness_6 : isomorphic_over_algebraic_closure W l) :
    N ≤ height_bound_formula_weierstrass_period_bounds (finrank ℚ K) (abs_log_height l) N ^ 90 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  obtain ⟨ι, Λ, division_alg_witness, K1, _, _, division_algebra_bound, l1, r, l_ne_one, hg, moller_column_decomposition⟩ := division_algebra_existence_main3 K W N l h_witness_6 hst hN
  have h_weighted_sum_eq : abs_log_height l1 = abs_log_height l := by rw [← field_embedding_preservation_weierstrass_period_bounds K1 ℂ division_algebra_bound l1, l_ne_one, field_embedding_preservation_weierstrass_period_bounds _ ℂ ι l]
  have hnn : 0 ≤ abs_log_height l := division_algebra_main_chain.nonneg_division_algebra_main_chain l
  have hdR : (1 : ℝ) ≤ (finrank ℚ K : ℝ) := Nat.one_le_cast.2 finrank_pos
  have finrank_bound : (finrank ℚ K1 : ℝ) ≤ 36 * (finrank ℚ K : ℝ) := by exact_mod_cast moller_column_decomposition
  have log_bound_3 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have h_log_mul_split : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have reduction_coordinate_height_dichotomy := division_algebra_main_chain.one_lt_log_six
  have hH : 26 ≤ 3 * abs_log_height l + 26 * Real.log (6 * (N : ℝ)) := by linarith
  have hceil : 36000 * (finrank ℚ K : ℝ) * (3 * abs_log_height l + 26 * Real.log (6 * (N : ℝ))) ≤
      (height_bound_formula_weierstrass_period_bounds (finrank ℚ K) (abs_log_height l) N : ℝ) := Nat.le_ceil _
  have height_bound_with_discriminant_height_and_lattice_definitions : height_log_bound_weierstrass_period_bounds l1 Λ.N = 3 * abs_log_height l + 26 * Real.log (6 * (N : ℝ)) := by rw [height_log_bound_weierstrass_period_bounds, h_weighted_sum_eq, division_alg_witness]
  have h_lower_bound_l : (46000 : ℝ) ≤ (height_bound_formula_weierstrass_period_bounds (finrank ℚ K) (abs_log_height l) N : ℝ) := by nlinarith
  have h_approx_bound_12 := division_polynomial_height_bound (ι l) Λ K1 division_algebra_bound l1 r l_ne_one hg
  obtain ⟨_, fatou_component⟩ := h_witness_6
  refine division_alg_witness.ge.trans (lattice_bound_prop_with_degree_proved (ι l) Λ _ K1 division_algebra_bound l1 r l_ne_one hg ?_ ?_ (by exact_mod_cast h_lower_bound_l)
    (lattice_multiplier_is_integer hW fatou_component ι Λ.L1 Λ.def_legendre_transform)).2
  · rw [division_alg_witness, h_weighted_sum_eq] at h_approx_bound_12
    linarith
  · rw [height_bound_with_discriminant_height_and_lattice_definitions]
    nlinarith

theorem height_bound_exponential (hW : cm_by_integer_multiplication W) (hst : has_galois_stable_order W N) :
    (N : ℝ) ≤ 10 ^ 1800 * ((finrank ℚ K : ℝ) * (1 + abs_log_height W.j)) ^ (180 : ℝ) := by
  obtain ⟨l, h_witness_6⟩ := height_field_extension.elliptic_curve_j_invariant_in_algebraic_closure W
  exact height_field_extension.arithmetic_ineq_w_plus_k_plus_g _ _ _ _ finrank_pos (division_algebra_main_chain.nonneg_division_algebra_main_chain _) (j_invariant_height_bound_public K W l h_witness_6)
    (height_bound_polynomial_exponent hW hst h_witness_6)

theorem analytic_bound_n_le_c {n c κ k X d h : ℝ} (hn : 1 ≤ n) (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hk : 2 ≤ k)
    (hX : 1 ≤ X) (moller_character_formula : 0 ≤ d) (hd : d ≤ k) (hh : 0 ≤ h) (neg_low_s : n ≤ X ∨ h ≤ X * Real.log (6 * n))
    (hE : n ≤ c * (d * (1 + h)) ^ κ) : n ≤ 6 * c ^ 2 * (2 * κ * (X * k ^ 2)) ^ (2 * κ) := by
  rcases neg_low_s with h1 | h2
  · have morphism_evaluation_at_points : X ≤ 2 * κ * (X * k ^ 2) :=
      (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
    have hZ2 := Real.self_le_rpow_of_one_le (hX.trans morphism_evaluation_at_points) (by linarith : (1 : ℝ) ≤ 2 * κ)
    exact ((h1.trans morphism_evaluation_at_points).trans hZ2).trans (le_mul_of_one_le_left (by linarith) (by nlinarith))
  · exact dimension_and_height_bounds.dimension_bound_from_covering n c κ k X d h hn hc hκ hk hX moller_character_formula hd hh h2 hE

theorem height_bound_via_analytic_inequality {A : ℝ} {B : ℕ} (hA : 1 ≤ A) (hU : height_bound_hypothesis_elliptic_torsion_conjecture (6 * finrank ℚ K) A B)
    (hW : cm_by_integer_multiplication W) (hst : has_galois_stable_order W N) :
    (N : ℝ) ≤ 6 * (10 ^ 1800) ^ 2 * (2 * 180 * (explicit_torsion_bound A B (finrank ℚ K) : ℝ) ^ (large_exponent_constant + 2)) ^ (2 * 180 : ℝ) := by
  have hk : (1024 : ℝ) ≤ (explicit_torsion_bound A B (finrank ℚ K) : ℝ) := by exact_mod_cast explicit_bound_at_least_1024 hA B finrank_pos
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.cast_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)) _)
  rw [pow_add]
  exact analytic_bound_n_le_c (Nat.one_le_cast.2 hN) (one_le_pow₀ (by norm_num)) (by norm_num) (by linarith)
    (one_le_pow₀ (by linarith)) (Nat.cast_nonneg _) (dimension_and_height_bounds.dim_le_sin_product_half_width hA B _) (division_algebra_main_chain.nonneg_division_algebra_main_chain _)
    ((residue_map_valuation_subring.elliptic_torsion_bound_unconditional A B hA K hU W N hst).imp_left fun h => (Nat.cast_le.2 h).trans_eq (Nat.cast_pow _ _))
    (height_bound_exponential hW hst)

end bounded_height_framework.prime_sum_bounded_measurable.height_bound_tower_estimates
