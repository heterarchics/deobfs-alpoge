import Mathlib
import Proofs.elliptic_lattice_period
import Proofs.quadratic_period_zeta
import Proofs.bounded_log_height_2
import Proofs.weierstrass_curve_injectivity
import Proofs.discriminant_cusp_form
import Proofs.sl2_matrix_divisibility
import Proofs.elliptic_torsion_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.G.elliptic_curve_lattice_period

open WeierstrassCurve.Affine elliptic_torsion_conjecture.weierstrass_period_bounds.U

noncomputable section

theorem elliptic_curve_existence_result (τ : ℂ) (hτ : τ ∈ upper_half_plane_abc_analytic_foundation) (l : ℂ) (h_last_bound_2 : l ≠ 0) (l_ne_one : l ≠ 1)
    (hjl : (elliptic_torsion_conjecture.augmented_label l).c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label l).Δ = upper_half_part τ) :
    ∃ (s : ℂ) (hs : s ≠ 0), elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial (scaled_period_pair_elliptic_curve_lattice_period (finite_index_full_lattice τ hτ) s hs) (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l := by
  obtain ⟨h_zero_smul, -, u_modular_property⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.u_modular_parametrization_property_theorem l h_last_bound_2 l_ne_one
  obtain ⟨hJ1, hJ2, modular_estimates⟩ := abc_analytic_foundation.J.j_invariant_lattice_correspondence_result_hecke_relation_j_invariant.2.1
  have h_j_invariant_eq : abc_analytic_foundation.P.j_invariant_from_period_pair (finite_index_full_lattice τ hτ) = abc_analytic_foundation.P.j_invariant_from_period_pair h_zero_smul := by
    rw [hJ2 h_zero_smul l u_modular_property, hjl, hJ1 (finite_index_full_lattice τ hτ) (by show 0 < (τ / 1).im; simpa using (show 0 < τ.im from hτ))]
    show upper_half_part (τ / 1) = upper_half_part τ
    rw [div_one]
  obtain ⟨s, hs, hsL⟩ := modular_estimates _ _ h_j_invariant_eq
  refine ⟨s, hs, ?_⟩
  have lattice_eq : (scaled_period_pair_elliptic_curve_lattice_period (finite_index_full_lattice τ hτ) s hs).lattice = h_zero_smul.lattice := by
    ext z
    rw [scaled_lattice_membership_elliptic_curve_lattice_period]
    constructor
    · intro h
      have : z ∈ (h_zero_smul.lattice : Set ℂ) := by
        rw [hsL]
        exact ⟨s⁻¹ * z, h, mul_inv_cancel_left₀ hs z⟩
      exact this
    · intro h
      have h' : z ∈ (h_zero_smul.lattice : Set ℂ) := h
      rw [hsL] at h'
      obtain ⟨y, hy, rfl⟩ := h'
      show s⁻¹ * (s * y) ∈ (finite_index_full_lattice τ hτ).lattice
      rwa [inv_mul_cancel_left₀ hs]
  obtain ⟨e2, phi_preserves_sum_condition⟩ := g_eq_of_range_eq _ h_zero_smul lattice_eq
  unfold elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial
  rw [e2, phi_preserves_sum_condition]
  exact u_modular_property

theorem diophantine_log_bound (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B)
    (ackermann_13 : IntermediateField ℚ ℂ) (hF0 : FiniteDimensional ℚ ackermann_13) (h_intro_68 : ℂ) (b c : ℤ) (g_nonzero_tau : h_intro_68 ∈ upper_half_plane_abc_analytic_foundation)
    (hq : h_intro_68 ^ 2 + (b : ℂ) * h_intro_68 + (c : ℂ) = 0) (hj0 : upper_half_part h_intro_68 ∈ ackermann_13) (r : ℂ) (h_r_in_domain : r ∈ ackermann_13)
    (norm_inv_two_real_le_one : r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) :
    ∃ d1 N : ℕ, d1 ≤ 6 * Module.finrank ℚ ackermann_13 ∧ 1 ≤ N ∧ (N : ℤ) ≤ |b ^ 2 - 4 * c| ∧
      |b ^ 2 - 4 * c| ≤ 4 * (N : ℤ) ∧
      (N ≤ elliptic_torsion_conjecture.power_bound_property A B d1 ^ elliptic_torsion_conjecture.nat_index_eq ∨
        Real.log ‖upper_half_part h_intro_68‖ ≤ (d1 : ℝ) * ((elliptic_torsion_conjecture.power_bound_property A B d1 : ℝ) ^ elliptic_torsion_conjecture.nat_index_eq * Real.log (6 * N))) := by
  have h_mem_ackermann : h_intro_68 ∈ ackermann_13 := by
    have discriminant_eq : r ^ 2 = (b : ℂ) ^ 2 - 4 * c := by rw [norm_inv_two_real_le_one]; push_cast; ring
    have e : (2 * h_intro_68 + b - r) * (2 * h_intro_68 + b + r) = 0 := by linear_combination 4 * hq - discriminant_eq
    have h2 : ((2 : ℤ) : ℂ)⁻¹ ∈ ackermann_13 := inv_mem (intCast_mem ackermann_13 2)
    rcases mul_eq_zero.mp e with e | e
    · have e' : h_intro_68 = (r - b) * ((2 : ℤ) : ℂ)⁻¹ := by push_cast; linear_combination e / 2
      rw [e']
      exact mul_mem (sub_mem h_r_in_domain (intCast_mem ackermann_13 b)) h2
    · have e' : h_intro_68 = (-r - b) * ((2 : ℤ) : ℂ)⁻¹ := by push_cast; linear_combination e / 2
      rw [e']
      exact mul_mem (sub_mem (neg_mem h_r_in_domain) (intCast_mem ackermann_13 b)) h2
  obtain ⟨l, h_last_bound_2, l_ne_one, hjl, weighted_summable_submodule, term_iozzmy, h_invariant_field, spectrum_map_composition, h_last_component_38⟩ := j_invariant_field_extension_global ackermann_13 hF0 (upper_half_part h_intro_68) hj0
  obtain ⟨s, hs, shifted_poly_eq⟩ := elliptic_curve_existence_result h_intro_68 g_nonzero_tau l h_last_bound_2 l_ne_one hjl
  set L := scaled_period_pair_elliptic_curve_lattice_period (finite_index_full_lattice h_intro_68 g_nonzero_tau) s hs with hL
  set κ : ℤ := (3 - b) / 2 with kappa_def
  have hκ : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  have integral_valued_implies_bounded_denominator : ((1 : ℤ) : ℂ) * h_intro_68 ^ 2 + (b : ℂ) * h_intro_68 + (c : ℂ) = 0 := by
    push_cast
    linear_combination hq
  have hp1 : ∀ e : ℤ, e ∣ 1 → e ∣ b → e ∣ c → IsUnit e := fun e h _ _ => isUnit_of_dvd_one h
  obtain ⟨-, -, hlo, hhi⟩ := abc_analytic_foundation.J.j_extended_combined_conditions_holds.2.2.2.1 h_intro_68 1 b c κ g_nonzero_tau one_ne_zero integral_valued_implies_bounded_denominator hp1 hκ
  rw [abc_analytic_foundation.J.j_det_formula] at hlo hhi
  set β : ℂ := h_intro_68 + ((κ + b : ℤ) : ℂ) with hβ
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![κ + b, 1; -c, κ] with hg
  have h_det_pos_2 : g.det = κ * (κ + b) + 1 * c := by
    rw [hg, Matrix.det_fin_two_of]
    ring
  have h_two_le_expr : (2 : ℝ) ≤ ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := le_trans (le_max_left _ _) hlo
  have pow_g_plus_one_pos : 0 < g.det := by
    rw [h_det_pos_2]
    have : (0 : ℝ) < ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  have integer_primitive : abc_analytic_foundation.J.is_primitive_matrix g := fun d hd => isUnit_of_dvd_one (by simpa [hg] using hd 0 1)
  have hb1 : β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂ := by
    show (h_intro_68 + ((κ + b : ℤ) : ℂ)) * (s * 1) = ((κ + b : ℤ) : ℂ) * (s * 1) + ((1 : ℤ) : ℂ) * (s * h_intro_68)
    push_cast
    ring
  have hb2 : β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂ := by
    show (h_intro_68 + ((κ + b : ℤ) : ℂ)) * (s * h_intro_68) = ((-c : ℤ) : ℂ) * (s * 1) + (κ : ℂ) * (s * h_intro_68)
    push_cast
    linear_combination s * hq
  obtain ⟨w, hw⟩ := group_property_period_pair_lattice L β g integer_primitive pow_g_plus_one_pos hb1 hb2
  have h_beta_in_submodule : β ∈ weighted_summable_submodule := add_mem (term_iozzmy h_mem_ackermann) (intCast_mem weighted_summable_submodule _)
  have h_weighted_summable_4 : l ∈ weighted_summable_submodule := h_invariant_field
  have beta_ne_zero : β ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [hβ] at this
    simp only [Complex.add_im, Complex.intCast_im, add_zero, Complex.zero_im] at this
    exact absurd this (ne_of_gt (show 0 < h_intro_68.im from g_nonzero_tau))
  have h_lattice_closed_2 : ∀ z ∈ L.lattice, β * z ∈ L.lattice := fun z hz => (hw z).2 ⟨0, by simpa using hz⟩
  have h_beta_w_in_lattice : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  have hcyc := galois_lattice_scalar_compat_under_hG divisor_count_is_subpolynomial weighted_summable_submodule l β h_weighted_summable_4 h_beta_in_submodule beta_ne_zero L shifted_poly_eq h_lattice_closed_2 w hw
  set L' := scaled_period_pair_elliptic_curve_lattice_period L β⁻¹ (inv_ne_zero beta_ne_zero) with hL'
  have scaled_lattice_iff : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L.lattice := fun z => by rw [scaled_lattice_membership_elliptic_curve_lattice_period, inv_inv]
  have h_zero_locus_prop : elliptic_torsion_conjecture.weierstrass_period_bounds.U.point_subgroup_from_lattice L L' (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) (elliptic_torsion_conjecture.augmented_label l) = AddSubgroup.zmultiples (period_pair_point L l w) := by
    obtain ⟨height_sum_bound_root_of_unity_height, existence_of_differentiable_determinant_function, -⟩ := isomorphism_additive_surjective_kernel_lattice l L shifted_poly_eq
    apply le_antisymm
    · rw [elliptic_torsion_conjecture.weierstrass_period_bounds.U.point_subgroup_from_lattice, AddSubgroup.closure_le]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := (hw z).1 ((scaled_lattice_iff z).1 hz)
      have e : z = (k : ℂ) * w + (z - (k : ℂ) * w) := by ring
      show period_pair_point L l z ∈ AddSubgroup.zmultiples (period_pair_point L l w)
      rw [e, height_sum_bound_root_of_unity_height, map_int_scalar_mul l L shifted_poly_eq, (existence_of_differentiable_determinant_function _).2 hk, add_zero]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩
    · rw [AddSubgroup.zmultiples_le]
      apply AddSubgroup.subset_closure
      exact ⟨w, (scaled_lattice_iff w).2 h_beta_w_in_lattice, rfl⟩
  have omega_bound : L.ω₁ = (g 0 0 : ℂ) * L'.ω₁ + (g 0 1 : ℂ) * L'.ω₂ := by
    show L.ω₁ = (g 0 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 0 1 : ℂ) * (β⁻¹ * L.ω₂)
    rw [show (g 0 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 0 1 : ℂ) * (β⁻¹ * L.ω₂) = β⁻¹ * (β * L.ω₁) by
      rw [hb1]; ring, inv_mul_cancel_left₀ beta_ne_zero]
  have omega2_eq : L.ω₂ = (g 1 0 : ℂ) * L'.ω₁ + (g 1 1 : ℂ) * L'.ω₂ := by
    show L.ω₂ = (g 1 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 1 1 : ℂ) * (β⁻¹ * L.ω₂)
    rw [show (g 1 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 1 1 : ℂ) * (β⁻¹ * L.ω₂) = β⁻¹ * (β * L.ω₂) by
      rw [hb2]; ring, inv_mul_cancel_left₀ beta_ne_zero]
  have add_order_eq_n_2 := elliptic_torsion_conjecture.weierstrass_period_bounds.universe_satisfies_determinant_period_ratio l L L' g shifted_poly_eq omega_bound omega2_eq
  rw [h_zero_locus_prop] at add_order_eq_n_2
  have hao : addOrderOf (period_pair_point L l w) = g.det.natAbs := by
    rw [← add_order_eq_n_2]
    unfold elliptic_torsion_conjecture.to_fin_conversion
    rw [Nat.card_zmultiples]
  set N := g.det.natAbs with hN
  have hN1 : 1 ≤ N := Int.natAbs_pos.mpr pow_g_plus_one_pos.ne'
  have eval_det_eq_matrix_det : (N : ℤ) = g.det := Int.natAbs_of_nonneg pow_g_plus_one_pos.le
  set lF : weighted_summable_submodule := ⟨l, h_invariant_field⟩ with h_log_f
  have hst : elliptic_torsion_conjecture.has_galois_stable_order (elliptic_torsion_conjecture.augmented_label lF) N :=
    abc_analytic_foundation.G.deriv_ideal_of_power_series_namespace_K weighted_summable_submodule spectrum_map_composition lF h_last_bound_2 l_ne_one (period_pair_point L l w) N hN1 hao (fun σ hσ => hcyc σ hσ)
  have : NumberField weighted_summable_submodule := {}
  have hΔ : (elliptic_torsion_conjecture.augmented_label lF).Δ ≠ 0 := by
    intro h
    have e := congrArg (algebraMap weighted_summable_submodule ℂ) h
    rw [map_zero, ← WeierstrassCurve.map_Δ, abc_analytic_foundation.G.iterated_derivation_exponential.map_lattice_compat, (abc_analytic_foundation.G.iterated_derivation_exponential.j_invariant_c4_delta_formula _).2] at e
    have : l - 1 ≠ 0 := sub_ne_zero.2 l_ne_one
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h_last_bound_2)) (pow_ne_zero _ this) e
  have : (elliptic_torsion_conjecture.augmented_label lF).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have htop := elliptic_torsion_conjecture.height_bound_implication_chain.torsion_bound_dichotomy A B hA hU weighted_summable_submodule (elliptic_torsion_conjecture.augmented_label lF) N hst
  have h_proximity_bound : b ^ 2 - 4 * 1 * c = b ^ 2 - 4 * c := by ring
  rw [h_proximity_bound] at hlo hhi
  refine ⟨Module.finrank ℚ weighted_summable_submodule, N, h_last_component_38, hN1, ?_, ?_, ?_⟩
  · rw [eval_det_eq_matrix_det, h_det_pos_2]
    exact hhi
  · rw [eval_det_eq_matrix_det, h_det_pos_2]
    have h1 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) / 4 ≤ ((κ * (κ + b) + 1 * c : ℤ) : ℝ) :=
      le_trans (le_max_right _ _) hlo
    have h2 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤ 4 * ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := by linarith
    exact_mod_cast h2
  · rcases htop with h | h
    · exact Or.inl h
    · right
      have h_j_eq_c4 : (elliptic_torsion_conjecture.augmented_label lF).j = (elliptic_torsion_conjecture.augmented_label lF).c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label lF).Δ := by
        rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', inv_mul_eq_div]
      have j_eq_j_prime : (((elliptic_torsion_conjecture.augmented_label lF).j : weighted_summable_submodule) : ℂ) = upper_half_part h_intro_68 := by
        rw [h_j_eq_c4, ← hjl]
        exact (abc_analytic_foundation.G.iterated_derivation_exponential.j_invariant_ratio_ring_hom_commutes (algebraMap weighted_summable_submodule ℂ) lF).symm
      have hli := bounded_log_height_conjecture_holds weighted_summable_submodule spectrum_map_composition (elliptic_torsion_conjecture.augmented_label lF).j
      rw [j_eq_j_prime] at hli
      refine le_trans hli ?_
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem real_inequality_bound (X y C1 P Z C : ℝ) (hy : 0 < y) (h_x_eq_four_y_sq : X = 4 * y ^ 2) (hX1 : 1 ≤ X)
    (hP : 0 ≤ P) (h_poly_cond : 8 * P + C ≤ Z) (hC : C1 + 1 ≤ C) (spectrum_map_comp_4 : 1 ≤ C)
    (nonvanishing_log_representation : 2 * Real.pi * y - C1 ≤ 8 * P * X ^ ((1 : ℝ) / 4)) : X ≤ Z ^ 4 := by
  set t : ℝ := X ^ ((1 : ℝ) / 4) with ht
  have height_of_finite_family_nonneg : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have galois_descent_main_group_action_analytic_chart_data : t ^ 4 = X := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have height_of_pair_u_one : t ^ 2 = 2 * y := by
    have e : (t ^ 2 - 2 * y) * (t ^ 2 + 2 * y) = 0 := by
      linear_combination galois_descent_main_group_action_analytic_chart_data + h_x_eq_four_y_sq
    rcases mul_eq_zero.mp e with e | e
    · linarith
    · nlinarith [sq_nonneg t]
  have log_bound : Real.pi * t ^ 2 - C1 ≤ 8 * P * t := by
    rw [height_of_pair_u_one]
    linarith
  have t_le_z : t ≤ Z := by
    by_contra h
    push Not at h
    have flat_subproperty_from_valuation_separation : 1 ≤ t := by linarith
    have hpi := Real.pi_gt_three
    have e1 : t * Z < t * t := mul_lt_mul_of_pos_left h (by linarith)
    have e2 : (8 * P + C) * t ≤ Z * t := mul_le_mul_of_nonneg_right h_poly_cond height_of_finite_family_nonneg
    have phi_preserves_sum_condition : C ≤ C * t := le_mul_of_one_le_right (by linarith) flat_subproperty_from_valuation_separation
    have bounded_rational_projection_from_linear_map : t * t ≤ Real.pi * t ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.pi - 1) (sq_nonneg t)]
    linarith
  rw [← galois_descent_main_group_action_analytic_chart_data]
  exact pow_le_pow_left₀ height_of_finite_family_nonneg t_le_z 4

theorem quadratic_discriminant_bound_in_group_g : quadratic_discriminant_bound_cm_elliptic_curves_and_torsion_bounds := by
  obtain ⟨-, -, -, -, -, covering_property_fast_growing_bounds_algebraic, C1, left_kernel_of_one_minus_eps⟩ := abc_analytic_foundation.J.bad_event_condition_holds
  refine ⟨1 + 2 * |covering_property_fast_growing_bounds_algebraic| + |C1|, by positivity, ?_⟩
  intro A B hA hU ackermann_13 hF0 h_intro_68 b c g_nonzero_tau hq hj0 hsq
  obtain ⟨r, h_r_in_domain, norm_inv_two_real_le_one⟩ := hsq
  have moller_character_formula : 1 ≤ Module.finrank ℚ ackermann_13 := Module.finrank_pos
  have hKc : 1024 ≤ elliptic_torsion_conjecture.power_bound_property A B (6 * Module.finrank ℚ ackermann_13) := elliptic_torsion_conjecture.explicit_bound_at_least_1024 hA B (by omega)
  have h_one_le_k_2 : (1 : ℝ) ≤ (elliptic_torsion_conjecture.power_bound_property A B (6 * Module.finrank ℚ ackermann_13) : ℝ) ^ elliptic_torsion_conjecture.nat_index_eq :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ elliptic_torsion_conjecture.power_bound_property A B (6 * Module.finrank ℚ ackermann_13) by omega))
  set K' : ℝ := (elliptic_torsion_conjecture.power_bound_property A B (6 * Module.finrank ℚ ackermann_13) : ℝ) ^ elliptic_torsion_conjecture.nat_index_eq with hK'
  set d0 : ℝ := (Module.finrank ℚ ackermann_13 : ℝ) with one_le_d_2
  have h_one_le_d0 : (1 : ℝ) ≤ d0 := by rw [one_le_d_2]; exact_mod_cast moller_character_formula
  set C := 1 + 2 * |covering_property_fast_growing_bounds_algebraic| + |C1| with hC
  have spectrum_map_comp_4 : 1 + |C1| ≤ C := by linarith [abs_nonneg covering_property_fast_growing_bounds_algebraic]
  have h_cy_ne_zero : 1 + 2 * |covering_property_fast_growing_bounds_algebraic| ≤ C := by linarith [abs_nonneg C1]
  set Z : ℝ := 8 * (6 * d0) * K' + C with morphism_evaluation_at_points
  have hZC : C ≤ Z := by nlinarith
  have hy : 0 < h_intro_68.im := g_nonzero_tau
  have h_x_eq_four_y_sq : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) = 4 * h_intro_68.im ^ 2 := by
    have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re hq
    have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im hq
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
      Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
    have hb : (b : ℝ) = -2 * h_intro_68.re := by
      have e : ((b : ℝ) + 2 * h_intro_68.re) * h_intro_68.im = 0 := by linear_combination hasFDeriv_im_of_hasDerivAt
      rcases mul_eq_zero.mp e with e | e
      · linarith
      · exact absurd e hy.ne'
    have hD : ((b ^ 2 - 4 * c : ℤ) : ℝ) = -4 * h_intro_68.im ^ 2 := by
      push_cast
      rw [hb] at hasFDeriv_re_of_hasDerivAt ⊢
      linear_combination (-4) * hasFDeriv_re_of_hasDerivAt
    rw [Int.cast_abs, hD, abs_of_nonpos (by nlinarith)]
    ring
  set X : ℝ := ((|b ^ 2 - 4 * c| : ℤ) : ℝ) with hX
  by_cases hY : covering_property_fast_growing_bounds_algebraic ≤ h_intro_68.im
  · have nonvanishing_log_representation := (left_kernel_of_one_minus_eps h_intro_68 hY).2
    obtain ⟨d1, N, moller_column_decomposition, hN1, hNX, h_exp_decay_bound, p_j_eq_two_false⟩ :=
      diophantine_log_bound A B hA hU ackermann_13 hF0 h_intro_68 b c g_nonzero_tau hq hj0 r h_r_in_domain norm_inv_two_real_le_one
    have h_n_le_x : (N : ℝ) ≤ X := by rw [hX]; exact_mod_cast hNX
    have h_x_upper_bound_2 : X ≤ 4 * (N : ℝ) := by rw [hX]; exact_mod_cast h_exp_decay_bound
    have h_one_le_n : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hX1 : 1 ≤ X := le_trans h_one_le_n h_n_le_x
    have k_subset_k' : (elliptic_torsion_conjecture.power_bound_property A B d1 : ℝ) ^ elliptic_torsion_conjecture.nat_index_eq ≤ K' :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast binomial_product_monotone_in_upper_index (by linarith) B moller_column_decomposition) _
    have hK0 : (0 : ℝ) ≤ (elliptic_torsion_conjecture.power_bound_property A B d1 : ℝ) ^ elliptic_torsion_conjecture.nat_index_eq := pow_nonneg (Nat.cast_nonneg _) _
    rcases p_j_eq_two_false with hc1 | norm_inv_two_complex_le_one
    · have h1 : (N : ℝ) ≤ (elliptic_torsion_conjecture.power_bound_property A B d1 : ℝ) ^ elliptic_torsion_conjecture.nat_index_eq := by exact_mod_cast hc1
      have jac_det_field : 1 ≤ Z := by linarith
      have hXZ : X ≤ Z := by nlinarith
      calc X ≤ Z := hXZ
        _ ≤ Z ^ 4 := le_self_pow₀ jac_det_field (by norm_num)
    · have log_bound_3 : Real.log (6 * N) ≤ Real.log (6 * X) :=
        Real.log_le_log (by positivity) (by linarith)
      have hq4 := group_property_g X hX1
      have h_nonneg_product_15 : 0 ≤ (d1 : ℝ) * (elliptic_torsion_conjecture.power_bound_property A B d1 : ℝ) ^ elliptic_torsion_conjecture.nat_index_eq := mul_nonneg (Nat.cast_nonneg _) hK0
      have iterated_deriv_eq : (d1 : ℝ) * (elliptic_torsion_conjecture.power_bound_property A B d1 : ℝ) ^ elliptic_torsion_conjecture.nat_index_eq ≤ 6 * d0 * K' :=
        mul_le_mul (by rw [one_le_d_2]; exact_mod_cast moller_column_decomposition) k_subset_k' hK0 (by positivity)
      have h2 : (d1 : ℝ) * ((elliptic_torsion_conjecture.power_bound_property A B d1 : ℝ) ^ elliptic_torsion_conjecture.nat_index_eq * Real.log (6 * N)) ≤
          (d1 : ℝ) * (elliptic_torsion_conjecture.power_bound_property A B d1 : ℝ) ^ elliptic_torsion_conjecture.nat_index_eq * (8 * X ^ ((1 : ℝ) / 4)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_trans log_bound_3 hq4) h_nonneg_product_15
      have imaginary_part_lower : 2 * Real.pi * h_intro_68.im - C1 ≤
          8 * ((d1 : ℝ) * (elliptic_torsion_conjecture.power_bound_property A B d1 : ℝ) ^ elliptic_torsion_conjecture.nat_index_eq) * X ^ ((1 : ℝ) / 4) := by
        have := le_trans (le_trans nonvanishing_log_representation norm_inv_two_complex_le_one) h2
        linarith
      have h_poly_cond : 8 * ((d1 : ℝ) * (elliptic_torsion_conjecture.power_bound_property A B d1 : ℝ) ^ elliptic_torsion_conjecture.nat_index_eq) + C ≤ Z := by
        rw [morphism_evaluation_at_points]
        linarith
      exact real_inequality_bound X h_intro_68.im C1 _ Z C hy h_x_eq_four_y_sq hX1 h_nonneg_product_15 h_poly_cond (by linarith [le_abs_self C1])
        (by linarith [abs_nonneg C1]) imaginary_part_lower
  · push Not at hY
    have h1 : X ≤ C ^ 4 := by
      rw [h_x_eq_four_y_sq]
      have : h_intro_68.im ≤ |covering_property_fast_growing_bounds_algebraic| := le_trans hY.le (le_abs_self _)
      have h2 : 2 * h_intro_68.im ≤ C := by linarith
      have h3 : 4 * h_intro_68.im ^ 2 ≤ C ^ 2 := by nlinarith
      have h4 : C ^ 2 ≤ C ^ 4 := by
        have h_one_le_c_2 : 1 ≤ C := by linarith [abs_nonneg C1, abs_nonneg covering_property_fast_growing_bounds_algebraic]
        have h5 : C ^ 2 ≤ (C ^ 2) ^ 2 := le_self_pow₀ (one_le_pow₀ h_one_le_c_2) (by norm_num)
        have e : (C ^ 2) ^ 2 = C ^ 4 := by ring
        linarith
      linarith
    calc X ≤ C ^ 4 := h1
      _ ≤ Z ^ 4 := pow_le_pow_left₀ (by linarith) hZC 4

end

end abc_analytic_foundation.G.elliptic_curve_lattice_period

namespace abc_analytic_foundation.G

theorem quadratic_discriminant_bound_second_instance : quadratic_discriminant_bound_cm_elliptic_curves_and_torsion_bounds := elliptic_curve_lattice_period.quadratic_discriminant_bound_in_group_g

theorem analytic_zeta_polynomial_dependence_holds : form_preservation_diophantine := quadratic_period_zeta_polynomial_dependence_duplicate quadratic_period_field_extension_alt_namespace quadratic_discriminant_bound_second_instance

end abc_analytic_foundation.G

