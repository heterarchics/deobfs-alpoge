import Proofs.nilpotency_diophantine_approximation
import Proofs.bounded_degree_diophantine

set_option autoImplicit false
noncomputable section
namespace good_triples_height.L
open Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra theta_series_lie_algebra.derivation_eval_structure
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions ht scaling_factor_existence family_of_points seminorm_structure quotient_ker_one_minus_sigma_mod_range lie_subalgebra_construction mod_p_map algebraic_structure_data_centralizer_adjoin_approximation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def bounded_growth_condition_diophantine_approximation_bounds_2 : Prop := universal_property_scheme_good_triples_height 7 fun g r _ 𝔲 D R => ∀ p ∈ extended_siegel_domain g r, ∀ d (t : ℝ), is_compatible_galois_descent_and_valuation_bounds (scaling_factor_existence (D.θ p)) d t →
  ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ approximation_growth_bounds.E 45 R ∧ ∃ T ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) p, theta_series_lie_algebra.spectral_gap_data (pair_well_formed g 𝔲 ⊔ lie_subalgebra_construction ⊥ T) N
theorem main_theorem_growth_bound (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (X : lie_algebra_height_and_submodule.Ext) (h0 : quotient_ker_one_minus_sigma_mod_range) (gl_int_to_matrix_R : main_prop_statement_good_triples_height) (lc : bounded_degree_bound_diophantine_approximation_bounds_2) : bounded_growth_condition_diophantine_approximation_bounds_2 := by
  classical
  intro g M lv r 𝔲 D R ⟨amf_construction, hn, hα, sp⟩
  have hM : M ≤ R := (approximation_growth_bounds.E_geq_R_monotone_lower_bound 95 M).trans amf_construction.1
  have hR : approximation_growth_bounds.growth_param_conditions R := le_trans (Nat.le_add_left _ g) ((approximation_growth_bounds.E_geq_R_monotone_lower_bound 7 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans amf_construction.2
  have hr : r ≤ R := (Nat.le_add_left r g).trans amf_construction.2
  have bad_reduction_condition : 1 ≤ R := le_trans (by norm_num) hR
  obtain ⟨_, p_lifts_to_ring⟩ := height_bounds_and_theta_series_approximation.every_group_element_has_lift G l b
    (gl_int_to_matrix_R g M ⟨lv.1, (Nat.factorial_dvd_factorial (approximation_growth_bounds.E_mono_left (by norm_num) _)).trans lv.2⟩).good D
  obtain ⟨e, be, bounded_integer_linear_systems_result⟩ := pade_approximation_main.linear_systems_implies_symplectic_idempotent (Fin D.n) R hR (by rwa [Fintype.card_fin])
  replace lc := lc g M lv r R amf_construction
  have h_block_diag_support := le_refl R
  have factorial_bound_le := le_refl (approximation_growth_bounds.E 40 R)
  obtain ⟨B, eB⟩ : ∃ B, (R + 2) ^ e = B := ⟨_, rfl⟩
  obtain ⟨C, inverse_twelve_k_sq⟩ : ∃ C, (B + 8 * M ^ 2) ^ Fintype.card (Option (coefficient_sum_type g r M)) +
    Fintype.card (coefficient_sum_type g r M × coefficient_sum_type g r M) * (2 * (D.n * B)) + 1 = C := ⟨_, rfl⟩
  obtain ⟨c, quarter_min, hc⟩ := ((((polynomial_growth_bounds_5.const C).mul polynomial_growth_bounds_5.identity_is_polynomial_growth).pow (approximation_growth_bounds.E 40 R)).add (polynomial_growth_bounds_5.const R)).bound_witness (c' := approximation_growth_bounds.E 45 R) (by
    rw [← inverse_twelve_k_sq, ← eB]; exact (approximation_growth_bounds.approximate_function (k := 44) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card))))
  have M0 := lv.1
  generalize approximation_growth_bounds.E 40 R = c₁ at lc hc
  generalize approximation_growth_bounds.E 45 R = c₂ at quarter_min
  clear factorial_bound_le be hR amf_construction lv
  rintro p pm d t ⟨k, _, y, hd, hy, hh⟩
  obtain ⟨T, structure_equiv_lift, ⟨s, cc, hs, x0, x1⟩, -⟩ := p_lifts_to_ring p pm
  clear p_lifts_to_ring
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (D.model.ne T structure_equiv_lift.1)
  have t0 := (ht_nonneg_height_degree_bounds_3 y).trans hh
  obtain ⟨u, hu⟩ : ∃ u : coefficient_sum_type g r M → ℂ, ∀ k, theta_series_lie_algebra.co M T k = theta_series_lie_algebra.co M T (none, cc none) * u k :=
    ⟨_, fun k => (mul_div_cancel₀ _ x0).symm⟩
  have u1 : ∀ k, theta_series_lie_algebra.co M T k = theta_series_lie_algebra.co M T (none, cc none) → u k = 1 := fun k w =>
    mul_left_cancel₀ x0 ((hu k).symm.trans (w.trans (mul_one _).symm))
  have coefficient_true_branch : ∀ i, theta_series_lie_algebra.monomial_two_var D.α (theta_series_lie_algebra.co M T) i = theta_series_lie_algebra.co M T (none, cc none) ^ (D.α i₀).degree * ∏ k', u k' ^ D.α i k' := fun i => by
    rw [theta_series_lie_algebra.monomial_two_var, Finsupp.prod_fintype _ _ fun _ => pow_zero _, (D.hom i₀ i).1, Finsupp.degree_eq_sum,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k' _ => by rw [← mul_pow, ← hu]
  have ry : ∀ i, (∏ k', u k' ^ D.α i k') / ∏ k', u k' ^ D.α i₀ k' = y (i, i₀) := fun i => by
    rw [hy, cell_lifting_data.θ, ← derivation_eval_structure.conj_implies_same_norm ((D.sep p pm T structure_equiv_lift.1).2 ⟨1, one_mem _, T, structure_equiv_lift, (theta_series_lie_algebra.gl_rep_one T).symm⟩), scaling_factor_existence, coefficient_true_branch, coefficient_true_branch,
      mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  have key : ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ u j ^ (q : ℤ) ∈ k ∧ integer_bounded_by_99 (u j ^ (q : ℤ)) ≤ D.n * B * t := fun j => by
    by_cases z : u j = 0
    · refine ⟨1, one_pos, eB ▸ Nat.one_le_pow _ _ (by omega), by simp [z], ?_⟩
      have := logheight_eq_finrank_ratio h0 k 0
      simp only [ZeroMemClass.coe_zero, Height.logHeight₁_zero, zero_div] at this
      rw [z, Nat.cast_one, zpow_one, this]
      positivity
    obtain ⟨q₀, β, β', q0, span_of_algebra_map_image, hβ⟩ := finsupp_weight_construction_diophantine_approximation_bounds_2 hs cc j
    obtain ⟨γ, f, g_at_base, hf⟩ := D.gen T structure_equiv_lift.1 {β, β'} (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨⟨rfl, fun _ _ => rfl⟩, span_of_algebra_map_image⟩, ⟨span_of_algebra_map_image.1.symm, fun S x => (span_of_algebra_map_image.2 S x).symm⟩, rfl, fun _ _ => rfl⟩)
    obtain ⟨j₁, e₁⟩ := hf β (Finset.mem_insert_self _ _)
    obtain ⟨j₂, e₂⟩ := hf β' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨q, w, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := diophantine_approximation_power (B := B) (fun ι A a x => by rw [← eB]; exact_mod_cast (bounded_integer_linear_systems_result ι R A a x).2) bad_reduction_condition
      (a := fun i k => D.α i k) (fun i k => (Finsupp.le_degree k _).trans (hα i)) z (right_ne_zero_of_mul (coefficient_true_branch i₀ ▸ n₀)) q0
      (γ := γ) (fun k' x => by_contra fun v => g_at_base k' (Finsupp.mem_support_iff.2 v) (by rw [hu, x, mul_zero]))
      (j := j₁) (j' := j₂) fun k' x => by
        obtain ⟨v₁, v₂⟩ := hβ k' (fun v => x (u1 _ (v ▸ rfl))) fun m hm v => x (u1 _ (v ▸ x1 m hm))
        rw [← Finsupp.finset_sum_apply, ← Finsupp.finset_sum_apply, ← e₁, ← e₂, Finsupp.add_apply, Finsupp.add_apply, v₁, v₂,
          zero_add]
        exact ⟨rfl, rfl⟩
    simp only [ry] at a_le_t_minus_invR_times_J_with_Q
    refine ⟨q, a1, a2, a_le_t_minus_invR_times_J_with_Q ▸ prod_mem fun i _ => zpow_mem (y _).2 _, ?_⟩
    rw [a_le_t_minus_invR_times_J_with_Q]
    refine (product_height_bound_galois_field_extension_polynomial_bounds h0 k _ fun i => zpow_mem (y _).2 _).trans ((Finset.sum_le_card_nsmul _ _ (B * t) fun i _ => ?_).trans
      (by simp [mul_assoc]))
    rw [pow_structure_compatibility_and_submodule_decomposition h0 k (y _).2]
    exact mul_le_mul (Nat.cast_le.2 (a3 i)) ((le_ht_structure_compatibility_and_submodule_decomposition h0 y _).trans hh) (nonneg_structure_compatibility_and_submodule_decomposition h0 k (y _).2) (Nat.cast_nonneg B)
  obtain ⟨K, _, le, iterated_shift_composition, lift_affine_point⟩ := finite_dim_extension_bound k (x := fun o : Option (coefficient_sum_type g r M) => o.elim (height_bounds_and_theta_series_approximation.epsilon_M M) u) (B := B + 8 * M ^ 2) (by
    rintro (_ | j)
    · exact ⟨8 * M ^ 2, by positivity, Nat.le_add_left _ _, by
        rw [zpow_natCast]; exact (number_theoretic_transfer.height_bound_thue_siegel.exp_one_over_8M2_pow_identity M0).1.symm ▸ one_mem k⟩
    · exact (key j).imp fun q x => ⟨x.1, x.2.1.trans (Nat.le_add_right _ _), x.2.2.1⟩)
  have := product_sum_eval K
  have hU : ∀ j, integer_bounded_by_99 (u j) ≤ D.n * B * t := fun j => (key j).elim fun q x =>
    (root_bound h0 K (lift_affine_point (some j)) (Int.natCast_ne_zero.2 x.1.ne')).trans x.2.2.2
  obtain ⟨N, sz, hN⟩ := lc T K (fun i => ⟨u i.1 * u i.2 ^ (-1 : ℤ), mul_mem (lift_affine_point (some _)) (zpow_mem (lift_affine_point (some _)) _)⟩)
    ⟨structure_equiv_lift.1, lift_affine_point none, fun i => by rw [scaling_factor_existence, hu i.1, hu i.2, mul_div_mul_left _ _ x0, div_eq_mul_inv, ← _root_.zpow_neg_one]⟩
  refine ⟨N + R, ?_, T, structure_equiv_lift, (height_bounds_and_theta_series_approximation.lie_algebra_nilpotency_bound_height_bounds_and_theta_series_approximation l (bounded_degree_leq ((preserves_properties X D.symm).2 R sp)) _ N
    (height_bounds_and_theta_series_approximation.projection_decomposition_bound l height_bounds_and_theta_series_approximation.bottom_is_subalgebra structure_equiv_lift.1).1.2.1 sz)⟩
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [Nat.cast_add]
  refine le_trans (add_le_add_left (hN.trans (pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (ht_nonneg_height_degree_bounds_3 _))
    zero_le_two) ?_ _)) _) ((hc (d + t + 2) (by linarith)).2.trans (pow_le_pow_right₀ (by linarith) quarter_min))
  have a1 : (Module.finrank ℚ K : ℝ) ≤ d * C := by
    exact_mod_cast iterated_shift_composition.trans (Nat.mul_le_mul hd (by omega))
  have a2 : (1 : ℝ) ≤ C := Nat.one_le_cast.2 (by omega)
  have a3 : (Fintype.card (coefficient_sum_type g r M × coefficient_sum_type g r M) : ℝ) * (2 * (D.n * B)) ≤ C := by exact_mod_cast (by omega)
  have a_le_t_minus_invR_times_J_with_Q := Finset.sum_le_card_nsmul Finset.univ (fun i : coefficient_sum_type g r M × coefficient_sum_type g r M => integer_bounded_by_99 (u i.1 * u i.2 ^ (-1 : ℤ)))
    (2 * (D.n * B) * t) fun i _ => (height_mul_le_sum h0 K (x := u i.1) (y := u i.2 ^ (-1 : ℤ)) (lift_affine_point (some _))
      (zpow_mem (lift_affine_point (some _)) _)).trans (by
      have := pow_structure_compatibility_and_submodule_decomposition h0 K (x := u i.2) (lift_affine_point (some _)) (-1)
      simp only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one, one_mul] at this
      linarith [hU i.1, hU i.2])
  rw [nsmul_eq_mul, Finset.card_univ, ← mul_assoc] at a_le_t_minus_invR_times_J_with_Q
  rw [ht_eq_sum h0]
  have ackermann_bound_by_A := a_le_t_minus_invR_times_J_with_Q.trans (mul_le_mul_of_nonneg_right a3 t0)
  clear * - a1 a2 ackermann_bound_by_A
  change _ + ∑ i : coefficient_sum_type g r M × coefficient_sum_type g r M, integer_bounded_by_99 (u i.1 * u i.2 ^ (-1 : ℤ)) + 2 ≤ C * (d + t + 2)
  linarith
end good_triples_height.L
