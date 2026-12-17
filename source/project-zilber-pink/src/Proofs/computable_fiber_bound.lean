import Proofs.norm_product_bounds

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.direct_sum_decomposition
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S MvPolynomial
open automorphic_transfer_framework hiding separating_model_data
open matrix_quadratic_form_bounds (triplet_structure separating_model_data fin_g_coproduct symm_implies rational_theta_series filtration_pair all_valid_partitions_finset)
open theta_series_lie_algebra (co extended_siegel_domain at_5 delta_i coefficient_sum_type optional_ordered_pair)
open approximation_growth_bounds (E Le growth_param_conditions approximate_function le_one_of_le_enum le_R_implies_le_E)
open fast_growing_bounds_algebraic.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))}

theorem prod_fst_x (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (go : good_triples_height.main_prop_statement_good_triples_height) (mu : bounded_fiber_membership) : def_approximation_existence_bounded_height_polynomials_and_eigenform_existence := fun g M r R lv amf_construction => by
  classical
  have G := go g M (lv.mono (by norm_num) le_rfl)
  have l := G.good.compatible_structure_canonical_family
  have H : theta_series_lie_algebra.siegel_parabolic_covering.derivation_basis_structure := ⟨a.G.f.gram_det_bounds, a.G.f.diff_order_2, a.l.seminorm_axioms_2, a.l.symplectic_embedding_axioms_2, a.l.orbit_decomposition_axioms_2, a.l.complex_conjugation_axioms_2⟩
  have graded_alg_hom_iterated := a.b.ps_val_galois g r M _ _ G.good
  have c0 := fun (T : triplet_structure (g + r)) t => theta_series_lie_algebra.siegel_parabolic_covering.co_none_eq (M := M) a.b.hB1 (T := T) t
  have m : M ≤ R := (approximation_growth_bounds.E_geq_R_monotone_lower_bound 95 M).trans amf_construction.1
  have h_block_diag_support : growth_param_conditions R := lv.product_with_multiplier.mono m
  have g1 : g ≤ R := le_self_add.trans amf_construction.2
  have r1 : r ≤ R := le_add_self.trans amf_construction.2
  have M0 := lv.1
  have d0 : ∀ T ∈ extended_siegel_domain g r, 0 < imaginary_part_det T := fun T t => t.2.2.det_pos
  refine ⟨_, le_one_of_le_enum h_block_diag_support (factorial_bound_le g1 m).mono, ⟨by positivity, fun β h => ?_⟩, ?_, fun T₁ t₁ => ?_, fun T₁ t₁ => ?_⟩
  · obtain ⟨fin_sum_inclusion, p⟩ := (graded_alg_hom_iterated.mem β).1 h
    obtain ⟨γ₀, b, c, d⟩ := H.c_vertex_element fin_sum_inclusion
    have k : ∀ T ∈ extended_siegel_domain g r, ∀ s : ℂ, co M (matrix_quadratic_form_bounds.multiplicative_action_instance β.1 T) = s • co M T → rational_theta_series M (matrix_quadratic_form_bounds.multiplicative_action_instance γ₀.1 (delta_i T)) = s • rational_theta_series M (delta_i T) :=
      fun T t s hs => funext fun x => by rw [← H.tau_projection_commutes_with_action d t, ← c0 _ (H.action_preserves_parabolic fin_sum_inclusion t), hs, Pi.smul_apply, c0 T t]; rfl
    refine ⟨fin_sum_inclusion, fun T t => (p T t).imp fun s u => ⟨u.2, ?_⟩⟩
    rw [(H.ad_J_is_idempotent_cubed g r).2.2.1 β fin_sum_inclusion, H.top_left_block_equals_original d]
    refine (mu g M _ l).1 γ₀ s _ t.2 (((H.a2 g M _ l).1 γ₀).2 fun τ hτ => ?_) (k T t s u.2)
    obtain ⟨s, x, y⟩ := p _ (H.lift_zero_mem hτ 0 isSymm_zero)
    have := k _ (H.lift_zero_mem hτ 0 isSymm_zero) s y
    rw [H.proj_left_inverse hτ 0 isSymm_zero] at this
    exact ⟨s, x, this⟩
  · obtain ⟨C, _, _, _, p, -, -, -, s⟩ := sequence_selector_def l
    exact ⟨C, fun T t => (s _ t.2).1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (congrArg _ (c0 T t i)).ge.trans (norm_le_pi_norm _ _)) 4) (d0 T t).le) p)⟩
  · obtain ⟨⟨U, hU, u⟩, w⟩ := graded_alg_hom_iterated.off T₁ t₁
    choose c hc using w
    have to_onnf_abbrev := theta_series_lie_algebra.B.growth_data_sorting_network_permutation_bounds.imaginary_part_bound_from_cover (r := r) ⟨a.G.f.gram_det_bounds, a.G.f.diff_order_2, a.G.f.pair_data_approx, a.l.seminorm_axioms_2, a.l.symplectic_embedding_axioms_2, a.l.orbit_decomposition_axioms_2, a.l.complex_conjugation_axioms_2, a.b.relation_degree_field, a.b.hB1,
      a.b.char_eigenvalue⟩ G
    have cd := G.good.base.card U hU
    obtain ⟨triangular_action_conditions, height_bound_implications⟩ := nonzero_and_bounded g1 amf_construction.1
    generalize theta_series_lie_algebra.height_bound_and_fiber_analysis.rho_commutes_with_smul g (E 95 M) = N at to_onnf_abbrev triangular_action_conditions height_bound_implications
    refine ⟨(4 ^ g + Fintype.card (optional_ordered_pair r)) * N, le_one_of_le_enum h_block_diag_support (.mul (.add (.pow .rational_num_bound (.le_of_le_R g1)) (.Le_antitone (b := r * r + 1) ?_
      (.add (.mul (.le_of_le_R r1) (.le_of_le_R r1)) .rational_num_bound))) height_bound_implications.mono), ((∏ x ∈ U, X (none, x)) * ∏ o, X (o, c o)) ^ N, .pow (.mul ?_ ?_) N, ?_,
      2 ^ N, fun T t i j => ?_⟩
    · rw [Fintype.card_option]
      exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp))
    · simpa [cd] using IsHomogeneous.prod U _ (fun _ => 1) fun x _ => isHomogeneous_X ℂ ((none, x) : coefficient_sum_type g r M)
    · simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun o _ => isHomogeneous_X ℂ ((o, c o) : coefficient_sum_type g r M)
    · simpa only [map_pow, map_mul, map_prod, eval_X] using pow_ne_zero N (mul_ne_zero u (Finset.prod_ne_zero_iff.2 fun o _ => hc o))
    simp only [map_pow, map_mul, map_prod, eval_X, norm_pow, norm_mul]
    rw [norm_prod Finset.univ]
    have p1 : ‖∏ x ∈ U, co M T (none, x)‖ ≤ ‖co M T‖ ^ 4 ^ g := by
      rw [norm_prod, ← cd, ← Finset.prod_const]
      gcongr
      exact norm_le_pi_norm _ _
    have p0 := norm_nonneg (∏ x ∈ U, co M T (none, x))
    replace to_onnf_abbrev := fun Y y k k' => to_onnf_abbrev T t U hU Y y k k' i j
    generalize ‖∏ x ∈ U, co M T (none, x)‖ = p at *
    by_cases z : p * ∏ o, ‖co M T (o, c o)‖ = 0
    · rw [z, zero_pow triangular_action_conditions, mul_zero]; positivity
    replace p0 := p0.lt_of_ne' (left_ne_zero_of_mul z)
    have z0 := fun o => (norm_nonneg _).lt_of_ne' (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul z) o (Finset.mem_univ o))
    have A := (one_le_div p0).2 p1
    have B := fun o => (one_le_div (z0 o)).2 (norm_le_pi_norm (co M T) (o, c o))
    have germ_valuation_axioms := product_of_ge_one_bounded_height_polynomials_and_eigenform_existence Finset.univ B
    have y2 : 2 ≤ 2 * (‖co M T‖ ^ 4 ^ g / p) * ∏ o, ‖co M T‖ / ‖co M T (o, c o)‖ := by nlinarith
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (to_onnf_abbrev _ y2 ((div_le_iff₀ p0).1 (by nlinarith)) fun o =>
      ((div_le_iff₀ (z0 o)).1 ?_).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun c => co M T (o, c)) _) (by linarith))))
      (by positivity)).trans_eq ?_
    · refine le_trans ?_ (le_mul_of_one_le_left (by linarith) (by linarith))
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ o)]
      exact le_mul_of_one_le_right (by linarith [B o]) (product_of_ge_one_bounded_height_polynomials_and_eigenform_existence _ B)
    · rw [Real.exp_nat_mul, Real.exp_log (by linarith), ← mul_pow, pow_mul, ← mul_pow, mul_mul_mul_comm, ← Finset.prod_mul_distrib,
        mul_assoc 2, div_mul_cancel₀ _ p0.ne', Finset.prod_congr rfl fun o _ => div_mul_cancel₀ _ (z0 o).ne', Finset.prod_const, pow_add,
        mul_assoc, Finset.card_univ]
  · obtain ⟨⟨U, hU, u⟩, -⟩ := graded_alg_hom_iterated.off T₁ t₁
    have cd := G.good.base.card U hU
    refine ⟨U, cd.trans_le (le_one_of_le_enum h_block_diag_support (.pow .rational_num_bound (.le_of_le_R g1))), u, fun k A => ?_⟩
    obtain ⟨K, hK⟩ := uniform_bound_product_norm l hU k
    choose C C0 hC using fun x => (theta_series_lie_algebra.siegel_parabolic_covering.co_is_approximation H a.b.hB1 G.good graded_alg_hom_iterated x).extract_witness_from_existential_bounded_field_degree_framework
    obtain ⟨K', kappa_injective, matrix_right_inverse⟩ : ∃ K' : ℝ, 0 ≤ K' ∧ ∀ x, C x * Real.exp (2 * Real.pi * (∑ i, ∑ j, |(theta_series_lie_algebra.siegel_parabolic_covering.filter_mul_step x.1 i j : ℝ)|) * A) ≤ K' :=
      have := fun x (_ : x ∈ Finset.univ) => mul_nonneg (C0 x) (Real.exp_pos (2 * Real.pi * (∑ i, ∑ j, |(theta_series_lie_algebra.siegel_parabolic_covering.filter_mul_step x.1 i j : ℝ)|) * A)).le
      ⟨_, Finset.sum_nonneg this, fun x => Finset.single_le_sum this (Finset.mem_univ x)⟩
    refine ⟨(K' ^ k) ^ 4 * K, fun T t b => le_trans ?_ (mul_le_mul_of_nonneg_left (hK _ t.2) (by positivity))⟩
    have : ‖co M T‖ ≤ K' * ‖rational_theta_series M (delta_i T)‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => (hC x T t).trans (by
      rw [pow_one, mul_right_comm]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (theta_series_lie_algebra.siegel_parabolic_covering.theta_norm_bound_siegel_parabolic_covering _ _ b) (C0 x)).trans (matrix_right_inverse x)) (norm_nonneg _))
    rw [← mul_assoc, ← mul_pow, mul_left_comm, ← mul_pow, cd]
    simp only [c0 T t]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) this _) (norm_nonneg _)) 4) (pow_pos (d0 T t) _).le

end diophantine_approximation_bounds_7.direct_sum_decomposition
