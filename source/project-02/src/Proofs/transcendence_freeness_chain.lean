import Proofs.bounded_height_approximation
import Proofs.genus_bound_inequality
import Proofs.tower_bound_finite_type
import Proofs.galois_linear_independence

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results.counting_function_pair_bound
open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures main_approximation_theorem IsDedekindDomain algebraic_independence_bounding
open scoped Classical

theorem prod_mk_2 (pl : main_hypotheses_bundle_main_approximation_theorem) (h_exists_base : diophantine_approximation_main_3.Base) (h_intro_38 : diophantine_approximation_main_3.structure_embedding) (hF : height_set_well_defined)
    (hSP : bounded_degree_bivariate_factorization) (hM : combined_volume_place_bound) (hS : nonarchimedean_log_shift) (hL : minimal_prime_valuation_bound) (hD : scaled_volume_membership_bound_main_arithmetic_geometry_results) : scheme_height_bounds.counting_function_pair_bound := by
  obtain ⟨cn, mv_poly_add_coeff, pairwise_sup_bound, ta, hSP⟩ := hSP
  obtain ⟨cN, c₀, cm, eta_T_extended, t₀, tm, hM⟩ := hM
  obtain ⟨cs, s_component, hS⟩ := hS
  obtain ⟨cd, specialized_dimension, hD⟩ := hD
  obtain ⟨ce, cartan_element_bracket_action, partial_diag_product⟩ : ∃ c : ℕ × ℕ × positive_real → positive_real, admissible_growth c ∧ ∀ p, c p = mk_positive_real (p.2.2.val /
      ((2 * p.1 + 2) * ((|c₀ (p.1, cn (p.1, p.2.1))| + 1) * (|mv_poly_add_coeff (p.1, p.2.1)| + 1)))) :=
    ⟨_, admissible_growth.bounded_ratio_of_bounded_functions (by fun_prop) (by fun_prop) fun p => one_le_mul_of_one_le_of_one_le
      (by linarith [p.1.cast_nonneg (α := ℝ)]) (one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))), fun _ => rfl⟩
  obtain ⟨cl, drop_prefix_x, el⟩ : ∃ c : ℕ × ℕ × positive_real → ℝ, admissible_growth c ∧ ∀ p, c p = Real.log (cs (p.1, cN (p.1, cn (p.1, p.2.1)))) :=
    ⟨_, admissible_growth.log_of_nat_bounded (by fun_prop), fun _ => rfl⟩
  refine ⟨fun p => p.2.2.val * (1 + p.2.1) + (8 * p.1 + 2) * (p.2.1 * (|cm (p.1, cn (p.1, p.2.1), ce p)| +
    |cd (cN (p.1, cn (p.1, p.2.1)), 33 * cN (p.1, cn (p.1, p.2.1)) ^ 2, 1, p.1, ce p)| +
    |cd (cN (p.1, cn (p.1, p.2.1)), 33 * cN (p.1, cn (p.1, p.2.1)) ^ 2, 2, p.1, ce p)| + cl p)), by fun_prop,
    fun g d ε hg hε => ?_⟩
  obtain ⟨n, h_witness_23, en, idempotent_commutes_with_a, homogeneous_submodule_as_span⟩ := hSP g d hg
  obtain ⟨N₀, A₀, denominator_bound_bound_expression_positivity, e₀, hm⟩ := hM g n hg
  obtain ⟨M, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, omega1_relation, hs⟩ := hS g N₀
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (|A₀| + 1) * (|h_witness_23| + 1) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  obtain ⟨η, eη, hη, h_coeff_eq_8⟩ : ∃ η : ℝ, η = ε / ((2 * g + 2) * c) ∧ 0 < η ∧ (2 * g + 2) * (η * c) = ε :=
    ⟨_, rfl, by positivity, by field_simp⟩
  obtain ⟨A, eA, hm⟩ := hm η hη
  have hN := Nat.le_self_pow two_ne_zero N₀
  obtain ⟨A₁, e₁, h₁⟩ := hD N₀ (33 * N₀ ^ 2) 1 g η hη (by omega) one_pos hg
  obtain ⟨A₂, e₂, h₂⟩ := hD N₀ (33 * N₀ ^ 2) 2 g η hη (by omega) two_pos hg
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have iterated_schwartz_lemma_alg_closed := Real.log_natCast_nonneg M
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = d * (|A| + |A₁| + |A₂| + Real.log M) := ⟨_, rfl⟩
  refine ⟨ε * (1 + d) + (8 * g + 2) * B, by simp only [hB, partial_diag_product, el, eA, e₁, e₂, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, eη, hc, denominator_bound_bound_expression_positivity, e₀, en, idempotent_commutes_with_a],
    fun F _ _ C S N hd hgen cone_satisfaction hNe => ?_⟩
  clear partial_diag_product el eA e₁ e₂ derivation_mul_valuation_bound_valuation_quadratic_form_bounds eη denominator_bound_bound_expression_positivity e₀ en idempotent_commutes_with_a
  obtain ⟨z, G, intertwining_structured_decomposition_partition_3, h_approx_bound_16⟩ := homogeneous_submodule_as_span F C S hd hgen cone_satisfaction
  obtain ⟨K, _, _, _, _, j, P, h_special_eigenvector_3, gen_bound, hH, h_alg_indep_apply, log_height_rational_bound⟩ := h_exists_base F C n z G intertwining_structured_decomposition_partition_3
  have hg' : genus_2 dual_algebraic_closure_Q K = g := gen_bound.trans hgen
  obtain ⟨X, s, b, V₁, V₂, Z, no_w_ne_one, hb, v1, v2, group_action_jet_smoothness, hlo⟩ := hm F K P hg'
  obtain ⟨a1, -⟩ := h₁ F K C j h_special_eigenvector_3 n P X s b V₁ hg' log_height_rational_bound no_w_ne_one v1
  obtain ⟨-, a2⟩ := h₂ F K C j h_special_eigenvector_3 n P X s b V₂ hg' log_height_rational_bound no_w_ne_one v2
  have e1 : frame_degree C 1 ≤ _ := csInf_le (hF F C 1 (hgen ▸ hg) one_pos).2 a1
  have e2 : _ ≤ frame_degree C 2 := le_csInf (hF F C 2 (hgen ▸ hg) two_pos).1 fun h hh => sub_le_iff_le_add.2 (a2 h hh)
  have h_g_bound_4 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_finrank_le_3 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have l_pos : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD0 := diophantine_approximation_main_3.log_discriminant_nonneg_transcendence_main_implications F
  have valuation_bound_submodule : 0 ≤ N := by linarith
  have hQ : finrank ℚ F * P.H ≤ |h_witness_23| * (N + 1) := by
    unfold smooth_proper_integral_curve.bound at h_approx_bound_16
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self h_witness_23) l_pos
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self h_witness_23) hD0
    have h3 := le_abs_self h_witness_23
    rw [hNe]
    linarith
  have p0 := abs_nonneg A₀
  have p1 := abs_nonneg h_witness_23
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have q_bracket_bound : finrank ℚ F * P.H ≤ c * (N + 1 + d) :=
    hQ.trans (mul_le_mul (by rw [hc]; nlinarith [mul_nonneg p0 p1]) (by linarith) (by linarith) c0.le)
  have pm_identity : finrank ℚ F * ht b ≤ c * (N + 1 + d) := by
    have h1 := mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))) h_g_bound_4.le
    have h2 := mul_le_mul_of_nonneg_left hQ p0
    have h3 := mul_le_mul_of_nonneg_left h_finrank_le_3 p0
    have h4 := mul_nonneg p0 valuation_bound_submodule
    have h5 := mul_nonneg p1 valuation_bound_submodule
    have reduction_coordinate_height_dichotomy := mul_nonneg p1 d0
    have h7 := mul_nonneg p0 reduction_coordinate_height_dichotomy
    rw [hc]
    linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = η * (c * (N + 1 + d)) := ⟨_, rfl⟩
  have eisenstein_series_bounds_2 : 0 ≤ W := by rw [hW]; positivity
  have h_weight_identity : (2 * g + 2) * W = ε * N + ε * (1 + d) := by rw [hW, ← h_coeff_eq_8]; ring
  have ev_negation_identity := hW ▸ mul_le_mul_of_nonneg_left q_bracket_bound hη.le
  have four_arg_typed_product := hW ▸ mul_le_mul_of_nonneg_left pm_identity hη.le
  have card_le_pow_self : ∀ x y : ℝ, x ≤ y → 0 ≤ y → y ≤ |A| + |A₁| + |A₂| + Real.log M → finrank ℚ F * x ≤ B := fun x y h h' h'' =>
    hB ▸ (mul_le_mul_of_nonneg_left h h_g_bound_4.le).trans (mul_le_mul h_finrank_le_3 h'' h' d0)
  have poly_f := abs_nonneg A
  have r1 := abs_nonneg A₁
  have r2 := abs_nonneg A₂
  have drop_first_var_aeval := card_le_pow_self _ _ (le_abs_self A) poly_f (by linarith)
  have ceiling_quotient_formula := card_le_pow_self _ _ (le_abs_self A₁) r1 (by linarith)
  have degree_formula_local_embedding_approximation := card_le_pow_self _ _ (le_abs_self A₂) r2 (by linarith)
  have unit_shift_lemma := card_le_pow_self _ _ le_rfl iterated_schwartz_lemma_alg_closed (by linarith)
  have e_base_sequence : 0 ≤ B := (mul_nonneg h_g_bound_4.le iterated_schwartz_lemma_alg_closed).trans unit_shift_lemma
  have relation_monotone_zero_level : finrank ℚ F * (V₂ - V₁) ≤ frame_degree C 2 - frame_degree C 1 + (W + 2 * B) := by linarith
  have inverse_and_lift_in_subring := mul_nonneg (show (0 : ℝ) ≤ g by linarith) eisenstein_series_bounds_2
  have block_count_with_ceil := mul_nonneg (show (0 : ℝ) ≤ g by linarith) e_base_sequence
  refine ⟨fun E _ _ _ C' p S' m hp hS' => ?_, ?_⟩
  swap
  · have h1 := mul_le_mul_of_nonneg_left group_action_jet_smoothness h_g_bound_4.le
    have h2 := mul_le_mul_of_nonneg_left relation_monotone_zero_level (show (0 : ℝ) ≤ g by linarith)
    have h3 := mul_le_mul_of_nonneg_left (show frame_degree C 1 ≤ finrank ℚ F * V₁ + B by linarith)
      (show (0 : ℝ) ≤ 4 * (g - 1) by linarith)
    linarith
  have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : E →ₐ[F] dual_algebraic_closure_Q := IsAlgClosed.lift
  let _ : Algebra E dual_algebraic_closure_Q := φ.toRingHom.toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := fun a => φ.commutes a
  obtain ⟨j', h_log_height_bound_12, w_exists⟩ := h_intro_38 F K C j h_special_eigenvector_3 n P log_height_rational_bound E C' p hcomp hp
  have hx : X.x ∈ Set.range j' := (w_exists _).1 fun γ _ => no_w_ne_one.rat γ fun a => γ.commutes a
  obtain ⟨E', _, _, _, hE, morphism_evaluation_at_points⟩ := (pl.plain E).2.1 Z
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨D⟩ := pl.below E E' T hE
  obtain ⟨pair_type_of_A_F⟩ := pl.prime_count_in_range E
  obtain ⟨R, hR, hRs⟩ := diophantine_approximation_main_3.nonempty_extension_existence_valuation_ideal_multiplicative_properties S' fun l => m l
  obtain ⟨S'', hS1, hS2⟩ := place_inequality_with_finite_places pl D R omega1_relation
  have h1 := hlo E' T S'' _ morphism_evaluation_at_points fun v frame_derivative_formula => by
    have hl : (D.fin v).maximalIdeal ∈ S' := by_contra fun h => hS1 v frame_derivative_formula (by rw [hR, if_neg h])
    have hq := pair_type_of_A_F.size (D.fin v)
    have hnm : 0 < index_shift_fn (D.fin v) := (Real.log_pos (by exact_mod_cast (pair_type_of_A_F.prime _).one_lt)).trans_le (pair_type_of_A_F.le _)
    have h := hs F K n P X s b (T.fin v) _ no_w_ne_one (hT.fin v) (hg' ▸ hL E K C' j' h_log_height_bound_12 X (D.fin v) _ (pair_type_of_A_F.π (D.fin v))
      (T.fin v) (hg' ▸ hg) hx ⟨hT.fin v, D.t v, one_pos.trans_le (D.pos v), D.finite_homogeneous_polynomial_vanishing v⟩
      (fun h => by rw [h, map_zero] at hq; exact (Real.exp_pos _).ne hq)
      (by rw [hq]; exact Real.exp_lt_one_iff.2 (by linarith)) (pair_type_of_A_F.top _) (hS' _ hl))
    have e : T.fin v M = v M := by rw [← T.finite_homogeneous_polynomial_vanishing v, up, map_natCast (algebraMap E' dual_algebraic_closure_Q)]
    rw [D.finite_homogeneous_polynomial_vanishing, hq, ← Real.exp_mul, Real.log_exp, e] at h
    show thin_condition g (T.fin v) X b _ (D.t v * (R (D.fin v) * index_shift_fn (D.fin v)) + Real.log (v M))
    convert h using 2
    rw [hR, if_pos hl]
    ring
  have h_k_exists : (0 : ℝ) < finrank ℚ E' := by exact_mod_cast Module.finrank_pos
  have hEF : (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm.trans (mul_comm _ _)
  have g1 : (0 : ℝ) < g - 1 := by linarith
  have h2 : (g - 1) * (∑ l ∈ S', m l * Real.log (Ideal.absNorm l.asIdeal) - finrank ℚ E * Real.log M) ≤
      finrank ℚ E * ((2 * g + 1) * (V₂ - V₁) + η * P.H + A) := by
    refine le_of_mul_le_mul_left ?_ h_k_exists
    have h3 := mul_le_mul_of_nonneg_left hS2 g1.le
    have h4 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (finrank ℚ E))
    rw [hRs] at h3
    linarith
  refine le_of_mul_le_mul_left ?_ g1
  have h3 := mul_le_mul_of_nonneg_left relation_monotone_zero_level (show (0 : ℝ) ≤ 2 * g + 1 by linarith)
  have h4 := mul_le_mul_of_nonneg_left unit_shift_lemma g1.le
  have h5 : 0 ≤ (g - 2) * (ε * N + (ε * (1 + d) + (8 * g + 2) * B)) := mul_nonneg (by linarith) (by positivity)
  have reduction_coordinate_height_dichotomy : finrank ℚ F * ((2 * g + 1) * (V₂ - V₁) + η * P.H + A) + (g - 1) * (finrank ℚ F * Real.log M) ≤ (g - 1) *
      ((2 * g + 1) / (g - 1) * (frame_degree C 2 - frame_degree C 1) + (ε * N + (ε * (1 + d) + (8 * g + 2) * B))) := by
    rw [mul_add (g - 1 : ℝ) (_ * _), ← mul_assoc _ (_ / _), mul_div_cancel₀ _ g1.ne']
    linarith
  have h7 := mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy (Nat.cast_nonneg (α := ℝ) (finrank F E))
  rw [hEF] at h2
  linarith

end bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results.counting_function_pair_bound

namespace bounded_height_framework.algebraic_independence_bounding
open scheme_height_bounds

theorem implication_chain_o_result : eight_hypothesis_implication_chain_o := fun g f l p m s d =>
  main_arithmetic_geometry_results.counting_function_pair_bound.prod_mk_2 g.place (diophantine_approximation_main_3.scalar_tower_finrank g.scheme_data_property g.trans_derivation g.is_galois_extension_galois_ring_of_integers g.frame_span_basis g.frame_height_bound_3 g.sub_fin_succ)
    (diophantine_approximation_main_3.multi_implication_chain_to_slice_extension_bound g.scheme_data_property g.place) f p m s l d

end bounded_height_framework.algebraic_independence_bounding
