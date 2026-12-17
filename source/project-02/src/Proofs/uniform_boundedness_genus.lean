import Proofs.bounded_height_approximation
import Proofs.height_bound_mordell_weil
import Proofs.tower_bound_finite_type
import Proofs.galois_linear_independence
import Proofs.height_pairing_adjoin
import Proofs.scheme_height_isomorphism
import Proofs.transcendental_kaehler_differential

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3.uniform_boundedness_genus_cover
open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures main_approximation_theorem IsDedekindDomain algebraic_independence_bounding
open scoped Classical

theorem is_unit_modulation {g : ℕ} (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) {J : ℕ} (left_kernel_of_one_minus_eps : (2 * g - 2 + 3 * dim g 2) / ε ≤ J)
    (ν : ℕ) (m : ℕ → ℕ) (s : ℝ) (hν : ν ≤ dim g 2) (hm : ∀ i, 0 < m i)
    (hs : ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s) : ∃ κ : has_int_sieve_bilinear_intersection_axioms_2 g J, κ.ν = ν ∧ (∀ j < ν, κ.m j ≤ m j) ∧
      κ.genus_slope_function ≤ genus_slope_function g s + ε := by
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨α, a0, a1, e⟩ := symbol_decomposition hg s
  have eisenstein_lambert_series : (0 : ℝ) < J + 1 := by positivity
  have f1 := Nat.floor_le (mul_nonneg a0 eisenstein_lambert_series.le)
  have f2 := Nat.lt_floor_add_one (α * (J + 1))
  obtain ⟨κ, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ : ∃ κ : has_int_sieve_bilinear_intersection_axioms_2 g J, κ.ν = ν ∧ (∀ j < ν, κ.m j = min (m j) (J + 1)) ∧
      κ.α * (J + 1) = ⌊α * (J + 1)⌋₊ := by
    refine ⟨(⟨ν, by omega⟩, fun j => ⟨min (m j - 1) J, by omega⟩, ⟨⌊α * (J + 1)⌋₊, ?_⟩), rfl, fun j hj => ?_,
      div_mul_cancel₀ _ eisenstein_lambert_series.ne'⟩
    · have : (⌊α * (J + 1)⌋₊ : ℝ) < J + 2 := by nlinarith
      exact_mod_cast this
    · have := hm j
      simp only [has_int_sieve_bilinear_intersection_axioms_2.m, dif_pos (hj.trans_le hν)]
      omega
  refine ⟨κ, ceiling_quotient_formula, fun j hj => degree_formula_local_embedding_approximation j hj ▸ min_le_left _ _, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (J + 1) := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ one_div_pos.2 eisenstein_lambert_series
  have exponential_size_bound : κ.α ≤ α := le_of_mul_le_mul_right (unit_shift_lemma ▸ f1) eisenstein_lambert_series
  have product_le_exponential : α - κ.α ≤ δ := by rw [hδ, le_div_iff₀ eisenstein_lambert_series]; linarith
  have card_le_two_pow_threshold : ∑ i ∈ Finset.range ν, (1 / κ.m i : ℝ) ≤ s + dim g 2 * δ := by
    refine (Finset.sum_le_sum (g := fun i => 1 / (m i : ℝ) + δ) fun i hi => ?_).trans ?_
    · rw [degree_formula_local_embedding_approximation i (Finset.mem_range.1 hi)]
      rcases min_choice (m i) (J + 1) with h | h <;> rw [h]
      · linarith
      · rw [hδ, Nat.cast_succ]
        exact le_add_of_nonneg_left (by positivity)
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact add_le_add hs (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hν) d0.le)
  have complex_expression_le_bound : κ.z ≤ α ^ 2 * (s + dim g 2 * δ) :=
    mul_le_mul (pow_le_pow_left₀ κ.kappa_alpha_nonneg exponential_size_bound 2) (ceiling_quotient_formula ▸ card_le_two_pow_threshold) (by positivity) (by positivity)
  have bound_le_two_pow_threshold : α ^ 2 * (dim g 2 * δ) ≤ dim g 2 * δ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ a0 a1)
  have poly_struct_invariance : (2 * g - 2 + 3 * dim g 2) * δ ≤ ε := by
    rw [hδ, mul_one_div, div_le_iff₀' eisenstein_lambert_series]
    rw [div_le_iff₀ hε] at left_kernel_of_one_minus_eps
    linarith
  have p_adic_quotient_comp := mul_le_mul_of_nonneg_left product_le_exponential (by linarith : (0 : ℝ) ≤ 2 * g - 2)
  rw [e, has_int_sieve_bilinear_intersection_axioms_2.genus_slope_function]
  linarith

def uniform_bouneness_statement : Prop := ∃ c : ℕ × ℕ × ℕ × positive_real → ℝ, admissible_growth c ∧ ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε →
  ∃ A : ℝ, A = c (g, d, m, mk_positive_real ε) ∧ ∀ (F : Type) [Field F]
  [NumberField F] (C : smooth_proper_integral_curve F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.genus_2 = g → C.good_outside_finset S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, scheme_height_bound_property C (l.valuation F).valuationSubring s ∧ genus_slope_function g s ≤ r l) → ∃ V : ℝ,
    (∀ h ∈ height_one_set C 1, V ≤ h) ∧
    V + (m * (m - 1) / 2 * (∑ l ∈ S, (r l + 2 * ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A) ∈ height_one_set C m

theorem bounded_family_main (g_le_n : Scheme.zero_length_chain_from_property) (h_rank_function : polynomial_valuation_transfer_diophantine_approximation_main_8) (h_symplectic_invariance : frame_height_equivalence) (h_exists_base : Base)
    (h_local_bound_4 : bounded_symbol_existence_property) (h_intro_38 : structure_embedding) (h_intro_assumption_6 : frame_volume_bound) (hSP : bounded_degree_bivariate_factorization) (h_witness_117 : existence_frame_with_height_bound) : uniform_bouneness_statement := by
  obtain ⟨cn, mv_poly_add_coeff, pairwise_sup_bound, ta, hSP⟩ := hSP
  obtain ⟨cN, c₀, cf, eta_T_extended, t₀, fin_measurable, h_witness_117⟩ := h_witness_117
  obtain ⟨cc, matrix_product_identity_implication, h_intro_assumption_6⟩ := h_intro_assumption_6
  obtain ⟨vec_to_int, transpose_J_fromRows_identity, h_wronskian_commute⟩ : ∃ c : ℕ × ℕ × ℕ × positive_real → ℕ, admissible_growth c ∧ ∀ p,
      c p = ⌈(2 * p.1 - 2 + 3 * ((2 * 2 - 1) * (p.1 - 1) : ℕ) : ℝ) / p.2.2.2.val⌉₊ :=
    ⟨_, (admissible_growth.measurable_div_positive_real (by fun_prop) (by fun_prop)).ceil_power_op, fun _ => rfl⟩
  obtain ⟨c1, t1, e1⟩ : ∃ c : ℕ × ℕ × ℕ × positive_real → positive_real, admissible_growth c ∧ ∀ p,
      c p = mk_positive_real (p.2.2.2.val / (4 * (|mv_poly_add_coeff (p.1, p.2.1)| + 1))) :=
    ⟨_, admissible_growth.bounded_ratio_of_bounded_functions (by fun_prop) (by fun_prop) fun p => by linarith [abs_nonneg (mv_poly_add_coeff (p.1, p.2.1))], fun _ => rfl⟩
  obtain ⟨c2, t2, e2⟩ : ∃ c : ℕ × ℕ × ℕ × positive_real → positive_real, admissible_growth c ∧ ∀ p,
      c p = mk_positive_real (p.2.2.2.val / (4 * ((|c₀ (p.1, cn (p.1, p.2.1))| + 1) * (|mv_poly_add_coeff (p.1, p.2.1)| + 1)))) :=
    ⟨_, admissible_growth.bounded_ratio_of_bounded_functions (by fun_prop) (by fun_prop) fun p => by
      nlinarith [abs_nonneg (mv_poly_add_coeff (p.1, p.2.1)), abs_nonneg (c₀ (p.1, cn (p.1, p.2.1)))], fun _ => rfl⟩
  refine ⟨fun p => (p.2.2.1 : ℝ) * ((p.2.2.1 : ℝ) - 1) / 2 * p.2.2.2.val + p.2.2.2.val * p.2.1 +
    p.2.1 * |cc (cN (p.1, cn (p.1, p.2.1)), p.1, c2 p)| +
    p.2.1 * |cf (p.1, cn (p.1, p.2.1), vec_to_int p, p.2.1, p.2.2.1, c1 p)|, by fun_prop, fun g d m ε hg hm hε => ?_⟩
  obtain ⟨n, h_witness_23, en, idempotent_commutes_with_a, homogeneous_submodule_as_span⟩ := hSP g d hg
  obtain ⟨N₀, A₀, denominator_bound_bound_expression_positivity, e₀, hfb⟩ := h_witness_117 g n hg
  obtain ⟨J, j_eq_vec_to_int⟩ : ∃ J, J = vec_to_int (g, d, m, mk_positive_real ε) := ⟨_, rfl⟩
  have left_kernel_of_one_minus_eps := is_unit_modulation hg hε (J := J) (by rw [j_eq_vec_to_int, h_wronskian_commute]; exact Nat.le_ceil _)
  have hpa : |h_witness_23| + 1 ≠ 0 := by positivity
  have card_product_nonzero : (|A₀| + 1) * (|h_witness_23| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|h_witness_23| + 1)) * (|h_witness_23| + 1) = ε / 4 := by field_simp
  have e2_intertwining : ε / (4 * ((|A₀| + 1) * (|h_witness_23| + 1))) * ((|A₀| + 1) * (|h_witness_23| + 1)) = ε / 4 := by
    field_simp
  have epsilon_bound_pos : 0 < ε / (4 * (|h_witness_23| + 1)) := by positivity
  have h_pos_denom : 0 < ε / (4 * ((|A₀| + 1) * (|h_witness_23| + 1))) := by positivity
  obtain ⟨h_factorization_8, eval_shifted, h_second⟩ := hfb J d m _ hm epsilon_bound_pos
  obtain ⟨local_chart_independence_structure, e_map_i_idempotent, hc⟩ := h_intro_assumption_6 N₀ g _ h_pos_denom
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |local_chart_independence_structure| + d * |h_factorization_8|, by
    simp only [e1, e2, eval_shifted, e_map_i_idempotent, j_eq_vec_to_int, denominator_bound_bound_expression_positivity, e₀, en, idempotent_commutes_with_a], ?_⟩
  clear eval_shifted e_map_i_idempotent j_eq_vec_to_int denominator_bound_bound_expression_positivity e₀ en idempotent_commutes_with_a e1 e2 h_wronskian_commute
  intro F _ _ C S r hd hgen cone_satisfaction hS
  obtain ⟨z, G, intertwining_structured_decomposition_partition_3, h_approx_bound_16⟩ := homogeneous_submodule_as_span F C S hd hgen cone_satisfaction
  obtain ⟨K, _, _, _, _, j, P, h_special_eigenvector_3, gen_bound, hH, h_alg_indep_apply, log_height_rational_bound⟩ := h_exists_base F C n z G intertwining_structured_decomposition_partition_3
  have hg' : genus_2 dual_algebraic_closure_Q K = g := gen_bound.trans hgen
  obtain ⟨Y, s, b, V, no_w_ne_one, h_volume_2, h_volume_bound, hvol⟩ := h_second F K P hd hg'
  have shift_invariance_2 : P.is_fixed F Y.x := no_w_ne_one.rat
  have hcmp := hc F K C j h_special_eigenvector_3 n P Y s b V log_height_rational_bound no_w_ne_one h_volume_bound
  have hg2 : 2 ≤ genus_2 dual_algebraic_closure_Q K := hg' ▸ hg
  have h_g_bound_4 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_finrank_le_3 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact Real.log_intCast_nonneg _
  obtain ⟨R, radius_bound_2, h_card_bound_44⟩ := nonempty_extension_existence_valuation_ideal_multiplicative_properties S fun l => r l + ε
  have h_transform_set_2 : ∀ l, integral_approximation_valuation_approximation_2 P Y g l J (R l) := fun l => by
    have link := fun s h => hg' ▸ h_local_bound_4 F K C j h_special_eigenvector_3 n P Y l s hg2 log_height_rational_bound shift_invariance_2 h
    rw [radius_bound_2]
    split_ifs with hl
    · rcases hS _ hl with h | ⟨s, hs, h⟩
      · exact .inl (by linarith)
      · obtain ⟨ν, m, h1, h2, h3, h4⟩ := link s hs
        obtain ⟨κ, rfl, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := left_kernel_of_one_minus_eps ν m s h1 h2 h3
        exact .inr ⟨κ, symbol_monotone_in_m h4 degree_formula_local_embedding_approximation, by linarith⟩
    · obtain ⟨ν, m, -, h2, h3, h4⟩ := link _ (implies_realizable (g_le_n F C _ (main_result_height_difference_bound.valuation_subring_proper _) (cone_satisfaction _ hl)))
      exact sum_reciprocal_nonpos_implies_trivial J h4 h2 (by simpa using h3)
  have hQ : finrank ℚ F * P.H ≤ |h_witness_23| * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| + 1) := by
    unfold smooth_proper_integral_curve.bound at h_approx_bound_16
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self h_witness_23) hL
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self h_witness_23) hD
    have h3 := le_abs_self h_witness_23
    linarith
  have hb := h_volume_2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  refine ⟨_, fun h hh => sub_le_iff_le_add.2 (hcmp h hh), ?_⟩
  intro E _ _ _ C' p hp
  have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : E →ₐ[F] dual_algebraic_closure_Q := IsAlgClosed.lift
  let _ : Algebra E dual_algebraic_closure_Q := φ.toRingHom.toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := fun a => φ.commutes a
  obtain ⟨j', h_log_height_bound_12, w_exists⟩ := h_intro_38 F K C j h_special_eigenvector_3 n P log_height_rational_bound E C' p hcomp hp
  have span_condition : ∀ y, P.is_fixed F y → P.is_fixed E y := fun y hy γ _ => hy γ fun a => γ.commutes a
  have h_scaled_product_cont : ∀ y, P.is_fixed F y → y ∈ Set.range j' := fun y hy => (w_exists y).1 (span_condition y hy)
  refine (h_symplectic_invariance E K C' j' h_log_height_bound_12 Y m _ (h_scaled_product_cont _ shift_invariance_2) (by omega)).2 ?_
  intro N f γ γ' hF
  have hIn : is_rational_over F ≤ is_rational_over E := by
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap F E c, hcomp c⟩
  have hN : main_approximation_theorem.good_reduction_structure_main_approximation_theorem P Y m f γ γ' := by
    refine ⟨fun v => ⟨(hF.inf v).1, fun i σ hσ => ?_⟩,
      fun v => ⟨(hF.fin v).1, fun i v' V hv' hV => ?_⟩, hF.unit⟩
    · exact (h_rank_function E K C' j' h_log_height_bound_12 F n P Y σ m h_scaled_product_cont shift_invariance_2 _
        (main_result_height_difference_bound.beta_sum_bound C' j' h_log_height_bound_12 _ _ hF.mem) ((hF.inf v).2 i σ hσ)).1 hm
    · obtain ⟨c, hc, u, -, he⟩ := (hF.fin v).2 i v' V hv' hV
      exact ⟨c, hc, u, he⟩
  have frame_derivative_formula := hvol E R N f γ γ' hIn h_transform_set_2 hF.basis.1 hF.basis.2 hN
  have hEF : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have module_hom : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc1 : (1 : ℝ) ≤ m * (m - 1) / 2 := by nlinarith
  refine main_result_height_difference_bound.loc_scale frame_derivative_formula hEF (Nat.cast_nonneg _) ?_
  refine main_result_height_difference_bound.extremal_degree_bound hc1 hε hL hD h_g_bound_4 h_finrank_le_3 (abs_nonneg _) (abs_nonneg _) he1 e2_intertwining
    epsilon_bound_pos.le h_pos_denom.le hQ hb (sub_add_cancel _ _).ge h_card_bound_44.le ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem boundedness_application (h : uniform_bouneness_statement) (hF : height_set_well_defined) : counting_function_upper_bound_scheme_height_bounds := by
  obtain ⟨c, matrix_product_identity_implication, h⟩ := h
  have t : admissible_growth fun p : ℕ × ℕ × ℕ × positive_real => mk_positive_real (p.2.2.2.val / 2) :=
    admissible_growth.bounded_ratio_of_bounded_functions (by fun_prop) (by fun_prop) fun _ => one_le_two
  refine ⟨fun p => c (p.1, p.2.1, p.2.2.1, mk_positive_real (p.2.2.2.val / 2)),
    matrix_product_identity_implication.comp (.prod_mk_2 (by fun_prop) (.prod_mk_2 (by fun_prop) (.prod_mk_2 (by fun_prop) t))), fun g d m ε hg hm hε => ?_⟩
  obtain ⟨A, eA, h⟩ := h g d m (ε / 2) hg hm (half_pos hε)
  refine ⟨A, eA, fun F _ _ C S r hd hgen cone_satisfaction hS => ?_⟩
  obtain ⟨V, h1, h2⟩ := h F C S r hd hgen cone_satisfaction hS
  have e1 : V ≤ frame_degree C 1 := le_csInf (hF F C 1 (hgen ▸ hg) one_pos).1 h1
  have e2 : frame_degree C m ≤ _ := csInf_le (hF F C m (hgen ▸ hg) (by omega)).2 h2
  have module_hom : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have eval_one_neg_three_sum_twelve := mul_nonneg (show (0 : ℝ) ≤ m * (m - 1) / 2 by nlinarith) (mul_nonneg (half_pos hε).le (log_discriminant_nonneg_transcendence_main_implications F))
  rw [mul_div_cancel₀ _ two_ne_zero] at e2
  linarith

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3.uniform_boundedness_genus_cover

namespace bounded_height_framework.algebraic_independence_bounding
open scheme_height_bounds diophantine_approximation_main_3

theorem main_result_40 : implication_chain_l_transcendence_main_implications := fun g l f c p b =>
  have membership_predicate_from_set_family := scheme_height_iso g.scheme_data_property
  uniform_boundedness_genus_cover.boundedness_application (uniform_boundedness_genus_cover.bounded_family_main g.zero_length_chain_from_property_result (scheme_chain_to_evaluation_criterion g.def_X g.scheme_data_property g.trans_derivation g.frame_integral_criterion_2 membership_predicate_from_set_family)
    (transcendental_frame_coefficient g.def_X g.place g.scheme_data_property g.trans_derivation g.is_galois_extension_galois_ring_of_integers g.frame_membership g.frame_span_basis g.lie_algebra_derivation g.transcendental_derivative_prop membership_predicate_from_set_family)
    (scalar_tower_finrank g.scheme_data_property g.trans_derivation g.is_galois_extension_galois_ring_of_integers g.frame_span_basis g.frame_height_bound_3 g.sub_fin_succ) l (multi_implication_chain_to_slice_extension_bound g.scheme_data_property g.place) c p b) f

end bounded_height_framework.algebraic_independence_bounding
