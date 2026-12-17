import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

namespace main_result_height_difference_bound

theorem extremal_degree_bound {c ε L D vec_val_fin_to_nat_valued d a a0 H product_valuation_bound_relation_valuation_construction V h local_chart_independence_structure h_factorization_8 h_param_20 C_valuation_submodule_constructions_2 T κ e1 e2 : ℝ}
    (hc : 1 ≤ c) (hε : 0 < ε) (hL : 0 ≤ L) (hD : 0 ≤ D) (h_g_bound_4 : 0 < vec_val_fin_to_nat_valued) (h_finrank_le_3 : vec_val_fin_to_nat_valued ≤ d)
    (ha : 0 ≤ a) (ha0 : 0 ≤ a0)
    (he1 : e1 * (a + 1) = ε / 4) (e2_intertwining : e2 * ((a0 + 1) * (a + 1)) = ε / 4)
    (epsilon_bound_pos : 0 ≤ e1) (h_pos_denom : 0 ≤ e2)
    (hQ : vec_val_fin_to_nat_valued * H ≤ a * (L + D + 1)) (hb : product_valuation_bound_relation_valuation_construction ≤ a0 * (H + 1))
    (hV : vec_val_fin_to_nat_valued * V ≤ h + vec_val_fin_to_nat_valued * (e2 * product_valuation_bound_relation_valuation_construction + local_chart_independence_structure)) (hR : h_param_20 ≤ C_valuation_submodule_constructions_2) (hT : T = C_valuation_submodule_constructions_2 + ε * L) :
    vec_val_fin_to_nat_valued * (V + c * ((h_param_20 + (κ + e1) * D) / vec_val_fin_to_nat_valued + e1 * H) + h_factorization_8) ≤
      h + (c * (T + (κ + ε) * D) + (c * ε + ε * d + d * |local_chart_independence_structure| + d * |h_factorization_8|)) := by
  have key : vec_val_fin_to_nat_valued * (V + c * ((h_param_20 + (κ + e1) * D) / vec_val_fin_to_nat_valued + e1 * H) + h_factorization_8) =
      vec_val_fin_to_nat_valued * V + c * (h_param_20 + (κ + e1) * D) + c * e1 * (vec_val_fin_to_nat_valued * H) + vec_val_fin_to_nat_valued * h_factorization_8 := by
    field_simp
    ring
  rw [key, hT]
  have hc0 : 0 ≤ c := by linarith
  have log_ratio_nonneg : 0 ≤ L + D + 1 := by linarith
  have h_e1_a_le_eps : e1 * a ≤ ε / 4 := by nlinarith
  have one_lt_e : e1 ≤ ε / 4 := by nlinarith
  have h_product_bound : e2 * a0 * a ≤ ε / 4 := by
    have : a0 * a ≤ (a0 + 1) * (a + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this h_pos_denom]
  have h_e2_a0_le : e2 * a0 ≤ ε / 4 := by
    have : a0 ≤ (a0 + 1) * (a + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this h_pos_denom]
  have valuation_subring_matrix_transfer : vec_val_fin_to_nat_valued * e2 * product_valuation_bound_relation_valuation_construction ≤ vec_val_fin_to_nat_valued * e2 * (a0 * (H + 1)) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have lie_adjoint_and_bilinear_forms : e2 * a0 * (vec_val_fin_to_nat_valued * H) ≤ e2 * a0 * (a * (L + D + 1)) :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have gaussian_sum_period_domain : e2 * a0 * a * (L + D + 1) ≤ ε / 4 * (L + D + 1) :=
    mul_le_mul_of_nonneg_right h_product_bound log_ratio_nonneg
  have local_invariant_smooth : e2 * a0 * vec_val_fin_to_nat_valued ≤ ε / 4 * d := mul_le_mul h_e2_a0_le h_finrank_le_3 h_g_bound_4.le (by positivity)
  have almost_finite_zeros : c * e1 * (vec_val_fin_to_nat_valued * H) ≤ c * e1 * (a * (L + D + 1)) :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have intermediate_field_discriminant_bounds : c * (e1 * a) * (L + D + 1) ≤ c * (ε / 4) * (L + D + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_e1_a_le_eps hc0) log_ratio_nonneg
  have ts_bounded_diophantine : c * e1 * D ≤ c * (ε / 4) * D :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left one_lt_e hc0) hD
  have discriminant_log_bound_with_theta : vec_val_fin_to_nat_valued * local_chart_independence_structure ≤ d * |local_chart_independence_structure| := (mul_le_mul_of_nonneg_left (le_abs_self local_chart_independence_structure) h_g_bound_4.le).trans
    (mul_le_mul_of_nonneg_right h_finrank_le_3 (abs_nonneg _))
  have germ_transcendence_degree : vec_val_fin_to_nat_valued * h_factorization_8 ≤ d * |h_factorization_8| := (mul_le_mul_of_nonneg_left (le_abs_self h_factorization_8) h_g_bound_4.le).trans
    (mul_le_mul_of_nonneg_right h_finrank_le_3 (abs_nonneg _))
  have scaled_bound_le : c * h_param_20 ≤ c * C_valuation_submodule_constructions_2 := mul_le_mul_of_nonneg_left hR hc0
  have epsilon_scaled_bound : ε / 4 * (L + D + 1) ≤ c * (ε / 4) * (L + D + 1) :=
    mul_le_mul_of_nonneg_right (by nlinarith) log_ratio_nonneg
  have h_eps_d_nonneg : 0 ≤ ε * d := mul_nonneg hε.le (h_g_bound_4.le.trans h_finrank_le_3)
  have ring_hom_specialization : 0 ≤ c * ε * L := by positivity
  have h_nonneg_product_14 : 0 ≤ c * ε * D := by positivity
  have nonneg_product_5 : 0 ≤ c * ε := by positivity
  linarith

theorem loc_scale {v lift_to_zmod_p_pow vec_val_fin_to_nat_valued lift_upper_half_plane X Y : ℝ} (frame_derivative_formula : v ≤ lift_to_zmod_p_pow * X) (hE : lift_to_zmod_p_pow = vec_val_fin_to_nat_valued * lift_upper_half_plane) (heF : 0 ≤ lift_upper_half_plane)
    (hk : vec_val_fin_to_nat_valued * X ≤ Y) : v ≤ lift_upper_half_plane * Y := by
  rw [hE] at frame_derivative_formula
  have := mul_le_mul_of_nonneg_left hk heF
  linarith

theorem beta_sum_bound {E K : Type} [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K]
    (C : smooth_proper_integral_curve E) (j : C.field →+* K) (hl : canonical_submodule_pair C j) {N : ℕ} (c : Fin N → E)
    (f : Fin N → K) (hf : ∀ k, f k ∈ Set.range j) : (∑ k, up (c k) • f k) ∈ Set.range j := by
  rw [← RingHom.coe_range]
  refine Subring.sum_mem _ fun k _ => ?_
  obtain ⟨y, hy⟩ := hf k
  rw [Algebra.smul_def, ← hy, ← hl.1]
  exact j.range.mul_mem (j.mem_range_self _) (j.mem_range_self _)

theorem valuation_subring_proper {F : Type} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : (v.valuation F).valuationSubring ≠ ⊤ := by
  intro htop
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hmem : π⁻¹ ∈ (v.valuation F).valuationSubring := htop ▸ ValuationSubring.mem_top _
  rw [Valuation.mem_valuationSubring_iff, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg,
    WithZero.exp_le_one_iff] at hmem
  norm_num at hmem

theorem fin {F : Type} [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (m : ℕ) (B : ℝ)
    (hB : BddBelow (height_one_set C m)) (hN : (height_one_set C 1).Nonempty)
    (hmem : ∀ h ∈ height_one_set C 1, h + B ∈ height_one_set C m) : frame_degree C m - frame_degree C 1 ≤ B := by
  have : frame_degree C m - B ≤ frame_degree C 1 := by
    apply le_csInf hN
    intro h hh
    have := csInf_le hB (hmem h hh)
    unfold frame_degree
    linarith
  linarith

theorem nonempty_extension_existence_valuation_ideal_multiplicative_properties {F : Type} [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (r : IsDedekindDomain.HeightOneSpectrum (𝓞 F) → ℕ) : ∃ R : FinitePlace F →₀ ℕ,
      (∀ l, R l = if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) ∧
      R.sum (fun l k => (k : ℝ) * index_shift_fn l) =
        ∑ l ∈ S, (r l : ℝ) * Real.log (Ideal.absNorm l.asIdeal) := by
  let emb : IsDedekindDomain.HeightOneSpectrum (𝓞 F) ↪ FinitePlace F :=
    ⟨FinitePlace.mk, fun a a' h => by
      simpa [FinitePlace.maximalIdeal_mk] using congrArg FinitePlace.maximalIdeal h⟩
  let f : FinitePlace F → ℕ := fun l => if l.maximalIdeal ∈ S then r l.maximalIdeal else 0
  have hf : ∀ l, f l ≠ 0 → l ∈ S.map emb := by
    intro l hl
    by_cases h : l.maximalIdeal ∈ S
    · exact Finset.mem_map.2 ⟨_, h, FinitePlace.mk_maximalIdeal l⟩
    · simp [f, h] at hl
  refine ⟨Finsupp.onFinset _ f hf, fun l => Finsupp.onFinset_apply, ?_⟩
  rw [Finsupp.onFinset_sum hf (fun _ => by simp), Finset.sum_map]
  refine Finset.sum_congr rfl fun v frame_derivative_formula => ?_
  have he : emb v = FinitePlace.mk v := rfl
  rw [he]
  simp [f, index_shift_fn, FinitePlace.maximalIdeal_mk, frame_derivative_formula]

end main_result_height_difference_bound

theorem main_result_height_difference_bound : prop_longest_chain_to := by
  intro intro_vars_2 g_le_n h_rank_function h_symplectic_invariance h_exists_base h_local_bound_4 h_intro_38 h_intro_assumption_6 hDF hSP h_witness_117 g d m ε hg hm hε
  obtain ⟨n, h_witness_23, homogeneous_submodule_as_span⟩ := hSP g hg d
  obtain ⟨N₀, A₀, hfb⟩ := h_witness_117 g n hg
  have hpa : |h_witness_23| + 1 ≠ 0 := by positivity
  have card_product_nonzero : (|A₀| + 1) * (|h_witness_23| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|h_witness_23| + 1)) * (|h_witness_23| + 1) = ε / 4 := by field_simp
  have e2_intertwining : ε / (4 * ((|A₀| + 1) * (|h_witness_23| + 1))) * ((|A₀| + 1) * (|h_witness_23| + 1)) = ε / 4 := by
    field_simp
  have epsilon_bound_pos : 0 < ε / (4 * (|h_witness_23| + 1)) := by positivity
  have h_pos_denom : 0 < ε / (4 * ((|A₀| + 1) * (|h_witness_23| + 1))) := by positivity
  obtain ⟨h_factorization_8, h_second⟩ := hfb d m _ hm epsilon_bound_pos
  obtain ⟨local_chart_independence_structure, hc⟩ := h_intro_assumption_6 N₀ g _ h_pos_denom
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |local_chart_independence_structure| + d * |h_factorization_8|, ?_⟩
  intro F _ _ C S r hd hgen cone_satisfaction hS
  obtain ⟨z, G, intertwining_structured_decomposition_partition_3, h_approx_bound_16⟩ := homogeneous_submodule_as_span F C S hd hgen cone_satisfaction
  obtain ⟨K, _, _, _, _, j, P, h_special_eigenvector_3, gen_bound, hH, h_alg_indep_apply, log_height_rational_bound⟩ := h_exists_base F C n z G intertwining_structured_decomposition_partition_3
  have hg' : genus_2 dual_algebraic_closure_Q K = g := gen_bound.trans hgen
  obtain ⟨Y, s, b, V, no_w_ne_one, h_volume_2, h_volume_bound, hvol⟩ := h_second F K P hd hg'
  have shift_invariance_2 : P.is_fixed F Y.x := no_w_ne_one.rat
  have hcmp := hc F K C j h_special_eigenvector_3 n P Y s b V log_height_rational_bound no_w_ne_one h_volume_bound
  have g_plus_two_le_error : 2 ≤ C.genus_2 := hgen ▸ hg
  have hg2 : 2 ≤ genus_2 dual_algebraic_closure_Q K := hg' ▸ hg
  have h_g_bound_4 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_finrank_le_3 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact Real.log_intCast_nonneg _
  obtain ⟨R, radius_bound_2, h_card_bound_44⟩ := main_result_height_difference_bound.nonempty_extension_existence_valuation_ideal_multiplicative_properties S r
  have h_transform_set_2 : ∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, special_place_condition P Y g l ν ∧ 3 * ν ≤ R l := by
    intro l
    by_cases hl : l.maximalIdeal ∈ S
    · have r_l_eq_maximal_ideal : R l = r l.maximalIdeal := by simp [radius_bound_2, hl]
      rw [r_l_eq_maximal_ideal]
      rcases hS _ hl with h | ⟨ν, hν, h3⟩
      · exact Or.inl h
      · refine Or.inr ⟨ν, ?_, h3⟩
        rw [← hg']
        exact h_local_bound_4 F K C j h_special_eigenvector_3 n P Y l ν hg2 log_height_rational_bound shift_invariance_2 hν
    · refine Or.inr ⟨0, ?_, by simp [radius_bound_2, hl]⟩
      rw [← hg']
      exact h_local_bound_4 F K C j h_special_eigenvector_3 n P Y l 0 hg2 log_height_rational_bound shift_invariance_2
        (g_le_n F C _ (main_result_height_difference_bound.valuation_subring_proper _) (cone_satisfaction _ hl))
  apply main_result_height_difference_bound.fin C m _ (hDF F C m g_plus_two_le_error (by omega)).2 (hDF F C 1 g_plus_two_le_error one_pos).1
  intro h hh E _ _ _ C' p hp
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
  have frame_derivative_formula := hvol E Y R N f γ γ' hIn shift_invariance_2 h_transform_set_2 hF.basis.1 hF.basis.2 hN
  have hEF : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have module_hom : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc1 : (1 : ℝ) ≤ m * (m - 1) / 2 := by nlinarith
  refine main_result_height_difference_bound.loc_scale frame_derivative_formula hEF (Nat.cast_nonneg _) ?_
  refine main_result_height_difference_bound.extremal_degree_bound hc1 hε hL hD h_g_bound_4 h_finrank_le_3 (abs_nonneg _) (abs_nonneg _) he1 e2_intertwining
    epsilon_bound_pos.le h_pos_denom.le ?_ ?_ (hcmp h hh) h_card_bound_44.le ?_
  · unfold smooth_proper_integral_curve.bound at h_approx_bound_16
    try simp only [main_approximation_theorem.safe_pair_index]
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self h_witness_23) hL
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self h_witness_23) hD
    have h3 := le_abs_self h_witness_23
    nlinarith
  · exact h_volume_2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
