module
public import Proofs.power_basis_height_bound

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition

open NumberField Module
open scoped nonZeroDivisors

theorem norm_structure_quotient_norm_decomposition.nonneg_order_subring {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E]
    [Module K E] (N : norm_structure_quotient_norm_decomposition K E) (w : InfinitePlace K) (s : E) : 0 ≤ N.toFun w s := by
  have h0 : N.toFun w 0 = 0 := by
    have := N.smul w 0 0
    simpa using this
  have hneg : N.toFun w (-s) = N.toFun w s := by
    have h1 : w (-1 : K) = 1 := by rw [← InfinitePlace.norm_embedding_eq]; simp
    have := N.smul w (-1) s
    rw [h1, one_mul, neg_one_smul] at this
    exact this
  have := N.add_le w s (-s)
  rw [add_neg_cancel, h0, hneg] at this
  linarith

theorem discriminant_natAbs_at_least_one (K : Type*) [Field K] [NumberField K] :
    (1 : ℝ) ≤ ((discr K).natAbs : ℝ) := by
  have : 1 ≤ (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  exact_mod_cast this

theorem uniform_bound_existence_from_six_hypotheses (hP : exists_power_of_two_generator_bound) (hR : embeddings_span_power_basis)
    (hW : height_bound_implies_lattice_bound) (hA : height_bound_implies_pow_bound)
    (hS : lattice_bound_implies_minkowski_bound_quotient_norm_decomposition_3) (hC : geometric_sum_polynomial_bound) : uniform_bound_existence_statement_quotient_norm_decomposition_3 := by
  choose c hc using hC
  refine ⟨c, fun K _ _ => ?_⟩
  obtain ⟨θ, hθ, hH⟩ := hP K
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hW' := hW hR K θ _ hθ hH
  refine ⟨1 + ∑ i ∈ Finset.range (finrank ℚ K),
    ((2 : ℝ) ^ (finrank ℚ K + 1) * ((discr K).natAbs : ℝ)) ^ i, ?_, ?_, hW',
    hA hR K θ _ hθ hH, hS K _ hW'⟩
  · have : 0 ≤ ∑ i ∈ Finset.range (finrank ℚ K),
        ((2 : ℝ) ^ (finrank ℚ K + 1) * ((discr K).natAbs : ℝ)) ^ i :=
      Finset.sum_nonneg fun i _ => by positivity
    linarith
  · exact hc (finrank ℚ K) _ hD

theorem existence_of_bounded_basis_and_constants (h_intro_var_53 : minkowski_type_existence_statement) (h_has_fderiv : uniform_bound_existence_statement_quotient_norm_decomposition_3) (hCD : integral_clearing_denominator_quotient_norm_decomposition_2)
    (h_surj_9 : exists_minimal_vector_norm_bound) (complex_structure_sq : fractional_ideal_integrality_quotient_norm_decomposition_2) (h_height_bound_33 : norm_bound_from_fractional_ideal_quotient_norm_decomposition_2) (h_sign_map : quotient_norm_decomposition_2)
    (lattice_eq_2 : inductive_step_norm_bound) (h_log_le : algebraicity_preservation_2) (h_intro_var2 : coefficient_bound_from_basis) (h_mem_filter_6 : product_integrality_from_factors_quotient_norm_decomposition_2)
    (hCS : uniform_polynomial_bound_existence_quotient_norm_decomposition) (m : ℕ) : ∀ d : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K = d → ∀ (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
      [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E], finrank K E = m →
      ∀ (N : norm_structure_quotient_norm_decomposition K E) (M : Submodule (𝓞 K) E), M.FG →
      Submodule.span K (M : Set E) = ⊤ →
      ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι K E) (lam : ι → ℝ) (N₀ : ℕ) (C : ℝ),
        reduced_basis_structure N M b lam N₀ C ∧ 1 ≤ C ∧
        (N₀ : ℝ) ≤ c * ((discr K).natAbs : ℝ) ^ c ∧ C ≤ c * ((discr K).natAbs : ℝ) ^ c := by
  obtain ⟨obtain_pair_2, h_card_bound_17⟩ := h_has_fderiv
  induction m with
  | zero =>
    intro d
    refine ⟨1, fun K _ _ _ E _ _ _ _ _ hE N M _ _ => ?_⟩
    have hD := discriminant_natAbs_at_least_one K
    refine ⟨Fin 0, inferInstance, Module.finBasisOfFinrankEq K E hE, fun _ => 1, 1, 1,
      ⟨fun a => a.elim0, fun a => a.elim0, le_rfl, fun _ _ a => a.elim0, fun a => a.elim0,
        fun a => a.elim0⟩, le_rfl, ?_, ?_⟩ <;> simpa using hD
  | succ m ih =>
    intro d
    obtain ⟨c', hc'⟩ := ih d
    obtain ⟨c, hc⟩ := hCS d m (obtain_pair_2 d) c'
    refine ⟨c, fun K _ _ hd E _ _ _ _ _ hE N M hFG h_deformation => ?_⟩
    have hD := discriminant_natAbs_at_least_one K
    set D : ℝ := ((discr K).natAbs : ℝ) with hd_def
    have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hE]; omega)
    obtain ⟨f, hfM, rational_in_zmultiples_implies_zero, lam, is_homogeneous_2, h_deriv_ne, exists_orthogonal_nilpotent_element⟩ := h_surj_9 hCD K E N M hFG h_deformation hnt
    obtain ⟨I, I₁, h_ideal_exists_2, hI₁, hnorm, hint⟩ := complex_structure_sq hCD K E M f hFG hfM rational_in_zmultiples_implies_zero
    obtain ⟨h_orthogonal_3, h_u_exists_4⟩ := h_height_bound_33 h_intro_var_53 K E N M f lam I I₁ rational_in_zmultiples_implies_zero is_homogeneous_2 h_ideal_exists_2 hnorm h_deriv_ne exists_orthogonal_nilpotent_element
    obtain ⟨N', integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := h_sign_map K E N f
    have h_k_exists : finrank K (E ⧸ Submodule.span K {f}) = m := by
      have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span K {f})
      rw [finrank_span_singleton rational_in_zmultiples_implies_zero, hE] at h1
      omega
    have fg_instance : (quotient_submodule_map M f).FG := hFG.map _
    have h_b_prime :
        Submodule.span K (quotient_submodule_map M f : Set (E ⧸ Submodule.span K {f})) = ⊤ := by
      have hcoe : (quotient_submodule_map M f : Set (E ⧸ Submodule.span K {f})) =
          (Submodule.span K {f}).mkQ '' (M : Set E) := by
        simp [quotient_submodule_map]
      rw [hcoe, Submodule.span_image, h_deformation, Submodule.map_top, Submodule.range_mkQ]
    obtain ⟨ι, hι, b', h_poly_witness, I', C', h_map_degree, h_witness_cond, h_index_bound_2, last_obtain⟩ :=
      hc' K hd (E ⧸ Submodule.span K {f}) h_k_exists N' (quotient_submodule_map M f) fg_instance h_b_prime
    obtain ⟨h_witness_60, h_norm_pos_2, decomp_fourth, hint', obtain_witness_3, h_final⟩ := h_map_degree
    obtain ⟨κ, h_kappa_ge_one, h_kappa_prop_2, h_intro_var_34, h_w_bound_2, -⟩ := h_card_bound_17 K
    rw [hd] at h_kappa_prop_2 h_w_bound_2
    have hcard : Fintype.card ι = m := by
      rw [← h_k_exists, Module.finrank_eq_card_basis b']
    obtain ⟨b, corollary_Q, h_b_exists_5, bm_def, h_final_witness⟩ := h_log_le K E N M f κ N' b' h_intro_var_34 hfM rational_in_zmultiples_implies_zero norm_inv_two_rat_le_one h_witness_60
    set Q : ℕ := ⌈8 * κ⌉₊ ^ d with hQ
    have ideal_restriction_norm_bound : ∀ a, lam ≤ 8 * Q * C' * h_poly_witness a := by
      intro a
      have b_mem_m : b (some a) ∈ M := bm_def _
      have hsn : b (some a) ∉ Submodule.span K {f} := by
        intro hmem
        have : (Submodule.span K {f}).mkQ (b (some a)) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr hmem
        rw [h_b_exists_5 a] at this
        exact b'.ne_zero a this
      choose t ht using fun w => norm_inv_two_rat_le_one w (b (some a))
      obtain ⟨w, hw⟩ := lattice_eq_2 K E N M Q f lam h_w_bound_2 hfM h_deriv_ne exists_orthogonal_nilpotent_element (b (some a)) b_mem_m hsn t
      have ht := ht w
      rw [h_b_exists_5 a] at ht
      have bound_monotone_exponent := (obtain_witness_3 a w).2
      have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      nlinarith
    have h_nonneg_c_prime : (0 : ℝ) ≤ C' := by linarith
    have h_nonneg_expression : (0 : ℝ) ≤ κ := by linarith
    set C'' : ℝ := (2 + 8 * (Q : ℝ) * κ) * C' with hC''
    have h_c''_ge_one : 1 ≤ C'' := by
      have : (0 : ℝ) ≤ 8 * (Q : ℝ) * κ := by positivity
      nlinarith
    have hlift : ∀ a w, N.toFun w (b (some a)) ≤ C'' * h_poly_witness a := by
      intro a w
      have h1 := h_final_witness a w
      have h2 := (obtain_witness_3 a w).2
      have h3 := h_deriv_ne w
      have h4 := ideal_restriction_norm_bound a
      have hla := h_norm_pos_2 a
      calc N.toFun w (b (some a)) ≤ 2 * N'.toFun w (b' a) + κ * N.toFun w f := h1
        _ ≤ 2 * (C' * h_poly_witness a) + κ * lam := by gcongr
        _ ≤ 2 * (C' * h_poly_witness a) + κ * (8 * Q * C' * h_poly_witness a) := by gcongr
        _ = C'' * h_poly_witness a := by rw [hC'']; ring
    set δ : ℝ := 2 ^ d * D with hδ
    have hδ1 : 1 ≤ δ := by
      have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
      nlinarith
    rw [hd] at h_orthogonal_3 h_u_exists_4
    subst corollary_Q
    have h_matrix_identity_2 := h_intro_var2 K E N b N' b' h_poly_witness lam δ C' C'' integral_valued_implies_bounded_denominator h_b_exists_5 h_norm_pos_2 is_homogeneous_2 h_nonneg_c_prime (by linarith)
      h_final h_u_exists_4 hlift
    have hint_2 := h_mem_filter_6 K E M b b' I₁ I' bm_def h_b_exists_5 (fun a ha => hint a ((h_ideal_exists_2 a).2 ha)) hint'
    rw [hcard] at h_matrix_identity_2
    set C : ℝ := δ * (1 + (m : ℝ) * C' * C'') with h_c_def_3
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h_delta_le_c : δ ≤ C := by
      have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
      nlinarith
    have spectrum_map_comp : 1 ≤ C := le_trans hδ1 h_delta_le_c
    have product_le_constant : ∀ a : ι, C' * C'' ≤ C := by
      intro a
      have hm1 : (1 : ℝ) ≤ m := by
        have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
        rw [hcard] at this
        exact_mod_cast this
      have h1 : C' * C'' ≤ (m : ℝ) * C' * C'' := by
        have : 0 ≤ C' * C'' := by positivity
        nlinarith
      have h2 : (m : ℝ) * C' * C'' ≤ C := by
        have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
        nlinarith
      linarith
    have h_c_prime_le_c : ∀ a : ι, C' ≤ C := fun a => by nlinarith [product_le_constant a]
    have bound_by_c : ∀ a : ι, C'' ≤ C := fun a => by nlinarith [product_le_constant a]
    have hN := N.nonneg_order_subring
    refine ⟨Option ι, inferInstance, b, fun o => o.elim lam h_poly_witness, I₁ * I', C,
      ⟨bm_def, ?_, ?_, ?_, ?_, ?_⟩, spectrum_map_comp, ?_, ?_⟩
    · rintro (_ | a)
      · exact is_homogeneous_2
      · exact h_norm_pos_2 a
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · exact hint_2
    · rintro (_ | a) w
      · refine ⟨?_, ?_⟩
        · change lam / C ≤ N.toFun w (b none)
          rw [div_le_iff₀ (by linarith)]
          have h1 := h_u_exists_4 w
          have h2 : δ * N.toFun w (b none) ≤ C * N.toFun w (b none) :=
            mul_le_mul_of_nonneg_right h_delta_le_c (hN _ _)
          linarith
        · change N.toFun w (b none) ≤ C * lam
          have h1 := h_deriv_ne w
          have h2 : lam ≤ C * lam := le_mul_of_one_le_left is_homogeneous_2.le spectrum_map_comp
          linarith
      · refine ⟨?_, ?_⟩
        · change h_poly_witness a / C ≤ N.toFun w (b (some a))
          have h1 := (obtain_witness_3 a w).1
          have h2 := integral_valued_implies_bounded_denominator w (b (some a))
          rw [h_b_exists_5 a] at h2
          have h3 : h_poly_witness a / C ≤ h_poly_witness a / C' :=
            div_le_div_of_nonneg_left (h_norm_pos_2 a).le (by linarith) (h_c_prime_le_c a)
          linarith
        · change N.toFun w (b (some a)) ≤ C * h_poly_witness a
          exact le_trans (hlift a w) (mul_le_mul_of_nonneg_right (bound_by_c a) (h_norm_pos_2 a).le)
    · rintro (_ | a) w s
      · exact (h_matrix_identity_2 w s).1
      · change w (b.repr s (some a)) ≤ C * N.toFun w s / h_poly_witness a
        have h1 := (h_matrix_identity_2 w s).2 a
        have h2 : C' * N.toFun w s / h_poly_witness a ≤ C * N.toFun w s / h_poly_witness a :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h_c_prime_le_c a) (hN w s)) (h_norm_pos_2 a).le
        linarith
    · have h := (hc ((discr K).natAbs) (Int.natAbs_pos.mpr (discr_ne_zero K)) κ C' h_kappa_ge_one h_kappa_prop_2 h_witness_cond
        last_obtain).2
      have h_i1_nonneg : (0 : ℝ) ≤ I₁ := Nat.cast_nonneg _
      have h_intermediate_field : (0 : ℝ) ≤ I' := Nat.cast_nonneg _
      rw [Nat.cast_mul]
      exact le_trans (mul_le_mul h_orthogonal_3 h_index_bound_2 h_intermediate_field (by positivity)) h
    · have h := (hc ((discr K).natAbs) (Int.natAbs_pos.mpr (discr_ne_zero K)) κ C' h_kappa_ge_one h_kappa_prop_2 h_witness_cond
        last_obtain).1
      exact h

theorem torsion_module_structure_from_bounds (h_intro_var_53 : minkowski_type_existence_statement) (h_has_fderiv : uniform_bound_existence_statement_quotient_norm_decomposition_3) (hCD : integral_clearing_denominator_quotient_norm_decomposition_2)
    (h_surj_9 : exists_minimal_vector_norm_bound) (complex_structure_sq : fractional_ideal_integrality_quotient_norm_decomposition_2) (h_height_bound_33 : norm_bound_from_fractional_ideal_quotient_norm_decomposition_2) (h_sign_map : quotient_norm_decomposition_2)
    (lattice_eq_2 : inductive_step_norm_bound) (h_log_le : algebraicity_preservation_2) (h_intro_var2 : coefficient_bound_from_basis) (h_mem_filter_6 : product_integrality_from_factors_quotient_norm_decomposition_2)
    (hCS : uniform_polynomial_bound_existence_quotient_norm_decomposition) : torsion_module_structure := by
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := existence_of_bounded_basis_and_constants h_intro_var_53 h_has_fderiv hCD h_surj_9 complex_structure_sq h_height_bound_33 h_sign_map lattice_eq_2 h_log_le h_intro_var2 h_mem_filter_6 hCS
  choose c hc using nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  refine ⟨fun m d => c m d ^ 2 + 2 * c m d, fun K _ _ E _ _ _ _ _ N M hFG h_deformation => ?_⟩
  have hD := discriminant_natAbs_at_least_one K
  obtain ⟨ι, hι, b, lam, N₀, C, h_main_bound_4, spectrum_map_comp, hN₀, hC⟩ :=
    hc (finrank K E) (finrank ℚ K) K rfl E rfl N M hFG h_deformation
  obtain ⟨bm_def, is_homogeneous_2, h_one_le_rpow, hint, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, h_matrix_identity_2⟩ := h_main_bound_4
  have hcard : Fintype.card ι = finrank K E := (Module.finrank_eq_card_basis b).symm
  let e : ι ≃ Fin (finrank K E) := Fintype.equivFinOfCardEq hcard
  set c₀ := c (finrank K E) (finrank ℚ K)
  have h_det_norm_lower_bound : (c₀ : ℝ) * ((discr K).natAbs : ℝ) ^ c₀ ≤
      ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) := by
    have h1 : (c₀ : ℝ) ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) := by
      have : c₀ ≤ c₀ ^ 2 + 2 * c₀ := by nlinarith
      exact_mod_cast this
    have h2 : ((discr K).natAbs : ℝ) ^ c₀ ≤ ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) :=
      pow_le_pow_right₀ hD (by nlinarith)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  refine ⟨b.reindex e, fun a => C * lam (e.symm a), N₀, C ^ 2, fun a => ?_, fun a => ?_,
    by omega, fun s hs a => ?_, fun a w => ?_, fun a w s => ?_, le_trans hN₀ h_det_norm_lower_bound, ?_⟩
  · rw [Basis.reindex_apply]; exact bm_def _
  · exact mul_pos (by linarith) (is_homogeneous_2 _)
  · rw [Basis.repr_reindex_apply]; exact hint s hs _
  · rw [Basis.reindex_apply]; exact (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ w).2
  · rw [Basis.repr_reindex_apply]
    have h := h_matrix_identity_2 (e.symm a) w s
    have hl := is_homogeneous_2 (e.symm a)
    rw [le_div_iff₀ hl] at h
    have valuation_compat_4 : (0 : ℝ) ≤ C := by linarith
    calc w (b.repr s (e.symm a)) * (C * lam (e.symm a))
        = C * (w (b.repr s (e.symm a)) * lam (e.symm a)) := by ring
      _ ≤ C * (C * N.toFun w s) := mul_le_mul_of_nonneg_left h valuation_compat_4
      _ = C ^ 2 * N.toFun w s := by ring
  · have valuation_compat_4 : (0 : ℝ) ≤ C := by linarith
    have h1 : C ^ 2 ≤ ((c₀ : ℝ) *     ((discr K).natAbs : ℝ) ^ c₀) ^ 2 := pow_le_pow_left₀ valuation_compat_4 hC 2
    have h2 : ((c₀ : ℝ) * ((discr     K).natAbs : ℝ) ^ c₀) ^ 2 ≤
        ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ)   * ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) := by
      rw [mul_pow, ← pow_mul]
      have h3 : ((c₀ : ℝ)) ^ 2 ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) := by push_cast; nlinarith
      have h4 : ((discr K).natAbs     : ℝ) ^ (c₀ * 2) ≤ ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) :=
        pow_le_pow_right₀ hD (by nlinarith)
      exact mul_le_mul h3 h4 (by positivity) (by positivity)
    exact le_trans h1 h2

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition
