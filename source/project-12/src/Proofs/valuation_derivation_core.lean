import Proofs.valuation_derivation_props
import Proofs.valuation_weight_residue

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

theorem eighth_power_injective_char2 {κ : Type} [Field κ] (two : (2 : κ) = 0) {x y : κ} (e : x ^ 8 = y ^ 8) : x = y :=
  sub_eq_zero.1 (pow_eq_zero_iff (by norm_num : 8 ≠ 0) |>.1 (by c2 two, e))
theorem valuation_coefficient_bound_valuation_derivation_core {F : Type} [Field F] {w : Valuation F Γ} {c : Fin 4 → F} (h : ¬ valuation_family_main_theorem.term_qmmesj w c < 1) (i : Fin 4) :
    w (c i) ≤ max (w (c 0)) (w (c 1)) := by
  refine le_of_not_gt fun b => h ?_
  have b' := b.trans_le (each_entry_le_max_valuation w c i)
  exact (div_lt_one₀ (zero_le'.trans_lt b')).2 b'

theorem main_valuation_derivation_result (p1 : h_permutation_agree.valuation_subring_matrix_transfer) (p2 : h_permutation_agree.lie_adjoint_and_bilinear_forms) (hg : h_permutation_agree.valuation_structure_valuation_core_properties) : h_permutation_agree.main_prop_valuation_derivation_core_6 := by
  rintro K F _ _ _ _ _ _ D S a ζ X drop_first_var_aeval sc_nnreal h2 hζ hs - hN hd hO hk bound_on_bind_one_pow_lie_lattice_entry_bounds t0 candidate_list s0 sd ⟨w, hw, he⟩
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have iota_pow_eight : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have degree_triple := hs.ne 3
  have ev_negation_identity : ∀ v : Valuation F Γ, 0 < v (a 3) := fun v => zero_lt_iff.2 (v.ne_zero_iff.2 degree_triple)
  have transcendence_basis_card_le_generating_set : ∀ {c : K}, ‖c‖ ≤ 1 → S.base_valuation (algebraMap K F c) ≤ 1 := fun {c} h => by
    simpa using (hN c 1).2 (by simpa using h)
  have h_kronecker_lt_one : ∀ {c : K}, S.base_valuation (algebraMap K F c) < 1 ↔ ‖c‖ < 1 := fun {c} => by
    rw [← not_le, ← not_le, not_iff_not]; simpa using hN 1 c
  have t1 : S.base_valuation (a 1 / a 3) = 1 := he.eq_one_iff_eq_one.2 (valuation_unit_sends_to_one hw)
  have tail_span : ∀ c : K, ¬ S.base_valuation (a 1 / a 3 - algebraMap K F c) < 1 := fun c b => by
    have := hw.2 (Polynomial.X - Polynomial.C c)
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
    refine (he.lt_one_iff_lt_one.1 b).not_ge ?_
    rw [this]
    refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
    simp
  obtain ⟨d, moller_character_formula⟩ : ∃ d, S.w d (a 1 / a 3) < 1 := by
    by_contra b
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3)⁻¹ fun d => by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_gt fun z => b ⟨d, z⟩)
    have c1 : S.base_valuation (algebraMap K F c) = 1 := by
      rw [Valuation.map_sub_swap] at hc
      rw [S.base_valuation.map_eq_of_sub_lt (by rwa [map_inv₀, t1, inv_one]), map_inv₀, t1, inv_one]
    have c0 : algebraMap K F c ≠ 0 := fun z => by simp [z] at c1
    have index_three := div_ne_zero (hs.ne 1) degree_triple
    refine tail_span c⁻¹ ?_
    rw [map_inv₀, show a 1 / a 3 - (algebraMap K F c)⁻¹ =
      -(((a 1 / a 3)⁻¹ - algebraMap K F c) * (a 1 / a 3) * (algebraMap K F c)⁻¹) by
        generalize a 1 / a 3 = t at index_three; field_simp; ring,
      Valuation.map_neg, map_mul, map_mul, t1, map_inv₀ S.base_valuation, c1, inv_one, mul_one, mul_one]
    exact hc
  obtain ⟨u0, primrec_snd_unpair⟩ : S.w d (a 0) = S.w d (a 3) ∧ S.w d (a 2) = S.w d (a 3) := by
    have implies_E := (p1 K F D _ _ a _ X (lt_one_implies_w_lt_one S d two_has_norm_lt_one) iota_pow_eight hs (hO d)).1
    have wz : S.w d (algebraMap K F ζ) = 1 := (pow_eq_one_iff_of_nonneg zero_le' (by norm_num : 8 ≠ 0)).1 (by
      rw [← map_pow, iota_pow_eight, Valuation.map_neg, map_one])
    rw [map_div₀, div_lt_one₀ (ev_negation_identity _)] at moller_character_formula
    have g23_has_valuation_one : S.w d (a 3) ≤ max (S.w d (a 0)) (S.w d (a 1)) := valuation_coefficient_bound_valuation_derivation_core (implies_E (0, false)) 3
    have product_le_exponential : S.w d (a 0) ≤ max (S.w d (a 1)) (S.w d (a 3)) := valuation_coefficient_bound_valuation_derivation_core (implies_E (1, true)) 2
    have card_le_two_pow_threshold : S.w d (a 2) ≤ max (S.w d (a 1)) (S.w d (a 3)) := valuation_coefficient_bound_valuation_derivation_core (implies_E (1, true)) 3
    have complex_expression_le_bound : S.w d (algebraMap K F ζ * a 3) ≤ max (S.w d (a 2)) (S.w d (algebraMap K F ζ * a 1)) :=
      valuation_coefficient_bound_valuation_derivation_core (implies_E (2, true)) 3
    rw [map_mul, map_mul, wz, one_mul, one_mul] at complex_expression_le_bound
    rw [max_eq_right moller_character_formula.le] at product_le_exponential card_le_two_pow_threshold
    exact ⟨le_antisymm product_le_exponential ((le_max_iff.1 g23_has_valuation_one).resolve_right moller_character_formula.not_ge),
      le_antisymm card_le_two_pow_threshold ((le_max_iff.1 complex_expression_le_bound).resolve_right moller_character_formula.not_ge)⟩
  have main_vanishing_theorem_polynomial_vanishing_conditions : ∀ i, S.base_valuation (a i) = S.base_valuation (a 3) := fun i => by
    fin_cases i
    · exact le_antisymm (w_monotone_in_direction S d u0.le) (w_monotone_in_direction S d u0.ge)
    · rwa [map_div₀, div_eq_one_iff_eq (ev_negation_identity _).ne'] at t1
    · exact le_antisymm (w_monotone_in_direction S d primrec_snd_unpair.le) (w_monotone_in_direction S d primrec_snd_unpair.ge)
    · rfl
  have top : ∀ v : Valuation F Γ, (∀ i, v (a i) = v (a 3)) → ∀ i, v (a i) = norm_sup v a := fun v h i => by
    obtain ⟨j, hj⟩ := max_valuation_attained_valuation_derivation_core_3 v a
    rw [← hj, h, h j]
  have all := top _ main_vanishing_theorem_polynomial_vanishing_conditions
  have one : ∀ i, S.base_valuation (a i / a 3) = 1 := fun i => by rw [map_div₀, main_vanishing_theorem_polynomial_vanishing_conditions, div_self (ev_negation_identity _).ne']
  have nd : ∀ i j, ‖sc_nnreal j - sc_nnreal i‖ ≤ max ‖sc_nnreal j‖ ‖sc_nnreal i‖ := fun i j => by
    rw [sub_eq_add_neg, ← norm_neg (sc_nnreal i)]; exact IsUltrametricDist.norm_add_le_max _ _
  obtain ⟨algebra_map_ne_zero, sigma_tendsto_at_top⟩ : algebraMap K F drop_first_var_aeval ≠ 0 ∧ ¬ (‖sc_nnreal 1‖ < 1 ∧ ‖sc_nnreal 2‖ < 1) := by
    obtain ⟨e, coroot_commutes_with_other_e⟩ := hg K F D S (Finset.univ.image a) (by simpa using hs.ne) hd
    have cmp : ∀ {g : F}, valuation_int_part (S.w e g) = 0 → S.w e g = S.base_valuation g := fun {g} h => by
      rcases eq_or_ne g 0 with rfl | permuted_u_nonzero
      · simp
      · have g23_has_valuation_one := (S.w e).ne_zero_iff.2 permuted_u_nonzero
        have product_le_exponential := S.base_valuation.ne_zero_iff.2 permuted_u_nonzero
        exact le_antisymm ((lex_order_le_iff_lex_order_valuation_injectivity g23_has_valuation_one product_le_exponential).2 (Or.inr ⟨S.size _ _, by rw [h, S.valuation_int_zero]⟩))
          ((lex_order_le_iff_lex_order_valuation_injectivity product_le_exponential g23_has_valuation_one).2 (Or.inr ⟨(S.size _ _).symm, by rw [h, S.valuation_int_zero]⟩))
    have al := top (S.w e) fun i => by rw [cmp (coroot_commutes_with_other_e _ (by simp)), cmp (coroot_commutes_with_other_e (a 3) (by simp)), main_vanishing_theorem_polynomial_vanishing_conditions]
    have g23_has_valuation_one := (p2 K F D _ _ a _ X (lt_one_implies_w_lt_one S e two_has_norm_lt_one) iota_pow_eight hs (hO e) al).2.1
    rw [← hk, ← cmp (S.const e drop_first_var_aeval), pow_left_inj₀ zero_le' zero_le' two_ne_zero, pair_sup,
      div_eq_iff (pow_ne_zero 2 (al 3 ▸ (ev_negation_identity _).ne'))] at g23_has_valuation_one
    obtain ⟨⟨i, j⟩, -, product_le_exponential⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun q : Fin 4 × Fin 4 => S.w e (pairwise_wronskian D a q.1 q.2)
    have algebra_map_ne_zero : algebraMap K F drop_first_var_aeval ≠ 0 := fun z => by
      have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w e (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ (0, 1))
      rw [g23_has_valuation_one, z, map_zero, zero_mul] at this
      exact hs.coprime_quadruple_derivative_nonzero 0 1 (by decide) ((S.w e).zero_iff.1 (le_antisymm this zero_le'))
    refine ⟨algebra_map_ne_zero, fun ⟨c1, matrix_divisibility_implies_subspace_preservation⟩ => ?_⟩
    have char_coeff_map_range : ∀ i, ‖sc_nnreal i‖ < 1 := fun i => by
      fin_cases i
      · exact (congrArg norm t0).trans_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt c1 matrix_divisibility_implies_subspace_preservation))
      · exact c1
      · exact matrix_divisibility_implies_subspace_preservation
      · exact (congrArg norm bound_on_bind_one_pow_lie_lattice_entry_bounds).trans_lt (by simp)
    have card_le_two_pow_threshold := (S.w e).map_add_lt (sd e i j (al i) (al j))
      (lt_one_implies_w_lt_one S e (h_kronecker_lt_one.2 ((nd i j).trans_lt (max_lt (char_coeff_map_range j) (char_coeff_map_range i)))))
    rw [sub_add_cancel, la, map_div₀, map_div₀, map_mul, al i, al j, ← pow_two, ← product_le_exponential, g23_has_valuation_one,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (al 3 ▸ (ev_negation_identity _).ne')), div_self ((S.w e).ne_zero_iff.2 algebra_map_ne_zero)] at card_le_two_pow_threshold
    exact card_le_two_pow_threshold.false
  have pow_le_pow_of_le_graded_operator_exponential_and_filtration : ∀ i j, S.base_valuation (la D a i j / algebraMap K F drop_first_var_aeval) ≤ 1 := fun i j => by
    have := S.base_valuation.map_add_le (s0 i j (all i) (all j)).le (transcendence_basis_card_le_generating_set ((nd i j).trans (max_le (candidate_list j) (candidate_list i))))
    rwa [sub_add_cancel] at this
  let ρ := IsLocalRing.residue S.base_valuation.valuationSubring
  have hz : ∀ y : S.base_valuation.valuationSubring, ρ y = 0 ↔ S.base_valuation y < 1 := fun y => by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  have two : (2 : IsLocalRing.ResidueField S.base_valuation.valuationSubring) = 0 := (map_ofNat ρ 2).symm.trans ((hz 2).2 two_has_norm_lt_one)
  let Y : Fin 4 → S.base_valuation.valuationSubring := fun i => ⟨a i / a 3, (one i).le⟩
  let L : Fin 4 → S.base_valuation.valuationSubring := fun i => ⟨la D a 3 i / algebraMap K F drop_first_var_aeval, pow_le_pow_of_le_graded_operator_exponential_and_filtration 3 i⟩
  let Θ : Fin 4 → S.base_valuation.valuationSubring := fun i => ⟨algebraMap K F (sc_nnreal i), transcendence_basis_card_le_generating_set (candidate_list i)⟩
  have r1 : ∀ i, ρ (L i) = ρ (Θ i) := fun i => by
    have := s0 3 i (all 3) (all i)
    rw [bound_on_bind_one_pow_lie_lattice_entry_bounds, sub_zero] at this
    exact sub_eq_zero.1 ((map_sub ρ _ _).symm.trans ((hz _).2 this))
  have r2 := congrArg ρ (show Θ 0 = Θ 1 + Θ 2 from Subtype.ext ((congrArg (algebraMap K F) t0).trans
    (map_add (algebraMap K F) _ _)))
  have real_inequality_convexity := congrArg ρ (show Y 0 ^ 8 + 1 = Y 1 ^ 8 + Y 2 ^ 8 from Subtype.ext (by
    show (a 0 / a 3) ^ 8 + 1 = (a 1 / a 3) ^ 8 + (a 2 / a 3) ^ 8
    field_simp
    exact hs.eq))
  have zmod4_eval_ring_hom := congrArg ρ (show Y 0 ^ 8 * L 0 = Y 1 ^ 8 * L 1 + Y 2 ^ 8 * L 2 from Subtype.ext (by
    show (a 0 / a 3) ^ 8 * (la D a 3 0 / _) = (a 1 / a 3) ^ 8 * (la D a 3 1 / _) + (a 2 / a 3) ^ 8 * (la D a 3 2 / _)
    have h := congrArg D hs.eq
    have := hs.ne 0; have := hs.ne 1; have := hs.ne 2
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one] at h
    simp only [la, pairwise_wronskian]
    field_simp
    linear_combination (a 3 / 8) * h - D (a 3) * hs.eq))
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at r2 real_inequality_convexity zmod4_eval_ring_hom
  rw [r1, r1, r1, r2] at zmod4_eval_ring_hom
  have etale_lifting_2 : ρ (Θ 1) * (ρ (Y 0) - ρ (Y 1)) ^ 8 = ρ (Θ 2) * (1 + ρ (Y 1)) ^ 8 := by c2 two, zmod4_eval_ring_hom + ρ (Θ 2) * real_inequality_convexity
  have invariant_poly_extension : ρ (Y 2) - 1 = ρ (Y 0) - ρ (Y 1) := eighth_power_injective_char2 two (by c2 two, real_inequality_convexity)
  have valuation_growth_bound : ρ (Θ 1) ≠ 0 := fun z => by
    rw [z, zero_mul] at etale_lifting_2
    rcases mul_eq_zero.1 etale_lifting_2.symm with b | b
    · exact sigma_tendsto_at_top ⟨h_kronecker_lt_one.1 ((hz _).1 z), h_kronecker_lt_one.1 ((hz _).1 b)⟩
    · refine tail_span 1 ?_
      rw [map_one]
      exact (hz (Y 1 - 1)).1 (by
        rw [map_sub, map_one]; c2 two, (pow_eq_zero_iff (by norm_num : 8 ≠ 0) |>.1 b))
  have n1 : ‖sc_nnreal 1‖ = 1 := le_antisymm (candidate_list 1) (le_of_not_gt fun b => valuation_growth_bound ((hz _).2 (h_kronecker_lt_one.2 b)))
  have period_matrix_col0 : S.base_valuation (algebraMap K F (sc_nnreal 1)) = 1 := le_antisymm (transcendence_basis_card_le_generating_set n1.le) (le_of_not_gt fun b => (h_kronecker_lt_one.1 b).ne n1)
  have eval_sum_result : sc_nnreal 1 ≠ 0 := fun z => by simp [z] at n1
  have h_coeff_eq_9 : algebraMap K F (sc_nnreal 1) ≠ 0 := (map_ne_zero _).2 eval_sum_result
  refine ⟨n1, all, fun i j => ?_, ?_, fun v boolean_component_weight => ?_⟩
  · have := hs.ne i; have := hs.ne j
    rw [show pairwise_wronskian D a i j / a 3 ^ 2 = la D a i j / algebraMap K F drop_first_var_aeval * (a i / a 3) * (a j / a 3) * algebraMap K F drop_first_var_aeval by
      rw [la]; field_simp, map_mul, map_mul, map_mul, one, one, mul_one, mul_one, map_mul, map_mul, period_matrix_col0, mul_one]
    exact mul_le_of_le_one_left' (pow_le_pow_of_le_graded_operator_exponential_and_filtration i j)
  · have b := s0 2 0 (all 2) (all 0)
    have := hs.ne 0; have := hs.ne 2
    rw [t0, add_sub_cancel_right] at b
    rw [show pairwise_wronskian D a 2 0 / (a 3 ^ 2 * algebraMap K F (drop_first_var_aeval * sc_nnreal 1)) - a 0 / a 3 * (a 2 / a 3) =
      (la D a 2 0 / algebraMap K F drop_first_var_aeval - algebraMap K F (sc_nnreal 1)) * (a 0 / a 3) * (a 2 / a 3) / algebraMap K F (sc_nnreal 1) by
        rw [la, map_mul]; field_simp, map_div₀, map_mul, map_mul, one, one, period_matrix_col0, mul_one, mul_one, div_one]
    exact b
  · have v1 : ‖v‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) (by norm_num : 8 ≠ 0)).1 (by
      rw [← norm_pow, boolean_component_weight, norm_div, n1, div_one]; exact candidate_list 2)
    let V : S.base_valuation.valuationSubring := ⟨algebraMap K F v, transcendence_basis_card_le_generating_set v1⟩
    have jacobian_wronskian_descent_2 := congrArg ρ (show V ^ 8 * Θ 1 = Θ 2 from Subtype.ext (by
      show algebraMap K F v ^ 8 * algebraMap K F (sc_nnreal 1) = algebraMap K F (sc_nnreal 2)
      rw [← map_pow, ← map_mul, boolean_component_weight, div_mul_cancel₀ _ eval_sum_result]))
    rw [map_mul, map_pow] at jacobian_wronskian_descent_2
    have h_aux_result_2 : ρ (Y 0) - ρ (Y 1) = ρ V * (1 + ρ (Y 1)) :=
      eighth_power_injective_char2 two (mul_left_cancel₀ valuation_growth_bound (by rw [etale_lifting_2, ← jacobian_wronskian_descent_2]; ring))
    have no : ∀ i, S.w d (a i) = S.w d (a 3) → ρ (Y i) - ρ (Y 1) ≠ 0 := fun i h z => by
      have b : S.base_valuation (a i / a 3 - a 1 / a 3) < 1 := (hz (Y i - Y 1)).1 ((map_sub ρ _ _).trans z)
      have := (S.w d).map_add_lt (lt_one_implies_w_lt_one S d b) moller_character_formula
      rw [sub_add_cancel, map_div₀, h, div_self (ev_negation_identity _).ne'] at this
      exact this.false
    refine ⟨le_antisymm v1 (le_of_not_gt fun b => no 0 u0 (by rw [h_aux_result_2, (hz V).2 (h_kronecker_lt_one.2 b), zero_mul])),
      le_antisymm ?_ (le_of_not_gt fun b => no 2 primrec_snd_unpair ?_), (hz (Y 2 - 1 - V * (1 + Y 1))).1 ?_,
      (hz (Y 0 - Y 1 - V * (1 + Y 1))).1 ?_⟩
    · rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le v1 (by simp))
    · have b' := h_kronecker_lt_one.2 b
      rw [map_sub, map_one] at b'
      have := (hz (V - 1)).2 b'
      rw [map_sub, map_one] at this
      c2 two, invariant_poly_extension + h_aux_result_2 + (1 + ρ (Y 1)) * this
    · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      linear_combination invariant_poly_extension + h_aux_result_2
    · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      linear_combination h_aux_result_2

end bounded_height_framework.valuation_derivation_core
