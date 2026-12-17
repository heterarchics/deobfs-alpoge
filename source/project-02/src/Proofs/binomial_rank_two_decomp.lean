import Proofs.quadratic_form_valuation
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def fin_to_finsupp_bounded_degree_polynomial_finiteness_3 (m j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (m - j) + Finsupp.single 1 j

theorem order_on_binomial_image {o : monomial_order_type (Fin 2)} (ho : monomial_order_lt_single o 0 1) {m k : ℕ} (hk : k ≤ m) :
    genus_bound_with_ratios o m ((Finset.range (k + 1)).image (fin_to_finsupp_bounded_degree_polynomial_finiteness_3 m)) := fun α hα => by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hα
  have hj := Finset.mem_range.mp hj
  refine ⟨by simp [fin_to_finsupp_bounded_degree_polynomial_finiteness_3]; omega, fun β hβ h => Finset.mem_image.mpr ⟨β 1, Finset.mem_range.mpr ?_, ?_⟩⟩
  · rw [Fin.sum_univ_two] at hβ
    by_contra hn
    have e1 : fin_to_finsupp_bounded_degree_polynomial_finiteness_3 m j = Finsupp.single 0 (β 0) + Finsupp.single 1 j + (β 1 - j) • Finsupp.single 0 1 := by
      ext i; fin_cases i <;> simp [fin_to_finsupp_bounded_degree_polynomial_finiteness_3]; omega
    have e2 : β = Finsupp.single 0 (β 0) + Finsupp.single 1 j + (β 1 - j) • Finsupp.single 1 1 := by
      ext i; fin_cases i <;> simp; omega
    refine h.not_ge ?_
    rw [e1]
    conv_rhs => rw [e2]
    rw [map_add, map_add o.toSyn (_ + _), map_nsmul, map_nsmul]
    exact add_le_add le_rfl (nsmul_le_nsmul_right (le_of_lt ho) _)
  · rw [Fin.sum_univ_two] at hβ
    ext i; fin_cases i <;> simp [fin_to_finsupp_bounded_degree_polynomial_finiteness_3]; omega

theorem dependent_bounded_implies_rank_two_polynomial_existence : chain_to_rank_two_polynomial_existence := by
  intro h_param_8 h_witness_22 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ o G e M ho hc X h1 h2 h3
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 / 2 : ℚ) • (M 1 - M 0) := ⟨_, rfl⟩
  have mv_polynomial_split_var_equiv : M 1 - M 0 = Y + Y := by rw [hY]; module
  rw [mv_polynomial_split_var_equiv] at h2 h3
  simp only [map_add, LinearMap.add_apply] at h2 h3
  choose C hC using h_witness_22 L Ω K t x ht hx B hB W _ o G e M hc ⟨0⟩
  obtain ⟨m, k, m0, hk, s, hs, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := h_param_8 (B X X) (B X Y) (B Y Y) (B (ef K t) X) (B (ef K t) Y)
    (max (C (X - (1 / 2 : ℚ) • (M 0 + M 1))) (C (-X - (1 / 2 : ℚ) • (M 0 + M 1)))) (by linarith) h1 (by linarith)
  obtain ⟨X', x1, C0prime_lower_bound, n0_cubed_le_n⟩ : ∃ X', (X' = X ∨ X' = -X) ∧ (∀ Z, B Z X' = s * B Z X) ∧ s * s = 1 := by
    rcases hs with rfl | rfl
    · exact ⟨X, .inl rfl, by simp, by simp⟩
    · exact ⟨-X, .inr rfl, by simp, by simp⟩
  have delta_le_v0_times_2T : C (X' - (1 / 2 : ℚ) • (M 0 + M 1)) ≤
      max (C (X - (1 / 2 : ℚ) • (M 0 + M 1))) (C (-X - (1 / 2 : ℚ) • (M 0 + M 1))) := by
    rcases x1 with rfl | rfl
    exacts [le_max_left _ _, le_max_right _ _]
  have denominator_bound_bound_expression_positivity : ∀ j ≤ k, mono (fun i => M i + (X' - (1 / 2 : ℚ) • (M 0 + M 1))) (fin_to_finsupp_bounded_degree_polynomial_finiteness_3 m j) =
      (m : ℚ) • X' + (2 * j - m : ℚ) • Y := fun j hj => by
    have a0 : fin_to_finsupp_bounded_degree_polynomial_finiteness_3 m j 0 = m - j := by simp [fin_to_finsupp_bounded_degree_polynomial_finiteness_3]
    have a1 : fin_to_finsupp_bounded_degree_polynomial_finiteness_3 m j 1 = j := by simp [fin_to_finsupp_bounded_degree_polynomial_finiteness_3]
    rw [mono, Fin.sum_univ_two, a0, a1, Nat.cast_sub (hj.trans hk), hY]
    module
  have inj : Function.Injective (fin_to_finsupp_bounded_degree_polynomial_finiteness_3 m) := fun a b h => by simpa [fin_to_finsupp_bounded_degree_polynomial_finiteness_3] using DFunLike.congr_fun h 1
  refine ⟨m, m0, X', x1, hC _ m _ (order_on_binomial_image ho hk) (fun α hα => ?_) ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hα
    have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [denominator_bound_bound_expression_positivity j hj, map_add, map_smul, map_smul, C0prime_lower_bound, Rat.smul_def, Rat.smul_def]
    push_cast
    linarith [ceiling_quotient_formula j hj]
  · rw [Finset.card_image_of_injective _ inj, Finset.card_range, Finset.sum_image fun a _ b _ h => inj h]
    refine lt_of_le_of_lt (by push_cast; gcongr) (degree_formula_local_embedding_approximation.trans_eq (Finset.sum_congr rfl fun j hj => ?_))
    have exponential_size_bound : B X' X' = B X X := by rw [C0prime_lower_bound, hB.symm X', C0prime_lower_bound, ← mul_assoc, n0_cubed_le_n, one_mul]
    rw [denominator_bound_bound_expression_positivity j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Rat.smul_def, exponential_size_bound, hB.symm X' Y, C0prime_lower_bound Y,
      hB.symm Y X]
    push_cast
    ring

theorem long_chain_implies_rank_two_submodule_decomposition : long_chain_to_rank_two_submodule_decomposition := by
  intro witness_exists_3 matrix_reduction h_intro_65 h_intro_16 h_4 h_continuous_12 aux_combined L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat X h2 h1 h3
  have := hx.closed
  obtain ⟨⟨o, ho⟩, -⟩ := witness_exists_3 2
  obtain ⟨e, he⟩ := h_intro_65 K W (fun A w => w ∉ A ∧ B (ef K t) (c ⊤ - c A) ≤
    rank_in_subset A ⊤ * (B (ef K t) (c (A ⊔ K ∙ w) - c A) + B (ef K t) X / 2)) (fun A hA =>
      ((h_4 L Ω K t x ht hx B hB W G D c ch nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat).2 A hA _ (half_pos h1)).imp fun w h => ⟨h.1, h⟩) 2 h2
  choose M hM using fun i => (matrix_reduction L Ω K t x ht hx W G _ (e i)).1 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.span (he i).1
  have hc : chain_of_boxes L Ω o G e M := fun i => by simpa only [ho] using hM i
  obtain ⟨s1, s2⟩ := h_intro_16 L Ω K t x ht hx B hB W G D c ch nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat 2 o e M ho hc
  rw [Fin.sum_univ_two] at s1 s2
  have a0 := (he 0).2
  rw [(nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.step _ _ _ (hM 0)).1.right hB] at a0
  have e0 : Submodule.span K (e '' {j | j < 0}) = ⊥ := by simp
  rw [e0, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.bot.1, sub_zero, s1.right hB, rank_in_subset, finrank_top, finrank_bot, h2] at a0
  rw [s1.both hB s1, s2] at h3
  obtain ⟨m, m0, X', x1, φ, h0, hφ⟩ := aux_combined L Ω K t x ht hx B hB W o G e M ((ho 0 1).mpr (by simp)) hc X h1 (by
    simp only [map_add, map_sub] at a0 ⊢
    push_cast at a0
    linarith) (by
    rw [show M 1 - M 0 = M 1 - D - (M 0 - D) by abel]
    generalize M 0 - D = P, M 1 - D = Q at h3 ⊢
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h3 ⊢
    linarith)
  obtain ⟨w, N, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := h_continuous_12 L Ω K t x ht hx W o G e M hc m _ φ h0 hφ
  have unit_shift_lemma : linear_constraints L Ω (∑ i, c (K ∙ w i)) (∑ i, (N i - D)) := linear_constraints.growth_bound_finset_sum _ fun i _ => by
    simpa [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.bot.1] using (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.step _ _ _ (ceiling_quotient_formula i)).1
  have pair_four_eq_neg_2 : algebraic_independence_bounding L Ω (∑ i, c (K ∙ w i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ - X')) := by
    convert bounded_add_valuation_module_main_theorems (bounded_add_valuation_module_main_theorems unit_shift_lemma.perturbed_divisor_existence degree_formula_local_embedding_approximation) (bounded_nsmul_valuation_module_main_theorems (q := m / 2) (by positivity) s1.symm.perturbed_divisor_existence) using 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  refine ⟨m, m0, fun i => K ∙ w i, fun i => finrank_span_singleton (by simpa using (ceiling_quotient_formula i).1), ?_⟩
  rcases x1 with rfl | rfl
  · exact .inl pair_four_eq_neg_2
  · exact .inr (by simpa only [sub_neg_eq_add] using pair_four_eq_neg_2)

theorem main_theorem_order_nonvanishing_implies_coefficient_bound : chain_to_all_coeffs_val_lt_one := by
  intro ⟨_, hA⟩ hG symplectic_faithful L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have g := symplectic_faithful L Ω K t x ht hx B hB W G D c ch nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  beta_reduce at g
  have a := (hG Ω K x hx W G).1
  rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.span] at a
  generalize (fun p : ring_hom_data Ω x => norm_closure p.1 (G : Set W)) = ν at g a
  refine ⟨?_, fun A kernel_nonzero ε hε => ?_⟩
  · obtain ⟨r, hr⟩ := (hA.degree Ω K x hx W W W).bounded ν ⊤ a
    refine ⟨volume_of_submodule ν ⊤ + (|r| + |B (ef K t) D|) * finrank K W, fun A => ?_⟩
    have h1 := hr A le_top
    have h2 : (finrank K A : ℝ) ≤ finrank K W := by exact_mod_cast A.finrank_le
    have h3 : (0 : ℝ) ≤ finrank K A := by positivity
    rw [finrank_top] at h1
    nlinarith [g A, mul_le_mul_of_nonneg_right (le_abs_self r) (sub_nonneg.mpr h2), mul_nonneg (abs_nonneg r) h3,
      mul_le_mul_of_nonneg_left (neg_abs_le (B (ef K t) D)) h3,
      mul_le_mul_of_nonneg_left h2 (abs_nonneg (B (ef K t) D))]
  have hD := hA.degree Ω K x hx W (W ⧸ A) W
  have hQ := hA.degree Ω K x hx (W ⧸ A) W W
  obtain ⟨q_bracket_bound, pm_identity⟩ := hD.derivation_quotient_well_defined_derivation_quotient_extension ν A.mkQ ⊤ a
  rw [Submodule.map_top, A.range_mkQ] at q_bracket_bound pm_identity
  rw [A.ker_mkQ, top_inf_eq] at pm_identity
  have := Submodule.Quotient.nontrivial_iff.mpr kernel_nonzero
  obtain ⟨v, -, v0, frame_derivative_formula⟩ := hQ.small _ ⊤ ε q_bracket_bound top_ne_bot hε
  obtain ⟨w, rfl⟩ := A.mkQ_surjective v
  have kronecker_delta_index : w ∉ A := fun h => v0 ((Submodule.Quotient.mk_eq_zero A).mpr h)
  obtain ⟨-, ev_negation_identity⟩ := hD.derivation_quotient_well_defined_derivation_quotient_extension ν A.mkQ (A ⊔ K ∙ w) (bounded_submodule_sub hA hx a le_top)
  have e1 : (A ⊔ K ∙ w).map A.mkQ = K ∙ A.mkQ w := by simp [Submodule.map_sup, Submodule.map_span]
  rw [A.ker_mkQ, inf_eq_right.mpr le_sup_left, e1, valuation_cong_on_submodule (ν' := fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) A.mkQ ⊤) fun b z hz => by
    unfold derivation_quotient_rule_derivation_quotient_extension
    congr 1
    ext s
    refine exists_congr fun u => ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    have : u ∈ ((A ⊔ K ∙ w).map A.mkQ).comap A.mkQ := by rw [e1, Submodule.mem_comap, h.2.1]; exact hz
    rwa [Submodule.comap_map_mkQ, ← sup_assoc, sup_idem] at this, (hQ.line _ ⊤ _ q_bracket_bound trivial v0).2] at ev_negation_identity
  have r1 : (finrank K (⊤ : Submodule K (W ⧸ A)) : ℝ) = rank_in_subset A ⊤ := by
    rw [rank_in_subset, finrank_top, finrank_top, ← A.finrank_quotient_add_finrank]; push_cast; ring
  have poly_f : 0 < rank_in_subset A ⊤ := by rw [← r1, finrank_top]; exact_mod_cast finrank_pos
  have r2 : finrank K ↥(A ⊔ K ∙ w) = finrank K A + 1 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq A (K ∙ w)
    rwa [(Submodule.disjoint_span_singleton_of_notMem kronecker_delta_index).eq_bot, finrank_bot, add_zero,
      finrank_span_singleton (fun h => kronecker_delta_index (by simp [h]))] at this
  refine ⟨w, kronecker_delta_index, ?_⟩
  rw [r1, pm_identity, ev_negation_identity, sub_le_iff_le_add, div_le_iff₀ poly_f, ← g, ← g, ← g, r2] at frame_derivative_formula
  rw [map_sub, map_sub]
  unfold rank_in_subset at frame_derivative_formula ⊢
  push_cast at frame_derivative_formula
  linarith

end bounded_height_framework.scheme_height_bounds.integral_element_structure
