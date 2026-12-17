import Proofs.schwarz_rank_bound
import Proofs.linear_map_monomial_bound
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem implication_i_proof : statement_triple_implies_k := by
  intro ⟨hC, hA⟩ gaussian_summability_bound h_extra_35 h_integrality_bounds h_inj_result h_extra_58 h_intro_var_18 hTop h_intro_var_50 hUp L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M
    hc hσ o' M' hc'
  have := hx.closed
  obtain ⟨F, _, _, _, _, _, y, l, H, H', hy, -, hH, h_apply_27, hd⟩ := h_inj_result L Ω K t x ht hx B hB W σ o G e M hc o' M' hc' 0
  generalize 0 + list_norm_sum K l = E at hH h_apply_27
  obtain ⟨E', l', hL⟩ := h_integrality_bounds L Ω K t x ht hx B hB F y hy
  choose q R q_bracket_bound nR norm_at_infty using fun i => gaussian_summability_bound L Ω K t x ht hx F y hy _ (h_apply_27 i).2.1
  have my := algebraic_over_omega hx hy
  obtain ⟨S₀, hW⟩ := h_extra_58 Ω F (σ ⊕ σ ⊕ σ) (Sum.elim (fun i => (H i).image (· i))
      (Sum.elim (fun i => (H' i).image (· i)) fun i => {1, y} * R i)) (by
    rintro (i | i | i)
    · exact ⟨(hH i).2.1, (hd i).1⟩
    · exact ⟨(h_apply_27 i).2.1, (hd i).2⟩
    · have n := (finset_pair_satisfies_predicate y).mul (nR i)
      have := (hL.add _ _ (norm_of_finset K ({1, y} * R i)) (integral_closure_is_integral_element (finset_pair_satisfies_predicate y)) (integral_closure_is_integral_element (nR i)) fun V _ => by
        rw [S_bound_add_le_shift, ← valuation_of_integral_closure_mul (finset_pair_satisfies_predicate y) (nR i)]).1
      rw [(hL.cl _ n).1, (hL.cl _ (nR i)).1, (hL.cl _ (finset_pair_satisfies_predicate y)).1] at this
      refine ⟨n, ?_⟩
      change 0 < (monomial_weight Ω ({1, y} * R i)).degree_2
      have h1 := ((h_extra_35 Ω F).1 _ (nR i)).2.1
      have h2 := ((h_extra_35 Ω F).2.2 y my).2
      rw [this, divisor_data.add_is_additive]
      omega)
  have period_matrix_col0 : ∀ i, field_setup Ω S₀ ((H i).image (· i)) := fun i => hW (.inl i)
  have between_points_inequality : ∀ i, field_setup Ω S₀ ((H' i).image (· i)) := fun i => hW (.inr (.inl i))
  obtain ⟨C₁, hT⟩ := hTop L Ω K t x ht hx B hB F y hy W σ o G e M hc hσ _ H hH S₀ period_matrix_col0
  obtain ⟨_, hT'⟩ := hTop L Ω K t x ht hx B hB F y hy W σ o' G e M' hc' hσ _ H' h_apply_27 S₀ between_points_inequality
  obtain ⟨C₂, hU⟩ := hUp L Ω K t x ht hx B hB F y hy σ S₀ _ (fun i => {1, y} * R i) fun i =>
    ⟨between_points_inequality i, hW (.inr (.inr i)), y :: q i, fun u hu => (List.mem_cons.mp hu).elim (fun h => my u (by simp [h])) (q_bracket_bound i u),
      fun V hV => by rw [valuation_list_cons, S_bound_add_le_shift, norm_at_infty i V hV, S_bound_add_le_shift, S_bound_add_le_shift, valuation_of_integral_closure_mul (finset_pair_satisfies_predicate y) (nR i), mul_left_comm]⟩
  refine ⟨E, norm_of_finset K S₀, 2 * |C₁ + C₂|, fun m I hI => ?_⟩
  have low : ∀ o : monomial_order_type σ, genus_bound_with_ratios o m I := fun o α h => ⟨(hI α).mp h, fun β hβ _ => (hI β).mpr hβ⟩
  obtain ⟨ν, U, a1, a2, a3⟩ := hT m I (low o)
  obtain ⟨ν', U', exponential_size_bound, product_le_exponential, -⟩ := hT' m I (low o')
  obtain ⟨_, p, hp⟩ := (h_intro_var_18 L Ω K t x ht hx F W σ o G e M hc m I).1.adjusted_value
  obtain ⟨_, _, -, -, -, k⟩ := h_intro_var_50 L Ω K t x ht hx B hB F y hy _ I _ p _ ν' U' (hp _) exponential_size_bound
  have le := (k fun α => (local_bound_for_weighted_sum h_extra_35 hL period_matrix_col0 hσ.some α.1).T_r_determine_point hB (schwarz_type_rank_bound hH S₀ ((hI α).mp α.2))).1
  clear k hp p
  obtain ⟨_, p, hp⟩ := (h_intro_var_18 L Ω K t x ht hx F W σ o' G e M' hc' m I).1.adjusted_value
  obtain ⟨ν₁, U₁, -, e2, ceiling_quotient_formula, k⟩ := h_intro_var_50 L Ω K t x ht hx B hB F y hy _ I _ p _ ν U (hp _) a1
  have s' := fun α : I => schwarz_type_rank_bound h_apply_27 S₀ ((hI α).mp α.2)
  obtain ⟨le', full⟩ := k fun α => (local_bound_for_weighted_sum h_extra_35 hL between_points_inequality hσ.some α.1).T_r_determine_point hB (s' α)
  have degree_formula_local_embedding_approximation : volume_of_submodule ν U ≤ ∑ α : I, (scaled_finrank_bilinear_form Ω y B (mono M' α + (norm_of_finset K S₀ + (m : ℚ) • E))
      (mono M' α + (norm_of_finset K S₀ + (m : ℚ) • E)) / 2 + C₂ * (m + 1)) := by
    rw [e2]
    refine Finset.sum_le_sum fun α _ => ?_
    have := hU α.1 _ _ ((ceiling_quotient_formula α).1.T_r_determine_point (s' α)) ((full (by linarith) α).trans ((s' α).valuation_eventually_max.threshold_count hB))
    rw [(s' α).valuation_eventually_max.scaled_finrank_bilinear_form hB (s' α).valuation_eventually_max, ← (hI α).mp α.2]
    push_cast
    exact this
  have denominator_bound_bound_expression_positivity : ∀ (M : σ → lattice_integral_closure K), ∑ α ∈ I, B (mono (fun i => M i + E) α + norm_of_finset K S₀) (mono (fun i => M i + E) α + norm_of_finset K S₀) =
      ∑ α : I, B (mono M α + (norm_of_finset K S₀ + (m : ℚ) • E)) (mono M α + (norm_of_finset K S₀ + (m : ℚ) • E)) := fun M => by
    rw [← Finset.sum_coe_sort I]
    exact Finset.sum_congr rfl fun α _ => by rw [mono_shift, (hI α).mp α.2, add_assoc, add_comm (norm_of_finset K S₀)]
  rw [denominator_bound_bound_expression_positivity, denominator_bound_bound_expression_positivity]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at degree_formula_local_embedding_approximation
  simp only [scaled_finrank_bilinear_form] at a3 degree_formula_local_embedding_approximation
  rw [← Finset.sum_div, ← Finset.mul_sum] at a3 degree_formula_local_embedding_approximation
  have d1 := finrank_ge_one hC hx hy
  have a_le_t_minus_invR_times_J_with_Q : (C₁ + C₂) * (m + 1) * I.card ≤ |C₁ + C₂| * (m + 1) * I.card := by gcongr; exact le_abs_self _
  have ackermann_bound_by_A : 0 ≤ |C₁ + C₂| * (m + 1) * I.card := by positivity
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le d1)
  nlinarith [mul_le_mul_of_nonneg_right d1 ackermann_bound_by_A]

theorem bilinear_mono_expansion {K σ : Type} [Field K] [Fintype σ] (B : lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ) (M : σ → lattice_integral_closure K) (α : σ →₀ ℕ) :
    B (mono M α) (mono M α) = ∑ i, ∑ j, α i * α j * B (M i) (M j) := by
  rw [mono, LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [Nat.cast_smul_eq_nsmul]; ring

theorem implication_chain_k_proof : hypothesis_to_opaque_result_6 := by
  intro h_intro_67 h_lift_function hComp L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc o' M' hc'
  have := hx.closed
  rcases isEmpty_or_nonempty σ with _ | hσ
  · simp
  obtain ⟨E, D, C, h⟩ := hComp L Ω K t x ht hx B hB W σ o G e M hc hσ o' M' hc'
  have s := (h_intro_67 L Ω K t x ht hx W σ o G e M hc o' M' hc').valuation_eventually_max
  obtain ⟨c, c0, hb⟩ := linear_map_monomial_bound (B D) fun i => M i + E
  obtain ⟨c', h_obtained_3, hb'⟩ := linear_map_monomial_bound (B D) fun i => M' i + E
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Fintype.card σ := ⟨_, rfl⟩
  have product_triple_le : 1 ≤ ρ := by rw [hρ]; exact_mod_cast Fintype.card_pos
  have e1 : ∑ i, ∑ j, B (M i + E) (M j + E) = ∑ i, ∑ j, B (M' i + E) (M' j + E) := by
    have := s.add (linear_constraints.rfl (D := ∑ _i : σ, E))
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at this
    have := this.both hB this
    rw [LinearMap.map_sum₂, LinearMap.map_sum₂] at this
    simpa only [map_sum] using this
  have e2 : ∀ M : σ → lattice_integral_closure K, ∑ i, B (M i + E) (M i + E) = ∑ i, B (M i) (M i) + 2 * B E (∑ i, M i) + ∑ _i : σ, B E E :=
    fun M => by
      rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [map_add, LinearMap.add_apply, hB.symm (M i) E]; ring
  by_contra hn
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ∑ i, B (M i) (M i) - ∑ i, B (M' i) (M' i) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (ρ * (ρ + 1) * (|C| + 2 * c + 2 * c') / δ)
  rw [div_lt_iff₀ δ0] at hm
  obtain ⟨I, hI⟩ : ∃ I : Finset (σ →₀ ℕ), ∀ α, α ∈ I ↔ ∑ i, α i = m :=
    ⟨Finset.finsuppAntidiag Finset.univ m, fun α => by simp⟩
  have combined_index_type_admissible_pair_data_bundle : (0 : ℝ) < I.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨Finsupp.single hσ.some m, (hI _).mpr (by simp [Finsupp.single_apply])⟩
  have k : ∑ α ∈ I, B (mono (fun i => M i + E) α) (mono (fun i => M i + E) α) ≤
      ∑ α ∈ I, B (mono (fun i => M' i + E) α) (mono (fun i => M' i + E) α) + (|C| + 2 * c + 2 * c') * (m + 1) * I.card := by
    have h1 := h m I hI
    simp only [map_add, LinearMap.add_apply, hB.symm _ D, Finset.sum_add_distrib] at h1
    have a1 := Finset.card_nsmul_le_sum I (fun α => B D (mono (fun i => M i + E) α)) (-(c * m)) fun α hα => by
      rw [← (hI α).mp hα]; exact (abs_le.mp (hb α)).1
    have a2 := Finset.sum_le_card_nsmul I (fun α => B D (mono (fun i => M' i + E) α)) (c' * m) fun α hα => by
      rw [← (hI α).mp hα]; exact (abs_le.mp (hb' α)).2
    have a3 : C * (m + 1) * I.card ≤ |C| * (m + 1) * I.card := by gcongr; exact le_abs_self _
    rw [nsmul_eq_mul] at a1 a2
    nlinarith [mul_nonneg c0 combined_index_type_admissible_pair_data_bundle.le, mul_nonneg h_obtained_3 combined_index_type_admissible_pair_data_bundle.le]
  simp only [bilinear_mono_expansion] at k
  have k' := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ ρ * (ρ + 1))
  rw [mul_add (ρ * (ρ + 1)), h_lift_function σ m I hI _ ρ hρ, h_lift_function σ m I hI _ ρ hρ, e1, e2, e2, s.right hB] at k'
  have m0 : (0 : ℝ) ≤ m := by positivity
  have degree_formula_local_embedding_approximation : I.card * (m * (m + ρ) * δ) ≤ I.card * (ρ * (ρ + 1) * (|C| + 2 * c + 2 * c') * (m + 1)) := by
    rw [hδ]; linarith
  have unit_shift_lemma := le_of_mul_le_mul_left degree_formula_local_embedding_approximation combined_index_type_admissible_pair_data_bundle
  nlinarith [mul_lt_mul_of_pos_right hm (by positivity : (0 : ℝ) < m + 1), mul_nonneg (mul_nonneg m0 δ0.le) (sub_nonneg.mpr product_triple_le)]

end bounded_height_framework.scheme_height_bounds.integral_element_structure
