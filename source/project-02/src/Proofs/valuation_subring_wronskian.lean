import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace pi_adic_spanning_module

open bounded_height_framework.V.extended_scheme_height_properties

variable {K : Type} [Field K]

theorem det_mem_valuation_subring_intermediate_field_integral_subalgebra {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rw [one_smul]; exact prod_mem fun i _ => h _ _
  · rw [Units.neg_smul, one_smul]; exact neg_mem (prod_mem fun i _ => h _ _)

theorem mul_small_by_subring_mem (O : ValuationSubring K) {a r : K} (ha : O.valuation a < 1) (hr : r ∈ O) :
    O.valuation (a * r) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hr)) ha

variable [Algebra ℂ K]

theorem wronskian_membership_subring (h_extra_83 : dvr_residue_field_finite) (h_wedge_trace : wedge_trace_identity_schanuel_main_2) (h_derivation_membership : derivation_valuation_membership_schanuel_main) (h_prop_5 : short_element_data)
    {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K)
    (hclosed : ∀ p', p = p' + 1 → wronskian_vanishing_over_complex p') (pred_trace : has_transcendence_basis ℂ K (p + 1))
    (nonvanishing_log_representation : has_bounded_lift (submodule_2 ℂ c y)) (X : auxiliary_polynomial_system_height_bound_transcendence ℂ K) (O : ValuationSubring K)
    (hO : is_valuation_ring_of_chart X O) (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K)
    (hD : lattice_pairing_integer_def D z) (h_xj_in_o : ∀ l, z l ∈ O) (closed_under_d : ∀ a, ∀ w ∈ O, D a w ∈ O)
    (hT : (∀ i, O.valuation (z i) = 1) → (∀ a, c a ∈ O) ∧ ∀ a j, y a j ∈ O) :
    evaluated_atom D c y ∈ O ∧ ∀ l, wedge_with_extra_derivation D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ O := by
  classical
  obtain ⟨hconst, π, hπ⟩ := h_extra_83 ℂ K X O hO
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ i, O.valuation (z i) = 1
  · obtain ⟨hc, hy⟩ := hT cubic_diophantine_bound_for_helper_fn
    have hcons : ∀ r : K, r ∈ O → ∀ a, reindexed_matrix_det D (Fin.cons r (y a)) ∈ O := by
      intro r hr a
      unfold reindexed_matrix_det
      refine det_mem_valuation_subring_intermediate_field_integral_subalgebra O _ fun k j => ?_
      rw [Matrix.of_apply]
      refine closed_under_d k _ ?_
      exact Fin.cases (by simpa using hr) (fun j => by simpa using hy a j) j
    refine ⟨?_, fun l => mul_mem ?_ (prod_mem fun i _ => h_xj_in_o i)⟩
    · unfold evaluated_atom; exact sum_mem fun a _ => hcons _ (hc a) a
    · unfold wedge_with_extra_derivation; exact sum_mem fun a _ => mul_mem (hc a) (hcons _ (h_xj_in_o l) a)
  push Not at cubic_diophantine_bound_for_helper_fn
  obtain ⟨i, hi⟩ := cubic_diophantine_bound_for_helper_fn
  have hilt : O.valuation (z i) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (h_xj_in_o i)) hi
  have d_is_integral : D i (z i) = 1 := by simpa using hD.1 i i
  have pi_ne_zero_2 : π ≠ 0 := hπ.1.1
  have pi_in_ring : π ∈ O := (O.valuation_le_one_iff _).mp ((hπ.1.2 π).mpr le_rfl).le
  have h_val_lt_one_11 : O.valuation π < 1 := (hπ.1.2 π).mpr le_rfl
  have heq : O.valuation (z i) = O.valuation π := by
    refine le_antisymm ((hπ.1.2 _).mp hilt) (not_lt.mp fun hlt => ?_)
    have hvw : O.valuation (z i / π) < 1 := by
      rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr pi_ne_zero_2))]
      exact hlt
    have h_w_bound : z i / π ∈ O := (O.valuation_le_one_iff _).mp hvw.le
    have hzi : z i = π * (z i / π) := by rw [mul_div_cancel₀ _ pi_ne_zero_2]
    have h_valuation_bound_8 : O.valuation (D i (z i)) < 1 := by
      rw [hzi, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact Valuation.map_add_lt _ (mul_small_by_subring_mem O h_val_lt_one_11 (closed_under_d i _ h_w_bound))
        (mul_small_by_subring_mem O hvw (closed_under_d i _ pi_in_ring))
    rw [d_is_integral, map_one] at h_valuation_bound_8
    exact lt_irrefl _ h_valuation_bound_8
  have hdisc : uniformizer_with_discrete_value_group O (z i) := by
    refine ⟨⟨fun h0 => by simp [h0] at d_is_integral, fun a => ?_⟩, fun a ha => ?_⟩
    · rw [heq]; exact hπ.1.2 a
    · rw [heq]; exact hπ.2 a ha
  obtain ⟨hfi, hfl⟩ := h_derivation_membership ℂ K p t O D z c y i hD closed_under_d hdisc (nonvanishing_log_representation O hconst)
  have H_product_rule : ∀ l, wedge_with_extra_derivation D c y (z l) * ∏ k ∈ Finset.univ.erase l, z k ∈ O := by
    intro l
    by_cases hl : l = i
    · subst hl; exact mul_mem hfi (prod_mem fun k _ => h_xj_in_o k)
    · rw [← Finset.mul_prod_erase (Finset.univ.erase l) z
        (Finset.mem_erase.mpr ⟨Ne.symm hl, Finset.mem_univ _⟩), ← mul_assoc,
        mul_comm (wedge_with_extra_derivation D c y (z l)) (z i)]
      exact mul_mem (hfl l) (prod_mem fun k _ => h_xj_in_o k)
  refine ⟨?_, H_product_rule⟩
  obtain _ | p' := p
  · rw [← h_wedge_trace ℂ K 0 t D z c y hD]
    refine sum_mem fun l _ => closed_under_d l _ ?_
    rw [Subsingleton.elim (α := Fin 1) l i]; exact hfi
  · exact h_prop_5 K X p' t O D z c y i (hclosed p' rfl) pred_trace hO hD h_xj_in_o closed_under_d hdisc.1 nonvanishing_log_representation

end pi_adic_spanning_module

theorem pi_adic_spanning_module : implies_fg_condition := by
  intro lex_order_neg h_extra_83 h_intro_param_3 h_dual_derivations h_wedge_trace h_derivation_membership h_prop_5 K _ _ p t c y hclosed infimum_related_value pred_trace nonvanishing_log_representation
  classical
  obtain ⟨X, hX, hXm⟩ := lex_order_neg ℂ K (p + 1)
    (Finset.univ.image c ∪ Finset.univ.image fun independent_2 : Fin t × Fin p => y independent_2.1 independent_2.2) infimum_related_value pred_trace
  refine ⟨X, hX, fun b q hq => ?_⟩
  obtain ⟨z, hz, det_nonzero_2, hT⟩ := hXm b q hq
  obtain ⟨D, hD, h_prime_2⟩ := (h_dual_derivations ℂ K (p + 1) z).2 X b q pred_trace det_nonzero_2
  have key : ∀ (O : ValuationSubring K) (r : PrimeSpectrum (X.local_deriv_bound b)), O ≠ ⊤ → r ≤ q →
      (O : Set K) = X.stalk_image_subring b r →
      evaluated_atom D c y ∈ O ∧ ∀ l, wedge_with_extra_derivation D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ O := by
    intro O r hO hr ordered_pair
    have hsub : X.stalk_image_subring b q ⊆ O := by rw [ordered_pair]; exact localization_antitone_in_prime hr
    refine pi_adic_spanning_module.wronskian_membership_subring h_extra_83 h_wedge_trace h_derivation_membership h_prop_5 c y hclosed pred_trace nonvanishing_log_representation X O
      ⟨hO, b, r, ordered_pair⟩ D z hD (fun l => hsub (hz l)) (fun a w hw => ?_) (fun h => ?_)
    · have hw' : w ∈ (O : Set K) := hw
      rw [ordered_pair] at hw'
      have h2 := h_prime_2 r hr a w hw'
      rw [← ordered_pair] at h2
      exact h2
    · have h2 := hT O hsub h
      refine ⟨fun a => h2 _ (by simp), fun a j => h2 _ (Finset.mem_union_right _ ?_)⟩
      exact Finset.mem_image.mpr ⟨(a, j), Finset.mem_univ _, rfl⟩
  refine ⟨z, D, hD, fun l => ⟨hz l, h_prime_2 q le_rfl l⟩, ?_, fun l => ?_⟩
  · exact h_intro_param_3 ℂ K X (p + 1) b q _ pred_trace hX fun O r hO hr ordered_pair => (key O r hO hr ordered_pair).1
  · exact h_intro_param_3 ℂ K X (p + 1) b q _ pred_trace hX fun O r hO hr ordered_pair => (key O r hO hr ordered_pair).2 l

end bounded_height_framework.schanuel_main
