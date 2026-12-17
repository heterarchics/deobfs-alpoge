import Proofs.nonarch_valuation_classes

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.binary_tree

open Filter
open scoped NNReal Classical

namespace integral_element_scaling

theorem integral_element_scaled (hInt : Integral) {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {S T : Finset K} (hD : val_subring_condition S T) {s t₀ : K} (hs : s ∈ S) (ht₀ : t₀ ≠ 0) :
    IsIntegral (Algebra.adjoin ℚ ((T.image (· / t₀) : Finset K) : Set K)) (s / t₀) := by
  apply hInt
  intro β hβ hT
  obtain ⟨t, htT, hst⟩ := hD β hβ s hs
  have h1 : β (t / t₀) ≤ 1 := hT _ (Finset.mem_image_of_mem _ htT)
  have beta_ne_zero : 0 < β t₀ := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff β).mpr ht₀)
  rw [map_div₀] at h1 ⊢
  exact (div_le_one₀ beta_ne_zero).mpr (hst.trans ((div_le_one₀ beta_ne_zero).mp h1))

theorem all_zero_if_T_zero {K : Type} [Field K] [CharZero K] {S T : Finset K} (hD : val_subring_condition S T)
    (hT : ∀ t ∈ T, t = 0) : ∀ s ∈ S, s = 0 := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := hD 1 (fun n hn => Valuation.one_apply_of_ne_zero (Nat.cast_ne_zero.mpr hn)) s hs
  rw [hT t ht, map_zero] at hst
  by_contra h
  rw [Valuation.one_apply_of_ne_zero h] at hst
  exact one_ne_zero (le_antisymm hst bot_le)

end integral_element_scaling

open integral_element_scaling in
theorem implication_i_proof : statement_triple_implies_k := by
  intro hSup hInt h_l1_norm_height K _ _ _ S T hD
  by_cases hT : ∃ t ∈ T, t ≠ 0
  · obtain ⟨t₁, h_t1_not_in_t, ht₁⟩ := hT
    set T₀ := T.filter (· ≠ 0) with hT₀
    have key : ∀ p : S × T₀, ∃ M L : ℕ, M ≠ 0 ∧ ∀ᶠ τ : valuation_data_valuation_norm_height_bounds K in gen K,
        (∀ a ∈ T.image (· / p.2.1), τ.v (τ.φ a) ≤ 1) →
        τ.v M * τ.v (τ.φ (p.1.1 / p.2.1)) ≤ L ∧
          (IsNonarchimedean τ.v → τ.v M * τ.v (τ.φ (p.1.1 / p.2.1)) ≤ 1) :=
      fun p => h_l1_norm_height K _ _ (integral_element_scaled hInt hD p.1.2 (Finset.mem_filter.mp p.2.2).2)
    choose M L hM homogeneous_form_eval_diophantine_approximation_main_2 using key
    have m_eq_n_mul_two_t : ∏ p, M p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => hM p
    refine ⟨∏ p, M p, (∏ p, M p) * ∏ p, (L p + 1), m_eq_n_mul_two_t,
      mul_ne_zero m_eq_n_mul_two_t (Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero _), ?_⟩
    have h_divides_iff : ∀ᶠ τ : valuation_data_valuation_norm_height_bounds K in gen K, ∀ q : T × T₀, τ.φ (q.1.1 / q.2.1) = τ.φ q.1.1 / τ.φ q.2.1 :=
      eventually_all.mpr fun q => phi_converges_to_ring_hom.property_closed_under_division _ _
    have h_eventually_mul : ∀ᶠ τ : valuation_data_valuation_norm_height_bounds K in gen K, ∀ q : S × T₀, τ.φ (q.1.1 / q.2.1) = τ.φ q.1.1 / τ.φ q.2.1 :=
      eventually_all.mpr fun q => phi_converges_to_ring_hom.property_closed_under_division _ _
    filter_upwards [eventually_all.mpr homogeneous_form_eval_diophantine_approximation_main_2, h_divides_iff, h_eventually_mul, phi_converges_to_ring_hom.zero_2, (hSup K T T).2]
      with τ hτ reindexed_eq_t h_tau_in_s h0 hpos
    have h_t := (hSup K T T).1 τ
    obtain ⟨a, h_26, ha⟩ := h_t.2.2.2.2 ⟨t₁, h_t1_not_in_t⟩
    have sup_t_positive : 0 < τ.sup_2 T := hpos.2.mpr ⟨t₁, h_t1_not_in_t, ht₁⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [h0, map_zero] at ha
      linarith
    have a_in_t0 : a ∈ T₀ := Finset.mem_filter.mpr ⟨h_26, ha0⟩
    have house_one_le_one_house_function_and_theta_polynomials : ∀ s : S, τ.v ((∏ p, M p : ℕ) : τ.k) * τ.v (τ.φ s) ≤
        (((∏ p, M p) * ∏ p, (L p + 1) : ℕ) : ℝ) * τ.sup_2 T ∧
        (IsNonarchimedean τ.v → τ.v ((∏ p, M p : ℕ) : τ.k) * τ.v (τ.φ s) ≤ τ.sup_2 T) := by
      intro s
      have h_matrix_exists : ∀ b ∈ T.image (· / a), τ.v (τ.φ b) ≤ 1 := by
        intro b hb
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
        have := reindexed_eq_t (⟨t, ht⟩, ⟨a, a_in_t0⟩)
        simp only at this
        rw [this, map_div₀, ← ha]
        exact div_le_one_of_le₀ (h_t.2.2.1 t ht) sup_t_positive.le
      have hp := hτ (s, ⟨a, a_in_t0⟩) h_matrix_exists
      have hq := h_tau_in_s (s, ⟨a, a_in_t0⟩)
      simp only at hp hq
      rw [hq, map_div₀, ← ha, ← mul_div_assoc, div_le_iff₀ sup_t_positive, div_le_iff₀ sup_t_positive, one_mul] at hp
      obtain ⟨hX1, hX2⟩ := hp
      set p : S × T₀ := (s, ⟨a, a_in_t0⟩)
      have hsplit := Finset.mul_prod_erase Finset.univ M (Finset.mem_univ p)
      set R := ∏ x ∈ Finset.univ.erase p, M x
      rw [← hsplit]
      push_cast
      rw [map_mul, mul_comm (τ.v (M p : τ.k)), mul_assoc]
      have h_log_height_nonneg_4 : 0 ≤ τ.v (M p : τ.k) * τ.v (τ.φ s) := by positivity
      have r_nonneg : 0 ≤ τ.v (R : τ.k) := by positivity
      refine ⟨?_, fun hna => ?_⟩
      · have h_eventually_bound_2 : τ.v (R : τ.k) ≤ R := τ.v.apply_nat_le_self R
        have hMp : (1 : ℝ) ≤ M p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hM p)
        have hLp : (L p : ℝ) ≤ ∏ q, ((L q : ℝ) + 1) := by
          have h := Finset.single_le_prod (f := fun q => L q + 1) (s := Finset.univ)
            (fun q _ => Nat.le_add_left 1 (L q)) (Finset.mem_univ p)
          have h' : ((L p + 1 : ℕ) : ℝ) ≤ ((∏ q, (L q + 1) : ℕ) : ℝ) := by exact_mod_cast h
          push_cast at h'
          linarith
        have hR1 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
        have hP0 : (0 : ℝ) ≤ ∏ q, ((L q : ℝ) + 1) := by positivity
        calc τ.v (R : τ.k) * (τ.v (M p : τ.k) * τ.v (τ.φ s))
            ≤ R * (L p * τ.sup_2 T) := mul_le_mul h_eventually_bound_2 hX1 h_log_height_nonneg_4 hR1
          _ ≤ (M p * R) * ((∏ q, ((L q : ℝ) + 1)) * τ.sup_2 T) := by
            apply mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_right hLp sup_t_positive.le)
              (mul_nonneg (Nat.cast_nonneg _) sup_t_positive.le) (by positivity)
          _ = _ := by ring
      · have hR1 : τ.v (R : τ.k) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
        calc τ.v (R : τ.k) * (τ.v (M p : τ.k) * τ.v (τ.φ s)) ≤ 1 * τ.sup_2 T :=
              mul_le_mul hR1 (hX2 hna) h_log_height_nonneg_4 zero_le_one
          _ = τ.sup_2 T := one_mul _
    rcases S.eq_empty_or_nonempty with h_house_bound_10 | kernel_nonzero
    · have hS0 : τ.sup_2 S = 0 := by subst h_house_bound_10; simp [valuation_data_valuation_norm_height_bounds.sup_2]
      rw [hS0, mul_zero]
      exact ⟨mul_nonneg (Nat.cast_nonneg _) h_t.1, fun _ => h_t.1⟩
    · obtain ⟨s, hs, he⟩ := ((hSup K S T).1 τ).2.2.2.2 kernel_nonzero
      rw [he]
      exact house_one_le_one_house_function_and_theta_polynomials ⟨s, hs⟩
  · push Not at hT
    have hS := all_zero_if_T_zero hD hT
    refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
    filter_upwards [phi_converges_to_ring_hom.zero_2] with τ h0
    have hS0 : τ.sup_2 S = 0 := by
      rcases S.eq_empty_or_nonempty with rfl | kernel_nonzero
      · simp [valuation_data_valuation_norm_height_bounds.sup_2]
      · obtain ⟨a, ha, he⟩ := ((hSup K S T).1 τ).2.2.2.2 kernel_nonzero
        rw [he, hS a ha, h0, map_zero]
    have valuation_subring_integral_2 := ((hSup K T T).1 τ).1
    rw [hS0]
    exact ⟨by simpa using valuation_subring_integral_2, fun _ => by simpa using valuation_subring_integral_2⟩

end bounded_height_framework.scheme_height_bounds.binary_tree
