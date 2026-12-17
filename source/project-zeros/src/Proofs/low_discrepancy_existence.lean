module
public import Proofs.sieve_weighted_indicator
public import Proofs.zmod_density_equidistribution

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.low_discrepancy_existence
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

private theorem zmod_val_congruence_low_discrepancy_existence {n m : ℕ} [NeZero m] {a : ZMod n} {f : ZMod m} {k : ℕ}
    (h : (a.val : ℤ) = (f.val : ℤ) + (m : ℤ) * (k : ℤ)) : ((a.val : ℤ) : ZMod m) = f := by
  rw [h]
  push_cast
  simp

private theorem outer_measure_monotone_low_discrepancy_existence {A B : product_finite_type → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B :=
  measureReal_mono fun o ho => h o ho

private theorem outer_measure_subadditive_three {A B C D : product_finite_type → Prop} (h : ∀ o, A o → B o ∨ C o ∨ D o) :
    probability_x A ≤ probability_x B + probability_x C + probability_x D := by
  unfold probability_x
  calc well_typed_assignment.real {o | A o} ≤ well_typed_assignment.real ({o | B o} ∪ {o | C o} ∪ {o | D o}) :=
        measureReal_mono fun o ho => by rcases h o ho with h | h | h <;> simp [h]
    _ ≤ well_typed_assignment.real ({o | B o} ∪ {o | C o}) + well_typed_assignment.real {o | D o} := measureReal_union_le _ _
    _ ≤ _ := add_le_add (measureReal_union_le _ _) le_rfl

private theorem pair_sum_cardinality_bound {Q q : ℕ} (h_mem_3 : q ≤ Q) :
    ((Finset.range Q ×ˢ Finset.range q).filter fun c : ℕ × ℕ => Q ≤ c.1 + c.2).card * 2 ≤ q * q := by
  rw [Finset.card_filter, Finset.sum_product_right]
  have hj : ∀ j ∈ Finset.range q, (∑ i ∈ Finset.range Q, if Q ≤ i + j then 1 else 0) = j := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← Finset.card_filter]
    have e : (Finset.range Q).filter (fun i => Q ≤ i + j) = Finset.Ico (Q - j) Q := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [e, Nat.card_Ico]
    omega
  rw [Finset.sum_congr rfl hj, Finset.sum_range_id_mul_two]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

private theorem measure_sum_vals_bound {Q q : ℕ} [NeZero Q] [NeZero q] (h_mem_3 : q ≤ Q) {Z : product_finite_type → ZMod Q × ZMod q}
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) : probability_x (fun o => Q ≤ (Z o).1.val + (Z o).2.val) ≤ (q : ℝ) / (2 * Q) := by
  set f : ZMod Q × ZMod q → ℕ × ℕ := fun p => (p.1.val, p.2.val) with hf
  have hs : ∀ o, (f ∘ Z) o ∈ Finset.range Q ×ˢ Finset.range q := fun o => by
    simp only [Function.comp, hf, Finset.mem_product, Finset.mem_range]
    exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩
  have e := independent_family_measure.loc_expectation_finite_sum (one_point_weighted_sum_probabilistic_independence_bounds.1.comp f) (fun c : ℕ × ℕ => Q ≤ c.1 + c.2) hs
  rw [Finset.filter_congr_decidable] at e
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hc : ∀ c ∈ Finset.range Q ×ˢ Finset.range q, probability_x (fun o => (f ∘ Z) o = c) = 1 / ((Q : ℝ) * q) := by
    rintro ⟨i, j⟩ hc
    simp only [Finset.mem_product, Finset.mem_range] at hc
    rw [independent_family_measure.probability_congr (B := fun o => Z o = ((i : ZMod Q), (j : ZMod q))), one_point_weighted_sum_probabilistic_independence_bounds.2, Fintype.card_prod,
      ZMod.card, ZMod.card]
    · push_cast; rfl
    · intro o
      simp only [Function.comp, hf, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        refine Prod.ext ?_ ?_
        · rw [← h1, ZMod.natCast_zmod_val]
        · rw [← h2, ZMod.natCast_zmod_val]
      · intro h
        rw [h]
        exact ⟨ZMod.val_cast_of_lt hc.1, ZMod.val_cast_of_lt hc.2⟩
  refine (le_of_eq e).trans ?_
  rw [Finset.sum_congr rfl fun c hc' => hc c (Finset.mem_filter.1 hc').1, Finset.sum_const, nsmul_eq_mul]
  have hk : ((((Finset.range Q ×ˢ Finset.range q).filter fun c : ℕ × ℕ => Q ≤ c.1 + c.2).card : ℕ) : ℝ) * 2 ≤
      (q : ℝ) * q := by exact_mod_cast pair_sum_cardinality_bound h_mem_3
  have h_q_le_q_4 : (q : ℝ) ≤ Q := by exact_mod_cast h_mem_3
  have key : ((((Finset.range Q ×ˢ Finset.range q).filter fun c : ℕ × ℕ => Q ≤ c.1 + c.2).card : ℕ) : ℝ) *
      (1 / ((Q : ℝ) * q)) ≤ (q : ℝ) / (2 * Q) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact key

theorem existence_of_low_discrepancy_triple {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] {A : product_finite_type → ∀ α, ZMod (Q α)} {X : product_finite_type → ∀ α, ZMod (q α)} (hU : uniform_random_variable (shifted_pair A X))
    {m : ℕ} [NeZero m] {τ : ℝ} (hτ : τ ≤ 1) (hm : ∀ α, 10 * (m : ℝ) ≤ τ * q α)
    (hQ : ∀ α, (q α : ℝ) ≤ τ * Q α) :
    ∃ E E' : product_finite_type → σ → ZMod m, uniform_random_variable (shifted_pair E E') ∧
      (∀ α, probability_x (fun o => E o α ≠ slice_by_fixed_q m (fun o' => ((A o' α).val : ℤ)) o) ≤ τ) ∧
      (∀ α, probability_x (fun o => E' o α ≠ slice_by_fixed_q m (fun o' => ((X o' α).val : ℤ)) o) ≤ τ) ∧
      ∀ α, probability_x (fun o => E o α + E' o α ≠ slice_by_fixed_q m (fun o' => ((zmod_shift_add (A o') (X o') α).val : ℤ)) o) ≤ τ := by
  classical
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have zero_character_bounded_denominator : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_log_height_nonneg_2 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
  have g_nonzero_tau : ∀ α, 0 < τ := fun α => by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (zero_character_bounded_denominator α).le
    linarith [hm α]
  have integrality_iff_real_cast : ∀ α, (m : ℝ) ≤ q α := fun α => by nlinarith [hm α, zero_character_bounded_denominator α, g_nonzero_tau α]
  have h_mem_3 : ∀ α, (q α : ℝ) ≤ Q α := fun α => by nlinarith [hQ α, h_log_height_nonneg_2 α, g_nonzero_tau α]
  have map_poly_le_r : ∀ α, m ≤ q α := fun α => by exact_mod_cast integrality_iff_real_cast α
  have h_q_le_q : ∀ α, q α ≤ Q α := fun α => by exact_mod_cast h_mem_3 α
  have hbq : ∀ α, (m : ℝ) / q α ≤ τ / 10 := fun α => by
    rw [div_le_iff₀ (zero_character_bounded_denominator α)]; linarith [hm α]
  have h_b_ne_zero_2 : ∀ α, (m : ℝ) / Q α ≤ τ / 10 := fun α =>
    (div_le_div_of_nonneg_left (by positivity) (zero_character_bounded_denominator α) (h_mem_3 α)).trans (hbq α)
  obtain ⟨F, F', K, K', threshold_bound_indexing_construction, hA, hX⟩ :=
    matrix_split_data.exists_approximate_decomposition_mod_m hU (m := m) (fun α => (map_poly_le_r α).trans (h_q_le_q α)) map_poly_le_r
  obtain ⟨transcendence_rank_bundle, mem_comap_inf, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 threshold_bound_indexing_construction
  have hP : uniform_random_variable (shifted_pair F F') := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨independent_family_measure.indep_fst transcendence_rank_bundle, independent_family_measure.indep_fst mem_comap_inf,
    hI.mono (independent_family_measure.indep_left F K) (independent_family_measure.indep_left F' K')⟩
  have hw : ∀ α, probability_x (fun o => Q α ≤ (A o α).val + (X o α).val) ≤ τ / 2 := by
    intro α
    let g : ((∀ α, ZMod (Q α)) × ∀ α, ZMod (q α)) →+ ZMod (Q α) × ZMod (q α) :=
      (Pi.evalAddMonoidHom (fun α => ZMod (Q α)) α).prodMap (Pi.evalAddMonoidHom (fun α => ZMod (q α)) α)
    have hg : Function.Surjective g := by
      rintro ⟨a, x⟩
      exact ⟨(Pi.single α a, Pi.single α x), by simp [g]⟩
    have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable (fun o => (A o α, X o α)) := uniform_random_variable.comp hU (surjective_add_hom_is_measurable g hg)
    refine (measure_sum_vals_bound (h_q_le_q α) one_point_weighted_sum_probabilistic_independence_bounds).trans ?_
    rw [div_le_iff₀ (by linarith [h_log_height_nonneg_2 α])]
    nlinarith [hQ α]
  refine ⟨F, F', hP, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · refine (outer_measure_monotone_low_discrepancy_existence ?_).trans ((hA α).trans ((h_b_ne_zero_2 α).trans (by linarith [g_nonzero_tau α])))
    intro o ho he
    have coroot_commutes_with_other_e : ((A o α).val : ℤ) = ((F o α).val : ℤ) + (m : ℤ) * ((K o α : ℕ) : ℤ) := he
    exact ho (zmod_val_congruence_low_discrepancy_existence coroot_commutes_with_other_e).symm
  · refine (outer_measure_monotone_low_discrepancy_existence ?_).trans ((hX α).trans ((hbq α).trans (by linarith [g_nonzero_tau α])))
    intro o ho he
    have coroot_commutes_with_other_e : ((X o α).val : ℤ) = ((F' o α).val : ℤ) + (m : ℤ) * ((K' o α : ℕ) : ℤ) := he
    exact ho (zmod_val_congruence_low_discrepancy_existence coroot_commutes_with_other_e).symm
  · refine (outer_measure_subadditive_three (B := fun o => lift_vec_to_O (fun o => A o α) o ≠ lift_vec_to_O (fun o => F o α) o + (m : ℤ) * ((K o α : ℕ) : ℤ))
      (C := fun o => lift_vec_to_O (fun o => X o α) o ≠ lift_vec_to_O (fun o => F' o α) o + (m : ℤ) * ((K' o α : ℕ) : ℤ))
      (D := fun o => Q α ≤ (A o α).val + (X o α).val) ?_).trans ?_
    · intro o ho
      by_contra hn
      simp only [not_or, ne_eq, not_not, not_le] at hn
      obtain ⟨h1, h2, h3⟩ := hn
      have h_coeff_eq_5 : ((A o α).val : ℤ) = ((F o α).val : ℤ) + (m : ℤ) * ((K o α : ℕ) : ℤ) := h1
      have h2' : ((X o α).val : ℤ) = ((F' o α).val : ℤ) + (m : ℤ) * ((K' o α : ℕ) : ℤ) := h2
      have hxv : ((((X o α).val : ℕ) : ZMod (Q α))).val = (X o α).val :=
        ZMod.val_cast_of_lt (lt_of_lt_of_le (ZMod.val_lt _) (h_q_le_q α))
      have boolean_component_weight : (zmod_shift_add (A o) (X o) α).val = (A o α).val + (X o α).val := by
        show (A o α + (((X o α).val : ℕ) : ZMod (Q α))).val = _
        rw [ZMod.val_add_of_lt (by rw [hxv]; exact h3), hxv]
      apply ho
      show F o α + F' o α = ((((zmod_shift_add (A o) (X o) α).val : ℕ) : ℤ) : ZMod m)
      rw [boolean_component_weight, Nat.cast_add, Int.cast_add, zmod_val_congruence_low_discrepancy_existence h_coeff_eq_5, zmod_val_congruence_low_discrepancy_existence h2']
    · linarith [hA α, hX α, hw α, h_b_ne_zero_2 α, hbq α, g_nonzero_tau α]

end spectral_character_approximation.normalization_structure.low_discrepancy_existence
