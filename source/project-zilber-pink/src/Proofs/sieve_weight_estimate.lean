module
public import Proofs.multiplicity_index_reindex

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

section Shapes
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

omit [DecidableEq σ] in
theorem bounded_coefficient_condition_additive_combinatorics_sieve.split {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a)
    (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) (θ : ℝ≥0) :
    bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ) := by
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_⟩
  · rintro (α | α)
    exacts [((ha.1 P hP).1 α).admissible_family_min θ, ((ha.1 P hP).1 α).admissible_family_subtraction θ]
  · rintro (α | α) m μ
    · exact (NNReal.coe_le_coe.2 (min_le_left _ _)).trans ((ha.1 P hP).2 α m μ)
    · exact (NNReal.coe_le_coe.2 tsub_le_self).trans ((ha.1 P hP).2 α m μ)
  · refine ⟨?_, ha.2.2⟩
    simp only [Fintype.card_sum, Nat.cast_add]
    linarith

omit [DecidableEq σ] [DecidableEq σ'] in
theorem bounded_coefficient_condition_additive_combinatorics_sieve.swap {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (h : bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P => Sum.elim (a P) (a' P)) :
    bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P => Sum.elim (a' P) (a P) := by
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_⟩
  · rintro (α | α)
    exacts [(h.1 P hP).1 (Sum.inr α), (h.1 P hP).1 (Sum.inl α)]
  · rintro (α | α) m μ
    exacts [(h.1 P hP).2 (Sum.inr α) m μ, (h.1 P hP).2 (Sum.inl α) m μ]
  · refine ⟨?_, h.2.2⟩
    have := h.2.1
    simp only [Fintype.card_sum, Nat.cast_add] at this ⊢
    linarith

omit [DecidableEq σ] [DecidableEq σ'] in
theorem bounded_coefficient_condition_additive_combinatorics_sieve.zero_left_pair {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (h : bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P => Sum.elim (a P) (a' P)) :
    bounded_coefficient_condition_additive_combinatorics_sieve ω S n a := by
  refine ⟨fun P hP => ⟨fun α => (h.1 P hP).1 (Sum.inl α), fun α m μ => (h.1 P hP).2 (Sum.inl α) m μ⟩, ?_, h.2.2⟩
  have := h.2.1
  simp only [Fintype.card_sum, Nat.cast_add] at this
  have : (0 : ℝ) ≤ Fintype.card σ' := Nat.cast_nonneg _
  linarith

private theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.swap {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P => Sum.elim (a P) (a' P)) {q : σ → ℕ}
    {q' : σ' → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ}
    (h : w.compatibility_condition_extension_data_boundedness ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim q q') B e) :
    w.compatibility_condition_extension_data_boundedness ω S n (fun P => Sum.elim (a' P) (a P)) (Sum.elim q' q) B e := by
  have h1 := (h.replace_q (q' := fun x => Sum.elim q' q (Equiv.sumComm σ σ' x))
    (by funext x; rcases x with x | x <;> rfl)).indep_family_reindex hst (Equiv.sumComm σ σ')
  exact h1.replace_coefficient_function fun P _ => by funext x; rcases x with x | x <;> rfl

end Shapes

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.doubling_step {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S G : ℝ} (hreg : ultrafilter_growth_data ω S G) {n r : ℕ}
    {a : Nat.Primes → ℕ → ℝ → ℝ≥0} (ha : ∀ P ∈ ω.S, decreasing_truncated_sequence_prop n (a P))
    (h_remaining_assumption : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) {t : ℝ≥0} (ht : 2 * (t : ℝ) ≤ S)
    (hr : 2 * (2 : ℝ) ^ (r + 1) ≤ S) {Q₀ Q₁ Q₂ : ℕ} [NeZero Q₀] [NeZero Q₁] [NeZero Q₂]
    (prod_monic : parameter_size_constraints_complexity_degree_bounds ω S n fun _ : Unit => Q₀) (hQ₁ : parameter_size_constraints_complexity_degree_bounds ω S n fun _ : Unit => Q₁)
    (hQ₂ : parameter_size_constraints_complexity_degree_bounds ω S n fun _ : Unit => Q₂) (height_zero_one_bound_2 : (Q₁ : ℝ) * S ^ 20 ≤ Q₀) (h12 : (Q₂ : ℝ) * S ^ 20 ≤ Q₁)
    {B e : ℝ} (hB : B + 2 * S ^ 30 ≤ G) (he : e + 2 / S ≤ 1)
    (h : w.compatibility_condition_extension_data_boundedness ω S n (fun P (β : Fin (2 ^ r)) m μ => min_remainder (2 * t) β (a P m μ)) (fun _ => Q₀) B e) :
    w.compatibility_condition_extension_data_boundedness ω S n (fun P (k : Fin (2 ^ (r + 1))) m μ => min_remainder t k (a P m μ)) (fun _ => Q₂)
      (B + 3 * S ^ 30) (e + 3 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1
  have s_pow_20_pos : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
  have hG : (0 : ℝ) ≤ G := le_trans (by positivity) hreg.2.1
  have h_self_pow : (0 : ℝ) ≤ S ^ 30 := by positivity
  have h_inv_submult : (0 : ℝ) ≤ 1 / S := by positivity
  have hpr : (2 : ℝ) ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
  have h_inv_sq_le_b_sq : 2 / S = 1 / S + 1 / S := by ring
  have h_three_over_s : 3 / S = 1 / S + 1 / S + 1 / S := by ring
  have hp0 : (0 : ℝ) < 2 ^ r := by positivity
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := t.2
  have property_C_monotone : ∀ x : ℝ≥0, x ≤ 2 * t → (x : ℝ) ≤ S := fun x hx =>
    (NNReal.coe_le_coe.2 hx).trans (by push_cast; linarith)
  have h2t : t ≤ 2 * t := by
    rw [two_mul]
    exact le_add_self
  have eval_zero_iff_neg : (Q₂ : ℝ) * S ^ 20 ≤ Q₀ := by
    have : (Q₁ : ℝ) ≤ Q₁ * S ^ 20 := le_mul_of_one_le_right (Nat.cast_nonneg _) s_pow_20_pos
    linarith
  have hF : bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P (β : Fin (2 ^ r)) m μ => min_remainder (2 * t) β (a P m μ) := by
    refine ⟨fun P hP => ⟨fun β => (ha P hP).min_remainder _ _, fun β m μ => property_C_monotone _ (f_bounded_by_threshold _ _ _)⟩, ?_, h_remaining_assumption⟩
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have h1 := h.split hreg hF (by simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]; linarith)
    (index_type_invariance prod_monic _) (index_type_invariance hQ₁ _) (fun _ => height_zero_one_bound_2) (θ := t) (by linarith) (by linarith) (by linarith)
  have hF₁ : bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P => Sum.elim (fun (β : Fin (2 ^ r)) m μ => min (min_remainder (2 * t) β (a P m μ)) t)
      (fun (β : Fin (2 ^ r)) m μ => min_remainder (2 * t) β (a P m μ) - t) := by
    refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h_remaining_assumption⟩
    · rintro (β | β)
      exacts [((ha P hP).min_remainder _ _).admissible_family_min t, ((ha P hP).min_remainder _ _).admissible_family_subtraction t]
    · rintro (β | β) m μ
      · exact property_C_monotone _ ((min_le_right _ _).trans h2t)
      · exact property_C_monotone _ (tsub_le_self.trans (f_bounded_by_threshold _ _ _))
    · simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      linarith
  have h2 := h1.split hreg hF₁
    (by simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; linarith)
    (weight_combine_index_maps (index_type_invariance prod_monic _) (index_type_invariance hQ₁ _)) (index_type_invariance hQ₂ _)
    (by rintro (x | x); exacts [eval_zero_iff_neg, h12]) (θ := 0) (by simp; linarith) (by linarith) (by linarith)
  have h_iterate_stabilized := hF₁.split
    (by simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; linarith) 0
  have h4 := h2.swap h_iterate_stabilized
  have h5 := h4.drop hreg h_iterate_stabilized.swap (weight_combine_index_maps (index_type_invariance hQ₂ _) (weight_combine_index_maps (index_type_invariance prod_monic _) (index_type_invariance hQ₁ _)))
    (by linarith) (by linarith)
  have reduction_coordinate_height_dichotomy := h5.indep_family_reindex h_iterate_stabilized.swap.zero_left_pair (fin_sum_equiv_fin_succ r) (q' := fun _ => Q₂)
  have key : ∀ P (x : Fin (2 ^ r) ⊕ Fin (2 ^ r)) m μ,
      Sum.elim (fun (β : Fin (2 ^ r)) m μ => min (min_remainder (2 * t) β (a P m μ)) t)
        (fun (β : Fin (2 ^ r)) m μ => min_remainder (2 * t) β (a P m μ) - t) x m μ - 0 =
        min_remainder t (fin_sum_equiv_fin_succ r x) (a P m μ) := by
    rintro P (β | β) m μ
    · simp only [Sum.elim_inl, tsub_zero]
      rw [fin_sum_equiv_left_even, min_doubling_theta_identity]
    · simp only [Sum.elim_inr, tsub_zero]
      rw [fin_sum_equiv_right_odd, subtraction_doubling_theta_identity]
  have h7 := reduction_coordinate_height_dichotomy.replace_coefficient_function (b := fun P (k : Fin (2 ^ (r + 1))) m μ => min_remainder t k (a P m μ)) fun P _ => by
    funext k m μ
    exact (key P ((fin_sum_equiv_fin_succ r).symm k) m μ).trans (by rw [Equiv.apply_symm_apply])
  exact h7.mono (by linarith) (by linarith)

end additive_combinatorics_sieve
