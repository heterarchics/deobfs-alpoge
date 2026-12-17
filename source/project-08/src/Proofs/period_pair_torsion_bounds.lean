module
public import Proofs.weierstrass_linear_independence

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_norm_bound_main_chain

open diophantine_approximation_height_bounds Real Module Matrix Complex
open scoped Classical

namespace period_pair_torsion_bounds

theorem period_pair_first_period_nonzero (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

theorem period_pair_torsion_sum_bound (h_second_component_11 : lattice_mod_shift_decay) {p : ℕ} [Fact p.Prime] {Λ : PeriodPair}
    {ι : Type} [Fintype ι] (T : ι → Finset (Fin 2 → ZMod p)) (h_main_bound : good_basis_structure_valuation_transcendence_main Λ)
    (h0 : ∀ j, 0 ∉ T j) (hdisj : ∀ j k, j ≠ k → Disjoint (T j) (T k)) :
    ∑ j, ‖sum_weierstrass_p_squared Λ (T j)‖ ≤ 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := by
  have hU : (0 : Fin 2 → ZMod p) ∉ Finset.univ.biUnion T := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    exact h0
  have h_lift_preserves_pair : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint T :=
    fun j _ k _ hjk => hdisj j k hjk
  calc ∑ j, ‖sum_weierstrass_p_squared Λ (T j)‖
      ≤ ∑ j, ∑ a ∈ T j, ‖6 * Λ.weierstrassP (lattice_point_from_zmod_pair Λ a) ^ 2 - Λ.g₂ / 2‖ :=
        Finset.sum_le_sum fun j _ => norm_sum_le _ _
    _ = ∑ a ∈ Finset.univ.biUnion T, ‖6 * Λ.weierstrassP (lattice_point_from_zmod_pair Λ a) ^ 2 - Λ.g₂ / 2‖ :=
        (Finset.sum_biUnion h_lift_preserves_pair).symm
    _ ≤ 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := h_second_component_11 p Λ _ h_main_bound hU

theorem sum_of_squares_bounded_by_square_of_sum {ι : Type} [Fintype ι] (f : ι → ℝ) (B : ℝ) (hf : ∀ j, 0 ≤ f j)
    (hB : ∑ j, f j ≤ B) : ∑ j, f j ^ 2 ≤ B ^ 2 := by
  have hB0 : 0 ≤ B := (Finset.sum_nonneg fun j _ => hf j).trans hB
  calc ∑ j, f j ^ 2 ≤ ∑ j, B * f j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have : f j ≤ B := (Finset.single_le_sum (fun k _ => hf k) (Finset.mem_univ j)).trans hB
        nlinarith [hf j]
    _ = B * ∑ j, f j := by rw [Finset.mul_sum]
    _ ≤ B * B := mul_le_mul_of_nonneg_left hB hB0
    _ = B ^ 2 := by ring

theorem parameter_bound_P_le_s_n {c s n d B P : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n)
    (hB : 0 < B) (hP : 0 < P) (hrank : c ^ 2 * d ≤ s * (c * B ^ 2)) (h_det_norm_lower_bound : P * B ^ 2 ≤ 10 ^ 4 * c * n * d) :
    P ≤ 10 ^ 4 * s * n := by
  have etale_lifting_3 : 0 < B ^ 2 := by positivity
  rcases hc.eq_or_lt with h | h
  · subst h
    have : P * B ^ 2 ≤ 0 := by simpa using h_det_norm_lower_bound
    nlinarith [mul_pos hP etale_lifting_3]
  · have hcd : c * d ≤ s * B ^ 2 := by
      have : c * (c * d) ≤ c * (s * B ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this h
    have : P * B ^ 2 ≤ (10 ^ 4 * s * n) * B ^ 2 := by
      calc P * B ^ 2 ≤ 10 ^ 4 * c * n * d := h_det_norm_lower_bound
        _ = 10 ^ 4 * n * (c * d) := by ring
        _ ≤ 10 ^ 4 * n * (s * B ^ 2) := by gcongr
        _ = (10 ^ 4 * s * n) * B ^ 2 := by ring
    exact le_of_mul_le_mul_right this etale_lifting_3

end period_pair_torsion_bounds

open period_pair_torsion_bounds in
theorem main_chain_final_holds : main_chain_final := by
  intro h_ae_linear h_second_component_11 p _ Λ A ι _ S x δ h_main_bound h0 bound_add_diophantine_approximation_bounds_7 hmul hdisj hdiag h_det_norm_lower_bound
  set B : ℝ := 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4
  obtain ⟨s, hli, pred_trace⟩ :=
    h_ae_linear ι (Matrix (Fin 2) (Fin 2) (ZMod p)) (fun i m => sum_weierstrass_p_squared Λ (S i m)) x
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hB : 0 < B := by
    have : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (period_pair_first_period_nonzero Λ)
    positivity
  have height_bound_bilinear : ∀ i, ∑ j, ‖sum_weierstrass_p_squared Λ (S i (x j))‖ ^ 2 ≤ B ^ 2 := fun i =>
    sum_of_squares_bounded_by_square_of_sum _ _ (fun _ => norm_nonneg _)
      (period_pair_torsion_sum_bound h_second_component_11 (fun j => S i (x j)) h_main_bound (fun j => h0 i _) (hdisj i))
  have htrace : ∑ i, sum_weierstrass_p_squared Λ (S i (x i)) = (Fintype.card ι : ℂ) * δ := by
    simp [hdiag]
  have hrank : ((Fintype.card ι : ℝ)) ^ 2 * ‖δ‖ ^ 2 ≤ s.card * (Fintype.card ι * B ^ 2) := by
    have h1 : ‖∑ i, sum_weierstrass_p_squared Λ (S i (x i))‖ ^ 2 = (Fintype.card ι : ℝ) ^ 2 * ‖δ‖ ^ 2 := by
      rw [htrace, norm_mul, Complex.norm_natCast, mul_pow]
    have h2 : ∑ i, ∑ j, ‖sum_weierstrass_p_squared Λ (S i (x j))‖ ^ 2 ≤ Fintype.card ι * B ^ 2 := by
      calc ∑ i, ∑ j, ‖sum_weierstrass_p_squared Λ (S i (x j))‖ ^ 2 ≤ ∑ _i : ι, B ^ 2 :=
            Finset.sum_le_sum fun i _ => height_bound_bilinear i
        _ = Fintype.card ι * B ^ 2 := by simp
    rw [← h1]
    exact pred_trace.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have h_factorization_8 : (p : ℝ) ^ 4 ≤ 10 ^ 4 * s.card * A.ncard :=
    parameter_bound_P_le_s_n (Nat.cast_nonneg _) (Nat.cast_nonneg _) hB
      (by positivity) hrank h_det_norm_lower_bound
  refine ⟨s.card, fun k => S (s.equivFin.symm k), by exact_mod_cast h_factorization_8, fun k m => h0 _ m,
    fun k m a ha => bound_add_diophantine_approximation_bounds_7 _ m a ha, fun k m g hg hu => hmul _ m g hg hu, ?_⟩
  exact hli.comp _ s.equivFin.symm.injective

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_norm_bound_main_chain
