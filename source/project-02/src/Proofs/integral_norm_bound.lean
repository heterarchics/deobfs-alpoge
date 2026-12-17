module
public import Proofs.place_norm_weight_bound

@[expose] public section

namespace bounded_height_framework.distance_completeness.implication_single_c
open NumberField

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private lemma int_is_integral_in_F (c : ℤ) : IsIntegral ℤ (c : F) := by
  simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := c)

private lemma denominator_clearing_integral_element (x : F) : ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : F) * x) := by
  have hx : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (.of_finite ℚ x)
  obtain ⟨y, hy0, hy⟩ := hx.exists_integral_multiple
  rw [zsmul_eq_mul] at hy
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, ?_⟩
  rcases Int.natAbs_eq y with h | h
  · rw [h] at hy
    simpa using hy
  · rw [h] at hy
    simpa using hy.neg

private lemma exists_K_integral_and_place_bounded (x : F) :
    ∃ K : ℕ, 0 < K ∧ IsIntegral ℤ ((K : F) * x) ∧ ∀ v : InfinitePlace F, v x ≤ K := by
  obtain ⟨D, hD, rep_zero_witness⟩ := denominator_clearing_integral_element x
  obtain ⟨M, hM⟩ := exists_nat_ge (∑ v : InfinitePlace F, v x)
  refine ⟨D * (M + 1), Nat.mul_pos hD M.succ_pos, ?_, fun v => ?_⟩
  · have h : ((D * (M + 1) : ℕ) : F) * x = (((M + 1 : ℕ) : ℤ) : F) * ((D : F) * x) := by
      push_cast; ring
    rw [h]
    exact (int_is_integral_in_F _).mul rep_zero_witness
  · have h1 : v x ≤ M :=
      (Finset.single_le_sum (fun u _ => apply_nonneg u x) (Finset.mem_univ v)).trans hM
    have h2 : (M : ℝ) ≤ ((D * (M + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_succ M).trans (Nat.le_mul_of_pos_left _ hD)
    exact h1.trans h2

private lemma norm_bounded_by_K_given_integrality_and_place_bound {x : F} {K : ℕ} (hK : IsIntegral ℤ ((K : F) * x))
    (frame_derivative_formula : ∀ v : InfinitePlace F, v x ≤ K) {N : ℕ+} (hN : K ∣ (N : ℕ)) (w : valuation_subring_data_reduced_basis_valuation F) :
    w.norm x ≤ w.bound N := by
  obtain ⟨c, hc⟩ := hN
  have hKN : K ≤ (N : ℕ) := Nat.le_of_dvd N.pos ⟨c, hc⟩
  rcases w with v | w
  · refine le_trans ?_ (le_max_left _ _)
    have h : v x ≤ v ((N : ℕ) : F) := by
      rw [InfinitePlace.map_natCast]
      exact (frame_derivative_formula v).trans (by exact_mod_cast hKN)
    exact pow_le_pow_left₀ (apply_nonneg v x) h _
  · refine le_trans ?_ (le_max_right _ _)
    show w x ≤ (w ((N : ℕ) : F))⁻¹
    have h_pos_n : 0 < w ((N : ℕ) : F) := FinitePlace.pos_iff.2 (by exact_mod_cast N.ne_zero)
    have hint : IsIntegral ℤ (((N : ℕ) : F) * x) := by
      have h : ((N : ℕ) : F) * x = (((c : ℕ) : ℤ) : F) * ((K : F) * x) := by
        rw [hc]; push_cast; ring
      rw [h]
      exact (int_is_integral_in_F _).mul hK
    have h1 : w (((N : ℕ) : F) * x) ≤ 1 := by
      have := FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal w) (⟨_, hint⟩ : 𝓞 F)
      rwa [FinitePlace.norm_embedding_eq] at this
    rw [map_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 h_pos_n.le)
    rwa [← mul_assoc, inv_mul_cancel₀ h_pos_n.ne', one_mul, mul_one] at h2

theorem uniform_norm_bound_for_finite_family {F ι : Type} [Field F] [NumberField F] [Finite ι] (x : ι → F) :
    ∃ N : ℕ+, ∀ (w : valuation_subring_data_reduced_basis_valuation F) (i : ι), w.norm (x i) ≤ w.bound N := by
  choose K hK0 h_is_integral h_box_count_ineq using fun i => exists_K_integral_and_place_bounded (x i)
  have := Fintype.ofFinite ι
  refine ⟨⟨∏ i, K i, Finset.prod_pos fun i _ => hK0 i⟩, fun w i => ?_⟩
  exact norm_bounded_by_K_given_integrality_and_place_bound (N := ⟨∏ i, K i, Finset.prod_pos fun i _ => hK0 i⟩) (h_is_integral i) (h_box_count_ineq i)
    (Finset.dvd_prod_of_mem K (Finset.mem_univ i)) w

end bounded_height_framework.distance_completeness.implication_single_c
