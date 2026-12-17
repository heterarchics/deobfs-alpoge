module
public import Proofs.j_invariant_height_bound
public import Proofs.height_bound_conditions

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private theorem height_one_positive_implies_val_lt_one {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : 0 < valuation_log_at v x) : v.valuation F x < 1 := by
  unfold valuation_log_at at h
  by_cases hx : v.valuation F x = 0
  · rw [hx]
    exact zero_lt_one
  · have h' : WithZero.log (v.valuation F x) < 0 := by omega
    simpa using (WithZero.log_lt_iff_lt_exp hx).1 h'

private theorem height_one_negative_implies_val_gt_one {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : 0 < -valuation_log_at v x) : 1 < v.valuation F x := by
  unfold valuation_log_at at h
  have hx : v.valuation F x ≠ 0 := by
    intro hx
    rw [hx, WithZero.log_zero] at h
    simp at h
  have h' : (0 : ℤ) < WithZero.log (v.valuation F x) := by omega
  simpa using (WithZero.lt_log_iff_exp_lt hx).1 h'

private theorem valuation_of_inverse_valuation_height_bounds_5 (v : HeightOneSpectrum (𝓞 F)) (x : F) : valuation_log_at v x⁻¹ = -valuation_log_at v x := by
  unfold valuation_log_at
  rw [map_inv₀, WithZero.log_inv]

private theorem valuation_of_divisor {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
    (h : (n : 𝓞 F) ∉ v.asIdeal) : valuation_log_at v (n : F) = 0 := by
  have h1 : v.valuation F (algebraMap (𝓞 F) F (n : 𝓞 F)) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := F) v).2 h
  rw [map_natCast] at h1
  unfold valuation_log_at
  rw [h1]
  simp

private theorem height_one_j_shift_1728 {v : HeightOneSpectrum (𝓞 F)} {j : F}
    (h : 0 < -valuation_log_at v j) : valuation_log_at v (j - 1728) = valuation_log_at v j := by
  have hj := height_one_negative_implies_val_gt_one h
  have h_1728_ne_zero : v.valuation F (1728 : F) ≤ 1 := by
    calc v.valuation F (1728 : F) = v.valuation F (algebraMap (𝓞 F) F 1728) := by
          rw [map_ofNat (algebraMap (𝓞 F) F)]
      _ ≤ 1 := HeightOneSpectrum.valuation_le_one (K := F) v (1728 : 𝓞 F)
  unfold valuation_log_at
  rw [Valuation.map_sub_eq_of_lt_left _ (h_1728_ne_zero.trans_lt hj)]

private theorem height_one_finite_exceptional_set (j : F) :
    {v : HeightOneSpectrum (𝓞 F) |
      0 < -valuation_log_at v j ∨ 0 < valuation_log_at v j ∨ 0 < valuation_log_at v (j - 1728)}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) j).union
    ((HeightOneSpectrum.Support.finite (𝓞 F) j⁻¹).union
      (HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)⁻¹))).subset ?_
  rintro v (h | h | h)
  · exact Or.inl (height_one_negative_implies_val_gt_one h)
  · refine Or.inr (Or.inl (height_one_negative_implies_val_gt_one ?_))
    rw [valuation_of_inverse_valuation_height_bounds_5]
    omega
  · refine Or.inr (Or.inr (height_one_negative_implies_val_gt_one ?_))
    rw [valuation_of_inverse_valuation_height_bounds_5]
    omega

theorem height_one_count_bound_via_good_reduction (j : F) (p M : ℕ) :
    sum_abs_norms_div_degree (good_reduction_set (6 * p) j) + sum_abs_norms_div_degree (bounded_valuation_set (6 * p) M j) ≤
      restricted_height_sum_single_j M p j := by
  set S : Set (HeightOneSpectrum (𝓞 F)) := {v | valuation_log_at v (6 * p : F) = 0 ∧
      ((0 < -valuation_log_at v j ∧ -valuation_log_at v j < M) ∨ (0 < valuation_log_at v j ∧ ¬ (3 : ℤ) ∣ valuation_log_at v j) ∨
        (0 < valuation_log_at v (j - 1728) ∧ ¬ (2 : ℤ) ∣ valuation_log_at v (j - 1728)))} with hS
  have hcast : ((6 * p : ℕ) : F) = 6 * p := by push_cast; ring
  have hfin : S.Finite := (height_one_finite_exceptional_set j).subset (by
    rintro v ⟨-, (h | h | h)⟩
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1))
  have hA : good_reduction_set (6 * p) j ⊆ S := by
    rintro v ⟨fatou_component, h⟩
    refine ⟨by rw [← hcast]; exact valuation_of_divisor fatou_component, ?_⟩
    rcases h with h | h | h
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hB : bounded_valuation_set (6 * p) M j ⊆ S := by
    rintro v ⟨fatou_component, h₁, h₂⟩
    exact ⟨by rw [← hcast]; exact valuation_of_divisor fatou_component, Or.inl ⟨h₁, h₂⟩⟩
  have hdisj : Disjoint (good_reduction_set (6 * p) j) (bounded_valuation_set (6 * p) M j) := by
    rw [Set.disjoint_left]
    rintro v ⟨-, h⟩ ⟨-, degree_bound_eq_3, -⟩
    have hsub := height_one_j_shift_1728 degree_bound_eq_3
    omega
  have hAB : good_reduction_set (6 * p) j ∪ bounded_valuation_set (6 * p) M j ⊆ S := Set.union_subset hA hB
  have key : (∑ᶠ v ∈ good_reduction_set (6 * p) j, log (Ideal.absNorm v.asIdeal : ℝ)) +
      ∑ᶠ v ∈ bounded_valuation_set (6 * p) M j, log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [← finsum_mem_union hdisj (hfin.subset hA) (hfin.subset hB), ← Set.union_sdiff_cancel hAB,
      finsum_mem_union Set.disjoint_sdiff_right ((hfin.subset hA).union (hfin.subset hB))
        hfin.sdiff]
    exact le_add_of_nonneg_right
      (finsum_nonneg fun v ↦ finsum_nonneg fun _ ↦ Real.log_natCast_nonneg _)
  unfold sum_abs_norms_div_degree restricted_height_sum_single_j
  rw [← add_div]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end valuation_height_bounds_4
