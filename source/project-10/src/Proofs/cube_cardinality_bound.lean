module
public import Proofs.discriminant_volume_counting

public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

open MeasureTheory

private lemma cube_bound_iff_integer_interval {Z : ℝ} (morphism_evaluation_at_points : 0 ≤ Z) (A : ℤ) :
    ((|A| ^ 3 : ℤ) : ℝ) ≤ Z ↔
      A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ) := by
  rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs, Nat.cast_le,
    Nat.le_floor_iff (by positivity), one_div,
    Real.le_rpow_inv_iff_of_pos (by positivity) morphism_evaluation_at_points (by norm_num)]
  norm_num

private lemma finite_set_ncard_sum_decomposition {σ : ℤ} {X Z : ℝ} (morphism_evaluation_at_points : 0 ≤ Z)
    (hfin : (integer_discriminant_set σ X Z).Finite) :
    (integer_discriminant_set σ X Z).ncard =
      ∑ A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ),
        {B : ℤ | 0 < σ * elliptic_curve_discriminant A B ∧ ((σ * elliptic_curve_discriminant A B : ℤ) : ℝ) ≤ X}.ncard := by
  rw [Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_card_fiberwise (f := Prod.fst)]
  · refine Finset.sum_congr rfl fun A hA => ?_
    rw [← Set.ncard_coe_finset]
    conv_rhs => rw [← Set.ncard_image_of_injective _ (Prod.mk_right_injective A)]
    refine congrArg Set.ncard ?_
    ext ⟨a, b⟩
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, integer_discriminant_set, Set.mem_ofPred_eq,
      Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h₁, h₂, -⟩, rfl⟩
      exact ⟨b, ⟨h₁, h₂⟩, rfl, rfl⟩
    · rintro ⟨b, ⟨h₁, h₂⟩, rfl, rfl⟩
      exact ⟨⟨h₁, h₂, (cube_bound_iff_integer_interval morphism_evaluation_at_points _).2 hA⟩, rfl⟩
  · intro q hq
    exact (cube_bound_iff_integer_interval morphism_evaluation_at_points q.1).1 (hfin.mem_toFinset.1 hq).2.2

theorem first_implication_chain_result : first_implication_chain_abc_discriminant_gcd := by
  intro valuation_shift h_intro_7 evaluate_at_onepoint σ hσ X Z hX morphism_evaluation_at_points
  set N := ⌊Z ^ ((1 : ℝ) / 3)⌋₊
  have hrows : |∑ A ∈ Finset.Icc (-(N : ℤ)) N,
      (({B : ℤ | 0 < σ * elliptic_curve_discriminant A B ∧ ((σ * elliptic_curve_discriminant A B : ℤ) : ℝ) ≤ X}.ncard : ℕ) : ℝ) -
        ∑ A ∈ Finset.Icc (-(N : ℤ)) N, fiber_discriminant_volume σ X A| ≤ 2 * (2 * N + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun A _ => (valuation_shift σ hσ X (by linarith) A).2).trans ?_
    have hcard : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    simp only [Finset.sum_const, Int.card_Icc, hcard, nsmul_eq_mul]
    push_cast
    linarith
  have hN : (N : ℝ) ≤ Z ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have finite_reindex_prop : 1 ≤ Z ^ ((1 : ℝ) / 3) := Real.one_le_rpow morphism_evaluation_at_points (by norm_num)
  have h_x_nonneg : 0 ≤ X ^ ((1 : ℝ) / 2) := by positivity
  rw [finite_set_ncard_sum_decomposition (by linarith) (evaluate_at_onepoint σ X Z), Nat.cast_sum]
  refine (abs_sub_le _ (∑ A ∈ Finset.Icc (-(N : ℤ)) N, fiber_discriminant_volume σ X A) _).trans ?_
  linarith [h_intro_7 σ hσ X Z hX morphism_evaluation_at_points]

end valuation_height_bounds_4.abc_discriminant_gcd
