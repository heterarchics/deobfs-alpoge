module

public import Proofs.bivariate_counting_estimate

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd MeasureTheory

private lemma cube_bound_iff_integer_interval {Z : ℝ} (morphism_evaluation_at_points : 0 ≤ Z) (A : ℤ) :
    ((|A| ^ 3 : ℤ) : ℝ) ≤ Z ↔
      A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ) := by
  rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs, Nat.cast_le,
    Nat.le_floor_iff (by positivity), one_div,
    Real.le_rpow_inv_iff_of_pos (by positivity) morphism_evaluation_at_points (by norm_num)]
  norm_num

private lemma cardinality_modular_counting {σ : ℤ} {V Z : ℝ} (morphism_evaluation_at_points : 0 ≤ Z) {m : ℕ} {a b : ℤ}
    (hfin : (integer_discriminant_set σ V Z).Finite) :
    {q : ℤ × ℤ | q ∈ integer_discriminant_set σ V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard =
      ∑ A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ) with
          A ≡ a [ZMOD m],
        {B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * elliptic_curve_discriminant A B ∧
          ((σ * elliptic_curve_discriminant A B : ℤ) : ℝ) ≤ V}.ncard := by
  have h_frobenius : {q : ℤ × ℤ | q ∈ integer_discriminant_set σ V Z ∧ q.1 ≡ a [ZMOD m] ∧
      q.2 ≡ b [ZMOD m]}.Finite := hfin.subset fun q hq => hq.1
  rw [Set.ncard_eq_toFinset_card _ h_frobenius, Finset.card_eq_sum_card_fiberwise (f := Prod.fst)]
  · refine Finset.sum_congr rfl fun A hA => ?_
    obtain ⟨hA, hAa⟩ := Finset.mem_filter.mp hA
    rw [← Set.ncard_coe_finset]
    conv_rhs => rw [← Set.ncard_image_of_injective _ (Prod.mk_right_injective A)]
    refine congrArg Set.ncard ?_
    ext ⟨x, y⟩
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, integer_discriminant_set, Set.mem_ofPred_eq,
      Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨h₁, h₂, -⟩, -, h₃⟩, rfl⟩
      exact ⟨y, ⟨h₃, h₁, h₂⟩, rfl, rfl⟩
    · rintro ⟨y, ⟨h₃, h₁, h₂⟩, rfl, rfl⟩
      exact ⟨⟨⟨h₁, h₂, (cube_bound_iff_integer_interval morphism_evaluation_at_points _).2 hA⟩, hAa, h₃⟩, rfl⟩
  · intro q hq
    obtain ⟨⟨-, -, h⟩, ha, -⟩ := h_frobenius.mem_toFinset.1 hq
    exact Finset.mem_filter.mpr ⟨(cube_bound_iff_integer_interval morphism_evaluation_at_points q.1).1 h, ha⟩

private lemma volume_approximation_bound (homogeneous_scaling_identity : volume_asymptotic_formula) (htail : tail_volume_bound_abc_discriminant_gcd_3)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {V Z : ℝ} (hV : 0 < V) (v_measurable_wrt_z : V ≤ Z) :
    |(volume (bounded_discriminant_region σ V Z)).toReal - unit_discriminant_volume σ * V ^ ((5 : ℝ) / 6)| ≤
      V * Z ^ (-(1 : ℝ) / 6) := by
  obtain ⟨-, hpos, -, h_scaling_identity⟩ := homogeneous_scaling_identity σ hσ
  have h_nonneg_vz_pow : 0 ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    mul_nonneg hV.le (Real.rpow_nonneg (hV.le.trans v_measurable_wrt_z) _)
  have ha_applied := h_scaling_identity V hV
  have hfin : volume (signed_discriminant_region σ V) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at ha_applied
    have : 0 < unit_discriminant_volume σ * V ^ ((5 : ℝ) / 6) := by positivity
    linarith
  have h_k_g_snd : bounded_discriminant_region σ V Z ⊆ signed_discriminant_region σ V := fun p hp => hp.1
  have h_volume_ne_top : volume (bounded_discriminant_region σ V Z) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono h_k_g_snd)
  have h_vanishes_2 : (volume (bounded_discriminant_region σ V Z)).toReal ≤ unit_discriminant_volume σ * V ^ ((5 : ℝ) / 6) := by
    rw [← ha_applied]
    exact ENNReal.toReal_mono hfin (measure_mono h_k_g_snd)
  have h_psi_sub_deriv : unit_discriminant_volume σ * V ^ ((5 : ℝ) / 6) ≤
      (volume (bounded_discriminant_region σ V Z)).toReal + V * Z ^ (-(1 : ℝ) / 6) := by
    rw [← ha_applied]
    refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg h_nonneg_vz_pow) ?_
    calc volume (signed_discriminant_region σ V)
        ≤ volume (bounded_discriminant_region σ V Z ∪ {p : ℝ × ℝ | p ∈ signed_discriminant_region σ V ∧ Z < |p.1| ^ 3}) := by
          refine measure_mono fun p hp => ?_
          rcases le_or_gt (|p.1| ^ 3) Z with h | h
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, h⟩
      _ ≤ volume (bounded_discriminant_region σ V Z) + volume {p : ℝ × ℝ | p ∈ signed_discriminant_region σ V ∧ Z < |p.1| ^ 3} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (volume (bounded_discriminant_region σ V Z)).toReal +
            ENNReal.ofReal (V * Z ^ (-(1 : ℝ) / 6)) := by
          rw [ENNReal.ofReal_toReal h_volume_ne_top]
          exact add_le_add le_rfl (htail σ hσ V Z hV v_measurable_wrt_z)
      _ = ENNReal.ofReal ((volume (bounded_discriminant_region σ V Z)).toReal + V * Z ^ (-(1 : ℝ) / 6)) :=
          (ENNReal.ofReal_add ENNReal.toReal_nonneg h_nonneg_vz_pow).symm
  rw [abs_le]
  constructor <;> linarith

theorem main_implication_chain_main : main_implication_chain_weierstrass_curve_modular_arithmetic := by
  intro valuation_shift bounding_constant_existence_2 h_fast_growing h_intro_7 h_left_kernel_4 h_intro_var_13 evaluate_at_onepoint σ hσ V Z hV v_measurable_wrt_z m hm a b
  have morphism_evaluation_at_points : 1 ≤ Z := hV.trans v_measurable_wrt_z
  set R := ⌊Z ^ ((1 : ℝ) / 3)⌋₊ with r_def
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set S := ∑ A ∈ Finset.Icc (-(R : ℤ)) R, fiber_discriminant_volume σ V A with h_s_def_3
  set T := ∑ A ∈ Finset.Icc (-(R : ℤ)) R with A ≡ a [ZMOD m], fiber_discriminant_volume σ V A with ht_def
  set C := (volume (bounded_discriminant_region σ V Z)).toReal with h_c_def_2
  set D := unit_discriminant_volume σ * V ^ ((5 : ℝ) / 6) with hd_def
  have fourier_parity : |∑ A ∈ Finset.Icc (-(R : ℤ)) R with A ≡ a [ZMOD m],
      (({B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * elliptic_curve_discriminant A B ∧
        ((σ * elliptic_curve_discriminant A B : ℤ) : ℝ) ≤ V}.ncard : ℕ) : ℝ) - T / m| ≤ 2 * (2 * R + 1) := by
    rw [ht_def, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun A _ => valuation_shift σ hσ V (by linarith) m hm A b).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc (-(R : ℤ)) R).card : ℝ) = 2 * R + 1 := by
      rw [Int.card_Icc, show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega]
      push_cast
      ring
    have hle : ((({A ∈ Finset.Icc (-(R : ℤ)) R | A ≡ a [ZMOD m]}).card : ℕ) : ℝ) ≤ 2 * R + 1 :=
      hcard ▸ Nat.cast_le.mpr (Finset.card_filter_le _ _)
    linarith
  obtain ⟨hbound, c, hmono, hanti⟩ := bounding_constant_existence_2 σ hσ V (by linarith)
  have implies_euclidean_plane : |T - S / m| ≤ 4 * V ^ ((1 : ℝ) / 2) :=
    h_fast_growing (fiber_discriminant_volume σ V) _ c hbound hmono hanti m hm a _ _
  have lie_adj_intertwining : |S - C| ≤ 4 * V ^ ((1 : ℝ) / 2) := h_intro_7 σ hσ V Z hV morphism_evaluation_at_points
  have weight_decomp_proximity : |C - D| ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    volume_approximation_bound h_left_kernel_4 h_intro_var_13 hσ (by linarith) v_measurable_wrt_z
  have log_height_division_bound : ∀ x : ℝ, |x / m| ≤ |x| := fun x => by
    rw [abs_div, abs_of_pos hm0]
    exact div_le_self (abs_nonneg x) hm'
  have log_bound : |T / m - D / (m : ℝ) ^ 2| ≤
      4 * V ^ ((1 : ℝ) / 2) + 4 * V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6) := by
    have e : T / m - D / (m : ℝ) ^ 2 = (T - S / m + (S - C) / m + (C - D) / m) / m := by
      field_simp
      ring
    rw [e]
    refine (log_height_division_bound _).trans ((abs_add_three _ _ _).trans ?_)
    linarith [log_height_division_bound (S - C), log_height_division_bound (C - D)]
  have hR : (R : ℝ) ≤ Z ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have finite_reindex_prop : 1 ≤ Z ^ ((1 : ℝ) / 3) := Real.one_le_rpow morphism_evaluation_at_points (by norm_num)
  have v_bound : 0 ≤ V ^ ((1 : ℝ) / 2) := by positivity
  have hT₀ : 0 ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  rw [cardinality_modular_counting (by linarith) (evaluate_at_onepoint σ V Z), Nat.cast_sum]
  refine (abs_sub_le _ (T / m) _).trans ?_
  linarith

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
