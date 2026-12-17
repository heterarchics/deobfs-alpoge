module
public import Proofs.lattice_approximation_basis

@[expose] public section

open scoped BigOperators

namespace bounded_height_framework.height_bound_implications.padic_integrality

open bounded_height_framework.height_bound_implications.Core

def subgroup_gen_y_U {ι : Type} (y : ι → ℤ) (U : ℤ) : AddSubgroup (ι → ℤ) where
  carrier := {v | ∃ s : ℤ, ∃ w : ι → ℤ, v = s • y + U • w}
  add_mem' := by
    rintro _ _ ⟨s, w, rfl⟩ ⟨s', w', rfl⟩
    exact ⟨s + s', w + w', by rw [add_smul, smul_add]; abel⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨s, w, rfl⟩
    exact ⟨-s, -w, by rw [neg_smul, smul_neg, neg_add]⟩

theorem subgroup_gen_y_U_mem_iff {ι : Type} (y : ι → ℤ) (U : ℤ) (v : ι → ℤ) :
    v ∈ subgroup_gen_y_U y U ↔ ∃ s : ℤ, ∃ w : ι → ℤ, v = s • y + U • w :=
  Iff.rfl

theorem subgroup_covering_bound {ι : Type} [Fintype ι] (y : ι → ℤ) (U B : ℕ)
    (hU : (B : ℤ) * ∑ i, |y i| < U)
    (hy : ∀ μ : ι → ℤ, (∀ i, |μ i| ≤ B) → ∑ i, μ i * y i = 0 → μ = 0) :
    bounded_independence_condition (subgroup_gen_y_U y U) U B := by
  intro μ hμ h_matrix_identity_2
  apply hy μ hμ
  have hmem : y ∈ subgroup_gen_y_U y U := (subgroup_gen_y_U_mem_iff _ _ _).2 ⟨1, 0, by simp⟩
  refine Int.eq_zero_of_abs_lt_dvd (h_matrix_identity_2 y hmem) ?_
  calc |∑ i, μ i * y i| ≤ ∑ i, |μ i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (B : ℤ) * |y i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hμ i) (abs_nonneg _)
    _ = (B : ℤ) * ∑ i, |y i| := (Finset.mul_sum _ _ _).symm
    _ < U := hU

theorem sqrt_ratio_le_plus_one (M B : ℕ) (hB : 0 < B) : √((M : ℝ) / B) ≤ M + 1 := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have ps_val_galois : (M : ℝ) / B ≤ ((M : ℝ) + 1) ^ 2 :=
    calc (M : ℝ) / B ≤ M := div_le_self hM hB1
      _ ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith
  calc √((M : ℝ) / B) ≤ √(((M : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt ps_val_galois
    _ = M + 1 := Real.sqrt_sq (by positivity)

theorem main_5 : basis_implies_shifted_basis := by
  intro hind ι _ _ y U B hB hU hy
  have h_bound_38 : (0 : ℤ) < U :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => abs_nonneg _)) hU
  have h_u_nonempty : 0 < U := by exact_mod_cast h_bound_38
  obtain ⟨v, h_det_bound_4, det_bound_divisibility, hbound⟩ := hind ι (subgroup_gen_y_U y U) U B h_u_nonempty hB
    (fun w => (subgroup_gen_y_U_mem_iff _ _ _).2 ⟨0, w, by simp⟩)
    (subgroup_covering_bound y U B hU hy)
  choose s w' theta_series_eq using fun b => (subgroup_gen_y_U_mem_iff _ _ _).1 (h_det_bound_4 b)
  have lin_diff_eq : ∀ b, (((s b % (U : ℤ)).toNat : ℕ) : ℤ) = s b % U := fun b =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ h_bound_38.ne')
  have v_le_bound_expr : ∀ b i, (((s b % (U : ℤ)).toNat : ℕ) : ℤ) * y i + (U : ℤ) * (s b / U * y i + w' b i) =
      v b i := by
    intro b i
    rw [lin_diff_eq b, theta_series_eq b]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (y i) * Int.mul_ediv_add_emod (s b) U
  refine ⟨fun b => (s b % (U : ℤ)).toNat, fun b i => s b / U * y i + w' b i, ?_, ?_, ?_, ?_⟩
  · intro b
    beta_reduce
    have h1 := lin_diff_eq b
    have h2 := Int.emod_lt_of_pos (s b) h_bound_38
    generalize s b % (U : ℤ) = r at h1 h2 ⊢
    omega
  · convert det_bound_divisibility using 2
    funext b i
    exact v_le_bound_expr b i
  · intro b i
    beta_reduce
    rw [v_le_bound_expr b i]
    exact hbound b i
  · intro b i
    beta_reduce
    have hk := v_le_bound_expr b i
    have valuation_subring_integral_2 : (0 : ℤ) ≤ ((s b % (U : ℤ)).toNat : ℤ) := Int.natCast_nonneg _
    have hTU : ((s b % (U : ℤ)).toNat : ℤ) ≤ U := by
      rw [lin_diff_eq b]; exact (Int.emod_lt_of_pos (s b) h_bound_38).le
    generalize ((s b % (U : ℤ)).toNat : ℤ) = T at hk valuation_subring_integral_2 hTU
    generalize s b / (U : ℤ) * y i + w' b i = W at hk ⊢
    have u_r_nonneg : (0 : ℝ) < U := by exact_mod_cast h_u_nonempty
    have h_decomposition_5 : (0 : ℝ) ≤ T := by exact_mod_cast valuation_subring_integral_2
    have h_t_le_u : (T : ℝ) ≤ U := by exact_mod_cast hTU
    have hWr : (U : ℝ) * W = v b i - T * y i := by
      have h : (U : ℤ) * W = v b i - T * y i := by linarith
      exact_mod_cast h
    have hsq := sqrt_ratio_le_plus_one (Fintype.card ι) B hB
    have h1 : (U : ℝ) * |(W : ℝ)| ≤ U * (((Fintype.card ι : ℝ) + 1) ^ 2 + |(y i : ℝ)|) :=
      calc (U : ℝ) * |(W : ℝ)| = |(U : ℝ) * W| := by rw [abs_mul, abs_of_pos u_r_nonneg]
        _ = |(v b i : ℝ) - T * y i| := by rw [hWr]
        _ ≤ |(v b i : ℝ)| + |(T : ℝ) * y i| := abs_sub _ _
        _ = |(v b i : ℝ)| + T * |(y i : ℝ)| := by rw [abs_mul, abs_of_nonneg h_decomposition_5]
        _ ≤ U * (((Fintype.card ι : ℝ) + 1) * √((Fintype.card ι : ℝ) / B)) + U * |(y i : ℝ)| :=
            add_le_add (hbound b i) (mul_le_mul_of_nonneg_right h_t_le_u (abs_nonneg _))
        _ ≤ U * (((Fintype.card ι : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1)) + U * |(y i : ℝ)| := by
            gcongr
        _ = U * (((Fintype.card ι : ℝ) + 1) ^ 2 + |(y i : ℝ)|) := by ring
    have h2 : |(W : ℝ)| ≤ |(y i : ℝ)| + ((Fintype.card ι : ℝ) + 1) ^ 2 := by
      have := le_of_mul_le_mul_left h1 u_r_nonneg
      linarith
    exact_mod_cast h2

end bounded_height_framework.height_bound_implications.padic_integrality
