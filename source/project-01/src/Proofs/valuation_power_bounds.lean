module
public import Proofs.valuative_extension_property

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.valuation_of_determinant_is_power
open Dual Polynomial
open scoped NNReal

private theorem nnreal_power_ratio_identity {x r : ℝ≥0} {a b : ℤ} {i j : ℕ} (hx : x ≠ 0) (hr : r ≠ 0)
    (h : x ^ a * r ^ i = x ^ b * r ^ j) (hij : i < j) : r ^ (j - i) = x ^ (a - b) := by
  have hj : r ^ j = r ^ i * r ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij.le]
  rw [hj, mul_left_comm, mul_comm (x ^ a)] at h
  have h' := mul_left_cancel₀ (pow_ne_zero i hr) h
  rw [zpow_sub₀ hx, eq_div_iff (zpow_ne_zero b hx), mul_comm, h']

private theorem nullstellensatz_homogeneous (s : ultrametric_data) (L : Subfield dual_algebraic_closure_Q) (π : dual_algebraic_closure_Q) (h_pos_zero_two : fiber_data_structure s s.v L π)
    (E : IntermediateField L dual_algebraic_closure_Q) [FiniteDimensional L E] {y : dual_algebraic_closure_Q} (hy : y ∈ E) (hy0 : y ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Module.finrank L E ∧ ∃ m : ℤ, s.v y ^ k = s.v π ^ m := by
  classical
  unfold fiber_data_structure at h_pos_zero_two
  obtain ⟨-, pi_ne_zero_2, -, complex_sign_to_zmod2⟩ := h_pos_zero_two
  have h_val_ne_zero : s.v π ≠ 0 := (Valuation.ne_zero_iff _).2 pi_ne_zero_2
  have hvy : s.v y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  let y' : E := ⟨y, hy⟩
  have hint : IsIntegral L y' := IsIntegral.of_finite L y'
  have hmonic : (minpoly L y').Monic := minpoly.monic hint
  have total_coeff_degree : (minpoly L y').natDegree ≤ Module.finrank L E := minpoly.natDegree_le y'
  set p := minpoly L y' with hp
  set D := p.natDegree with hD
  set a : ℕ → dual_algebraic_closure_Q := fun i => algebraMap L dual_algebraic_closure_Q (p.coeff i) * y ^ i with ha
  have bounded_integral_power_and_root : ∑ i ∈ Finset.range (D + 1), a i = 0 := by
    have h0 : aeval y' p = 0 := minpoly.aeval L y'
    have h1 : aeval (E.val y') p = 0 := by rw [aeval_algHom_apply, h0, map_zero]
    rw [aeval_eq_sum_range] at h1
    simpa [a, Algebra.smul_def] using h1
  have hcoeff : ∀ i, p.coeff i ≠ 0 → ∃ m : ℤ, s.v (algebraMap L dual_algebraic_closure_Q (p.coeff i)) = s.v π ^ m := fun i hi =>
    complex_sign_to_zmod2 _ (p.coeff i).2 (by simpa using hi)
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (D + 1)) (fun i => s.v (a i)) ⟨D, by simp⟩
  have hlead : p.coeff D = 1 := hmonic.coeff_natDegree
  have htop : s.v (a D) ≠ 0 := by simp [a, hlead, hy0]
  have hj0 : s.v (a j) ≠ 0 := fun h => htop (le_antisymm (h ▸ hmax D (by simp)) zero_le')
  obtain ⟨i, hi, hij, heq⟩ : ∃ i ∈ Finset.range (D + 1), i ≠ j ∧ s.v (a i) = s.v (a j) := by
    by_contra kernel_nonzero
    push_neg at kernel_nonzero
    have hlt : ∀ i ∈ Finset.range (D + 1) \ {j}, s.v (a i) < s.v (a j) := by
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      exact lt_of_le_of_ne (hmax i hi.1) (kernel_nonzero i hi.1 hi.2)
    have := Valuation.map_sum_eq_of_lt s.v hj hlt
    rw [bounded_integral_power_and_root, map_zero] at this
    exact hj0 this.symm
  have hci : p.coeff i ≠ 0 := fun h => hj0 (by rw [← heq]; simp [a, h])
  have hcj : p.coeff j ≠ 0 := fun h => hj0 (by simp [a, h])
  obtain ⟨sigma_fst_is_nat_fn, hmi⟩ := hcoeff i hci
  obtain ⟨three_p_pow_j_pos, h_m_le_j⟩ := hcoeff j hcj
  have heq' : s.v π ^ sigma_fst_is_nat_fn * s.v y ^ i = s.v π ^ three_p_pow_j_pos * s.v y ^ j := by
    simpa [a, map_mul, map_pow, hmi, h_m_le_j] using heq
  have zmod_divide_by_p : i ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h_j_le_degree : j ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨j - i, by omega, by omega, sigma_fst_is_nat_fn - three_p_pow_j_pos, nnreal_power_ratio_identity h_val_ne_zero hvy heq' h⟩
  · exact ⟨i - j, by omega, by omega, three_p_pow_j_pos - sigma_fst_is_nat_fn, nnreal_power_ratio_identity h_val_ne_zero hvy heq'.symm h⟩

public theorem valuative_extension_property_kaehler_differential_valuation_integrality_3 : valuative_extension_property_kaehler_differential_valuation_integrality_2 := by
  intro s L π C h_pos_zero_two
  classical
  let E := IntermediateField.adjoin L (C : Set dual_algebraic_closure_Q)
  haveI : FiniteDimensional L E := IntermediateField.finiteDimensional_adjoin fun c _ =>
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).isIntegral).tower_top
  set N := (Module.finrank L E).factorial with card_def_2
  have hN : N ≠ 0 := Nat.factorial_ne_zero _
  have h_val_power_is_int_pow : ∀ y ∈ E, y ≠ 0 → ∃ m : ℤ, s.v y ^ N = s.v π ^ m := by
    intro y hy hy0
    obtain ⟨k, transition_matrix_existence, factorial_divisibility_preservation, m, hm⟩ := nullstellensatz_homogeneous s L π h_pos_zero_two E hy hy0
    obtain ⟨l, hl⟩ := Nat.dvd_factorial transition_matrix_existence factorial_divisibility_preservation
    exact ⟨m * l, by rw [card_def_2, hl, pow_mul, hm, zpow_mul, zpow_natCast]⟩
  unfold fiber_data_structure at h_pos_zero_two
  obtain ⟨proj_complement_in_span, pi_ne_zero_2, h_level_bound_2, -⟩ := h_pos_zero_two
  have h_val_ne_zero : s.v π ≠ 0 := (Valuation.ne_zero_iff _).2 pi_ne_zero_2
  let H : AddSubgroup ℤ :=
    { carrier := {m | ∃ y ∈ E, y ≠ 0 ∧ s.v y ^ N = s.v π ^ m}
      add_mem' := fun ⟨y, hy, hy0, integrality_result_2⟩ ⟨z, hz, norm_nonneg_z, obtain_decomp⟩ => ⟨y * z, mul_mem hy hz, mul_ne_zero hy0 norm_nonneg_z,
        by rw [map_mul, mul_pow, integrality_result_2, obtain_decomp, zpow_add₀ h_val_ne_zero]⟩
      zero_mem' := ⟨1, one_mem _, one_ne_zero, by simp⟩
      neg_mem' := fun ⟨y, hy, hy0, integrality_result_2⟩ => ⟨y⁻¹, inv_mem hy, inv_ne_zero hy0,
        by rw [map_inv₀, inv_pow, integrality_result_2, zpow_neg]⟩ }
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic H
  have nat_le_mul_height : (N : ℤ) ∈ H := ⟨π, E.algebraMap_mem ⟨π, proj_complement_in_span⟩, pi_ne_zero_2, by rw [zpow_natCast]⟩
  have hdvd : ∀ m ∈ H, a ∣ m := by
    intro m hm
    rw [ha, AddSubgroup.mem_closure_singleton] at hm
    obtain ⟨n, rfl⟩ := hm
    exact ⟨n, by rw [smul_eq_mul, mul_comm]⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hN (by exact_mod_cast zero_dvd_iff.1 (hdvd _ nat_le_mul_height))
  obtain ⟨y₀, hy₀, h_y_ne_zero, h_y_zero_prop⟩ : ∃ y ∈ E, y ≠ 0 ∧ s.v y ^ N = s.v π ^ a := by
    have : a ∈ H := by rw [ha]; exact AddSubgroup.subset_closure rfl
    exact this
  obtain ⟨y₁, e, hy₁, h_y1_ne_zero, nonzero_cond, he0, h_exists_y⟩ : ∃ (y₁ : dual_algebraic_closure_Q) (e : ℤ), y₁ ∈ E ∧ y₁ ≠ 0 ∧
      s.v y₁ ^ N = s.v π ^ e ∧ 0 < e ∧ ∀ m ∈ H, e ∣ m := by
    rcases lt_or_gt_of_ne ha0 with h | h
    · exact ⟨y₀⁻¹, -a, inv_mem hy₀, inv_ne_zero h_y_ne_zero, by rw [map_inv₀, inv_pow, h_y_zero_prop, zpow_neg], by omega,
        fun m hm => neg_dvd.2 (hdvd m hm)⟩
    · exact ⟨y₀, a, hy₀, h_y_ne_zero, h_y_zero_prop, h, hdvd⟩
  have s_v_lt_one : s.v y₁ < 1 := by
    by_contra independent_on_Z
    push_neg at independent_on_Z
    have h1 : 1 ≤ s.v y₁ ^ N := one_le_pow₀ independent_on_Z
    rw [nonzero_cond, ← Int.toNat_of_nonneg he0.le, zpow_natCast] at h1
    exact absurd h1 (not_le.2 (pow_lt_one₀ zero_le' h_level_bound_2 (by omega)))
  refine ⟨E.toSubfield, y₁, fun c hc => E.algebraMap_mem ⟨c, hc⟩,
    fun c hc => IntermediateField.subset_adjoin L (C : Set dual_algebraic_closure_Q) hc, ?_⟩
  unfold fiber_data_structure
  refine ⟨hy₁, h_y1_ne_zero, s_v_lt_one, fun y hy hy0 => ?_⟩
  obtain ⟨m, hm⟩ := h_val_power_is_int_pow y hy hy0
  obtain ⟨q, rfl⟩ := h_exists_y m ⟨y, hy, hy0, hm⟩
  refine ⟨q, (pow_left_inj₀ zero_le' zero_le' hN).1 ?_⟩
  rw [hm, zpow_mul, ← nonzero_cond, ← zpow_natCast, ← zpow_natCast (s.v y₁ ^ q), ← zpow_mul, ← zpow_mul, mul_comm]

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.valuation_of_determinant_is_power
