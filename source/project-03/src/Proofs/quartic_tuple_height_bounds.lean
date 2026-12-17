module
public import Proofs.ramsey_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open diophantine_approximation_height_bounds valuation_height_bounds_3 Filter

private lemma positive_height_and_lattice_definitions (a : ℕ) : 0 < radical_diophantine_approximation_height_bounds a :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma largest_prime_factor_le_self {a : ℕ} (ha : 0 < a) : radical_diophantine_approximation_height_bounds a ≤ a :=
  Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)

private lemma largest_prime_factor_mul_le_mul (a b : ℕ) : radical_diophantine_approximation_height_bounds (a * b) ≤ radical_diophantine_approximation_height_bounds a * radical_diophantine_approximation_height_bounds b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_mul]; exact Nat.le_mul_of_pos_right _ (positive_height_and_lattice_definitions b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero]; exact Nat.le_mul_of_pos_left _ (positive_height_and_lattice_definitions a)
  unfold radical_diophantine_approximation_height_bounds
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma largest_prime_factor_pow_le_self {a : ℕ} (ha : 0 < a) {k : ℕ} (hk : k ≠ 0) : radical_diophantine_approximation_height_bounds (a ^ k) ≤ a := by
  unfold radical_diophantine_approximation_height_bounds
  rw [Nat.primeFactors_pow a hk]
  exact largest_prime_factor_le_self ha

private def quartic_tuple (m : ℕ) : Fin 4 → ℤ := ![1, (m : ℤ) ^ 3, 3 * m * (m + 1), -((m : ℤ) + 1) ^ 3]

private lemma quartic_tuple_index_zero (m : ℕ) : quartic_tuple m 0 = 1 := rfl
private lemma quartic_tuple_index_one (m : ℕ) : quartic_tuple m 1 = (m : ℤ) ^ 3 := rfl
private lemma quartic_tuple_index_two (m : ℕ) : quartic_tuple m 2 = 3 * m * (m + 1) := rfl
private lemma quartic_tuple_index_three (m : ℕ) : quartic_tuple m 3 = -((m : ℤ) + 1) ^ 3 := rfl

private lemma quartic_tuple_sum_zero (m : ℕ) : ∑ i, quartic_tuple m i = 0 := by
  rw [Fin.sum_univ_four, quartic_tuple_index_zero, quartic_tuple_index_one, quartic_tuple_index_two, quartic_tuple_index_three]
  ring

private lemma quartic_tuple_gcd_one (m : ℕ) : Finset.univ.gcd (quartic_tuple m) = 1 := by
  have h : Finset.univ.gcd (quartic_tuple m) ∣ 1 := by
    have := Finset.gcd_dvd (s := Finset.univ) (f := quartic_tuple m) (Finset.mem_univ 0)
    rwa [quartic_tuple_index_zero] at this
  rw [← Finset.normalize_gcd, normalize_eq_one]
  exact isUnit_of_dvd_one h

private lemma quartic_tuple_positive_except_last {m : ℕ} (hm : 1 ≤ m) (i : Fin 4) (hi : i ≠ 3) : 0 < quartic_tuple m i := by
  have h0 : (0 : ℤ) < m := by exact_mod_cast hm
  fin_cases i
  · rw [show ((⟨0, by norm_num⟩ : Fin 4)) = 0 from rfl, quartic_tuple_index_zero]; norm_num
  · rw [show ((⟨1, by norm_num⟩ : Fin 4)) = 1 from rfl, quartic_tuple_index_one]; exact pow_pos h0 3
  · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = 2 from rfl, quartic_tuple_index_two]; positivity
  · exact absurd rfl hi

private lemma quartic_tuple_partial_sum_positive {m : ℕ} (hm : 1 ≤ m) (t : Finset (Fin 4)) (ht : t.Nonempty)
    (h3 : (3 : Fin 4) ∉ t) : 0 < ∑ i ∈ t, quartic_tuple m i :=
  Finset.sum_pos (fun i hi => quartic_tuple_positive_except_last hm i (fun h => h3 (h ▸ hi))) ht

private lemma quartic_tuple_no_proper_subsum_vanishes {m : ℕ} (hm : 1 ≤ m) :
    valuation_height_bounds_3.no_proper_subsum_zero (quartic_tuple m) := by
  intro s hs transcendence_basis_implies_intermediate_field_generation
  by_cases h3 : (3 : Fin 4) ∈ s
  · have hc : sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      exact transcendence_basis_implies_intermediate_field_generation ((Finset.compl_eq_empty_iff s).mp h)
    have hpos := quartic_tuple_partial_sum_positive hm sᶜ hc (fun h => (Finset.mem_compl.mp h) h3)
    have bound_add_diophantine_approximation_bounds_7 := Finset.sum_compl_add_sum s (quartic_tuple m)
    rw [quartic_tuple_sum_zero] at bound_add_diophantine_approximation_bounds_7
    intro h0
    rw [h0] at bound_add_diophantine_approximation_bounds_7
    linarith
  · exact (quartic_tuple_partial_sum_positive hm s hs h3).ne'

private lemma quartic_tuple_product_natAbs (m : ℕ) :
    (∏ j, quartic_tuple m j).natAbs = 3 * m ^ 4 * (m + 1) ^ 4 := by
  have h : ∏ j, quartic_tuple m j = -((3 * m ^ 4 * (m + 1) ^ 4 : ℕ) : ℤ) := by
    rw [Fin.prod_univ_four, quartic_tuple_index_zero, quartic_tuple_index_one, quartic_tuple_index_two, quartic_tuple_index_three]
    push_cast
    ring
  rw [h, Int.natAbs_neg, Int.natAbs_natCast]

private lemma quartic_tuple_product_lpf_bound {k : ℕ} (hk : 1 ≤ k) :
    radical_diophantine_approximation_height_bounds (∏ j, quartic_tuple (4 ^ k - 1) j).natAbs ≤ 6 * (4 ^ k - 1) := by
  have h4 : 4 ≤ 4 ^ k := le_self_pow (by norm_num : (1 : ℕ) ≤ 4) (by omega : k ≠ 0)
  have hm1 : 4 ^ k - 1 + 1 = 4 ^ k := by omega
  have hm0 : 0 < 4 ^ k - 1 := by omega
  have h2 : radical_diophantine_approximation_height_bounds ((4 ^ k - 1 + 1) ^ 4) ≤ 2 := by
    rw [hm1, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact largest_prime_factor_pow_le_self (by norm_num) (by positivity)
  rw [quartic_tuple_product_natAbs]
  calc radical_diophantine_approximation_height_bounds (3 * (4 ^ k - 1) ^ 4 * (4 ^ k - 1 + 1) ^ 4)
      ≤ radical_diophantine_approximation_height_bounds (3 * (4 ^ k - 1) ^ 4) * radical_diophantine_approximation_height_bounds ((4 ^ k - 1 + 1) ^ 4) := largest_prime_factor_mul_le_mul _ _
    _ ≤ (radical_diophantine_approximation_height_bounds 3 * radical_diophantine_approximation_height_bounds ((4 ^ k - 1) ^ 4)) * 2 := Nat.mul_le_mul (largest_prime_factor_mul_le_mul _ _) h2
    _ ≤ (3 * (4 ^ k - 1)) * 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (largest_prime_factor_le_self (by norm_num))
          (largest_prime_factor_pow_le_self hm0 (by norm_num)))
    _ = 6 * (4 ^ k - 1) := by ring

theorem no_ramsey_for_kappa_below_three : no_ramsey_for_kappa_lt_3_height_and_lattice_definitions_2 := by
  intro κ C hκ hN
  set κ' := max κ 0
  set C' := max C 1
  have hδ : 0 < 3 - κ' := by
    have := max_lt hκ (by norm_num : (0 : ℝ) < 3)
    linarith
  have h_pow_le : Tendsto (fun k : ℕ => ((4 ^ k - 1 : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    have : k < 4 ^ k := Nat.lt_pow_self (by norm_num : 1 < 4)
    exact_mod_cast (by omega : k ≤ 4 ^ k - 1)
  obtain ⟨k, from_membership, h_det_norm_lower_bound⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop hδ).comp h_pow_le).eventually_gt_atTop (C' * 6 ^ κ'))).exists
  simp only [Function.comp_apply] at h_det_norm_lower_bound
  have h4 : 4 ≤ 4 ^ k := le_self_pow (by norm_num : (1 : ℕ) ≤ 4) (by omega : k ≠ 0)
  have hm1 : 1 ≤ 4 ^ k - 1 := by omega
  have delta_bound_hypothesis := quartic_tuple_product_lpf_bound from_membership
  have h := hN (quartic_tuple (4 ^ k - 1)) (quartic_tuple_sum_zero _) (quartic_tuple_gcd_one _)
    (quartic_tuple_no_proper_subsum_vanishes hm1) 1
  rw [quartic_tuple_index_one] at h
  set m := 4 ^ k - 1
  set R : ℝ := (radical_diophantine_approximation_height_bounds (∏ j, quartic_tuple m j).natAbs : ℝ) with hR
  have hx0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hR1 : (1 : ℝ) ≤ R := by rw [hR]; exact Nat.one_le_cast.mpr (positive_height_and_lattice_definitions _)
  have valuation_compat_state_2 : R ≤ 6 * (m : ℝ) := by rw [hR]; exact_mod_cast delta_bound_hypothesis
  have spectrum_map_comp : (1 : ℝ) ≤ C' := le_max_right _ _
  have habs : |(((m : ℤ) ^ 3 : ℤ) : ℝ)| = (m : ℝ) ^ 3 := by
    push_cast
    exact abs_of_nonneg (by positivity)
  rw [habs] at h
  have e1 : R ^ κ ≤ R ^ κ' := Real.rpow_le_rpow_of_exponent_le hR1 (le_max_left _ _)
  have e2 : R ^ κ' ≤ (6 * (m : ℝ)) ^ κ' := Real.rpow_le_rpow (by linarith) valuation_compat_state_2 (le_max_right _ _)
  have eval_rename_sum_inr_eq_aeval_map : (6 * (m : ℝ)) ^ κ' = 6 ^ κ' * (m : ℝ) ^ κ' := Real.mul_rpow (by norm_num) hx0.le
  have bounded_rational_projection_from_linear_map : C * R ^ κ ≤ C' * R ^ κ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
  have bounded_height_and_index_main_implication : (m : ℝ) ^ 3 = (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' := by
    rw [← Real.rpow_add hx0, sub_add_cancel, ← Real.rpow_natCast]
    norm_num
  have hpos : 0 < (m : ℝ) ^ κ' := Real.rpow_pos_of_pos hx0 _
  have key : (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' ≤ (C' * 6 ^ κ') * (m : ℝ) ^ κ' := by
    calc (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' = (m : ℝ) ^ 3 := bounded_height_and_index_main_implication.symm
      _ ≤ C * R ^ κ := h
      _ ≤ C' * R ^ κ := bounded_rational_projection_from_linear_map
      _ ≤ C' * R ^ κ' := mul_le_mul_of_nonneg_left e1 (by linarith)
      _ ≤ C' * ((6 * (m : ℝ)) ^ κ') := mul_le_mul_of_nonneg_left e2 (by linarith)
      _ = (C' * 6 ^ κ') * (m : ℝ) ^ κ' := by rw [eval_rename_sum_inr_eq_aeval_map]; ring
  have := le_of_mul_le_mul_right key hpos
  linarith

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
