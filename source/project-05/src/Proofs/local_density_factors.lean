module
public import Proofs.squarefree_counting_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial Finset

private def local_density_factor_valuation_height_bounds_5 (f : ℤ[X]) (k p : ℕ) : ℝ :=
  1 - (count_divisibility_mod_p_k f (p ^ k) : ℝ) / (p : ℝ) ^ k

private def product_local_density_factors (f : ℤ[X]) (k z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, local_density_factor_valuation_height_bounds_5 f k p

private theorem root_count_mod_n_le_n (f : ℤ[X]) (q : ℕ) : count_divisibility_mod_p_k f q ≤ q := by
  unfold count_divisibility_mod_p_k
  exact (card_filter_le _ _).trans (card_range q).le

private theorem normalized_root_count_prime_power_in_unit_interval (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ (count_divisibility_mod_p_k f (p ^ k) : ℝ) / (p : ℝ) ^ k ∧
      (count_divisibility_mod_p_k f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ 1 := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).2 ?_⟩
  have := root_count_mod_n_le_n f (p ^ k)
  exact_mod_cast this

private theorem local_root_density_nonneg (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ local_density_factor_valuation_height_bounds_5 f k p :=
  sub_nonneg.2 (normalized_root_count_prime_power_in_unit_interval f k hp).2

private theorem local_root_density_le_one (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    local_density_factor_valuation_height_bounds_5 f k p ≤ 1 :=
  sub_le_self _ (normalized_root_count_prime_power_in_unit_interval f k hp).1

private theorem root_count_over_p_k_bound_by_r_over_p_sq (f : ℤ[X]) {k p r : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hr : count_divisibility_mod_p_k f (p ^ k) ≤ r) :
    (count_divisibility_mod_p_k f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ r * ((p : ℝ) ^ 2)⁻¹ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hpk : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ k := pow_le_pow_right₀ hp1 hk
  rw [← div_eq_mul_inv]
  calc (count_divisibility_mod_p_k f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ (r : ℝ) / (p : ℝ) ^ k := by
        gcongr
    _ ≤ (r : ℝ) / (p : ℝ) ^ 2 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp2 hpk

private theorem one_minus_sum_le_prod_one_minus (s : Finset ℕ) (x : ℕ → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  revert h0 h1
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih h0 h1
  rw [sum_insert ha, prod_insert ha]
  have hs0 : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
  have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi))
    (fun i hi => h1 i (mem_insert_of_mem hi))
  have ha0 := h0 a (mem_insert_self a s)
  have imaginary_part_inequality := h1 a (mem_insert_self a s)
  nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.2 imaginary_part_inequality), mul_nonneg ha0 hs0]

private theorem coeff_bounded_zero_one (f : ℤ[X]) (k z : ℕ) :
    0 ≤ product_local_density_factors f k z ∧ product_local_density_factors f k z ≤ 1 :=
  ⟨prod_nonneg fun _ hp => local_root_density_nonneg f k (mem_filter.1 hp).2,
    prod_le_one₀ (fun _ hp => local_root_density_nonneg f k (mem_filter.1 hp).2)
      fun _ hp => local_root_density_le_one f k (mem_filter.1 hp).2⟩

private theorem residue_root_count_antitone (f : ℤ[X]) (k : ℕ) {z w : ℕ} (h : z ≤ w) :
    product_local_density_factors f k w ≤ product_local_density_factors f k z := by
  have hsub : (range (z + 1)).filter Nat.Prime ⊆ (range (w + 1)).filter Nat.Prime := by
    intro p hp
    rw [mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  unfold product_local_density_factors
  rw [← prod_sdiff hsub]
  refine mul_le_of_le_one_left (prod_nonneg fun _ hp => ?_) (prod_le_one₀ (fun _ hp => ?_)
    fun _ hp => ?_)
  · exact local_root_density_nonneg f k (mem_filter.1 hp).2
  · exact local_root_density_nonneg f k (mem_filter.1 (mem_sdiff.1 hp).1).2
  · exact local_root_density_le_one f k (mem_filter.1 (mem_sdiff.1 hp).1).2

private theorem sum_inverse_squares_bound_local_density_root_counting (z : ℕ) (hz : 1 ≤ z) {w : ℕ} (hzw : z ≤ w) :
    ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ ≤ (z : ℝ)⁻¹ - (w : ℝ)⁻¹ := by
  induction w, hzw using Nat.le_induction with
  | base => simp
  | succ n h_z_eq_neg_sum ih =>
    rw [sum_Ioc_succ_top h_z_eq_neg_sum]
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast hz.trans h_z_eq_neg_sum
    have reduce_polynomial_identity_to_S : ((((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ - (((n + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast
      rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ (by positivity)
        (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private theorem sum_inverse_squares_le_inv_z (z : ℕ) (hz : 1 ≤ z) (w : ℕ) :
    ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ ≤ (z : ℝ)⁻¹ := by
  rcases le_total z w with hzw | hwz
  · have := sum_inverse_squares_bound_local_density_root_counting z hz hzw
    have : (0 : ℝ) ≤ (w : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    linarith
  · rw [Ioc_eq_empty_of_le hwz, sum_empty]
    exact inv_nonneg.2 (Nat.cast_nonneg _)

theorem main_theorem_45 : main_implication_chain_two_local_density_root_counting := by
  intro hB hR f hf H hH k hk z hz
  obtain ⟨u, v, D, hD0, h_obtain_mid, hUV⟩ := hB f hf H hH
  set d := f.natDegree
  have h_deg_eq_2 : D.natAbs ≤ bound_base_d_H d H := by
    rw [Int.abs_eq_natAbs] at h_obtain_mid
    exact_mod_cast h_obtain_mid
  have hD1 : 1 ≤ D.natAbs := Int.natAbs_pos.2 hD0
  have coordinate_satisfies_H : 1 ≤ z := by omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast coordinate_satisfies_H
  have det_nonzero_2 : (0 : ℝ) ≤ (d : ℝ) / z := div_nonneg (Nat.cast_nonneg _) hzpos.le
  change 0 ≤ product_local_density_factors f k z - ⨅ w : ℕ, product_local_density_factors f k w ∧
    product_local_density_factors f k z - ⨅ w : ℕ, product_local_density_factors f k w ≤ (d : ℝ) / z
  have hbdd : BddBelow (Set.range (product_local_density_factors f k)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact (coeff_bounded_zero_one f k w).1
  have ideal_restriction_norm_bound : ∀ w, product_local_density_factors f k z - (d : ℝ) / z ≤ product_local_density_factors f k w := by
    intro w
    rcases le_total w z with hwz | hzw
    · have := residue_root_count_antitone f k hwz
      linarith
    set T := ((range (w + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ z) with hT
    have hsplit : product_local_density_factors f k w =
        product_local_density_factors f k z * ∏ p ∈ T, local_density_factor_valuation_height_bounds_5 f k p := by
      unfold product_local_density_factors
      rw [← prod_filter_mul_prod_filter_not ((range (w + 1)).filter Nat.Prime)
        (fun p => p ≤ z)]
      congr 1
      refine prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨⟨_, hp⟩, hpz⟩; exact ⟨by omega, hp⟩
      · rintro ⟨hpz, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
    have all_prime : ∀ p ∈ T, p.Prime ∧ z < p ∧ p ≤ w := by
      intro p hp
      rw [hT, mem_filter, mem_filter, mem_range] at hp
      exact ⟨hp.1.2, by omega, by omega⟩
    have h_ratio_in_oval : ∀ p ∈ T, (count_divisibility_mod_p_k f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤
        d * ((p : ℝ) ^ 2)⁻¹ := by
      intro p hp
      obtain ⟨hpp, hpz, _⟩ := all_prime p hp
      have h_dvd_discr : ¬ (p : ℤ) ∣ D := by
        intro hdvd
        have := Nat.le_of_dvd (Int.natAbs_pos.2 hD0) (Int.ofNat_dvd_left.1 hdvd)
        omega
      exact root_count_over_p_k_bound_by_r_over_p_sq f hk hpp (hR f u v D p k hpp (by omega) hUV h_dvd_discr)
    have hsum : ∑ p ∈ T, (count_divisibility_mod_p_k f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤
        (d : ℝ) / z := by
      calc ∑ p ∈ T, (count_divisibility_mod_p_k f (p ^ k) : ℝ) / (p : ℝ) ^ k
          ≤ ∑ p ∈ T, (d : ℝ) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum h_ratio_in_oval
        _ ≤ ∑ i ∈ Ioc z w, (d : ℝ) * ((i : ℝ) ^ 2)⁻¹ := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun i _ _ => by positivity
          obtain ⟨_, h1, h2⟩ := all_prime p hp
          exact mem_Ioc.2 ⟨h1, h2⟩
        _ = (d : ℝ) * ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
        _ ≤ (d : ℝ) * (z : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_inverse_squares_le_inv_z z coordinate_satisfies_H w) (Nat.cast_nonneg _)
        _ = (d : ℝ) / z := (div_eq_mul_inv _ _).symm
    have H_product_rule : 1 - (d : ℝ) / z ≤ ∏ p ∈ T, local_density_factor_valuation_height_bounds_5 f k p := by
      have := one_minus_sum_le_prod_one_minus T
        (fun p => (count_divisibility_mod_p_k f (p ^ k) : ℝ) / (p : ℝ) ^ k)
        (fun p hp => (normalized_root_count_prime_power_in_unit_interval f k (all_prime p hp).1).1)
        (fun p hp => (normalized_root_count_prime_power_in_unit_interval f k (all_prime p hp).1).2)
      unfold local_density_factor_valuation_height_bounds_5
      linarith
    obtain ⟨hP0, hP1⟩ := coeff_bounded_zero_one f k z
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left H_product_rule hP0
    have h2 : product_local_density_factors f k z * ((d : ℝ) / z) ≤ (d : ℝ) / z :=
      mul_le_of_le_one_left det_nonzero_2 hP1
    nlinarith
  refine ⟨sub_nonneg.2 (ciInf_le hbdd z), ?_⟩
  have := le_ciInf ideal_restriction_norm_bound
  linarith

end valuation_height_bounds_4.residue_field_derivations
