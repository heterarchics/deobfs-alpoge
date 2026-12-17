module
public import Proofs.squarefree_counting_bound

public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial Finset

private def local_density_factor_valuation_height_bounds_5 (f : ℤ[X]) (k p : ℕ) : ℝ :=
  1 - (count_divisibility_mod_p_k f (p ^ k) : ℝ) / (p : ℝ) ^ k

private def product_local_density_factors (f : ℤ[X]) (k z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, local_density_factor_valuation_height_bounds_5 f k p

private theorem root_count_eq_inf_over_residues (f : ℤ[X]) (k : ℕ) :
    singular_series_density f k = ⨅ z : ℕ, product_local_density_factors f k z := rfl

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

private theorem wolstenholm_count_bound (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (h : ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) : count_divisibility_mod_p_k f (p ^ k) < p ^ k := by
  obtain ⟨m, hm⟩ := h
  have hq : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  set q : ℤ := ((p ^ k : ℕ) : ℤ) with hq_def
  have hr0 : 0 ≤ m % q := Int.emod_nonneg m hq.ne'
  have hrq : m % q < q := Int.emod_lt_of_pos m hq
  have product_rule_arg : ¬ q ∣ f.eval (m % q) := by
    intro hd
    have h1 : q ∣ m - m % q := (Int.mod_modEq m q).dvd
    have h2 : q ∣ f.eval m - f.eval (m % q) := h1.trans (sub_dvd_eval_sub m (m % q) f)
    have h3 := dvd_add h2 hd
    rw [sub_add_cancel] at h3
    exact hm (by rw [hq_def, Nat.cast_pow] at h3; exact h3)
  unfold count_divisibility_mod_p_k
  refine (card_lt_card (filter_ssubset.2 ⟨(m % q).toNat, ?_, ?_⟩)).trans_eq (card_range _)
  · rw [mem_range]; omega
  · rw [Int.toNat_of_nonneg hr0]; exact product_rule_arg

private theorem wolstenholm_density_lower_bound (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (h : ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) : ((p : ℝ) ^ k)⁻¹ ≤ local_density_factor_valuation_height_bounds_5 f k p := by
  have hlt := wolstenholm_count_bound f k hp h
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  have hle : (count_divisibility_mod_p_k f (p ^ k) : ℝ) + 1 ≤ (p : ℝ) ^ k := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  unfold local_density_factor_valuation_height_bounds_5
  rw [inv_eq_one_div, le_sub_iff_add_le, ← add_div, div_le_one hpos]
  linarith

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

private theorem residue_root_count_antitone (f : ℤ[X]) (k : ℕ) {z w : ℕ} (h : z ≤ w) :
    product_local_density_factors f k w ≤ product_local_density_factors f k z := by
  have hsub : (range (z + 1)).filter Nat.Prime ⊆ (range (w + 1)).filter Nat.Prime := by
    intro p hp
    rw [mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  unfold product_local_density_factors
  rw [← prod_sdiff hsub]
  refine mul_le_of_le_one_left (prod_nonneg fun p hp => ?_) (prod_le_one₀ (fun p hp => ?_)
    fun p hp => ?_)
  · exact local_root_density_nonneg f k (mem_filter.1 hp).2
  · exact local_root_density_nonneg f k (mem_filter.1 (mem_sdiff.1 hp).1).2
  · exact local_root_density_le_one f k (mem_filter.1 (mem_sdiff.1 hp).1).2

private theorem four_pow_kN_inv_le_sum (f : ℤ[X]) (k N : ℕ)
    (cubic_diophantine_bound_for_helper_fn : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) :
    ((4 : ℝ) ^ (k * N))⁻¹ ≤ product_local_density_factors f k N := by
  have hprim : ((primorial N : ℕ) : ℝ) ^ k ≤ (4 : ℝ) ^ (k * N) := by
    rw [mul_comm, pow_mul]
    gcongr
    exact_mod_cast primorial_le_four_pow N
  have h_residual_in_adjoin : (0 : ℝ) < ((primorial N : ℕ) : ℝ) ^ k := by
    have := primorial_pos N
    positivity
  calc ((4 : ℝ) ^ (k * N))⁻¹ ≤ (((primorial N : ℕ) : ℝ) ^ k)⁻¹ := inv_anti₀ h_residual_in_adjoin hprim
    _ = ∏ p ∈ (range (N + 1)).filter Nat.Prime, ((p : ℝ) ^ k)⁻¹ := by
      rw [primorial, Nat.cast_prod, ← prod_pow, prod_inv_distrib]
    _ ≤ product_local_density_factors f k N :=
      prod_le_prod₀ (fun p _ => by positivity)
        fun p hp => wolstenholm_density_lower_bound f k (mem_filter.1 hp).2
          (cubic_diophantine_bound_for_helper_fn p (mem_filter.1 hp).2)

private theorem nonzero_poly_coeff_bound_implies_H_ge_one {f : ℤ[X]} (hf : f ≠ 0) {H : ℕ}
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) : 1 ≤ H := by
  have h1 : (1 : ℤ) ≤ |f.coeff f.natDegree| :=
    Int.one_le_abs (leadingCoeff_ne_zero.2 hf)
  have h2 := h1.trans (hH f.natDegree)
  exact_mod_cast h2

private theorem two_d_plus_one_le_bound (d : ℕ) {H : ℕ} (hH : 1 ≤ H) : 2 * d + 1 ≤ bound_base_d_H d H := by
  unfold bound_base_d_H
  have h1 : 2 * d + 1 ≤ (2 * d + 1) * ((d + 1) * H) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos d) hH)
  exact h1.trans (Nat.le_self_pow (by omega) _)

theorem main_implication_chain_five_local_density_root_counting_2 : main_implication_chain_five_local_density_root_counting_3 := by
  intro hB hR f hf H hH k hk cubic_diophantine_bound_for_helper_fn
  obtain ⟨u, v, D, hD, h_obtain_mid, hUV⟩ := hB f hf H hH
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (Polynomial.map_zero _)
  have one_le_h : 1 ≤ H := nonzero_poly_coeff_bound_implies_H_ge_one rational_in_zmultiples_implies_zero hH
  set r := f.natDegree
  set N := shifted_dimension_bound r H with hN
  have h_bezout := two_d_plus_one_le_bound r one_le_h
  have h_one_le_abs_discr : D.natAbs ≤ bound_base_d_H r H := by
    rw [Int.abs_eq_natAbs] at h_obtain_mid
    exact_mod_cast h_obtain_mid
  have hDN : D.natAbs < N := by
    rw [hN]; unfold shifted_dimension_bound; omega
  have hrN : 4 * r ≤ N + 1 := by
    rw [hN]; unfold shifted_dimension_bound; omega
  have hA := four_pow_kN_inv_le_sum f k N cubic_diophantine_bound_for_helper_fn
  have hbound : ∀ z, product_local_density_factors f k N / 2 ≤ product_local_density_factors f k z := by
    intro z
    refine le_trans ?_ (residue_root_count_antitone f k (le_max_left z N))
    set w := max z N with hw
    set T := ((range (w + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ N) with hT
    have hsplit : product_local_density_factors f k w =
        product_local_density_factors f k N * ∏ p ∈ T, local_density_factor_valuation_height_bounds_5 f k p := by
      have h_beta_nat_multiple : N ≤ w := le_max_right z N
      unfold product_local_density_factors
      rw [← prod_filter_mul_prod_filter_not ((range (w + 1)).filter Nat.Prime)
        (fun p => p ≤ N)]
      congr 1
      refine prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨⟨_, hp⟩, h_prime_contains⟩; exact ⟨by omega, hp⟩
      · rintro ⟨h_prime_contains, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
    have all_prime : ∀ p ∈ T, p.Prime ∧ N < p ∧ p < w + 1 := by
      intro p hp
      rw [hT, mem_filter, mem_filter, mem_range] at hp
      exact ⟨hp.1.2, by omega, hp.1.1⟩
    have h_ratio_in_oval : ∀ p ∈ T, (count_divisibility_mod_p_k f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤
        r * ((p : ℝ) ^ 2)⁻¹ := by
      intro p hp
      obtain ⟨hpp, h_prime_contains, _⟩ := all_prime p hp
      have h_dvd_discr : ¬ (p : ℤ) ∣ D := by
        intro hd
        have := Nat.le_of_dvd (Int.natAbs_pos.2 hD) (Int.ofNat_dvd_left.1 hd)
        omega
      exact root_count_over_p_k_bound_by_r_over_p_sq f hk hpp (hR f u v D p k hpp (by omega) hUV h_dvd_discr)
    have hsum : ∑ p ∈ T, (count_divisibility_mod_p_k f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ 1 / 2 := by
      calc ∑ p ∈ T, (count_divisibility_mod_p_k f (p ^ k) : ℝ) / (p : ℝ) ^ k
          ≤ ∑ p ∈ T, (r : ℝ) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum h_ratio_in_oval
        _ ≤ ∑ i ∈ Ioo N (w + 1), (r : ℝ) * ((i : ℝ) ^ 2)⁻¹ := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun i _ _ => by positivity
          obtain ⟨_, h1, h2⟩ := all_prime p hp
          exact mem_Ioo.2 ⟨h1, h2⟩
        _ = (r : ℝ) * ∑ i ∈ Ioo N (w + 1), ((i : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
        _ ≤ (r : ℝ) * (2 / ((N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le N (w + 1)) (Nat.cast_nonneg _)
        _ ≤ 1 / 2 := by
          have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
          have term_pioyel : 4 * (r : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hrN
          rw [mul_div_assoc', div_le_div_iff₀ hN1 (by norm_num)]
          linarith
    have H_product_rule : 1 / 2 ≤ ∏ p ∈ T, local_density_factor_valuation_height_bounds_5 f k p := by
      have := one_minus_sum_le_prod_one_minus T
        (fun p => (count_divisibility_mod_p_k f (p ^ k) : ℝ) / (p : ℝ) ^ k)
        (fun p hp => (normalized_root_count_prime_power_in_unit_interval f k (all_prime p hp).1).1)
        (fun p hp => (normalized_root_count_prime_power_in_unit_interval f k (all_prime p hp).1).2)
      unfold local_density_factor_valuation_height_bounds_5
      linarith
    have h_poly_coeff_nonneg : 0 ≤ product_local_density_factors f k N :=
      prod_nonneg fun p hp => local_root_density_nonneg f k (mem_filter.1 hp).2
    rw [hsplit]
    nlinarith
  rw [root_count_eq_inf_over_residues]
  refine le_ciInf fun z => ?_
  have heq : epsilon_bound_local_density_root_counting r H k = ((4 : ℝ) ^ (k * N))⁻¹ / 2 := by
    unfold epsilon_bound_local_density_root_counting
    rw [← hN]
    ring
  rw [heq]
  linarith [hbound z]

end valuation_height_bounds_4.residue_field_derivations
