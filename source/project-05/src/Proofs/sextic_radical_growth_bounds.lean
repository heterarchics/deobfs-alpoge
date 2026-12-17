module
public import Proofs.sextic_lift_chain

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding

private theorem radical_bound_product_square {b m : ℕ} (hb : b ≠ 0) (hm : m ≠ 0) :
    radical_diophantine_approximation_height_bounds (b * m ^ 2) ≤ b * m := by
  have h : (b * m ^ 2).primeFactors = (b * m).primeFactors := by
    rw [Nat.primeFactors_mul hb (pow_ne_zero 2 hm), Nat.primeFactors_pow _ two_ne_zero,
      Nat.primeFactors_mul hb hm]
  rw [radical_diophantine_approximation_height_bounds, h]
  exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)

private theorem evaluate_homogeneous_form {g : ℤ[X]} (hg : g.natDegree = 6) (a : ℤ) {b : ℤ}
    (hb : b ≠ 0) :
    (homogenized_polynomial_value g a b : ℚ) = b ^ 6 * (g.map (Int.castRingHom ℚ)).eval ((a : ℚ) / b) := by
  have hlt : (g.map (Int.castRingHom ℚ)).natDegree < 7 := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hg]
    norm_num
  rw [eval_eq_sum_range' hlt, homogenized_polynomial_value, hg, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ 6 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have house_pow_le_pow_house : (b : ℚ) ^ 6 = b ^ (6 - i) * b ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  have hb' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.2 hb
  rw [house_pow_le_pow_house, coeff_map, eq_intCast, div_pow]
  field_simp

private theorem bound_homogenized_eval_degree_six {g : ℤ[X]} (hg : g.natDegree = 6) (a b : ℤ) :
    |(homogenized_polynomial_value g a b : ℝ)| ≤
      (∑ i ∈ Finset.range 7, |(g.coeff i : ℝ)|) * max |(a : ℝ)| |(b : ℝ)| ^ 6 := by
  rw [homogenized_polynomial_value, hg, Finset.sum_mul]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi : i ≤ 6 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  calc |(g.coeff i : ℝ) * a ^ i * b ^ (6 - i)|
      = |(g.coeff i : ℝ)| * (|(a : ℝ)| ^ i * |(b : ℝ)| ^ (6 - i)) := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow, mul_assoc]
    _ ≤ |(g.coeff i : ℝ)| *
          (max |(a : ℝ)| |(b : ℝ)| ^ i * max |(a : ℝ)| |(b : ℝ)| ^ (6 - i)) := by
        gcongr
        exacts [le_max_left _ _, le_max_right _ _]
    _ = |(g.coeff i : ℝ)| * max |(a : ℝ)| |(b : ℝ)| ^ 6 := by
        rw [← pow_add, Nat.add_sub_cancel' hi]

private theorem prod_five_consecutive_ints_height_bound {g : ℤ[X]} (hg : g.natDegree = 6) {c : ℝ} (hc : 0 < c) {a b m : ℤ}
    (hb : 0 < b) (hm : homogenized_polynomial_value g a b = m * m) (hm0 : m ≠ 0)
    (delta_bound_hypothesis : c * max |(a : ℝ)| |(b : ℝ)| ^ (9 / 2 : ℝ) ≤ radical_diophantine_approximation_height_bounds (b * homogenized_polynomial_value g a b).natAbs) :
    max |(a : ℝ)| |(b : ℝ)| ≤ (∑ i ∈ Finset.range 7, |(g.coeff i : ℝ)|) / c ^ 2 := by
  set H := max |(a : ℝ)| |(b : ℝ)|
  set S := ∑ i ∈ Finset.range 7, |(g.coeff i : ℝ)|
  have h_b_dvd_h : |(b : ℝ)| ≤ H := le_max_right _ _
  have hH : 0 < H := lt_of_lt_of_le (abs_pos.2 (by exact_mod_cast hb.ne')) h_b_dvd_h
  have radical_height_bound : (radical_diophantine_approximation_height_bounds (b * homogenized_polynomial_value g a b).natAbs : ℝ) ≤ |(b : ℝ)| * |(m : ℝ)| := by
    have h := radical_bound_product_square (Int.natAbs_ne_zero.2 hb.ne') (Int.natAbs_ne_zero.2 hm0)
    rw [hm, Int.natAbs_mul, Int.natAbs_mul, ← sq]
    calc (radical_diophantine_approximation_height_bounds (b.natAbs * m.natAbs ^ 2) : ℝ) ≤ ((b.natAbs * m.natAbs : ℕ) : ℝ) := by
          exact_mod_cast h
      _ = |(b : ℝ)| * |(m : ℝ)| := by push_cast [Nat.cast_natAbs, Int.cast_abs]; rfl
  have h_mem_filter_3 : (m : ℝ) ^ 2 ≤ S * H ^ 6 := by
    have h := bound_homogenized_eval_degree_six hg a b
    rwa [hm, Int.cast_mul, abs_mul_self, ← sq] at h
  have house_pow_le_pow_house : (H ^ (9 / 2 : ℝ)) ^ 2 = H ^ 9 := by
    rw [← Real.rpow_mul_natCast hH.le]
    norm_num
  have h_sub_ne_zero : c ^ 2 * H ^ 9 ≤ S * H ^ 8 := by
    calc c ^ 2 * H ^ 9 = (c * H ^ (9 / 2 : ℝ)) ^ 2 := by rw [mul_pow, house_pow_le_pow_house]
      _ ≤ (|(b : ℝ)| * |(m : ℝ)|) ^ 2 := by
          exact pow_le_pow_left₀ (by positivity) (delta_bound_hypothesis.trans radical_height_bound) 2
      _ = |(b : ℝ)| ^ 2 * (m : ℝ) ^ 2 := by simp only [mul_pow, sq_abs]
      _ ≤ H ^ 2 * (S * H ^ 6) := by gcongr
      _ = S * H ^ 8 := by ring
  rw [le_div_iff₀ (by positivity)]
  have z_sub_x_ne_zero : 0 < H ^ 8 := by positivity
  nlinarith

private theorem clear_denominator_degree_six_bounded {g : ℕ} {f : ℚ[X]} (total_coeff_degree : f.natDegree ≤ 6)
    (hf : ∀ k, prop_rational_bounded_by_g g (f.coeff k)) :
    ∃ (D : ℕ) (p : ℤ[X]), 0 < D ∧ p.map (Int.castRingHom ℚ) = C ((D : ℚ) ^ 2) * f ∧
      ∀ i, |p.coeff i| ≤ ((g ^ 15 : ℕ) : ℤ) := by
  obtain ⟨D, hD⟩ : ∃ D, D = ∏ k ∈ Finset.range 7, (f.coeff k).den := ⟨_, rfl⟩
  have hD0 : 0 < D := hD ▸ Finset.prod_pos fun k _ => (f.coeff k).den_pos
  have h_valuation_bound_3 : D ≤ g ^ 7 := by
    simpa [hD] using Finset.prod_le_pow_card (Finset.range 7) (fun k => (f.coeff k).den) g
      fun k _ => (hf k).2
  have hint : ∀ i, ∃ z : ℤ, (z : ℚ) = (D : ℚ) ^ 2 * f.coeff i := by
    intro i
    by_cases hi : i < 7
    · obtain ⟨e, he⟩ : (f.coeff i).den ∣ D := hD ▸ Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hi)
      refine ⟨D * e * (f.coeff i).num, ?_⟩
      have hden : ((f.coeff i).den : ℚ) ≠ 0 := by exact_mod_cast (f.coeff i).den_ne_zero
      conv_rhs => rw [← Rat.num_div_den (f.coeff i)]
      rw [he]
      push_cast
      field_simp
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp⟩
  have hlift : C ((D : ℚ) ^ 2) * f ∈ lifts (Int.castRingHom ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    obtain ⟨z, hz⟩ := hint i
    exact ⟨z, by rw [eq_intCast, coeff_C_mul, hz]⟩
  obtain ⟨p, hp⟩ := hlift
  rw [coe_mapRingHom] at hp
  refine ⟨D, p, hD0, hp, fun i => ?_⟩
  have hc : (p.coeff i : ℚ) = (D : ℚ) ^ 2 * f.coeff i := by
    have h : (p.map (Int.castRingHom ℚ)).coeff i = (C ((D : ℚ) ^ 2) * f).coeff i := by
      rw [hp]
    rwa [coeff_map, eq_intCast, coeff_C_mul] at h
  have habs : |f.coeff i| ≤ g := by
    calc |f.coeff i| = |((f.coeff i).num : ℚ)| / (f.coeff i).den := by
          conv_lhs => rw [← Rat.num_div_den (f.coeff i)]
          rw [abs_div, Nat.abs_cast]
      _ ≤ |((f.coeff i).num : ℚ)| :=
          div_le_self (abs_nonneg _) (by exact_mod_cast (f.coeff i).den_pos)
      _ ≤ g := by
          rw [← Int.cast_abs, ← Nat.cast_natAbs]
          exact_mod_cast (hf i).1
  have hq : |(p.coeff i : ℚ)| ≤ ((g ^ 15 : ℕ) : ℚ) := by
    have h_bound_22 : (D : ℚ) ≤ (g : ℚ) ^ 7 := by exact_mod_cast h_valuation_bound_3
    rw [hc, abs_mul, abs_pow, Nat.abs_cast]
    push_cast
    calc (D : ℚ) ^ 2 * |f.coeff i| ≤ ((g : ℚ) ^ 7) ^ 2 * g := by gcongr
      _ = (g : ℚ) ^ 15 := by ring
  exact_mod_cast hq

private theorem lift_triple_exponential_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) : 3 ^ (14 * g + 1) ≤ G^[5] g := by
  have h_finrank_bound_6 := hG.thousand_le_double_iterate g
  have one_minus_s_sq : 14 * g ≤ G^[3] g := hG.entropy_subadditive (by omega : 14 ≤ G^[2] g) (hG.le_iterate_self 2 g)
  have h1 : 1 ≤ G^[3] g := hG.up (by omega : 1 ≤ G^[2] g) (by norm_num)
  exact hG.two_pow_q_le_C (hG.up (by omega : 3 ≤ G^[2] g) (by norm_num : 2 ≤ 4)) (hG.c_plus_8_le_C one_minus_s_sq h1)

private theorem iterate_growth_lower_bound_seven {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) :
    7 * (g ^ 15 + 6) * G (g ^ 15 + 6) ^ 2 ≤ G^[7] g := by
  have h_finrank_bound_6 := hG.thousand_le_double_iterate g
  have house_pow_le_pow_house : g ^ 15 ≤ G^[3] g := hG.two_pow_q_le_C (hG.le_iterate_self 2 g) (by omega : 15 ≤ G^[2] g)
  have hg₁ : g ^ 15 + 6 ≤ G^[4] g :=
    hG.c_plus_8_le_C house_pow_le_pow_house (hG.up (by omega : 6 ≤ G^[2] g) (by norm_num))
  have hK : G (g ^ 15 + 6) ^ 2 ≤ G^[6] g :=
    hG.two_pow_q_le_C (hG.iterate_bound_apply_g hg₁) (hG.up (by omega : 2 ≤ G^[2] g) (by norm_num))
  have h7 : 7 * (g ^ 15 + 6) ≤ G^[6] g :=
    hG.entropy_subadditive (hG.up (by omega : 7 ≤ G^[2] g) (by norm_num)) (hG.up hg₁ (by norm_num))
  exact hG.entropy_subadditive h7 hK

theorem alias_of_main_theorem : sextic_lift_chain := by
  intro G G' hL hRoot h_intro_var_38 h_bound_47 g f hsep total_coeff_degree hf x y hxy
  have hG := hL.1
  by_cases hx : f.eval x = 0
  · have hcoeff : ∀ k, ht (f.coeff k) ≤ (g : ℝ) := fun k => by
      simpa using (h_intro_var_38 ℚ (f.coeff k) g).1 (hf k)
    have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => by simp [h] at total_coeff_degree
    have hxh := hRoot ℚ ℚ f 6 g x rational_in_zmultiples_implies_zero total_coeff_degree.le hcoeff (by simpa using hx)
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := (h_intro_var_38 ℚ x (14 * g + 1)).2 (by rw [Rat.cast_id]; push_cast at hxh ⊢; linarith)
    have h3 := hL.le (lift_triple_exponential_bound hG g) (by norm_num)
    exact ⟨homogeneous_poly_eval_bound_galois_valuation_analytic_structure.1.trans h3, homogeneous_poly_eval_bound_galois_valuation_analytic_structure.2.trans h3⟩
  obtain ⟨D, p, hD, hp, hpc⟩ := clear_denominator_degree_six_bounded total_coeff_degree.le hf
  have h_bound_22 : (D : ℚ) ^ 2 ≠ 0 := by positivity
  have hpdeg : p.natDegree = 6 := by
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)), hp,
      natDegree_C_mul h_bound_22, total_coeff_degree]
  have h_separable_3 : (p.map (Int.castRingHom ℚ)).Separable := by
    rw [hp]
    exact Separable.unit_mul (isUnit_C.2 h_bound_22.isUnit) hsep
  have hpb : int_poly_bounded_by (g ^ 15 + 6) p :=
    ⟨by omega, fun i => (hpc i).trans (by exact_mod_cast Nat.le_add_right (g ^ 15) 6)⟩
  have hb : (0 : ℤ) < x.den := by exact_mod_cast x.den_pos
  have complex_sign_to_zmod2 : (homogenized_polynomial_value p x.num x.den : ℚ) = x.den ^ 6 * ((D : ℚ) ^ 2 * f.eval x) := by
    rw [evaluate_homogeneous_form hpdeg _ hb.ne', hp, Int.cast_natCast, Rat.num_div_den, eval_mul, eval_C]
  have hF0 : homogenized_polynomial_value p x.num x.den ≠ 0 := by
    rw [Ne, ← Int.cast_eq_zero (α := ℚ), complex_sign_to_zmod2]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 x.den_ne_zero)) (mul_ne_zero h_bound_22 hx)
  have hsq : IsSquare (homogenized_polynomial_value p x.num x.den : ℚ) :=
    ⟨x.den ^ 3 * D * y, by rw [complex_sign_to_zmod2, hxy]; ring⟩
  obtain ⟨m, hm⟩ := Rat.isSquare_intCast_iff.1 hsq
  have hcop : IsCoprime x.num (x.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 x.reduced
  have delta_bound_hypothesis := h_bound_47 _ p hpb h_separable_3 _ _ hcop (mul_ne_zero hb.ne' hF0)
  rw [hpdeg] at delta_bound_hypothesis
  have hK : (0 : ℝ) < G (g ^ 15 + 6) := by exact_mod_cast (Nat.zero_le _).trans_lt (hG.lower_tail_sup _)
  have hH : 1 ≤ max |(x.num : ℝ)| |((x.den : ℤ) : ℝ)| := by
    refine le_max_of_le_right ?_
    rw [Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast x.den_pos
  have h_num_den_bound : 1 / (G (g ^ 15 + 6) : ℝ) * max |(x.num : ℝ)| |((x.den : ℤ) : ℝ)| ^ (9 / 2 : ℝ) ≤
      radical_diophantine_approximation_height_bounds (x.den * homogenized_polynomial_value p x.num x.den).natAbs := by
    rw [one_div_mul_eq_div, div_le_iff₀' hK]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hH ?_) delta_bound_hypothesis
    have h7 : (7 : ℝ) ≤ (g : ℝ) ^ 15 + 6 + 1 := by
      have := pow_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) 15
      linarith
    have := one_div_le_one_div_of_le (by norm_num) h7
    push_cast
    linarith
  have hmax := prod_five_consecutive_ints_height_bound hpdeg (one_div_pos.2 hK) hb hm (by rintro rfl; simp [hm] at hF0) h_num_den_bound
  have hS : ∑ i ∈ Finset.range 7, |(p.coeff i : ℝ)| ≤ 7 * ((g : ℝ) ^ 15 + 6) := by
    have hi : ∀ i ∈ Finset.range 7, |(p.coeff i : ℝ)| ≤ (g : ℝ) ^ 15 + 6 := fun i _ => by
      have h : ((|p.coeff i| : ℤ) : ℝ) ≤ ((g ^ 15 : ℕ) : ℤ) := by exact_mod_cast hpc i
      rw [Int.cast_abs] at h
      push_cast at h
      linarith
    calc _ ≤ ∑ _i ∈ Finset.range 7, ((g : ℝ) ^ 15 + 6) := Finset.sum_le_sum hi
      _ = 7 * ((g : ℝ) ^ 15 + 6) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_num
  have hN : max |(x.num : ℝ)| |((x.den : ℤ) : ℝ)| ≤
      ((7 * (g ^ 15 + 6) * G (g ^ 15 + 6) ^ 2 : ℕ) : ℝ) := by
    refine hmax.trans ?_
    rw [one_div, inv_pow, div_inv_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right hS (by positivity)
  have three_n_le_gn := hL.le (iterate_growth_lower_bound_seven hG g) (by norm_num)
  generalize 7 * (g ^ 15 + 6) * G (g ^ 15 + 6) ^ 2 = N at hN three_n_le_gn
  have hnum : (x.num.natAbs : ℝ) ≤ N := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact (le_max_left _ _).trans hN
  have hden : (x.den : ℝ) ≤ N := by
    have h := (le_max_right _ _).trans hN
    rwa [Int.cast_natCast, Nat.abs_cast] at h
  exact ⟨(Nat.cast_le.1 hnum).trans three_n_le_gn, (Nat.cast_le.1 hden).trans three_n_le_gn⟩

end valuation_height_bounds_4.algebraic_height_bounds
