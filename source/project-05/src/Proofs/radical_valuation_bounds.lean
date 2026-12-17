module
public import Proofs.squarefree_counting_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial Finset diophantine_approximation_height_bounds

private theorem positive_valuation_height_bounds_5_2 (n : ℕ) : 0 < radical_diophantine_approximation_height_bounds n :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private theorem prime_square_divisibility_valuation_height_bounds_5 {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h : p ^ 2 ∣ n) :
    p * radical_diophantine_approximation_height_bounds n ∣ n := by
  have hmem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp, (dvd_pow_self p two_ne_zero).trans h, hn⟩
  unfold radical_diophantine_approximation_height_bounds
  rw [← mul_prod_erase _ _ hmem, ← mul_assoc, ← pow_two]
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
  · apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro q hq
    have hq' := mem_erase.1 hq
    exact (Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors hq'.2)).2 (Ne.symm hq'.1)
  · exact h
  · exact (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _)).trans (Nat.prod_primeFactors_dvd n)

private theorem submultiplicative_valuation_height_bounds_5_2 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    radical_diophantine_approximation_height_bounds (a * b) ≤ radical_diophantine_approximation_height_bounds a * radical_diophantine_approximation_height_bounds b := by
  have hpos := Nat.mul_pos (positive_valuation_height_bounds_5_2 a) (positive_valuation_height_bounds_5_2 b)
  unfold radical_diophantine_approximation_height_bounds at hpos ⊢
  rw [Nat.primeFactors_mul ha hb]
  apply Nat.le_of_dvd hpos
  rw [← prod_union_inter]
  exact dvd_mul_right _ _

private theorem product_bound_valuation_height_bounds_5 (N : ℕ → ℕ) (J : ℕ) (h : ∀ i < J, N i ≠ 0) :
    radical_diophantine_approximation_height_bounds (∏ i ∈ range J, N i) ≤ ∏ i ∈ range J, radical_diophantine_approximation_height_bounds (N i) := by
  induction J with
  | zero => simp [radical_diophantine_approximation_height_bounds]
  | succ J ih =>
    rw [prod_range_succ, prod_range_succ]
    have h1 : ∏ i ∈ range J, N i ≠ 0 :=
      prod_ne_zero_iff.2 fun i hi => h i (by rw [mem_range] at hi; omega)
    calc _ ≤ radical_diophantine_approximation_height_bounds (∏ i ∈ range J, N i) * radical_diophantine_approximation_height_bounds (N J) := submultiplicative_valuation_height_bounds_5_2 h1 (h J (by omega))
      _ ≤ _ := Nat.mul_le_mul_right _ (ih fun i hi => h i (by omega))

open scoped Classical in
private theorem prime_power_product_inequality (N : ℕ → ℕ) (J : ℕ) (hN : ∀ i < J, N i ≠ 0) (P : ℝ)
    (hP : 1 ≤ P) :
    P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i} *
        (radical_diophantine_approximation_height_bounds (∏ i ∈ range J, N i) : ℝ) ≤ ∏ i ∈ range J, (N i : ℝ) := by
  set B := {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i}
  have integral_valued_implies_bounded_denominator : ∀ i ∈ range J, 1 ≤ (N i : ℝ) / radical_diophantine_approximation_height_bounds (N i) := by
    intro i hi
    have hpos := positive_valuation_height_bounds_5_2 (N i)
    rw [le_div_iff₀ (by exact_mod_cast hpos), one_mul]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (hN i (mem_range.1 hi)))
      (Nat.prod_primeFactors_dvd _)
  have h_choose_property : ∀ i ∈ B, P ≤ (N i : ℝ) / radical_diophantine_approximation_height_bounds (N i) := by
    intro i hi
    obtain ⟨hi, p, hp, hPp, hdvd⟩ := mem_filter.1 hi
    have h_norm_bound_11 := hN i (mem_range.1 hi)
    have hpos := positive_valuation_height_bounds_5_2 (N i)
    rw [le_div_iff₀ (by exact_mod_cast hpos)]
    have hle : p * radical_diophantine_approximation_height_bounds (N i) ≤ N i :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero h_norm_bound_11) (prime_square_divisibility_valuation_height_bounds_5 h_norm_bound_11 hp hdvd)
    calc P * radical_diophantine_approximation_height_bounds (N i) ≤ p * radical_diophantine_approximation_height_bounds (N i) :=
          mul_le_mul_of_nonneg_right hPp.le (Nat.cast_nonneg _)
      _ ≤ N i := by exact_mod_cast hle
  have hsplit := prod_filter_mul_prod_filter_not (range J)
    (fun i => ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i) (fun i => (N i : ℝ) / radical_diophantine_approximation_height_bounds (N i))
  have h_prod_bound_2 : 1 ≤ ∏ i ∈ range J with ¬ ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i,
      (N i : ℝ) / radical_diophantine_approximation_height_bounds (N i) :=
    one_le_prod₀ fun i hi => integral_valued_implies_bounded_denominator i (mem_filter.1 hi).1
  have h1 : P ^ #B ≤ ∏ i ∈ range J, (N i : ℝ) / radical_diophantine_approximation_height_bounds (N i) := by
    rw [← hsplit]
    calc P ^ #B = ∏ i ∈ B, P := (prod_const P).symm
      _ ≤ ∏ i ∈ B, (N i : ℝ) / radical_diophantine_approximation_height_bounds (N i) := prod_le_prod₀ (fun _ _ => by linarith) h_choose_property
      _ ≤ _ := le_mul_of_one_le_right
          (prod_nonneg fun i hi => le_trans zero_le_one (integral_valued_implies_bounded_denominator i (mem_filter.1 hi).1)) h_prod_bound_2
  have hR : (0 : ℝ) < ∏ i ∈ range J, (radical_diophantine_approximation_height_bounds (N i) : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast positive_valuation_height_bounds_5_2 _
  have h2 : (∏ i ∈ range J, (N i : ℝ) / radical_diophantine_approximation_height_bounds (N i)) * (radical_diophantine_approximation_height_bounds (∏ i ∈ range J, N i) : ℝ) ≤
      ∏ i ∈ range J, (N i : ℝ) := by
    rw [prod_div_distrib, div_mul_eq_mul_div, div_le_iff₀ hR]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => Nat.cast_nonneg _)
    exact_mod_cast product_bound_valuation_height_bounds_5 N J hN
  exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans h2

private theorem univariate_poly_eval_bound (g : ℤ[X]) (x : ℤ) :
    |((g.eval x : ℤ) : ℝ)| ≤
      (∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)|) * (|(x : ℝ)| + 1) ^ g.natDegree := by
  rw [eval_eq_sum_range, sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h0 := abs_nonneg (x : ℝ)
  calc |(x : ℝ)| ^ i ≤ (|(x : ℝ)| + 1) ^ i := pow_le_pow_left₀ h0 (by linarith) i
    _ ≤ (|(x : ℝ)| + 1) ^ g.natDegree :=
      pow_le_pow_right₀ (by linarith) (by rw [mem_range] at hi; omega)

private theorem coeff_bounded_by_sum_abs (g : ℤ[X]) (S : ℕ)
    (hS : ∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)| ≤ S) (i : ℕ) :
    |g.coeff i| ≤ (S : ℤ) := by
  by_cases hi : i ≤ g.natDegree
  · have h1 : |(g.coeff i : ℝ)| ≤ ∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)| :=
      single_le_sum (f := fun i => |(g.coeff i : ℝ)|) (fun _ _ => abs_nonneg _)
        (mem_range.2 (Nat.lt_succ_of_le hi))
    have h2 : ((|g.coeff i| : ℤ) : ℝ) ≤ ((S : ℤ) : ℝ) := by
      push_cast; exact h1.trans hS
    exact_mod_cast h2
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
    exact Int.natCast_nonneg S

theorem main_implication_chain_one_local_density_root_counting_3 : main_implication_chain_one_local_density_root_counting_2 := by
  intro hbounds h_bound_extra K delta_bound_hypothesis f hf H hH J m P hP hnz
  classical
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (Polynomial.map_zero _)
  set l := H_shift H with l_eq_to_list
  set g : ℤ[X] := shifted_composition_product f J l with def_g_def
  have hg : (g.map (Int.castRingHom ℚ)).Separable := h_bound_extra f H J hf hH
  obtain ⟨total_coeff_degree, hsum⟩ := hbounds f H J l rational_in_zmultiples_implies_zero hH
  set type_e : ℕ := bound_d_H_J_l f.natDegree H J l with shimura_bound_alias
  set D := g.natDegree with h_disc_eq
  set S := ∑ i ∈ range (D + 1), |(g.coeff i : ℝ)| with h_s_def_2
  have h_s_le_bound : S ≤ type_e := by
    have e : g.natDegree = J * f.natDegree := total_coeff_degree
    change ∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)| ≤ type_e
    rw [e]
    exact hsum
  have hcoeff : ∀ i, |g.coeff i| ≤ (type_e : ℤ) := coeff_bounded_by_sum_abs g type_e h_s_le_bound
  set c : ℕ := K (J * f.natDegree) type_e 0 with h_c_def
  have hconst :
      (aux_bound_with_exponential K f.natDegree H J : ℝ) = type_e * 2 ^ (J * f.natDegree) * c + type_e := by
    simp only [aux_bound_with_exponential, h_c_def, shimura_bound_alias, l_eq_to_list]; push_cast; ring
  rw [hconst, ← total_coeff_degree]
  set N : ℕ → ℕ := fun i => (f.eval (m + ((i * l : ℕ) : ℤ))).natAbs with h_n_def
  have hN : ∀ i < J, N i ≠ 0 := fun i hi => Int.natAbs_ne_zero.2 (hnz i hi)
  have hgm : g.eval m = ∏ i ∈ range J, f.eval (m + ((i * l : ℕ) : ℤ)) := by
    simp [g, shifted_composition_product, eval_prod, eval_comp]
  have h_g_le_n : (g.eval m).natAbs = ∏ i ∈ range J, N i := by
    rw [hgm]; exact map_prod Int.natAbsHom _ _
  have h_eval_abs_prod : |((g.eval m : ℤ) : ℝ)| = ∏ i ∈ range J, (N i : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, h_g_le_n]; push_cast; rfl
  have h_factorization_7 : {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
      (p : ℤ) ^ 2 ∣ f.eval (m + (i * l : ℕ))} =
      {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i} := by
    apply filter_congr
    intro i _
    simp only [N, ← Int.natCast_dvd, Nat.cast_pow]
  have v_le_bound_expr := prime_power_product_inequality N J hN P hP
  rw [← h_eval_abs_prod, ← h_g_le_n] at v_le_bound_expr
  rw [h_factorization_7]
  set j := #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i}
  set R := (radical_diophantine_approximation_height_bounds (g.eval m).natAbs : ℝ) with h_rho_def
  have hR1 : 1 ≤ R := Nat.one_le_cast.2 (positive_valuation_height_bounds_5_2 _)
  have h_coset_prop : 0 ≤ P ^ j := pow_nonneg (by linarith) _
  have bound_monotone_exponent : |((g.eval m : ℤ) : ℝ)| ≤ S * (|(m : ℝ)| + 1) ^ D := univariate_poly_eval_bound g m
  have hS0 : (0 : ℝ) ≤ type_e := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  by_cases hm : m = 0
  · subst hm
    have h0 : P ^ j ≤ type_e :=
      calc P ^ j ≤ P ^ j * R := le_mul_of_one_le_right h_coset_prop hR1
        _ ≤ |((g.eval 0 : ℤ) : ℝ)| := v_le_bound_expr
        _ ≤ S * (|((0 : ℤ) : ℝ)| + 1) ^ D := bound_monotone_exponent
        _ = S := by simp
        _ ≤ type_e := h_s_le_bound
    have h1 : (0 : ℝ) ≤ type_e * 2 ^ D * c := by positivity
    simp only [Int.cast_zero, abs_zero, zero_add, one_pow, mul_one]
    linarith
  · set t := |(m : ℝ)| with h_t_def
    have ht : 1 ≤ t := by
      rw [h_t_def, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
    have hgne : g.eval m ≠ 0 := by
      rw [hgm]; exact prod_ne_zero_iff.2 fun i hi => hnz i (mem_range.1 hi)
    have hc' : t ^ ((D : ℝ) - 1 - 1 / ((0 : ℕ) + 1 : ℝ)) ≤ (c : ℝ) * R := by
      have := delta_bound_hypothesis g hg type_e 0 hcoeff m hm hgne
      have e : g.natDegree = J * f.natDegree := total_coeff_degree
      rw [e] at this
      rw [total_coeff_degree]
      exact this
    set u := t ^ ((D : ℝ) - 1 - 1) with h_u_exists_2
    have hu' : t ^ ((D : ℝ) - 1 - 1 / ((0 : ℕ) + 1 : ℝ)) = u := by
      rw [h_u_exists_2]; norm_num
    rw [hu'] at hc'
    have hu : 0 < u := Real.rpow_pos_of_pos (by linarith) _
    have h_theta_zero : t ^ D = u * t ^ 2 := by
      rw [h_u_exists_2, ← Real.rpow_natCast, ← Real.rpow_natCast t 2, ← Real.rpow_add (by linarith)]
      congr 1; ring
    have h2t : (t + 1) ^ D ≤ 2 ^ D * t ^ D := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) D
    have hA : 0 ≤ (type_e : ℝ) * 2 ^ D * t ^ 2 := by positivity
    have main : P ^ j * R ≤ type_e * 2 ^ D * c * t ^ 2 * R :=
      calc P ^ j * R ≤ |((g.eval m : ℤ) : ℝ)| := v_le_bound_expr
        _ ≤ S * (t + 1) ^ D := bound_monotone_exponent
        _ ≤ type_e * (t + 1) ^ D := mul_le_mul_of_nonneg_right h_s_le_bound (by positivity)
        _ ≤ type_e * (2 ^ D * t ^ D) := mul_le_mul_of_nonneg_left h2t hS0
        _ = type_e * 2 ^ D * t ^ 2 * u := by rw [h_theta_zero]; ring
        _ ≤ type_e * 2 ^ D * t ^ 2 * (c * R) := mul_le_mul_of_nonneg_left hc' hA
        _ = type_e * 2 ^ D * c * t ^ 2 * R := by ring
    have main_combinatorial_theorem : P ^ j ≤ type_e * 2 ^ D * c * t ^ 2 :=
      le_of_mul_le_mul_right main (by linarith)
    have height_of_pair_u_one : t ^ 2 ≤ (t + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hB : (0 : ℝ) ≤ type_e * 2 ^ D * c := by positivity
    calc P ^ j ≤ type_e * 2 ^ D * c * t ^ 2 := main_combinatorial_theorem
      _ ≤ type_e * 2 ^ D * c * (t + 1) ^ 2 := mul_le_mul_of_nonneg_left height_of_pair_u_one hB
      _ ≤ (type_e * 2 ^ D * c + type_e) * (t + 1) ^ 2 := by nlinarith

end valuation_height_bounds_4.residue_field_derivations
