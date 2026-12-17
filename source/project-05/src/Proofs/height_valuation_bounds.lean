module
public import Proofs.height_bound_predicates
public import Proofs.computable_height_bounds_10

@[expose] public section

namespace computable_height_bounds_2

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds valuation_height_bounds_4 Polynomial

private lemma valuation_bounded_by_one_valuation_height_bounds_5 (v : HeightOneSpectrum (𝓞 ℚ)) (a : ℤ) :
    v.valuation ℚ (a : ℚ) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ)]
  exact v.valuation_le_one _

private lemma valuation_eq_one_iff_not_in_ideal_computable_height_bounds_2 (v : HeightOneSpectrum (𝓞 ℚ)) (a : ℤ) :
    v.valuation ℚ (a : ℚ) = 1 ↔ (a : 𝓞 ℚ) ∉ v.asIdeal := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ)]
  exact HeightOneSpectrum.valuation_eq_one_iff_notMem (R := 𝓞 ℚ) (K := ℚ) (v := v)

private lemma valuation_one_from_prime_factors (v : HeightOneSpectrum (𝓞 ℚ)) (S : Finset ℕ)
    {u : ℤ} (hu : u ≠ 0) (h_subset_7 : ∀ p ∈ u.natAbs.primeFactors, p ∈ S)
    (hP : (((∏ p ∈ S, p : ℕ) : ℤ) : 𝓞 ℚ) ∉ v.asIdeal) : (u : 𝓞 ℚ) ∉ v.asIdeal := by
  intro hmem
  have habs : ((u.natAbs : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
    rcases Int.natAbs_eq u with h | h
    · rw [h, Int.cast_natCast] at hmem; exact hmem
    · rw [h, Int.cast_neg, neg_mem_iff, Int.cast_natCast] at hmem; exact hmem
  rw [Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.2 hu), Nat.cast_prod] at habs
  obtain ⟨p, hp, h_selector_def⟩ := Ideal.IsPrime.prod_mem_iff.1 habs
  rw [Nat.cast_pow] at h_selector_def
  have hp' : ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := v.isPrime.mem_of_pow_mem _ h_selector_def
  apply hP
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun q : ℕ => q) (h_subset_7 p hp)
  rw [Int.cast_natCast, hk, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hp'

private lemma height_of_rational_positive_denominator {x y : ℤ} (hy : 0 < y) (hxy : IsCoprime x y) :
    ht ((x : ℚ) / (y : ℚ)) = Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
  have hc : Nat.Coprime x.natAbs y.natAbs := Int.isCoprime_iff_gcd_eq_one.1 hxy
  have hn := Rat.num_div_eq_of_coprime hy hc
  have hd := Rat.den_div_eq_of_coprime hy hc
  unfold ht
  rw [finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max, hn]
  congr 1
  have hd' : (((x / y : ℚ).den : ℤ) : ℝ) = (y : ℝ) := by rw [hd]
  push_cast at hd'
  rw [Nat.cast_max, hd', abs_of_pos (by exact_mod_cast hy : (0 : ℝ) < y)]
  simp [Nat.cast_natAbs]

private lemma height_of_rational_nonzero_denominator {x y : ℤ} (hy : y ≠ 0) (hxy : IsCoprime x y) :
    ht ((x : ℚ) / (y : ℚ)) = Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
  rcases hy.lt_or_gt with hy | hy
  · have h := height_of_rational_positive_denominator (neg_pos.2 hy) hxy.neg_neg
    have he : (((-x : ℤ) : ℚ) / ((-y : ℤ) : ℚ)) = (x : ℚ) / (y : ℚ) := by
      push_cast; exact neg_div_neg_eq _ _
    rw [he] at h
    rw [h]
    push_cast
    rw [abs_neg, abs_neg]
  · exact height_of_rational_positive_denominator hy hxy

private lemma height_invariance_under_embedding_computable_height_bounds_2 (n : ℕ) (f : ℤ[X]) :
    root_count_with_degree_correction (AlgebraicClosure ℚ) n (f.map (algebraMap ℤ ℚ)) = root_count_with_degree_correction ℂ n f := by
  unfold root_count_with_degree_correction
  have total_coeff_degree : (f.map (algebraMap ℤ ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f
  have h_zero_locus_prop := (IsAlgClosed.splits ((f.map (algebraMap ℤ ℚ)).map
    (algebraMap ℚ (AlgebraicClosure ℚ)))).image_rootSet
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure ℚ))
  rw [total_coeff_degree, ← rootSet_map (T := ℚ) (R := ℂ) f, ← h_zero_locus_prop]
  congr 1
  exact (Set.ncard_image_of_injective _
    (RingHom.injective
      (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure ℚ)).toRingHom)).symm

private lemma height_bound_by_coefficients_computable_height_bounds_2 {n : ℕ} {f : ℤ[X]} (hf : f.natDegree ≤ n) {H : ℝ} (m : ℤ)
    (hH : ∀ i, |(f.coeff i : ℝ)| ≤ H) :
    poly_height (f.map (algebraMap ℤ ℚ)) ≤
      (n + 1) * Real.log (max (max H |(m : ℝ)|) 2) := by
  have total_coeff_degree : (f.map (algebraMap ℤ ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f
  have hL : 0 ≤ Real.log (max (max H |(m : ℝ)|) 2) :=
    Real.log_nonneg (by linarith [le_max_right (max H |(m : ℝ)|) 2])
  unfold poly_height
  rw [total_coeff_degree]
  calc ∑ i ∈ Finset.range (f.natDegree + 1), ht ((f.map (algebraMap ℤ ℚ)).coeff i)
      ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), Real.log (max (max H |(m : ℝ)|) 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [coeff_map, algebraMap_int_eq, eq_intCast, height_int_le_natAbs_mul_log2]
        refine Real.log_le_log (by positivity) (max_le ?_ ?_)
        · exact (hH i).trans ((le_max_left _ _).trans (le_max_left _ _))
        · exact le_max_of_le_right one_le_two
    _ = (f.natDegree + 1) * Real.log (max (max H |(m : ℝ)|) 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (n + 1) * Real.log (max (max H |(m : ℝ)|) 2) := by
        gcongr

private lemma height_bound_squarefree_product (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    sum_log_abs_norm_valuation_height_bounds_5 (support_finset (((∏ p ∈ S, p : ℕ) : ℤ) : ℚ)) ≤ 2 * ∑ p ∈ S, Real.log p := by
  refine (support_sum_le_two_height _).trans ?_
  have hP : (1 : ℝ) ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
    exact Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2
      (Finset.prod_ne_zero_iff.2 fun p hp => (hS p hp).ne_zero))
  rw [height_int_le_natAbs_mul_log2]
  push_cast at hP ⊢
  rw [abs_of_nonneg (by positivity), max_eq_left hP,
    Real.log_prod (fun p hp => by exact_mod_cast (hS p hp).ne_zero)]

private lemma bound_with_abs_c {n : ℕ} {c : ℝ} (hc : rat_approximation_height_bound_valuation_height_bounds_5 1 n 1 c) :
    hyperelliptic_height_bound_with_prime_factors n (4 + |c| * (n + 3)) := by
  unfold hyperelliptic_height_bound_with_prime_factors
  intro f hfd bounded_integral_power_and_root H S hS m u x y hH hm hu h_subset_7 hxy heq
  set L := Real.log (max (max H |(m : ℝ)|) 2) with hessian_def
  have hL2 : Real.log 2 ≤ L := Real.log_le_log two_pos (le_max_right _ _)
  have h_log_two_nonneg : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hsum : 0 ≤ ∑ p ∈ S, Real.log (p : ℝ) :=
    Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  have hc' : 0 ≤ 4 + |c| * (n + 3) := by positivity
  by_cases hy : y = 0
  · subst hy
    have hx : |x| = 1 := Int.isUnit_iff_abs_eq.1 (isCoprime_zero_right.1 hxy)
    have hx' : |(x : ℝ)| = 1 := by rw [← Int.cast_abs, hx, Int.cast_one]
    rw [hx', Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.log_one]
    exact mul_nonneg hc' (by linarith)
  · set P : ℕ := ∏ p ∈ S, p with h_p_def_3
    have hP0 : ((P : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast Finset.prod_ne_zero_iff.2 fun p hp => (hS p hp).ne_zero
    have total_coeff_degree : (f.map (algebraMap ℤ ℚ)).natDegree = f.natDegree :=
      natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f
    have hw : unit_outside_set (support_finset ((P : ℤ) : ℚ)) (u : ℚ) := by
      refine ⟨Int.cast_ne_zero.2 hu, fun v boolean_component_weight => ?_⟩
      rw [mem_support_iff_valuation_ne_one hP0, not_not, valuation_eq_one_iff_not_in_ideal_computable_height_bounds_2] at boolean_component_weight
      rw [valuation_eq_one_iff_not_in_ideal_computable_height_bounds_2]
      exact valuation_one_from_prime_factors v S hu h_subset_7 boolean_component_weight
    have group_convolution_form : eval_two_var_poly n (f.map (algebraMap ℤ ℚ)) (x : ℚ) (y : ℚ) = (m : ℚ) * (u : ℚ) := by
      have h := congrArg (Int.cast : ℤ → ℚ) heq
      unfold eval_two_var_poly at h ⊢
      push_cast at h
      simpa [coeff_map] using h
    have key := hc ℚ (finrank_self ℚ) (f.map (algebraMap ℤ ℚ)) (total_coeff_degree.le.trans hfd)
      (by rw [height_invariance_under_embedding_computable_height_bounds_2]; exact bounded_integral_power_and_root)
      (fun i => by rw [coeff_map, algebraMap_int_eq, eq_intCast]; exact isIntegral_algebraMap)
      (support_finset ((P : ℤ) : ℚ)) (m : ℚ) (u : ℚ) (x : ℚ) (y : ℚ) (Int.cast_ne_zero.2 hm) hw
      (Int.cast_ne_zero.2 hy) (fun v _ => valuation_bounded_by_one_valuation_height_bounds_5 v x)
      (fun v _ => valuation_bounded_by_one_valuation_height_bounds_5 v y) group_convolution_form
    rw [height_of_rational_nonzero_denominator hy hxy, Rat.numberField_discr, Int.cast_one, abs_one,
      Real.log_one, add_zero] at key
    have hA := height_bound_squarefree_product S hS
    have hB : ht (m : ℚ) ≤ L := by
      rw [height_int_le_natAbs_mul_log2]
      refine Real.log_le_log (by positivity) (max_le ?_ ?_)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact le_max_of_le_right one_le_two
    have hC := height_bound_by_coefficients_computable_height_bounds_2 hfd m hH
    have valuation_compat_3 : 0 ≤ poly_height (f.map (algebraMap ℤ ℚ)) :=
      Finset.sum_nonneg fun i _ => height_elem_nonneg _
    have c_le_x : c * (1 + poly_height (f.map (algebraMap ℤ ℚ))) ≤ |c| * ((n + 3) * L) := by
      calc c * (1 + poly_height (f.map (algebraMap ℤ ℚ)))
          ≤ |c| * (1 + poly_height (f.map (algebraMap ℤ ℚ))) :=
            mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
        _ ≤ |c| * ((n + 3) * L) := by
            gcongr; nlinarith
    have c_witness_2 : 0 ≤ |c| * (n + 3) * ∑ p ∈ S, Real.log (p : ℝ) := by positivity
    nlinarith

def four_plus_c_times_n_plus_three (c : ℕ → ℕ) (n : ℕ) : ℕ := 4 + c n * (n + 3)

theorem four_plus_c_times_n_plus_three_monotone {c c' : ℕ → ℕ} (h : ∀ n, c n ≤ c' n) (n : ℕ) :
    four_plus_c_times_n_plus_three c n ≤ four_plus_c_times_n_plus_three c' n := by
  unfold four_plus_c_times_n_plus_three
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (h n)) 4

theorem four_plus_c_times_n_plus_three_computable {c : ℕ → ℕ} (hc : Computable c) :
    Computable (four_plus_c_times_n_plus_three c) :=
  Primrec.nat_add.to_comp.comp (Computable.const 4)
    (Primrec.nat_mul.to_comp.comp hc
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 3)))

theorem four_plus_c_times_n_plus_three_satisfies_property {c : ℕ → ℕ} (hc : ∀ n, 3 ≤ n → rat_approximation_height_bound_valuation_height_bounds_5 1 n 1 (c n)) :
    uniform_hyperelliptic_height_bound_with_prime_factors_function (four_plus_c_times_n_plus_three c) := by
  intro n hn
  have hcast : ((four_plus_c_times_n_plus_three c n : ℕ) : ℝ) = 4 + |((c n : ℕ) : ℝ)| * (n + 3) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    unfold four_plus_c_times_n_plus_three
    push_cast
    ring
  rw [hcast]
  exact bound_with_abs_c (hc n hn)

end computable_height_bounds_2
