module
public import Proofs.localization_ratio_membership
public import Proofs.ring_integer_ideal_norm
public import Proofs.homogenize_localization_subalg

@[expose] public section

namespace bounded_height_framework.V.homogeneous_aeval_and_localization

open MvPolynomial diophantine_approximation_height_bounds NumberField Height

variable {k : ℕ}

theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {n e : ℕ} {G : MvPolynomial (Fin n) ℤ} (hG : G.IsHomogeneous e) (r : ℚ)
    (y : Fin n → ℚ) : aeval (r • y) G = r ^ e * aeval y G := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    rw [← Finsupp.degree_eq_sum]
    by_contra h
    exact (mem_support_iff.mp hd) (hG.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem aeval_int_to_rat_coercion {n : ℕ} (G : MvPolynomial (Fin n) ℤ) (a : Fin n → ℤ) :
    aeval (fun i => (a i : ℚ)) G = ((eval a G : ℤ) : ℚ) := by
  rw [aeval_def, show algebraMap ℤ ℚ = (Int.castRingHom ℚ).comp (RingHom.id ℤ) from RingHom.ext_int _ _]
  exact (eval₂_comp_left (Int.castRingHom ℚ) (RingHom.id ℤ) a G).symm

theorem nested_aeval_vanishing (p : MvPolynomial (Fin (k + 2)) ℚ) (hp : aeval (image_in_ring_of_int k) p = 0)
    (c : Fin k → ℚ) : aeval (fun i => aeval c (extended_variable_vector k i)) p = 0 := by
  have h2 : algebraMap (MvPolynomial (Fin k) ℚ) (mv_poly_fraction_ring_homogeneous_aeval_and_localization k) (aeval (extended_variable_vector k) p) = 0 := by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    exact hp
  have hp' : aeval (extended_variable_vector k) p = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (mv_poly_fraction_ring_homogeneous_aeval_and_localization k))).1 h2
  rw [← comp_aeval_apply, hp', map_zero]

theorem zero_sum_integer_ratio_property (a : Fin (k + 2) → ℤ) (ha0 : a 0 ≠ 0) (hsum : ∑ i, a i = 0) :
    bounded_height_framework.V.chart_data_matrix_quadratic_forms.homogeneous_vanishing (pair_construction_homogeneous_aeval_and_localization k) (fun i : Fin (k + 2) => (a i : ℚ) / a 0) := by
  intro e p _ hp
  have a_ne_zero_2 : (a 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  have hy : ∀ i, aeval (fun j : Fin k => (a j.castSucc.succ : ℚ) / a 0) (extended_variable_vector k i) =
      (a i : ℚ) / a 0 := by
    intro i
    induction i using Fin.cases with
    | zero => rw [extended_var_zero_is_one, map_one, div_self a_ne_zero_2]
    | succ j =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, extended_var_last_is_neg_sum]
        simp only [map_neg, map_add, map_one, map_sum, aeval_X]
        have hs : ((a 0 : ℤ) : ℚ) + ∑ j : Fin k, (a j.castSucc.succ : ℚ) + a (Fin.last (k + 1)) = 0 := by
          have h := hsum
          rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last] at h
          have h' := congrArg (fun z : ℤ => (z : ℚ)) h
          push_cast at h'
          linarith
        rw [← Finset.sum_div]
        field_simp
        linear_combination -hs
      | cast j => rw [extended_var_succ_is_X, aeval_X]
  have h := nested_aeval_vanishing p hp (fun j : Fin k => (a j.castSucc.succ : ℚ) / a 0)
  rw [funext hy] at h
  exact h

theorem coefficient_product_identity_homogeneous_aeval_and_localization (i : Fin (k + 2)) :
    normalized_ratio_homogeneous_aeval_and_localization i * ∏ j, image_in_ring_of_int k j = image_in_ring_of_int k i :=
  div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun j _ => image_extended_var_nonzero k j)

theorem algebra_hom_preserves_product_identity {A : Subalgebra ℚ (pair_construction_homogeneous_aeval_and_localization k).K}
    (hx : ∀ b, (pair_construction_homogeneous_aeval_and_localization k).x b ∈ A) (hf : ∀ i, normalized_ratio_homogeneous_aeval_and_localization i ∈ A) (φ : A →ₐ[ℚ] ℚ) (i : Fin (k + 2)) :
    φ ⟨normalized_ratio_homogeneous_aeval_and_localization i, hf i⟩ * ∏ j : Fin (k + 2), φ ⟨(pair_construction_homogeneous_aeval_and_localization k).x j, hx j⟩ =
      φ ⟨(pair_construction_homogeneous_aeval_and_localization k).x i, hx i⟩ := by
  rw [← map_prod, ← map_mul]
  congr 1
  apply Subtype.ext
  rw [Subalgebra.coe_mul, SubmonoidClass.coe_finset_prod]
  exact coefficient_product_identity_homogeneous_aeval_and_localization i

theorem homogeneous_nonvanishing_under_normalization {e : ℕ} {G : MvPolynomial (Fin (k + 2)) ℤ} (hG : G.IsHomogeneous e) (a : Fin (k + 2) → ℤ)
    (ha0 : a 0 ≠ 0) (w_analytic_at : eval a G ≠ 0) : aeval (fun i => (a i : ℚ) / a 0) G ≠ 0 := by
  have a_ne_zero_2 : ((a 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  have hy : (fun i => (a i : ℚ) / a 0) = (a 0 : ℚ)⁻¹ • fun i => (a i : ℚ) :=
    funext fun i => by simp [div_eq_inv_mul]
  rw [hy, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hG, aeval_int_to_rat_coercion]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero a_ne_zero_2)) (Int.cast_ne_zero.2 w_analytic_at)

theorem sum_of_vars_vanishes_at_point :
    aeval (image_in_ring_of_int k) (∑ i, X i : MvPolynomial (Fin (k + 2)) ℤ) = 0 := by
  simp only [map_sum, aeval_X]
  exact image_extended_var_sum_zero k

theorem radical_lower_bound (m : ℕ) : 1 ≤ radical_diophantine_approximation_height_bounds m :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem main_implication_homogeneous_aeval_and_localization (h_cone_admissibility : bounded_height_framework.V.chart_data_matrix_quadratic_forms.points_condition)
    (hV : uniform_linear_growth_bound) : diophantine_approximation_bound_diophantine_approximation_height_bounds := by
  intro n hn ε hε
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have one_plus_eps_pos : 0 < 1 + ε := by linarith
  have hε' : 0 < ε / (1 + ε) := div_pos hε one_plus_eps_pos
  obtain ⟨U, C, hU⟩ := hV (pair_construction_homogeneous_aeval_and_localization k) 1 0 (k + 2) (fun i => normalized_ratio_homogeneous_aeval_and_localization i)
    (fun i => normalized_ratio_in i) 1 (ε / (1 + ε)) hε'
  obtain ⟨e, G, h_extra_prop_2, scaled_denominator_result, h_extra_result⟩ := h_cone_admissibility (pair_construction_homogeneous_aeval_and_localization k) U.A U.good_poly_x_in_set U.fg
  refine ⟨G, e, Real.exp ((1 + ε) * C), h_extra_prop_2, ?_, ?_⟩
  · rintro ⟨H, hH⟩
    apply scaled_denominator_result
    have h0 : aeval (image_in_ring_of_int k) G = 0 := by
      rw [hH, map_mul, sum_of_vars_vanishes_at_point, zero_mul]
    exact h0
  intro a hsum hgcd ha w_analytic_at i
  have ha0 : ((a 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (ha 0)
  set y : Fin (k + 2) → ℚ := fun i => (a i : ℚ) / a 0 with hy
  have hy' : y = (a 0 : ℚ)⁻¹ • fun i => (a i : ℚ) := funext fun i => by simp [hy, div_eq_inv_mul]
  have hy0 : y 0 = 1 := div_self ha0
  have y_ne_zero_2 : ∀ i, y i ≠ 0 := fun i => div_ne_zero (Int.cast_ne_zero.2 (ha i)) ha0
  have h_g_exists_2 := homogeneous_nonvanishing_under_normalization h_extra_prop_2 a (ha 0) w_analytic_at
  obtain ⟨φ, hφ⟩ := h_extra_result ℚ y hy0 (zero_sum_integer_ratio_property a (ha 0) hsum) h_g_exists_2
  have h := hU ℚ (Module.finrank_self ℚ) φ
  have hxφ : (fun i => φ ⟨(pair_construction_homogeneous_aeval_and_localization k).x i, U.good_poly_x_in_set i⟩) = y := funext fun i => hφ i
  have hfφ : (fun i => φ ⟨normalized_ratio_homogeneous_aeval_and_localization i, U.curve_coeff_in_ring i⟩) = (∏ j, y j)⁻¹ • y := by
    funext i
    have hm := algebra_hom_preserves_product_identity U.good_poly_x_in_set U.curve_coeff_in_ring φ i
    have h_prod_eq : ∏ j : Fin (k + 2), φ ⟨(pair_construction_homogeneous_aeval_and_localization k).x j, U.good_poly_x_in_set j⟩ = ∏ j, y j :=
      Finset.prod_congr rfl fun j _ => hφ j
    have hm' : φ ⟨normalized_ratio_homogeneous_aeval_and_localization i, U.curve_coeff_in_ring i⟩ * ∏ j, y j = y i := by
      rw [← h_prod_eq, ← hφ i]
      exact hm
    have H_product_rule : ∏ j, y j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => y_ne_zero_2 j
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, eq_div_iff H_product_rule]
    exact hm'
  rw [hxφ] at h
  change logHeight (fun i => φ ⟨normalized_ratio_homogeneous_aeval_and_localization i, U.curve_coeff_in_ring i⟩) / ((1 : ℕ) : ℝ) ≤ _ at h
  rw [hfφ] at h
  have H_product_rule : ∏ j, y j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => y_ne_zero_2 j
  have hhf : logHeight ((∏ j, y j)⁻¹ • y) = logHeight y := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (inv_ne_zero H_product_rule)]
  have hhy : logHeight y = Real.log ((⨆ j, |a j| : ℤ) : ℝ) := by
    rw [hy', logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (inv_ne_zero ha0)]
    exact Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd
  have hdisc : Real.log |((discr ℚ : ℤ) : ℝ)| = 0 := by rw [discr_rat]; simp
  rw [hhf, hdisc] at h
  simp only [Nat.cast_one, div_one, one_mul, Nat.cast_zero, zero_add, add_zero, mul_one] at h
  set M : ℝ := ((⨆ j, |a j| : ℤ) : ℝ) with hM
  set R : ℝ := (radical_diophantine_approximation_height_bounds (∏ j, a j).natAbs : ℝ) with hR
  have hT : (pair_construction_homogeneous_aeval_and_localization k).height_from_valuations (F := ℚ) y ≤ Real.log R := log_bound_for_nonzero_integer_tuples a ha
  have r_nonneg : 0 < R := by rw [hR]; exact_mod_cast radical_lower_bound _
  have hai : |(a i : ℝ)| ≤ M := by
    rw [hM, ← Int.cast_abs]
    exact_mod_cast le_ciSup (Set.finite_range fun j => |a j|).bddAbove i
  have hM1 : 1 ≤ M := by
    have h0 : |(a 0 : ℝ)| ≤ M := by
      rw [hM, ← Int.cast_abs]
      exact_mod_cast le_ciSup (Set.finite_range fun j => |a j|).bddAbove 0
    have : (1 : ℝ) ≤ |(a 0 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (ha 0)
    linarith
  have hL : Real.log M ≤ Real.log R + ε / (1 + ε) * Real.log M + C := by
    rw [hhy, show logHeight (ι := Fin ((pair_construction_homogeneous_aeval_and_localization k).M + 1)) y = Real.log M from hhy] at h
    calc Real.log M ≤ (pair_construction_homogeneous_aeval_and_localization k).height_from_valuations (F := ℚ) y + ε / (1 + ε) * Real.log M + C := h
      _ ≤ Real.log R + ε / (1 + ε) * Real.log M + C := by linarith
  have hL' : Real.log M ≤ (1 + ε) * Real.log R + (1 + ε) * C := by
    have hmul := mul_le_mul_of_nonneg_left hL one_plus_eps_pos.le
    have hee : (1 + ε) * (ε / (1 + ε)) = ε := by field_simp
    have exp_nilpotent_intertiner : (1 + ε) * (Real.log R + ε / (1 + ε) * Real.log M + C) =
        (1 + ε) * Real.log R + ε * Real.log M + (1 + ε) * C := by
      rw [mul_add, mul_add, ← mul_assoc, hee]
    linarith
  calc |(a i : ℝ)| ≤ M := hai
    _ = Real.exp (Real.log M) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp ((1 + ε) * C + Real.log R * (1 + ε)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp ((1 + ε) * C) * R ^ (1 + ε) := by rw [Real.exp_add, Real.rpow_def_of_pos r_nonneg]

end bounded_height_framework.V.homogeneous_aeval_and_localization

namespace diophantine_approximation_height_bounds

theorem uniform_growth_implies_diophantine_bound : uniform_linear_growth_bound → diophantine_approximation_bound_diophantine_approximation_height_bounds :=
  bounded_height_framework.V.homogeneous_aeval_and_localization.main_implication_homogeneous_aeval_and_localization bounded_height_framework.V.chart_data_matrix_quadratic_forms.points_condition_holds

end diophantine_approximation_height_bounds
