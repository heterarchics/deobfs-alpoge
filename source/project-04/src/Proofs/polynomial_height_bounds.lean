import Mathlib
import Proofs.ten_var_poly_valuation
import Proofs.iterated_derivative_eval
import Proofs.coeff_nat_abs_sum_bounds
import Proofs.polynomial_degree_bounds_3
import Proofs.polynomial_valuation_bounds
import Proofs.homogeneous_substitution_inverse
import Proofs.doubly_exponential_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X.polynomial_height_bounds

open MvPolynomial NumberField IsDedekindDomain elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E

noncomputable section

theorem auxiliary_function_bound_by_delta_pow_15 (δ : ℕ) (hδ : 1024 ≤ δ) : height_bound_definition δ + 1 ≤ δ ^ 15 := by
  have h1 : 11 ^ 10 ≤ δ ^ 4 := (show 11 ^ 10 ≤ 1024 ^ 4 by norm_num).trans (Nat.pow_le_pow_left hδ 4)
  have : height_bound_definition δ ≤ δ ^ 14 := by
    unfold height_bound_definition sq_2
    calc 11 ^ 10 * δ ^ 10 ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ h1
      _ = δ ^ 14 := by rw [← pow_add]
  have h3 : 1 ≤ δ ^ 14 := Nat.one_le_pow _ _ (by omega)
  calc height_bound_definition δ + 1 ≤ δ ^ 14 + δ ^ 14 := by omega
    _ ≤ δ ^ 15 := sum_of_powers_bound (by omega) (by      norm_num) (by norm_num)

theorem polynomial_height_bound_polynomial_height_bounds_7 (δ : ℕ) (hδ : 1024 ≤ δ) (N : Polynomial ten_var_poly) (h_det_nonzero : N.natDegree ≤ height_bound_definition δ)
    (h_norm_bound_15 : ∀ i, mv_polynomial_l1_norm_height_bounds_and_derivations (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) :
    tower_bound_product N ≤ 2 ^ δ ^ 314 := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  rw [polynomial_valuation_eq_finset_sum N _ Polynomial.supp_subset_range_natDegree_succ]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h_norm_bound_15 i).trans ?_
  rw [Finset.card_range, smul_eq_mul]
  have hB : 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) ≤ 2 ^ δ ^ 313 := by
    have : δ ^ 14 + 2 ≤ δ ^ 15 := by
      have : 2 ≤ δ ^ 14 := h2.trans (Nat.le_self_pow (by norm_num) δ)
      exact (Nat.add_le_add_left this _).trans (sum_of_powers_bound h2 (by norm_num) (by norm_num))
    exact product_of_exponentials_bound h2 le_rfl (power_of_doubly_exponential_bound h1 (power_le_doubly_exponential this) le_rfl le_rfl) (by norm_num) (by norm_num)
  exact product_of_exponentials_bound h2 (power_le_doubly_exponential ((Nat.succ_le_succ h_det_nonzero).trans (auxiliary_function_bound_by_delta_pow_15 δ hδ))) hB (by norm_num) (by norm_num)

theorem sum_bound_delta_pow_674 (δ T' : ℕ) (hδ : 1024 ≤ δ) (hT' : T' ≤ δ ^ 673) : T' + delta_pow_28 δ ≤ δ ^ 674 :=
  (Nat.add_le_add_right hT' _).trans (sum_of_powers_bound (by omega) (by norm_num) (by norm_num))

theorem composite_height_bound (δ T' c : ℕ) (hδ : 1024 ≤ δ) (hT' : T' ≤ δ ^ 673) (hc : c ≤ 3 * δ ^ 24)
    (lam : Fin 10 → ten_var_poly) (l1_norm_bound_2 : ∀ i, mv_polynomial_l1_norm_height_bounds_and_derivations (lam i) ≤ 2 ^ (δ ^ 2)) (N partial_derivative_product : Polynomial ten_var_poly) (α β' : ten_var_poly)
    (h_det_nonzero : N.natDegree ≤ height_bound_definition δ)
    (h_norm_bound_15 : ∀ i, mv_polynomial_l1_norm_height_bounds_and_derivations (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14))
    (hk : partial_derivative_product.natDegree ≤ δ ^ 43)
    (h_find_spec_3 : ∑ n ∈ Finset.range (partial_derivative_product.natDegree + 1), mv_polynomial_l1_norm_height_bounds_and_derivations (partial_derivative_product.coeff n) ≤ 2 ^ (δ ^ 892))
    (alpha_n_bound : mv_polynomial_l1_norm_height_bounds_and_derivations α ≤ 2 ^ (δ ^ 1530)) (beta_prime_bound : mv_polynomial_l1_norm_height_bounds_and_derivations β' ≤ 2 ^ (δ ^ 1530)) :
    tower_bound_product (auxiliary_polynomial_construction_valuation_height_main lam (delta_pow_28 δ) T' c N partial_derivative_product α β') ≤ 2 ^ δ ^ 1533 := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  set T := T' + delta_pow_28 δ with ht_def
  have hT := sum_bound_delta_pow_674 δ T' hδ hT'
  have analytic_approx : 1 ≤ T := by
    have : 1 ≤ delta_pow_28 δ := Nat.one_le_pow _ _ (by omega)
    omega
  have h_pow_succ_2 : δ * δ ^ 674 = δ ^ 675 := by rw [← pow_succ']
  have hM : 1 ≤ 2 ^ (δ ^ 2) := Nat.one_le_two_pow
  set P := tower_bound_product (interpolation_polynomial_valuation_height_main (delta_pow_28 δ) T c) * (2 ^ (δ ^ 2)) ^ (2 * T) + 1 with hP
  have norm_map_le_x := (norm_map_bind_mul_X_le lam _ hM l1_norm_bound_2 (delta_pow_28 δ) T c).trans (Nat.le_succ _)
  refine (constructed_poly_norm_bound_polynomial_height_bounds_7 lam (delta_pow_28 δ) T' c N partial_derivative_product α β' P (by omega) norm_map_le_x).trans ?_
  have h_support_finite_5 : T.factorial ≤ 2 ^ δ ^ 1348 := factorial_doubly_exponential_bound h1 hT
  have hμf : (delta_pow_28 δ).factorial ≤ 2 ^ δ ^ 56 := factorial_doubly_exponential_bound h1 (le_of_eq rfl)
  have hc3 : (c + 1) ^ 3 ≤ 2 ^ δ ^ 26 := by
    have : c + 1 ≤ δ ^ 25 := by
      have : 3 * δ ^ 24 + 1 ≤ δ * δ ^ 24 := by
        have := Nat.one_le_pow 24 δ (by omega); nlinarith
      have e : δ ^ 25 = δ * δ ^ 24 := by rw [← pow_succ']
      omega
    exact power_of_doubly_exponential_bound h1 (power_le_doubly_exponential this) (show 3 ≤ δ ^ 1 by rw [pow_one]; omega) le_rfl
  have lam_ge_hundred : (100 * T) ^ T ≤ 2 ^ δ ^ 1349 := by
    have : 100 * T ≤ δ ^ 675 := by rw [← h_pow_succ_2]; exact Nat.mul_le_mul (by omega) hT
    exact power_of_doubly_exponential_bound h1 (power_le_doubly_exponential this) hT (by norm_num)
  have h_bound_33 : 3 * T + 1 ≤ 2 ^ δ ^ 675 := by
    refine power_le_doubly_exponential ?_
    rw [← h_pow_succ_2]; nlinarith
  have m_le_m_sq : (2 ^ (δ ^ 2)) ^ (2 * T) ≤ 2 ^ δ ^ 677 := by
    have : 2 * T ≤ δ ^ 675 := by rw [← h_pow_succ_2]; exact Nat.mul_le_mul (by omega) hT
    exact power_of_doubly_exponential_bound h1 (le_refl _) this (by norm_num)
  have hb1 : (c + 1) ^ 3 * (delta_pow_28 δ).factorial ≤ 2 ^ δ ^ 57 := product_of_exponentials_bound h2 hc3 hμf (by norm_num) (by norm_num)
  have hb2 : (c + 1) ^ 3 * (delta_pow_28 δ).factorial * T.factorial ≤ 2 ^ δ ^ 1349 :=
    product_of_exponentials_bound h2 hb1 h_support_finite_5 (by norm_num) (by norm_num)
  have h_growth_bound_18 : (c + 1) ^ 3 * (delta_pow_28 δ).factorial * T.factorial * (100 * T) ^ T ≤ 2 ^ δ ^ 1350 :=
    product_of_exponentials_bound h2 hb2 lam_ge_hundred (by norm_num) (by norm_num)
  have hb : tower_bound_product (interpolation_polynomial_valuation_height_main (delta_pow_28 δ) T c) ≤ 2 ^ δ ^ 1351 := (norm_f_upper_bound _ _ _).trans
    (product_of_exponentials_bound h2 h_bound_33 h_growth_bound_18 (by norm_num) (by norm_num))
  have hPb : P ≤ 2 ^ δ ^ 1353 :=
    sum_of_doubly_exponentials_bound h2 (product_of_exponentials_bound (e := 1352) h2 hb m_le_m_sq (by norm_num) (by norm_num)) (show 1 ≤ 2 ^ δ ^ 0 by simp) (by norm_num) (by norm_num)
  have h_degree_bound_14 : P ^ partial_derivative_product.natDegree ≤ 2 ^ δ ^ 1396 := power_of_doubly_exponential_bound h1 hPb hk (by norm_num)
  have factorial_degree_bound : T.factorial ^ partial_derivative_product.natDegree ≤ 2 ^ δ ^ 1391 := power_of_doubly_exponential_bound h1 h_support_finite_5 hk (by norm_num)
  have hN := polynomial_height_bound_polynomial_height_bounds_7 δ hδ N h_det_nonzero h_norm_bound_15
  have f1 : T.factorial ^ partial_derivative_product.natDegree * mv_polynomial_l1_norm_height_bounds_and_derivations α ≤ 2 ^ δ ^ 1531 := product_of_exponentials_bound h2 factorial_degree_bound alpha_n_bound (by norm_num) (by norm_num)
  have f2 : T.factorial ^ partial_derivative_product.natDegree * mv_polynomial_l1_norm_height_bounds_and_derivations α * tower_bound_product N ≤ 2 ^ δ ^ 1532 :=
    product_of_exponentials_bound h2 f1 hN (by norm_num) (by norm_num)
  have g1 : (∑ n ∈ Finset.range (partial_derivative_product.natDegree + 1), mv_polynomial_l1_norm_height_bounds_and_derivations (partial_derivative_product.coeff n)) * T.factorial ^ partial_derivative_product.natDegree ≤
      2 ^ δ ^ 1392 := product_of_exponentials_bound h2 h_find_spec_3 factorial_degree_bound (by norm_num) (by norm_num)
  have g2 : (∑ n ∈ Finset.range (partial_derivative_product.natDegree + 1), mv_polynomial_l1_norm_height_bounds_and_derivations (partial_derivative_product.coeff n)) * T.factorial ^ partial_derivative_product.natDegree *
      P ^ partial_derivative_product.natDegree ≤ 2 ^ δ ^ 1397 := product_of_exponentials_bound h2 g1 h_degree_bound_14 (by norm_num) (by norm_num)
  have eta2_over_eta3_cubed := product_of_exponentials_bound h2 beta_prime_bound g2 (show 1530 < 1531 by norm_num) (by norm_num)
  exact sum_of_doubly_exponentials_bound h2 f2 eta2_over_eta3_cubed (by norm_num) (by norm_num)

theorem algebraic_element_height_bound_via_relations {F : Type*} [Field F] [NumberField F] (p : HeightOneSpectrum (𝓞 F))
    (coeff_sequence : Fin 10 → F) (h_adic_bound_2 : ∀ i, Core.adic_abv_on_spectrum p (coeff_sequence i) ≤ 1) (t : F) (ht : Core.adic_abv_on_spectrum p t ≤ 1) (T' : ℕ)
    (sc_ext_class : ten_var_poly) (Rel A : Fin 10 → Polynomial ten_var_poly) (s : Finset (Fin 10))
    (hcong : ∀ i < T', (Polynomial.C sc_ext_class - ∑ j ∈ s, A j * Rel j).coeff i = 0)
    (hrel : ∀ j ∈ s, Core.adic_abv_on_spectrum p (((Rel j).map (ev coeff_sequence)).eval t) ≤ Core.adic_abv_on_spectrum p t ^ T') :
    Core.adic_abv_on_spectrum p (aeval coeff_sequence sc_ext_class) ≤ Core.adic_abv_on_spectrum p t ^ T' := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_pow_dvd_iff.2 hcong
  have h := congrArg (fun P => (P.map (ev coeff_sequence)).eval t) hQ
  simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
  have e : aeval coeff_sequence sc_ext_class = ∑ j ∈ s, ((A j).map (ev coeff_sequence)).eval t * ((Rel j).map (ev coeff_sequence)).eval t +
      t ^ T' * (Q.map (ev coeff_sequence)).eval t := by
    rw [← h]; simp [ev]
  have hpos : 0 ≤ Core.adic_abv_on_spectrum p t ^ T' := pow_nonneg (AbsoluteValue.nonneg _ _) _
  rw [e]
  refine (NumberField.HeightOneSpectrum.adicAbv_add_le_max F p _ _).trans (max_le ?_ ?_)
  · refine adic_abs_finite_sum_bound p _ _ _ hpos fun j hj => ?_
    rw [core_map_mul]
    have ha : Core.adic_abv_on_spectrum p (((A j).map (ev coeff_sequence)).eval t) ≤ 1 := by
      rw [Polynomial.eval_map]; exact core_map_eval2_le_one p coeff_sequence h_adic_bound_2 _ t ht
    calc _ ≤ 1 * Core.adic_abv_on_spectrum p t ^ T' := mul_le_mul ha (hrel j hj) (AbsoluteValue.nonneg _ _) zero_le_one
      _ = _ := one_mul _
  · show Core.adic_abv_on_spectrum p _ ≤ _
    rw [core_map_mul, core_map_pow]
    have hq : Core.adic_abv_on_spectrum p ((Q.map (ev coeff_sequence)).eval t) ≤ 1 := by
      rw [Polynomial.eval_map]; exact core_map_eval2_le_one p coeff_sequence h_adic_bound_2 _ t ht
    calc _ ≤ Core.adic_abv_on_spectrum p t ^ T' * 1 := mul_le_mul_of_nonneg_left hq hpos
      _ = _ := mul_one _

def embed_fin_z_into_fin_ten (z D1 : ℕ) (ι : Fin z → Fin D1) : Fin 10 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => if h : k.val < z then (ι ⟨k.val, h⟩).val else 0

theorem embed_fin_z_into_fin_ten_eval (z D1 : ℕ) (ι : Fin z → Fin D1) (k : Fin 10) :
    embed_fin_z_into_fin_ten z D1 ι k = if h : k.val < z then (ι ⟨k.val, h⟩).val else 0 := by
  simp [embed_fin_z_into_fin_ten]

theorem embed_fin_z_into_fin_ten_injective (z D1 : ℕ) (hz : z ≤ 10) : Function.Injective (embed_fin_z_into_fin_ten z D1) := by
  intro a b h
  funext k
  have := DFunLike.congr_fun h ⟨k.val, by omega⟩
  simp only [embed_fin_z_into_fin_ten_eval, k.isLt, dif_pos] at this
  exact Fin.ext this

theorem embed_fin_z_into_fin_ten_bounded (z D1 : ℕ) (ι : Fin z → Fin D1) (k : Fin 10) : embed_fin_z_into_fin_ten z D1 ι k ≤ D1 := by
  rw [embed_fin_z_into_fin_ten_eval]; split_ifs <;> omega

theorem monomial_total_degree_bound_polynomial_height_bounds_7 (z D1 : ℕ) (ι : Fin z → Fin D1) : (monomial (embed_fin_z_into_fin_ten z D1 ι) (1 : ℤ)).totalDegree ≤ 10 * D1 := by
  rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc _ ≤ ∑ _k : Fin 10, D1 := Finset.sum_le_sum fun k _ => embed_fin_z_into_fin_ten_bounded z D1 ι k
    _ = 10 * D1 := by simp

theorem monomial_vars_subset (z D1 : ℕ) (ι : Fin z → Fin D1) : (monomial (embed_fin_z_into_fin_ten z D1 ι) (1 : ℤ)).vars ⊆ fin_lt_prefix_10 z := by
  rw [vars_monomial one_ne_zero]
  intro k hk
  rw [Finsupp.mem_support_iff, embed_fin_z_into_fin_ten_eval] at hk
  simp only [fin_lt_prefix_10, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra h; exact hk (dif_neg h)

theorem monomial_coefficient_height_bound (e : Fin 10 →₀ ℕ) : mv_polynomial_l1_norm_height_bounds_and_derivations (monomial e (1 : ℤ)) ≤ 1 := by
  classical
  rw [mv_polynomial_l1_norm_height_bounds_and_derivations, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  rfl

theorem linear_combination_coefficient_extraction (z D1 : ℕ) (hz : z ≤ 10) (v : (Fin z → Fin D1) → ℤ) (h_coeff_8 : Fin z → Fin D1) :
    (∑ ι, v ι • monomial (embed_fin_z_into_fin_ten z D1 ι) (1 : ℤ)).coeff (embed_fin_z_into_fin_ten z D1 h_coeff_8) = v h_coeff_8 := by
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul]
  rw [Finset.sum_eq_single h_coeff_8 (fun b _ hb => by rw [if_neg ((embed_fin_z_into_fin_ten_injective z D1 hz).ne hb), mul_zero])
    (by simp)]
  simp

theorem linear_combination_vars_subset (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) :
    (∑ ι, v ι • monomial (embed_fin_z_into_fin_ten z D1 ι) (1 : ℤ)).vars ⊆ fin_lt_prefix_10 z := by
  classical
  refine (vars_sum_subset _ _).trans (Finset.biUnion_subset.2 fun ι _ => ?_)
  rw [smul_eq_C_mul]
  refine (vars_mul _ _).trans (Finset.union_subset (by rw [vars_C]; exact Finset.empty_subset _) (monomial_vars_subset z D1 ι))

theorem linear_combination_total_degree_bound (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) :
    (∑ ι, v ι • monomial (embed_fin_z_into_fin_ten z D1 ι) (1 : ℤ)).totalDegree ≤ 10 * D1 :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ =>
    (totalDegree_smul_le _ _).trans (monomial_total_degree_bound_polynomial_height_bounds_7 z D1 ι))

theorem sum_monomial_natAbs_bound (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) (B : ℕ) (fatou_component : ∀ ι, (v ι).natAbs ≤ B) :
    mv_polynomial_l1_norm_height_bounds_and_derivations (∑ ι, v ι • monomial (embed_fin_z_into_fin_ten z D1 ι) (1 : ℤ)) ≤ D1 ^ z * B := by
  refine ((sum_bound_coeff_and_degree_height_bounds_and_derivations_3 _ _ _ _).1).trans ?_
  calc _ ≤ ∑ _ι : Fin z → Fin D1, B := Finset.sum_le_sum fun ι _ => by
        rw [smul_eq_C_mul]
        refine (valuation_mul_le_polynomial_height_bounds_7 _ _).trans ?_
        calc _ ≤ (v ι).natAbs * 1 := Nat.mul_le_mul (norm_C_le_nat_abs _) (monomial_coefficient_height_bound _)
          _ ≤ B := by rw [mul_one]; exact fatou_component ι
    _ = D1 ^ z * B := by simp

theorem vars_subset_pair (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (minus_endomorphism j c i).vars ⊆ {i, j} := by
  classical
  unfold minus_endomorphism
  split_ifs
  · refine (vars_sub_subset _).trans (Finset.union_subset ?_ ?_)
    · rw [vars_X]; simp
    · refine (vars_mul _ _).trans (Finset.union_subset (by rw [vars_C]; exact Finset.empty_subset _) ?_)
      rw [vars_X]; simp
  · rw [vars_X]; simp

end
end elliptic_torsion_conjecture.X.polynomial_height_bounds
