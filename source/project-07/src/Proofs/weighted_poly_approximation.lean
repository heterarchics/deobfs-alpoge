module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial Filter Topology

namespace weighted_aeval_expansion

theorem mv_aeval_expansion (g : lie_adjoint_and_bilinear_forms) (u v : ℝ) :
    aeval ![u, v] g = ∑ m ∈ g.support, (g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1) := by
  rw [aeval_def, eval₂_eq']
  simp [Fin.prod_univ_two]

theorem weighted_aeval_expansion_2 (g : lie_adjoint_and_bilinear_forms) (lam ν : ℚ) (x : ℝ) :
    Polynomial.aeval x (of_option g lam ν) =
      ∑ m ∈ g.support.filter (fun m => wt lam m = ν), (g.coeff m : ℝ) * x ^ m 0 := by
  simp [of_option, map_sum, Polynomial.aeval_monomial]

theorem wt_formula (lam : ℚ) (m : Fin 2 →₀ ℕ) : ((wt lam m : ℚ) : ℝ) = (lam : ℝ) * m 0 + m 1 := by
  simp only [wt]; push_cast; ring

theorem power_weight_identity {v : ℝ} (boolean_component_weight : 0 < v) (lam : ℚ) (m : Fin 2 →₀ ℕ) :
    (v ^ (lam : ℝ)) ^ m 0 * v ^ m 1 = v ^ ((wt lam m : ℚ) : ℝ) := by
  rw [wt_formula, Real.rpow_add boolean_component_weight, Real.rpow_mul_natCast boolean_component_weight.le, Real.rpow_natCast]

theorem weighted_power_simplification {v : ℝ} (boolean_component_weight : 0 < v) (u : ℝ) {lam ν : ℚ} {m : Fin 2 →₀ ℕ} (h : wt lam m = ν) :
    v ^ (ν : ℝ) * (u / v ^ (lam : ℝ)) ^ m 0 = u ^ m 0 * v ^ m 1 := by
  have hp : 0 < (v ^ (lam : ℝ)) ^ m 0 := pow_pos (Real.rpow_pos_of_pos boolean_component_weight _) _
  rw [← h, ← power_weight_identity boolean_component_weight, div_pow]
  field_simp

theorem weighted_bound_weighted_aeval_expansion {u v A : ℝ} (boolean_component_weight : 0 < v) {lam : ℚ} (hu : |u| ≤ A * v ^ (lam : ℝ))
    (m : Fin 2 →₀ ℕ) :
    |u ^ m 0 * v ^ m 1| ≤ |A| ^ m 0 * v ^ ((wt lam m : ℚ) : ℝ) := by
  have hl : 0 < v ^ (lam : ℝ) := Real.rpow_pos_of_pos boolean_component_weight _
  have hA : 0 ≤ A := by
    by_contra hA
    have : A * v ^ (lam : ℝ) < 0 := mul_neg_of_neg_of_pos (not_le.1 hA) hl
    linarith [abs_nonneg u]
  rw [← power_weight_identity boolean_component_weight, abs_mul, abs_pow, abs_pow, abs_of_pos boolean_component_weight, abs_of_nonneg hA, ← mul_assoc,
    ← mul_pow]
  gcongr

theorem tail_eventually_small (g : lie_adjoint_and_bilinear_forms) (lam ν : ℚ) (A ε : ℝ) (hε : 0 < ε)
    (hwt : ∀ m ∈ g.support, wt lam m ≤ ν) :
    ∀ᶠ v : ℝ in atTop, ∀ m ∈ g.support.filter (fun m => wt lam m ≠ ν),
      (|(g.coeff m : ℝ)| * |A| ^ m 0 + 1) * v ^ (((wt lam m : ℚ) : ℝ) - ν) ≤ ε := by
  refine (eventually_all_finset _).2 fun m hm => ?_
  have hlt : wt lam m < ν :=
    lt_of_le_of_ne (hwt m (Finset.mem_filter.1 hm).1) (Finset.mem_filter.1 hm).2
  have hd : 0 < (ν : ℝ) - ((wt lam m : ℚ) : ℝ) := by
    rw [sub_pos]; exact_mod_cast hlt
  have ht := (tendsto_rpow_neg_atTop hd).const_mul (|(g.coeff m : ℝ)| * |A| ^ m 0 + 1)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (Iic_mem_nhds hε)] with v boolean_component_weight
  simpa [neg_sub] using boolean_component_weight

end weighted_aeval_expansion

open weighted_aeval_expansion in
theorem main_approximation_result_hilbert_irreducibility_main : approximation_statement_hilbert_irreducibility_main := by
  classical
  intro g lam ν A η hwt hη
  set L := g.support.filter (fun m => wt lam m ≠ ν) with hL
  set ε : ℝ := η / (L.card + 1) with set_eps
  have hε : 0 < ε := by positivity
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.1 (tail_eventually_small g lam ν A ε hε hwt)
  refine ⟨max c₀ 1, le_max_right _ _, fun u v hu boolean_component_weight => ?_⟩
  have hv1 : 1 < v := lt_of_le_of_lt (le_max_right _ _) boolean_component_weight
  have cons_le_sum_pairs : 0 < v := by linarith
  have h_j_bound_2 := hc₀ v (le_trans (le_max_left _ _) boolean_component_weight.le)
  have hdiff : aeval ![u, v] g - v ^ (ν : ℝ) * Polynomial.aeval (u / v ^ (lam : ℝ)) (of_option g lam ν) =
      ∑ m ∈ L, (g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1) := by
    rw [mv_aeval_expansion, weighted_aeval_expansion_2,
      ← Finset.sum_filter_add_sum_filter_not g.support (fun m => wt lam m = ν), Finset.mul_sum]
    have htop : ∑ m ∈ g.support.filter (fun m => wt lam m = ν),
          v ^ (ν : ℝ) * ((g.coeff m : ℝ) * (u / v ^ (lam : ℝ)) ^ m 0)
        = ∑ m ∈ g.support.filter (fun m => wt lam m = ν),
          (g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← weighted_power_simplification cons_le_sum_pairs u (Finset.mem_filter.1 hm).2]
      ring
    rw [htop]
    ring
  rw [hdiff]
  have log_height_bound_2 : ∀ m ∈ L, |(g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1)| ≤ ε * v ^ (ν : ℝ) := by
    intro m hm
    have hb := h_j_bound_2 m hm
    have hsplit : v ^ ((wt lam m : ℚ) : ℝ) = v ^ (((wt lam m : ℚ) : ℝ) - ν) * v ^ (ν : ℝ) := by
      rw [← Real.rpow_add cons_le_sum_pairs]; ring_nf
    have hpos : 0 ≤ v ^ (((wt lam m : ℚ) : ℝ) - ν) := (Real.rpow_pos_of_pos cons_le_sum_pairs _).le
    have rpow_nonneg_2 : 0 ≤ v ^ (ν : ℝ) := (Real.rpow_pos_of_pos cons_le_sum_pairs _).le
    calc |(g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1)|
        = |(g.coeff m : ℝ)| * |u ^ m 0 * v ^ m 1| := abs_mul _ _
      _ ≤ |(g.coeff m : ℝ)| * (|A| ^ m 0 * v ^ ((wt lam m : ℚ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (weighted_bound_weighted_aeval_expansion cons_le_sum_pairs hu m) (abs_nonneg _)
      _ ≤ (|(g.coeff m : ℝ)| * |A| ^ m 0 + 1) * v ^ (((wt lam m : ℚ) : ℝ) - ν) * v ^ (ν : ℝ) := by
          rw [hsplit]; nlinarith [mul_nonneg hpos rpow_nonneg_2]
      _ ≤ ε * v ^ (ν : ℝ) := mul_le_mul_of_nonneg_right hb rpow_nonneg_2
  calc |∑ m ∈ L, (g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1)|
      ≤ ∑ m ∈ L, |(g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ L, ε * v ^ (ν : ℝ) := Finset.sum_le_sum log_height_bound_2
    _ = L.card * ε * v ^ (ν : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ η * v ^ (ν : ℝ) := by
        have rpow_nonneg_2 : 0 ≤ v ^ (ν : ℝ) := (Real.rpow_pos_of_pos cons_le_sum_pairs _).le
        have hc : (L.card : ℝ) * ε ≤ η := by
          rw [set_eps, mul_div_assoc']
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        exact mul_le_mul_of_nonneg_right hc rpow_nonneg_2

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
