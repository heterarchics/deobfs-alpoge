import Proofs.jacobian_criterion_height
import Proofs.height_invariance_number_field
import Proofs.charpoly_minpoly_root
import Proofs.abs_val_symmetric_bounds
import Proofs.height_absolute_value_bounds

namespace bounded_height_framework.field_jacobian_criterion_main
open Polynomial NumberField Module Height Height.AdmissibleAbsValues
open diophantine_approximation_height_bounds (ht)

namespace coefficient_product_bounds

theorem height_bound_log_inequality_height_absolute_value_bounds_2 {K : Type} [Field K] [NumberField K] {ι : Type} (s : Finset ι) (y : ι → K) (x : K)
    {C : ℝ} (hC : 0 < C) (e : ℕ) (h : mulHeight₁ x ≤ C ^ totalWeight K * ∏ i ∈ s, mulHeight₁ (y i) ^ e) :
    ht x ≤ Real.log C + e * ∑ i ∈ s, ht (y i) := by
  have hw : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have nonvanishing_log_representation : Real.log (mulHeight₁ x) ≤ totalWeight K * Real.log C + e * ∑ i ∈ s, Real.log (mulHeight₁ (y i)) := by
    have hpos : ∀ i ∈ s, 0 < mulHeight₁ (y i) ^ e := fun i _ => pow_pos (mulHeight₁_pos _) e
    refine (Real.log_le_log (mulHeight₁_pos x) h).trans (le_of_eq ?_)
    rw [Real.log_mul (pow_pos hC _).ne' (Finset.prod_pos hpos).ne', Real.log_pow,
      Real.log_prod (fun i hi => (hpos i hi).ne'), Finset.mul_sum]
    simp only [Real.log_pow]
  have h_approx_bound_12 : ∀ z : K, ht z = Real.log (mulHeight₁ z) / finrank ℚ K := fun z => rfl
  have key : Real.log C + e * ∑ i ∈ s, ht (y i) =
      (totalWeight K * Real.log C + e * ∑ i ∈ s, Real.log (mulHeight₁ (y i))) / finrank ℚ K := by
    simp only [h_approx_bound_12, totalWeight_eq_finrank, ← Finset.sum_div]
    field_simp
  rw [key, h_approx_bound_12]
  exact div_le_div_of_nonneg_right nonvanishing_log_representation hw.le

end coefficient_product_bounds

open coefficient_product_bounds in
theorem height_bound_algebraic_evaluation_holds : height_bound_algebraic_evaluation := by
  intro k F _ _ _ _ _ d x₀ hd
  classical
  set p : k[X] := (Algebra.lmul k F x₀).charpoly with hp
  have hmonic : p.Monic := LinearMap.charpoly_monic _
  have total_coeff_degree : p.natDegree = d := by rw [hp, LinearMap.charpoly_natDegree, hd]
  have moller_character_formula : 0 < d := hd ▸ finrank_pos
  have h_deg : ∀ l : Fin d, charpoly_coeff_vector k d x₀ l = p.coeff l := fun l => rfl
  have h_log_two_nonneg : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  constructor
  ·
    set a : Fin d → F := fun l => algebraMap k F (charpoly_coeff_vector k d x₀ l) with ha
    have bounded_integral_power_and_root : x₀ ^ d + ∑ l, a l * x₀ ^ (l : ℕ) = 0 := by
      have h0 := Algebra.aeval_self_charpoly_lmul (R := k) x₀
      rw [← hp, aeval_eq_sum_range, total_coeff_degree, Finset.sum_range_succ, ← total_coeff_degree, hmonic.coeff_natDegree, total_coeff_degree, one_smul,
        ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i • x₀ ^ i)] at h0
      rw [← h0, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def]
      rfl
    have hH : mulHeight₁ x₀ ≤ (d : ℝ) ^ totalWeight F * ∏ l ∈ Finset.univ, mulHeight₁ (a l) ^ 1 := by
      refine mulheight_bound_via_places Finset.univ a x₀ d 1 (Nat.cast_nonneg d) (fun v _ => ?_) (fun v boolean_component_weight => ?_)
      · simpa only [pow_one] using root_bound_archimedean_height_absolute_value_bounds_2 v moller_character_formula a x₀ bounded_integral_power_and_root
      · simpa only [pow_one] using root_bound_nonarchimedean_height_absolute_value_bounds_2 (isNonarchimedean v boolean_component_weight) a x₀ bounded_integral_power_and_root
    have h := height_bound_log_inequality_height_absolute_value_bounds_2 Finset.univ a x₀ (Nat.cast_pos.mpr moller_character_formula) 1 hH
    have hinv : ∀ l, ht (a l) = ht (charpoly_coeff_vector k d x₀ l) := fun l => height_invariant_under_ring_hom_height_absolute_value_bounds_2_2 (algebraMap k F) _
    simp only [hinv, Nat.cast_one, one_mul] at h
    have h_log_nonneg_14 : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr moller_character_formula)).trans (by linarith)
    linarith
  ·
    intro e P hP
    set L := p.SplittingField
    have : FiniteDimensional ℚ L := Module.Finite.trans k L
    have : NumberField L := ⟨⟩
    have hsplit : (p.map (algebraMap k L)).Splits := SplittingField.splits p
    set S := (p.map (algebraMap k L)).roots with hS
    have H_product_rule : p.map (algebraMap k L) = (S.map fun t => X - C t).prod :=
      hsplit.eq_prod_roots_of_monic (hmonic.map _)
    have hcard : Multiset.card S = d := by
      rw [← total_coeff_degree, ← natDegree_map (f := algebraMap k L)]
      exact splits_iff_card_roots.mp hsplit
    set r : Fin S.toList.length → L := S.toList.get with hr
    have map_r_eq_s : Finset.univ.val.map r = S := by
      rw [Fin.univ_val_map, hr, List.ofFn_get, Multiset.coe_toList]
    have hι : Fintype.card (Fin S.toList.length) = d := by rw [Fintype.card_fin, Multiset.length_toList, hcard]
    have h_ht_const : ∀ i, ht (r i) = ht x₀ := fun i => by
      refine height_invariant_under_minpoly_map (k := k) x₀ (r i) (charpoly_root_implies_minpoly_root (k := k) x₀ (r i) ?_)
      have hm : r i ∈ S := Multiset.mem_toList.mp (List.get_mem _ _)
      exact (mem_roots (hmonic.map (algebraMap k L)).ne_zero).mp hm
    set y : Fin d → L := fun l => algebraMap k L (charpoly_coeff_vector k d x₀ l) with hy
    have hyS : ∀ l : Fin d, y l = (-1) ^ (d - l) * (Finset.univ.val.map r).esymm (d - l) := fun l => by
      have h := congrArg (fun q => Polynomial.coeff q l) H_product_rule
      simp only [coeff_map] at h
      show algebraMap k L (p.coeff l) = _
      rw [h, Multiset.prod_X_sub_C_coeff S (by rw [hcard]; exact l.2.le), hcard, map_r_eq_s]
    have habs : ∀ (v : AbsoluteValue L ℝ) (l : Fin d), v (y l) = v ((Finset.univ.val.map r).esymm (d - l)) :=
      fun v l => by rw [hyS, v.map_mul, v.map_pow, v.map_neg, v.map_one, one_pow, one_mul]
    set N : ℝ := ∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ) with hN
    have hN2 : max N 1 ≤ 2 ^ e := max_le (by rw [hN]; exact_mod_cast hP.2) (one_le_pow₀ (by norm_num))
    have complex_sign_to_zmod2 : MvPolynomial.aeval y P = algebraMap k L (MvPolynomial.aeval (charpoly_coeff_vector k d x₀) P) := by
      exact (MvPolynomial.comp_aeval_apply (charpoly_coeff_vector k d x₀) (algebraMap k L).toIntAlgHom P).symm
    have hH : mulHeight₁ (MvPolynomial.aeval y P) ≤ (max N 1 * 2 ^ (d * e)) ^ totalWeight L *
        ∏ i ∈ Finset.univ, mulHeight₁ (r i) ^ e := by
      refine mulheight_bound_via_places Finset.univ r _ _ e (by positivity) (fun v _ => ?_) (fun v boolean_component_weight => ?_)
      · have hB : ∀ l, max (v (y l)) 1 ≤ 2 ^ d * ∏ i, max (v (r i)) 1 := fun l => by
          have h := esymm_abs_val_bound v r (d - l)
          rw [hι] at h
          rw [habs]
          exact h
        have hB1 : (1 : ℝ) ≤ 2 ^ d * ∏ i, max (v (r i)) 1 := by
          have h1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
          have h2 : (1 : ℝ) ≤ ∏ i, max (v (r i)) 1 := Finset.one_le_prod₀ fun i _ => le_max_right _ _
          nlinarith
        refine (evaluation_bound_by_coefficient_sum v P hP.1 y _ hB1 hB).trans (le_of_eq ?_)
        rw [mul_pow, ← pow_mul, Finset.prod_pow, mul_assoc]
      · have hna := isNonarchimedean v boolean_component_weight
        have hB : ∀ l, max (v (y l)) 1 ≤ ∏ i, max (v (r i)) 1 := fun l => by
          rw [habs]
          exact esymm_abs_val_bound_nonarch hna r _
        have hB1 : (1 : ℝ) ≤ ∏ i, max (v (r i)) 1 := Finset.one_le_prod₀ fun i _ => le_max_right _ _
        refine (nonarchimedean_evaluation_bound hna P hP.1 y _ hB1 hB).trans (le_of_eq ?_)
        rw [Finset.prod_pow]
    have h := height_bound_log_inequality_height_absolute_value_bounds_2 Finset.univ r _ (by positivity) e hH
    rw [complex_sign_to_zmod2, height_invariant_under_ring_hom_height_absolute_value_bounds_2_2] at h
    simp only [h_ht_const, Finset.sum_const, Finset.card_univ, hι, nsmul_eq_mul] at h
    have h_log_bound_40 : Real.log (max N 1 * 2 ^ (d * e)) ≤ e + d * e := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h1 : Real.log (max N 1) ≤ e * Real.log 2 := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hN2
      push_cast
      nlinarith [Real.log_pos (one_lt_two : (1 : ℝ) < 2), (Nat.cast_nonneg e : (0 : ℝ) ≤ e),
        mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
    have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast moller_character_formula
    have h_approx_bound_12 : 0 ≤ ht x₀ := div_nonneg (zero_le_logHeight₁ x₀) (Nat.cast_nonneg _)
    have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    nlinarith [mul_nonneg he h_approx_bound_12, mul_nonneg (mul_nonneg he h_approx_bound_12) (by linarith : (0 : ℝ) ≤ d - 1),
      mul_nonneg he (by nlinarith : (0 : ℝ) ≤ (d : ℝ) ^ 2 - d), mul_nonneg (mul_nonneg he h_approx_bound_12) (by linarith : (0 : ℝ) ≤ d)]

end bounded_height_framework.field_jacobian_criterion_main
