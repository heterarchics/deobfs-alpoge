module
public import Proofs.height_bound_auxiliary
public import Proofs.fast_growing_iterate_bounds
public import Proofs.bounded_poly_height_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift

open NumberField Height Module bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_polynomial_height

theorem logHeight1_le_logHeight {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (y : Fin (n + 1) → F) (hy : y 0 = 1) (i : Fin (n + 1)) : logHeight₁ (y i) ≤ logHeight y := by
  rw [logHeight₁_eq_logHeight]
  have h : (![y i, 1] : Fin 2 → F) = y ∘ ![i, 0] := by
    ext j
    fin_cases j <;> simp [hy]
  rw [h]
  exact logHeight_comp_le _ _

theorem iterated_growth_lower_bound_bounded_polynomial_height {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g d b M : ℕ} (hd : d ≤ g) (hb : b ≤ g)
    (hM : M ≤ g) :
    (3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d) ^ (M + 1) ≤ G^[99] g := by
  obtain ⟨-, -, -, hmono, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, h_sub_ne_zero, -⟩ := growth_hierarchy_axioms_holds G hG
  have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun h hij =>
    h.trans (hmono _ _ g g hij le_rfl)
  have base : ∀ {x}, x ≤ g → x ≤ G^[3] g := fun h => up (i := 0) h (by norm_num)
  have const : ∀ {x}, x ≤ 10 ^ 9 → x ≤ G^[3] g := fun h => h.trans (h_sub_ne_zero g)
  have b_norm_bound : 3 ^ b ≤ G^[4] g := (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat 3 g 3 b (const (by norm_num)) (base hb)).2.2.1
  have h_derivation_kernel : 2 ^ d ≤ G^[4] g := (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat 3 g d d (base hd) (base hd)).2.2.2.1
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : b * d ≤ G^[4] g := (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat 3 g b d (base hb) (base hd)).2.1
  have h_power_bound_2 : 9 ^ (b * d) ≤ G^[5] g :=
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat 4 g 9 (b * d) (up (const (by norm_num)) (by norm_num)) homogeneous_poly_eval_bound_galois_valuation_analytic_structure).2.2.1
  have H_product_rule : 2 ^ d * 9 ^ (b * d) ≤ G^[6] g := (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat 5 g _ _ (up h_derivation_kernel (by norm_num)) h_power_bound_2).2.1
  have htwo : 2 * (2 ^ d * 9 ^ (b * d)) ≤ G^[7] g :=
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat 6 g 2 _ (up (const (by norm_num)) (by norm_num)) H_product_rule).2.1
  have house_one_le_one_house_function_and_theta_polynomials : 2 * (2 ^ d * 9 ^ (b * d)) + 1 ≤ G^[8] g :=
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat 7 g _ 1 htwo (up (const (by norm_num)) (by norm_num))).1
  have moller_column_decomposition : d + 1 ≤ G^[8] g := up (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat 3 g d 1 (base hd) (const (by norm_num))).1 (by norm_num)
  have house_pow_le_pow_house : (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) ≤ G^[9] g := (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat 8 g _ _ house_one_le_one_house_function_and_theta_polynomials moller_column_decomposition).2.2.1
  have hmul : 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) ≤ G^[10] g :=
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat 9 g _ _ (up b_norm_bound (by norm_num)) house_pow_le_pow_house).2.1
  have hN : 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d ≤ G^[11] g :=
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat 10 g _ _ hmul (up (base hd) (by norm_num))).2.1
  have hM1 : M + 1 ≤ G^[11] g := up (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat 3 g M 1 (base hM) (const (by norm_num))).1 (by norm_num)
  exact up (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat 11 g _ _ hN hM1).2.2.1 (by norm_num)

end bounded_polynomial_height

open bounded_polynomial_height in
theorem point_count_condition_holds : bounded_polynomial_height := by
  intro G G' hGG' g M F _ _ h_det_eq_2
  classical
  obtain ⟨T, hT, hcard⟩ := finite_set_bounded_height_elements_bounded_polynomial_height F g
  have hsub : {y : Fin (M + 1) → F | y 0 = 1 ∧ logHeight y ≤ g} ⊆
      ↑(Fintype.piFinset fun _ : Fin (M + 1) => T) :=
    fun y hy => Finset.mem_coe.2 <| Fintype.mem_piFinset.2 fun i =>
      hT ((logHeight1_le_logHeight y hy.1 i).trans hy.2)
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hle := (Nat.pow_le_pow_left hcard (M + 1)).trans
    ((iterated_growth_lower_bound_bounded_polynomial_height hGG'.1 (by omega) le_rfl (by omega)).trans (hGG'.2 g))
  exact_mod_cast hle

end bounded_height_framework.height_bound_counting_lift
