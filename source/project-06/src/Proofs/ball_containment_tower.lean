module
public import Proofs.height_bound_pigeonhole
import Proofs.polynomial_l1_norm_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (mv_polynomial_coefficient_sum_abs mv_polynomial_l1_norm_finset_sum_le mv_polynomial_l1_norm_monomial mv_polynomial_l1_norm_mul_le max_coeff_pow_le_pow_polynomial_l1_norm_height max_coeff_prod_le_prod_polynomial_l1_norm_height)

namespace ball_containment_and_tower_bounds

theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : main_estimates_and_descent e P) :
    main_estimates_and_descent e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem product_degree_bound_homogenization_degree_bounds_2 {σ : Type} {e e' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent e P) (hQ : main_estimates_and_descent e' Q) :
    main_estimates_and_descent (e + e') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  rw [pow_add]
  exact (mv_polynomial_l1_norm_mul_le P Q).trans (Nat.mul_le_mul hP.2 hQ.2)

theorem pow_bounded_complexity_framework {σ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent e P) (k : ℕ) :
    main_estimates_and_descent (k * e) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1), ?_⟩
  rw [mul_comm k e, pow_mul]
  exact (max_coeff_pow_le_pow_polynomial_l1_norm_height P k).trans (Nat.pow_le_pow_left hP.2 k)

theorem mv_poly_degree_prod {σ ι : Type} [Fintype ι] (f : ι → MvPolynomial σ ℤ) {e : ℕ} (hf : ∀ i, main_estimates_and_descent e (f i)) :
    main_estimates_and_descent (Fintype.card ι * e) (∏ i, f i) := by
  refine ⟨(totalDegree_finsetProd _ f).trans ?_, ?_⟩
  · calc ∑ i, (f i).totalDegree ≤ ∑ _i : ι, e := Finset.sum_le_sum fun i _ => (hf i).1
      _ = Fintype.card ι * e := by simp
  · refine (max_coeff_prod_le_prod_polynomial_l1_norm_height Finset.univ f).trans ?_
    calc ∏ i, mv_polynomial_coefficient_sum_abs (f i) ≤ ∏ _i : ι, 2 ^ e := Finset.prod_le_prod fun i _ => (hf i).2
      _ = 2 ^ (Fintype.card ι * e) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]

theorem root_power_reduction_mod_monic {R K : Type} [CommRing R] [CommRing K] (f : R →+* K) {W : Polynomial R}
    (hW : W.Monic) {g : ℕ} (hd : W.natDegree ≤ g) {t : K} (ht : W.eval₂ f t = 0) (k : ℕ) :
    t ^ k = ∑ j : Fin (g + 1), f ((Polynomial.X ^ k %ₘ W).coeff j) * t ^ (j : ℕ) := by
  have h : (Polynomial.X ^ k : Polynomial R).eval₂ f t = (Polynomial.X ^ k %ₘ W).eval₂ f t := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div (Polynomial.X ^ k) W]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, ht, zero_mul, add_zero]
  rw [Polynomial.eval₂_X_pow] at h
  rw [h, Polynomial.eval₂_eq_sum_range' f
    ((Polynomial.natDegree_modByMonic_le _ hW).trans_lt (Nat.lt_succ_of_le hd)) t]
  exact (Fin.sum_univ_eq_sum_range (fun j => f ((Polynomial.X ^ k %ₘ W).coeff j) * t ^ j) (g + 1)).symm

theorem is_square (g : ℕ) : tower_function_power_eight_g_plus_one g = tower_function_power_four_g_plus_one g * tower_function_power_four_g_plus_one g := by
  unfold tower_function_power_eight_g_plus_one tower_function_power_four_g_plus_one
  rw [← pow_add]
  congr 1
  ring

theorem lower_bound_cubic_ball_containment_and_tower_bounds (g : ℕ) : g * g * g + g * g + 3 * g ≤ tower_function_power_four_g_plus_one g := by
  unfold tower_function_power_four_g_plus_one
  have h : (4 * (g + 1)) ^ 3 = 64 * (g * g * g) + 192 * (g * g) + 192 * g + 64 := by ring
  calc g * g * g + g * g + 3 * g ≤ (4 * (g + 1)) ^ 3 := by rw [h]; linarith [Nat.zero_le (g * g * g), Nat.zero_le (g * g)]
    _ ≤ (4 * (g + 1)) ^ (4 * g + 4) := Nat.pow_le_pow_right (by omega) (by omega)

theorem lower_bound_exponential (g : ℕ) : (g + 1) ^ (4 * g) * 4 ≤ tower_function_power_four_g_plus_one g := by
  unfold tower_function_power_four_g_plus_one
  calc (g + 1) ^ (4 * g) * 4 ≤ (4 * (g + 1)) ^ (4 * g) * (4 * (g + 1)) ^ 4 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
          ((show 4 ≤ 4 * (g + 1) by omega).trans (Nat.le_self_pow (by norm_num) _))
    _ = (4 * (g + 1)) ^ (4 * g + 4) := by rw [← pow_add]

theorem strict_inequality_power_bound {n m g : ℕ} (hnm : n < m) (filter_eval_clear_denominator : m ≤ g) :
    2 * (g + 1) ^ m * (g * (g * tower_function_power_four_g_plus_one g + (g * g + 1) * tower_function_power_four_g_plus_one g) + 1) ^ n <
      (tower_function_power_four_g_plus_one g + 1) ^ m := by
  have h4 := lower_bound_exponential g
  generalize tower_function_power_four_g_plus_one g = D at *
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hpos : 0 < (g + 1) ^ (4 * g) := by positivity
  have hD : 1 ≤ D := by linarith
  have hs : g * (g * D + (g * g + 1) * D) + 1 ≤ (g + 1) ^ 3 * D := by
    have e : (g + 1) ^ 3 * D = g * (g * D + (g * g + 1) * D) + D * (2 * g * g + 2 * g + 1) := by ring
    have h1 : 1 ≤ D * (2 * g * g + 2 * g + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [e]; linarith
  have hlt : 2 * (g + 1) ^ (4 * k + 1) < D := by
    have h1 : (g + 1) ^ (4 * k + 1) ≤ (g + 1) ^ (4 * g) := Nat.pow_le_pow_right (by omega) (by omega)
    linarith
  calc 2 * (g + 1) ^ (k + 1) * (g * (g * D + (g * g + 1) * D) + 1) ^ n
      ≤ 2 * (g + 1) ^ (k + 1) * ((g + 1) ^ 3 * D) ^ k := by
        refine Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by omega) (by omega : n ≤ k)).trans ?_)
        exact Nat.pow_le_pow_left hs k
    _ = 2 * (g + 1) ^ (4 * k + 1) * D ^ k := by
        rw [mul_pow, ← pow_mul, show 4 * k + 1 = (k + 1) + 3 * k by ring, pow_add]; ring
    _ < D * D ^ k := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
    _ = D ^ (k + 1) := by ring
    _ ≤ (D + 1) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _

theorem product_bound_by_power_of_two {m g : ℕ} (filter_eval_clear_denominator : m ≤ g) :
    (tower_function_power_four_g_plus_one g + 1) ^ m * ((tower_function_power_four_g_plus_one g + 1) ^ m *
      2 ^ (g * (g * tower_function_power_four_g_plus_one g + (g * g + 1) * tower_function_power_four_g_plus_one g))) ≤ 2 ^ tower_function_power_eight_g_plus_one g := by
  have hc := lower_bound_cubic_ball_containment_and_tower_bounds g
  rw [is_square]
  generalize tower_function_power_four_g_plus_one g = D at *
  have h1 : (D + 1) ^ m ≤ 2 ^ (D * g) :=
    calc (D + 1) ^ m ≤ (2 ^ D) ^ m := Nat.pow_le_pow_left Nat.lt_two_pow_self m
      _ = 2 ^ (D * m) := by rw [← pow_mul]
      _ ≤ 2 ^ (D * g) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left D filter_eval_clear_denominator)
  have h2 : D * g + (D * g + g * (g * D + (g * g + 1) * D)) ≤ D * D := by
    have e : D * g + (D * g + g * (g * D + (g * g + 1) * D)) = D * (g * g * g + g * g + 3 * g) := by ring
    rw [e]
    exact Nat.mul_le_mul_left D hc
  calc (D + 1) ^ m * ((D + 1) ^ m * 2 ^ (g * (g * D + (g * g + 1) * D)))
      ≤ 2 ^ (D * g) * (2 ^ (D * g) * 2 ^ (g * (g * D + (g * g + 1) * D))) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h1)
    _ = 2 ^ (D * g + (D * g + g * (g * D + (g * g + 1) * D))) := by rw [pow_add, pow_add]
    _ ≤ 2 ^ (D * D) := Nat.pow_le_pow_right (by norm_num) h2

def modified_coefficient {σ κ : Type} [Fintype κ] (D g : ℕ) (a : κ → MvPolynomial σ ℤ)
    (W : κ → Polynomial (MvPolynomial σ ℤ)) (α : κ → Fin (D + 1)) (β : κ → Fin (g + 1)) : MvPolynomial σ ℤ :=
  ∏ l, a l ^ (D - α l) * (Polynomial.X ^ (α l : ℕ) %ₘ W l).coeff (β l)

def finsupp_from_fin_function {κ : Type} [Fintype κ] {D : ℕ} (α : κ → Fin (D + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (α l : ℕ)

theorem to_finsupp_apply {κ : Type} [Fintype κ] {D : ℕ} (α : κ → Fin (D + 1)) (l : κ) : finsupp_from_fin_function α l = α l :=
  Finsupp.equivFunOnFinite_symm_apply_apply _ _

theorem to_finsupp_injective {κ : Type} [Fintype κ] {D : ℕ} : Function.Injective (finsupp_from_fin_function (κ := κ) (D := D)) := by
  intro α β h
  funext l
  have := DFunLike.congr_fun h l
  rw [to_finsupp_apply, to_finsupp_apply] at this
  exact Fin.ext this

theorem prod_mul_pow_degree {σ κ K : Type} [Fintype κ] [DecidableEq κ] [Field K] {D g : ℕ} (y : σ → K) (z : κ → K)
    (a : κ → MvPolynomial σ ℤ) (W : κ → Polynomial (MvPolynomial σ ℤ))
    (hW : ∀ l, (W l).Monic ∧ (W l).natDegree ≤ g)
    (hz : ∀ l, (W l).eval₂ (aeval y).toRingHom (aeval y (a l) * z l) = 0) (α : κ → Fin (D + 1)) :
    ∏ l, aeval y (a l) ^ D * z l ^ (α l : ℕ) =
      ∑ β : κ → Fin (g + 1), aeval y (modified_coefficient D g a W α β) * ∏ l, (aeval y (a l) * z l) ^ (β l : ℕ) := by
  have hl : ∀ l, aeval y (a l) ^ D * z l ^ (α l : ℕ) = ∑ j : Fin (g + 1),
      aeval y (a l ^ (D - α l) * (Polynomial.X ^ (α l : ℕ) %ₘ W l).coeff j) * (aeval y (a l) * z l) ^ (j : ℕ) := by
    intro l
    have hα : (α l : ℕ) ≤ D := Nat.lt_succ_iff.mp (α l).isLt
    have hD : aeval y (a l) ^ D = aeval y (a l) ^ (D - α l) * aeval y (a l) ^ (α l : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel hα]
    rw [hD, mul_assoc, ← mul_pow, root_power_reduction_mod_monic (aeval y).toRingHom (hW l).1 (hW l).2 (hz l) (α l),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  rw [Finset.prod_congr rfl fun l _ => hl l, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_mul_distrib, modified_coefficient, map_prod]

end ball_containment_and_tower_bounds

open ball_containment_and_tower_bounds in
theorem alias_of_bounded_complexity_framework : ball_containment_and_tower_bounds := by
  intro hMod h_g_2 σ κ K _ _ _ g y z a W h_kappa_bound_2 cast_mul_eq ha hW hz
  classical
  set D := tower_function_power_four_g_plus_one g
  set s := g * (g * D + (g * g + 1) * D)
  have hc : ∀ (α : κ → Fin (D + 1)) (β : κ → Fin (g + 1)), main_estimates_and_descent s (modified_coefficient D g a W α β) := by
    intro α β
    have hf : ∀ l, main_estimates_and_descent (g * D + (g * g + 1) * D)
        (a l ^ (D - α l) * (Polynomial.X ^ (α l : ℕ) %ₘ W l).coeff (β l)) := by
      intro l
      have hα : (α l : ℕ) ≤ D := Nat.lt_succ_iff.mp (α l).isLt
      refine product_degree_bound_homogenization_degree_bounds_2 (integrality_degree_monotone_polynomial_homogenization_lift ?_ (pow_bounded_complexity_framework (ha l).1 (D - α l)))
        (integrality_degree_monotone_polynomial_homogenization_lift ?_ (hMod σ (g * g) (α l) (W l) (hW l).1 (hW l).2.2 (β l)))
      · calc (D - α l) * g ≤ D * g := Nat.mul_le_mul_right g (Nat.sub_le _ _)
          _ = g * D := mul_comm _ _
      · exact Nat.mul_le_mul_left _ hα
    exact integrality_degree_monotone_polynomial_homogenization_lift (Nat.mul_le_mul_right _ cast_mul_eq) (mv_poly_degree_prod _ hf)
  have hcard : 2 * Fintype.card (κ → Fin (g + 1)) * (s + 1) ^ Fintype.card σ < Fintype.card (κ → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact strict_inequality_power_bound h_kappa_bound_2 cast_mul_eq
  obtain ⟨ξ, xi_ne_zero, h_ba_xi_le_one, hξ⟩ := h_g_2 (κ → Fin (D + 1)) (κ → Fin (g + 1)) σ s (modified_coefficient D g a W) hc hcard
  refine ⟨∑ α, monomial (finsupp_from_fin_function α) (ξ α), ?_, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨α₀, hα₀⟩ := Function.ne_iff.mp xi_ne_zero
    intro h0
    have h_deg : (∑ α, monomial (finsupp_from_fin_function α) (ξ α)).coeff (finsupp_from_fin_function α₀) = ξ α₀ := by
      rw [coeff_sum, Finset.sum_eq_single α₀]
      · simp
      · intro α _ kernel_nonzero
        rw [coeff_monomial]
        exact ite_eq_right_iff.mpr fun h => absurd (to_finsupp_injective h) kernel_nonzero
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [h0] at h_deg
    exact hα₀ (by simpa using h_deg.symm)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α _ => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp only [id_eq, to_finsupp_apply]
    calc ∑ l, (α l : ℕ) ≤ ∑ _l : κ, D := Finset.sum_le_sum fun l _ => Nat.lt_succ_iff.mp (α l).isLt
      _ = Fintype.card κ * D := by simp
      _ ≤ D * D := Nat.mul_le_mul_right D (cast_mul_eq.trans
          (((by omega : g ≤ 3 * g).trans (Nat.le_add_left _ _)).trans (lower_bound_cubic_ball_containment_and_tower_bounds g)))
      _ = tower_function_power_eight_g_plus_one g := (is_square g).symm
  · show mv_polynomial_coefficient_sum_abs (∑ α, monomial (finsupp_from_fin_function α) (ξ α)) ≤ 2 ^ tower_function_power_eight_g_plus_one g
    calc mv_polynomial_coefficient_sum_abs (∑ α, monomial (finsupp_from_fin_function α) (ξ α)) ≤ ∑ α, mv_polynomial_coefficient_sum_abs (monomial (finsupp_from_fin_function α) (ξ α)) := mv_polynomial_l1_norm_finset_sum_le _ _
      _ = ∑ α, (ξ α).natAbs := by simp only [mv_polynomial_l1_norm_monomial]
      _ ≤ ∑ _α : κ → Fin (D + 1), Fintype.card (κ → Fin (D + 1)) * 2 ^ s :=
          Finset.sum_le_sum fun α _ => h_ba_xi_le_one α
      _ = (D + 1) ^ Fintype.card κ * ((D + 1) ^ Fintype.card κ * 2 ^ s) := by
          simp [Fintype.card_fin]
      _ ≤ 2 ^ tower_function_power_eight_g_plus_one g := product_bound_by_power_of_two cast_mul_eq
  · have hP : (∏ l, aeval y (a l) ^ D) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => pow_ne_zero _ (ha l).2
    have key : (∏ l, aeval y (a l) ^ D) * aeval z (∑ α, monomial (finsupp_from_fin_function α) (ξ α)) = 0 := by
      calc (∏ l, aeval y (a l) ^ D) * aeval z (∑ α, monomial (finsupp_from_fin_function α) (ξ α))
          = ∑ α, (ξ α : K) * ∏ l, aeval y (a l) ^ D * z l ^ (α l : ℕ) := by
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finset.prod_mul_distrib]
            simp only [to_finsupp_apply, algebraMap_int_eq, eq_intCast]
            ring
        _ = ∑ α, (ξ α : K) * ∑ β : κ → Fin (g + 1),
              aeval y (modified_coefficient D g a W α β) * ∏ l, (aeval y (a l) * z l) ^ (β l : ℕ) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [prod_mul_pow_degree y z a W (fun l => ⟨(hW l).1, (hW l).2.1⟩) hz α]
        _ = ∑ β : κ → Fin (g + 1), aeval y (∑ α, ξ α • modified_coefficient D g a W α β) *
              ∏ l, (aeval y (a l) * z l) ^ (β l : ℕ) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [map_zsmul, zsmul_eq_mul]
            ring
        _ = 0 := by simp only [hξ, map_zero, zero_mul, Finset.sum_const_zero]
    exact (mul_eq_zero.mp key).resolve_left hP

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
