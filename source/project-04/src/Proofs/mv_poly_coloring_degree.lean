import Mathlib
import Proofs.weierstrass_function_bounds
import Proofs.degree_ratio_formulas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.lambda_operator_degree_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds

def fin4_to_finsupp {D : ℕ} (e : Fin 4 → Fin D) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)

theorem fin4_to_finsupp_apply {D : ℕ} (e : Fin 4 → Fin D) (i : Fin 4) : fin4_to_finsupp e i = e i := by
  simp [fin4_to_finsupp]

theorem fin4_to_finsupp_injective {D : ℕ} {e e' : Fin 4 → Fin D} (h : fin4_to_finsupp e = fin4_to_finsupp e') : e = e' := by
  funext i
  apply Fin.ext
  rw [← fin4_to_finsupp_apply e i, ← fin4_to_finsupp_apply e' i, h]

def mvPoly_from_coloring {D B : ℕ} (c : (Fin 4 → Fin D) → Fin B) : MvPolynomial (Fin 4) ℤ :=
  ∑ e : Fin 4 → Fin D, MvPolynomial.monomial (fin4_to_finsupp e) (((c e : ℕ) : ℤ))

theorem mvPoly_from_coloring_coeff {D B : ℕ} (c : (Fin 4 → Fin D) → Fin B) (e : Fin 4 → Fin D) :
    (mvPoly_from_coloring c).coeff (fin4_to_finsupp e) = ((c e : ℕ) : ℤ) := by
  rw [mvPoly_from_coloring, MvPolynomial.coeff_sum, Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    rw [MvPolynomial.coeff_monomial, if_neg (fun h => hb (fin4_to_finsupp_injective h))]
  · intro h
    exact absurd (Finset.mem_univ e) h

theorem mvPoly_from_coloring_zero_coeff {D B : ℕ} (c : (Fin 4 → Fin D) → Fin B) (m : Fin 4 →₀ ℕ)
    (hm : ∀ e : Fin 4 → Fin D, fin4_to_finsupp e ≠ m) : (mvPoly_from_coloring c).coeff m = 0 := by
  rw [mvPoly_from_coloring, MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun e _ => by rw [MvPolynomial.coeff_monomial, if_neg (hm e)]

theorem coeff_nonzero_implies_monomial_in_range {D B : ℕ} (c c' : (Fin 4 → Fin D) → Fin B) (m : Fin 4 →₀ ℕ)
    (h : (mvPoly_from_coloring c - mvPoly_from_coloring c').coeff m ≠ 0) : ∃ e : Fin 4 → Fin D, fin4_to_finsupp e = m := by
  by_contra hn
  push_neg at hn
  apply h
  rw [MvPolynomial.coeff_sub, mvPoly_from_coloring_zero_coeff c m hn, mvPoly_from_coloring_zero_coeff c' m hn, sub_zero]

theorem degree_of_difference_bounded {D B : ℕ} (hD : 0 < D) (c c' : (Fin 4 → Fin D) → Fin B) (i : Fin 4) :
    (mvPoly_from_coloring c - mvPoly_from_coloring c').degreeOf i < D := by
  rw [MvPolynomial.degreeOf_lt_iff hD]
  intro m hm
  obtain ⟨e, rfl⟩ := coeff_nonzero_implies_monomial_in_range c c' m (MvPolynomial.mem_support_iff.mp hm)
  rw [fin4_to_finsupp_apply]
  exact (e i).isLt

theorem degree_of_map_bounded {D B : ℕ} (hD : 0 < D) (c : (Fin 4 → Fin D) → Fin B) (i : Fin 4) :
    (mvPoly_from_coloring c).degreeOf i < D := by
  rw [MvPolynomial.degreeOf_lt_iff hD]
  intro m hm
  by_cases hx : ∃ e : Fin 4 → Fin D, fin4_to_finsupp e = m
  · obtain ⟨e, rfl⟩ := hx
    rw [fin4_to_finsupp_apply]
    exact (e i).isLt
  · push_neg at hx
    exact absurd (mvPoly_from_coloring_zero_coeff c m hx) (MvPolynomial.mem_support_iff.mp hm)

theorem coeff_abs_bounded_by_two_pow_T {D T : ℕ} (c : (Fin 4 → Fin D) → Fin (2 ^ T + 1)) (m : Fin 4 →₀ ℕ) :
    |(mvPoly_from_coloring c).coeff m| ≤ 2 ^ T := by
  by_cases hx : ∃ e : Fin 4 → Fin D, fin4_to_finsupp e = m
  · obtain ⟨e, rfl⟩ := hx
    rw [mvPoly_from_coloring_coeff]
    have h1 : ((c e : ℕ) : ℤ) ≤ 2 ^ T := by
      have := (c e).isLt
      exact_mod_cast (by omega : (c e : ℕ) ≤ 2 ^ T)
    rw [abs_of_nonneg (by positivity)]
    exact h1
  · push_neg at hx
    rw [mvPoly_from_coloring_zero_coeff c m hx]
    simp

theorem coeff_diff_abs_bounded_by_two_pow_T {D T : ℕ} (c c' : (Fin 4 → Fin D) → Fin (2 ^ T + 1))
    (m : Fin 4 →₀ ℕ) : |(mvPoly_from_coloring c - mvPoly_from_coloring c').coeff m| ≤ 2 ^ T := by
  by_cases hx : ∃ e : Fin 4 → Fin D, fin4_to_finsupp e = m
  · obtain ⟨e, rfl⟩ := hx
    rw [MvPolynomial.coeff_sub, mvPoly_from_coloring_coeff, mvPoly_from_coloring_coeff]
    have h1 : (c e : ℕ) ≤ 2 ^ T := by have := (c e).isLt; omega
    have h2 : (c' e : ℕ) ≤ 2 ^ T := by have := (c' e).isLt; omega
    rw [abs_le]
    constructor
    · have : ((c' e : ℕ) : ℤ) ≤ 2 ^ T := by exact_mod_cast h2
      have : (0 : ℤ) ≤ ((c e : ℕ) : ℤ) := by positivity
      linarith
    · have : ((c e : ℕ) : ℤ) ≤ 2 ^ T := by exact_mod_cast h1
      have : (0 : ℤ) ≤ ((c' e : ℕ) : ℤ) := by positivity
      linarith
  · push_neg at hx
    rw [MvPolynomial.coeff_sub, mvPoly_from_coloring_zero_coeff c m hx, mvPoly_from_coloring_zero_coeff c' m hx]
    simp

theorem evaluate_as_sum_over_support {l : ℂ} (Λ : lattice_relation_data l) (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ)
    (S : Finset (Fin 4 →₀ ℕ)) (hS : F.support ⊆ S) :
    A.multivariate_construction Λ ℓ F t s = ∑ m ∈ S, ((F.coeff m : ℤ) : ℂ) *
      ∏ i, A.finite_sin_product Λ ℓ i (A.shifted_argument Λ ℓ i t s) ^ (2 * (power_fourteen ℓ - m i)) *
        A.lattice_shifted_sin_ratio Λ ℓ i (A.shifted_argument Λ ℓ i t s) ^ (m i) := by
  rw [A.multivariate_construction]
  apply Finset.sum_subset hS
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm]
  simp

theorem evaluate_subtraction_linearity {l : ℂ} (Λ : lattice_relation_data l) (ℓ : ℕ) (F G : MvPolynomial (Fin 4) ℤ) (t s : ℂ) :
    A.multivariate_construction Λ ℓ (F - G) t s = A.multivariate_construction Λ ℓ F t s - A.multivariate_construction Λ ℓ G t s := by
  classical
  have h1 : F.support ⊆ F.support ∪ G.support := Finset.subset_union_left
  have h2 : G.support ⊆ F.support ∪ G.support := Finset.subset_union_right
  have h3 : (F - G).support ⊆ F.support ∪ G.support := MvPolynomial.support_sub _ F G
  rw [evaluate_as_sum_over_support Λ ℓ F t s _ h1, evaluate_as_sum_over_support Λ ℓ G t s _ h2, evaluate_as_sum_over_support Λ ℓ (F - G) t s _ h3,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_sub]
  push_cast
  ring

theorem floor_min_close_implies_near (M δ x y : ℝ) (hδ : 0 < δ) (hx : |x| ≤ M) (hy : |y| ≤ M)
    (h : min ⌊(x + M) / δ⌋₊ ⌊2 * M / δ⌋₊ = min ⌊(y + M) / δ⌋₊ ⌊2 * M / δ⌋₊) : |x - y| < δ := by
  have hx0 : 0 ≤ (x + M) / δ := div_nonneg (by linarith [neg_abs_le x]) hδ.le
  have hy0 : 0 ≤ (y + M) / δ := div_nonneg (by linarith [neg_abs_le y]) hδ.le
  have hx1 : ⌊(x + M) / δ⌋₊ ≤ ⌊2 * M / δ⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [le_abs_self x]) hδ.le)
  have hy1 : ⌊(y + M) / δ⌋₊ ≤ ⌊2 * M / δ⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [le_abs_self y]) hδ.le)
  rw [min_eq_left hx1, min_eq_left hy1] at h
  have a1 := Nat.floor_le hx0
  have a2 := Nat.lt_floor_add_one ((x + M) / δ)
  have box_power := Nat.floor_le hy0
  have box_scalar_multiple := Nat.lt_floor_add_one ((y + M) / δ)
  rw [h] at a1 a2
  have e : x - y = ((x + M) / δ - (y + M) / δ) * δ := by field_simp; ring
  rw [e, abs_mul, abs_of_pos hδ]
  have : |(x + M) / δ - (y + M) / δ| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  nlinarith

theorem unit_circle_exp_norm_le_one (ℓ T k : ℕ) :
    ‖(A.threshold_count ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((T : ℕ) : ℂ))‖ ≤ 1 := by
  have e : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((T : ℕ) : ℂ) =
      ((2 * Real.pi * k / T : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    A.threshold_count, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, A.sq_2]
  have := sq_nonneg (ℓ : ℝ)
  linarith

theorem rat_cast_im_zero (j n : ℕ) : ((j : ℂ) / (n : ℂ)).im = 0 := by
  rw [show (j : ℂ) / (n : ℂ) = ((j / n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]

theorem implies_lambda_operator_degree_bounds (h3f : A.prop_smoothness_and_periodicity) : A.homogeneous_ideal_membership := by
  intro l Λ ℓ K1 _ _ ι l1 r H n1 hodd hlo hhi
  have hℓ := H.h_lower_bound_l
  have h_one_le_l : 1 ≤ ℓ := by omega
  have hD : 0 < power_fourteen ℓ := by unfold power_fourteen; positivity
  set M := A.exp_half_product ℓ with hM
  set ε := A.sqrt_expression_nr ℓ with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have h_nonneg_product_5 : 0 ≤ A.sq_2 ℓ * (scaled_degree_bound_weierstrass_period_bounds ℓ : ℝ) := by unfold A.sq_2; positivity
  have hM1 : 1 ≤ M := by rw [hM, A.exp_half_product]; exact Real.one_le_exp (by linarith)
  have epsilon_minus_one_mem : ε ≤ 1 := by rw [hε, A.sqrt_expression_nr, Real.exp_le_one_iff]; linarith
  set δ := 2 * ε / 3 with hδ
  have h_delta_nonneg : 0 < δ := by positivity
  set K := ⌊2 * M / δ⌋₊ with hK
  let main_conclusion_quotients_generate_valuation_conditions : Fin n1 → ℂ := fun j => ((j : ℕ) : ℂ) / (n1 : ℂ)
  let sp : Fin (2 * scaled_degree_bound_weierstrass_period_bounds ℓ) → ℂ := fun k => (A.threshold_count ℓ : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℕ) : ℂ) / ((2 * scaled_degree_bound_weierstrass_period_bounds ℓ : ℕ) : ℂ))
  let cell : ℝ → Fin (K + 1) := fun x => ⟨min ⌊(x + M) / δ⌋₊ K, by omega⟩
  let val : ((Fin 4 → Fin (power_fourteen ℓ)) → Fin (2 ^ scaled_degree_bound_weierstrass_period_bounds ℓ + 1)) → (Fin n1 × Fin (2 * scaled_degree_bound_weierstrass_period_bounds ℓ) × Fin 2 → Fin (K + 1)) :=
    fun c p => cell (if p.2.2 = 0 then (A.multivariate_construction Λ ℓ (mvPoly_from_coloring c) (main_conclusion_quotients_generate_valuation_conditions p.1) (sp p.2.1)).re
      else (A.multivariate_construction Λ ℓ (mvPoly_from_coloring c) (main_conclusion_quotients_generate_valuation_conditions p.1) (sp p.2.1)).im)
  have h_factorization_11 := property_holds_for_A_weierstrass_period_bounds_3 ℓ n1 hℓ hhi
  have hcard : Fintype.card (Fin n1 × Fin (2 * scaled_degree_bound_weierstrass_period_bounds ℓ) × Fin 2 → Fin (K + 1)) <
      Fintype.card ((Fin 4 → Fin (power_fourteen ℓ)) → Fin (2 ^ scaled_degree_bound_weierstrass_period_bounds ℓ + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hK1 : ((K + 1 : ℕ) : ℝ) ≤ 4 * M / ε := by
      push_cast
      have := Nat.floor_le (show 0 ≤ 2 * M / δ by positivity)
      have e : 2 * M / δ = 3 * M / ε := by rw [hδ]; field_simp
      rw [← hK, e] at this
      have h3 : 3 * M / ε + 1 ≤ 4 * M / ε := by
        rw [div_add_one hε0.ne', div_le_div_iff_of_pos_right hε0]
        linarith
      linarith
    have hlt : (((K + 1) ^ (n1 * (2 * scaled_degree_bound_weierstrass_period_bounds ℓ * 2)) : ℕ) : ℝ) <
        (((2 ^ scaled_degree_bound_weierstrass_period_bounds ℓ + 1) ^ (power_fourteen ℓ ^ 4) : ℕ) : ℝ) := by
      push_cast
      calc ((K : ℝ) + 1) ^ (n1 * (2 * scaled_degree_bound_weierstrass_period_bounds ℓ * 2)) ≤ (4 * M / ε) ^ (n1 * (2 * scaled_degree_bound_weierstrass_period_bounds ℓ * 2)) := by
            apply pow_le_pow_left₀ (by positivity)
            exact_mod_cast hK1
        _ = (4 * M / ε) ^ (4 * scaled_degree_bound_weierstrass_period_bounds ℓ * n1) := by ring_nf
        _ < (2 : ℝ) ^ (scaled_degree_bound_weierstrass_period_bounds ℓ * power_fourteen ℓ ^ 4) := h_factorization_11
        _ = ((2 : ℝ) ^ scaled_degree_bound_weierstrass_period_bounds ℓ) ^ (power_fourteen ℓ ^ 4) := pow_mul _ _ _
        _ ≤ ((2 : ℝ) ^ scaled_degree_bound_weierstrass_period_bounds ℓ + 1) ^ (power_fourteen ℓ ^ 4) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
    exact_mod_cast hlt
  obtain ⟨c, c', kernel_nonzero, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt val hcard
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ (c0 : (Fin 4 → Fin (power_fourteen ℓ)) → Fin (2 ^ scaled_degree_bound_weierstrass_period_bounds ℓ + 1)) (j : Fin n1) (k : Fin (2 * scaled_degree_bound_weierstrass_period_bounds ℓ)),
      ‖A.multivariate_construction Λ ℓ (mvPoly_from_coloring c0) (main_conclusion_quotients_generate_valuation_conditions j) (sp k)‖ ≤ M := by
    intro c0 j k
    refine (h3f l Λ ℓ K1 ι l1 r H (mvPoly_from_coloring c0) (degree_of_map_bounded hD c0) (coeff_abs_bounded_by_two_pow_T c0)).2.2.2
      (main_conclusion_quotients_generate_valuation_conditions j) (sp k) ?_ (unit_circle_exp_norm_le_one ℓ (2 * scaled_degree_bound_weierstrass_period_bounds ℓ) k)
    rw [rat_cast_im_zero, abs_zero, A.x0_2]
    positivity
  refine ⟨mvPoly_from_coloring c - mvPoly_from_coloring c', ?_, degree_of_difference_bounded hD c c', coeff_diff_abs_bounded_by_two_pow_T c c', ?_⟩
  · obtain ⟨e, he⟩ := Function.ne_iff.mp kernel_nonzero
    intro h0
    have := congrArg (fun F : MvPolynomial (Fin 4) ℤ => F.coeff (fin4_to_finsupp e)) h0
    simp only [MvPolynomial.coeff_sub, mvPoly_from_coloring_coeff, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, sub_eq_zero] at this
    exact he (Fin.ext (by exact_mod_cast this))
  · intro j hj k hk
    have hasFDeriv_re_of_hasDerivAt := congrFun heq (⟨j, hj⟩, ⟨k, hk⟩, 0)
    have hasFDeriv_im_of_hasDerivAt := congrFun heq (⟨j, hj⟩, ⟨k, hk⟩, 1)
    simp only [val, cell, if_pos rfl, Fin.mk.injEq] at hasFDeriv_re_of_hasDerivAt
    simp only [val, cell, show (1 : Fin 2) ≠ 0 by decide, if_false, Fin.mk.injEq] at hasFDeriv_im_of_hasDerivAt
    set z := A.multivariate_construction Λ ℓ (mvPoly_from_coloring c) (main_conclusion_quotients_generate_valuation_conditions ⟨j, hj⟩) (sp ⟨k, hk⟩)
    set w := A.multivariate_construction Λ ℓ (mvPoly_from_coloring c') (main_conclusion_quotients_generate_valuation_conditions ⟨j, hj⟩) (sp ⟨k, hk⟩)
    have hz := homogeneous_poly_eval_bound_galois_valuation_analytic_structure c ⟨j, hj⟩ ⟨k, hk⟩
    have hw := homogeneous_poly_eval_bound_galois_valuation_analytic_structure c' ⟨j, hj⟩ ⟨k, hk⟩
    have h1 := floor_min_close_implies_near M δ z.re w.re h_delta_nonneg ((Complex.abs_re_le_norm z).trans hz)
      ((Complex.abs_re_le_norm w).trans hw) hasFDeriv_re_of_hasDerivAt
    have h2 := floor_min_close_implies_near M δ z.im w.im h_delta_nonneg ((Complex.abs_im_le_norm z).trans hz)
      ((Complex.abs_im_le_norm w).trans hw) hasFDeriv_im_of_hasDerivAt
    have e : A.multivariate_construction Λ ℓ (mvPoly_from_coloring c - mvPoly_from_coloring c') ((j : ℂ) / (n1 : ℂ))
        ((A.threshold_count ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
          ((2 * scaled_degree_bound_weierstrass_period_bounds ℓ : ℕ) : ℂ))) = z - w := evaluate_subtraction_linearity Λ ℓ _ _ _ _
    rw [e]
    have hsq : ‖z - w‖ ^ 2 < ε ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      have u1 : (z.re - w.re) * (z.re - w.re) < δ ^ 2 := by
        have := sq_lt_sq' (abs_lt.mp h1).1 (abs_lt.mp h1).2
        nlinarith
      have primrec_snd_unpair : (z.im - w.im) * (z.im - w.im) < δ ^ 2 := by
        have := sq_lt_sq' (abs_lt.mp h2).1 (abs_lt.mp h2).2
        nlinarith
      have : 2 * δ ^ 2 ≤ ε ^ 2 := by rw [hδ]; nlinarith
      linarith
    exact (lt_of_pow_lt_pow_left₀ 2 hε0.le hsq).le

end elliptic_torsion_conjecture.weierstrass_period_bounds.lambda_operator_degree_bounds
