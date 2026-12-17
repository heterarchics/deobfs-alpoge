import Mathlib
import Proofs.analytic_derivative_tools

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace approximation_growth_bounds.analysis_matrix_tools
open Finset zero_count_main zero_count_main.A Real
variable {g : ℕ}

theorem existence_of_interpolant {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : principal_element_conditions g → ℝ) (hX : ∀ p, |X p| < 1)
    (n1 : ∀ i, ν i i = 1) (shift_two : ∀ i j, i < j → |ν i j| ≤ 3 / 4) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 3 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ d i)
    (hη : ∀ i, 16 * η ≤ d i) (h : ∀ i j, i ≤ j → |closure_implies_universe_membership Y i j - d i * ν i j| ≤ η) :
    ∃ t, (∀ p, off_diag_param p t = X p) ∧ (∀ i, indicator_vec i t = closure_implies_universe_membership Y i i) ∧ ∀ i j, i ≤ j → point_y_coordinate i j t = Y i j := by
  have w : ∀ i, d i - η ≤ closure_implies_universe_membership Y i i ∧ closure_implies_universe_membership Y i i ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1] at this
    constructor <;> linarith [this.1, this.2]
  have w_is_grade_zero : ∀ i, 0 < closure_implies_universe_membership Y i i := fun i => by linarith [(w i).1, hη i, d0 i]
  let D : ℕ → ℝ := fun k => k.casesOn 1 fun k => if h : k < g then closure_implies_universe_membership Y ⟨k, h⟩ ⟨k, h⟩ else 1
  have D1 : ∀ i : Fin g, D (i + 1) = closure_implies_universe_membership Y i i := fun i => dif_pos i.2
  have D2 : ∀ i : Fin g, 0 < D i ∧ D i < 4 * closure_implies_universe_membership Y i i := by
    rintro ⟨_ | k, hk⟩
    · exact ⟨one_pos, show (1 : ℝ) < _ by linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]⟩
    · have hk' := Nat.lt_of_succ_lt hk
      rw [show D (⟨k + 1, hk⟩ : Fin g) = _ from D1 ⟨k, hk'⟩]
      exact ⟨w_is_grade_zero _, by linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩]⟩
  let t : bound_predicate g → ℝ := fun l => tan (π / 2 * l.elim X fun p =>
    if p.1.1 = p.1.2 then D p.1.1 / closure_implies_universe_membership Y p.1.1 p.1.1 / 2 - 1 else closure_implies_universe_membership Y p.1.1 p.1.2 / closure_implies_universe_membership Y p.1.1 p.1.1)
  have r : ∀ i : Fin g, threshold_count i t = D i / closure_implies_universe_membership Y i i := fun i => by
    have a := div_pos (D2 i).1 (w_is_grade_zero i)
    have b := (div_lt_iff₀ (w_is_grade_zero i)).2 (D2 i).2
    rw [threshold_count, dif_pos i.2]
    simp only [t, Sum.elim_inr, if_true, Fin.eta]
    rw [scaled_arctan_tan_inverse (abs_lt.2 ⟨by linarith, by linarith⟩)]
    ring
  have e : ∀ k ≤ g, exp_decay_factor k t = (D k)⁻¹ := fun k hk => by
    induction k with
    | zero => exact inv_one.symm
    | succ k ih =>
      rw [partial_product_recurrence, ih (Nat.le_of_succ_le hk), r ⟨k, hk⟩, D1 ⟨k, hk⟩, div_eq_mul_inv, inv_mul_cancel_left₀ (D2 ⟨k, hk⟩).1.ne']
  have e1 : ∀ i, indicator_vec i t = closure_implies_universe_membership Y i i := fun i => by rw [indicator_vec, e _ i.2, inv_inv, D1]
  have e2 : ∀ i j, i ≤ j → nonunit_iff_valuation_lt_one i j t = closure_implies_universe_membership Y i j / closure_implies_universe_membership Y i i := fun i j hij => by
    rcases hij.eq_or_lt with rfl | l
    · rw [div_self (w_is_grade_zero i).ne']; exact (teichm_ller_lift t).one i
    · rw [nonunit_iff_valuation_lt_one, dif_pos l]
      simp only [t, Sum.elim_inr, if_neg l.ne]
      refine scaled_arctan_tan_inverse ?_
      have a := abs_sub_abs_le_abs_sub (closure_implies_universe_membership Y i j) (d i * ν i j)
      rw [abs_mul, abs_of_pos (d0 i)] at a
      rw [abs_div, abs_of_pos (w_is_grade_zero i), div_lt_one (w_is_grade_zero i)]
      linarith [h i j hij, (w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (shift_two i j l) (d0 i).le]
  refine ⟨t, fun p => scaled_arctan_tan_inverse (hX p), e1, fun i j hij => ?_⟩
  rw [point_y_coordinate, gram_matrix_split (teichm_ller_lift t), e1, e2 i j hij, mul_div_cancel₀ _ (w_is_grade_zero i).ne', alt_pair_fiber_at_most_two, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
  refine sum_congr rfl fun k hk => ?_
  have hk := (mem_Iio.1 hk).le
  rw [e1, e2 k i hk, e2 k j (hk.trans hij), mul_div_cancel₀ _ (w_is_grade_zero k).ne', mul_div_assoc]

theorem derivative_implies_b_zero {a b : ℝ} (h : HasDerivAt (fun s : ℝ => coefficient_true_branch (a + s * b)) 0 0) : b = 0 := by
  have k := ((((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).arctan.const_mul (2 / π)).unique h
  have p : (2 / π) * (1 / (1 + (a + id 0 * b) ^ 2)) ≠ 0 := by positivity
  exact (mul_eq_zero.1 (by linarith : (2 / π) * (1 / (1 + (a + id 0 * b) ^ 2)) * b = 0)).resolve_left p

def representable_by_polynomial (t ξ : bound_predicate g → ℝ) (f : bracket_structure (bound_predicate g)) : Prop := HasDerivAt (fun s : ℝ => f (t + s • ξ)) 0 0

theorem vanishing_derivative_implies_zero_direction {t ξ : bound_predicate g → ℝ} (h : ∀ p, HasDerivAt (fun s : ℝ => reindexed_product_function (t + s • ξ) p) 0 0) : ξ = 0 := by
  have mul : ∀ {f f'}, representable_by_polynomial t ξ f → representable_by_polynomial t ξ f' → representable_by_polynomial t ξ fun x => f x * f' x := fun a b => (HasDerivAt.mul a b).congr_deriv (by simp)
  have inv : ∀ {f}, representable_by_polynomial t ξ f → (∀ x, f x ≠ 0) → representable_by_polynomial t ξ fun x => (f x)⁻¹ := fun a b => (HasDerivAt.inv a (b _)).congr_deriv (by simp)
  have y : ∀ i j, i ≤ j → representable_by_polynomial t ξ (point_y_coordinate i j) := fun i j l => by
    simpa [representable_by_polynomial, reindexed_product_function, Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (h ⟨(i, j), l⟩)
  have k : ∀ i, representable_by_polynomial t ξ (indicator_vec i) ∧ ∀ j, i ≤ j → representable_by_polynomial t ξ (nonunit_iff_valuation_lt_one i j) := fun i => by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
    have a : ∀ j, i ≤ j → representable_by_polynomial t ξ fun x => indicator_vec i x * nonunit_iff_valuation_lt_one i j x := fun j l => by
      have e : (fun x => indicator_vec i x * nonunit_iff_valuation_lt_one i j x) = fun x => point_y_coordinate i j x - ∑ k ∈ Iio i, indicator_vec k x * nonunit_iff_valuation_lt_one k i x * nonunit_iff_valuation_lt_one k j x :=
        funext fun x => by rw [point_y_coordinate, gram_matrix_split (teichm_ller_lift x), add_sub_cancel_right]
      rw [e]
      have m : ∀ k ∈ Iio i, representable_by_polynomial t ξ fun x => indicator_vec k x * nonunit_iff_valuation_lt_one k i x * nonunit_iff_valuation_lt_one k j x := fun k hk =>
        have hk := mem_Iio.1 hk
        mul (mul (ih k hk).1 ((ih k hk).2 i hk.le)) ((ih k hk).2 j (hk.le.trans l))
      exact (HasDerivAt.fun_sub (y i j l) (HasDerivAt.fun_sum m)).congr_deriv (by simp)
    have b : representable_by_polynomial t ξ (indicator_vec i) := by simpa only [(teichm_ller_lift _).one, mul_one] using a i le_rfl
    exact ⟨b, fun j l => by
      simpa only [inv_mul_cancel_left₀ ((mv_poly_has_growth_bound _).pos i).ne'] using mul (inv b fun x => ((mv_poly_has_growth_bound x).pos i).ne') (a j l)⟩
  have e : ∀ n ≤ g, representable_by_polynomial t ξ (exp_decay_factor n) := fun n hn => by
    cases n with
    | zero => exact hasDerivAt_const _ (1 : ℝ)
    | succ n => simpa only [indicator_vec, inv_inv] using inv (k ⟨n, hn⟩).1 fun x => ((mv_poly_has_growth_bound x).pos _).ne'
  funext l
  rcases l with p | ⟨⟨i, j⟩, hij⟩
  · exact derivative_implies_b_zero (a := t (.inl p)) (by
      simpa [reindexed_product_function, off_diag_param, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (h p))
  rcases hij.eq_or_lt with q | l
  · obtain rfl : i = j := q
    have r := mul (inv (e i i.2.le) fun x => (partial_product_positive _ x).ne') (e (i + 1) i.2)
    simp only [partial_product_recurrence, inv_mul_cancel_left₀ (partial_product_positive _ _).ne', threshold_count, dif_pos i.2] at r
    exact derivative_implies_b_zero (a := t (.inr ⟨(i, i), hij⟩)) (by simpa using (HasDerivAt.sub_const 2 r).const_mul (1 / 2 : ℝ))
  · have r := (k i).2 j hij
    rw [nonunit_iff_valuation_lt_one, dif_pos (show i < j from l)] at r
    exact derivative_implies_b_zero r

end approximation_growth_bounds.analysis_matrix_tools
