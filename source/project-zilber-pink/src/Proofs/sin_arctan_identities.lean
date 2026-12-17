import Mathlib
import Proofs.analytic_derivative_tools

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace approximation_growth_bounds.analysis_matrix_tools
open Finset zero_count_main zero_count_main.A Real Matrix
variable {g : ℕ}

def Q_a_le_J (a : ℝ) : ℝ := a * (√(1 + a * a))⁻¹
def bound_qa_le_j_negation_vector_bounds_3 (a : ℝ) : ℝ := 1 / 3 + a + (1 + a * a) * (√(1 + a * a))⁻¹

theorem one_plus_sq_positive (a : ℝ) : 0 < 1 + a * a := by nlinarith [mul_self_nonneg a]
theorem eq_sin_arctan (a : ℝ) : Q_a_le_J a = sin (arctan a) := by rw [sin_arctan, Q_a_le_J, sq, div_eq_mul_inv]
theorem eq_exp_arsinh (a : ℝ) : bound_qa_le_j_negation_vector_bounds_3 a = 1 / 3 + exp (arsinh a) := by
  rw [exp_arsinh, bound_qa_le_j_negation_vector_bounds_3, sq, ← div_eq_mul_inv, div_sqrt, add_assoc]

theorem abs_lt_one (a : ℝ) : |Q_a_le_J a| < 1 := by
  have h := sqrt_pos.2 (one_plus_sq_positive a)
  rw [Q_a_le_J, ← div_eq_mul_inv, abs_div, abs_of_pos h, div_lt_one h]
  exact lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)

theorem injective_analysis_matrix_tools {a b : ℝ} (h : Q_a_le_J a = Q_a_le_J b) : a = b := by
  rw [eq_sin_arctan, eq_sin_arctan, sin_arctan, sin_arctan] at h
  exact arctan_injective (by rw [arctan_eq_arcsin, arctan_eq_arcsin, h])

theorem opaque_fn_surjective_onto_interval {c u : ℝ} (h : |u| < c) : ∃ a, c * Q_a_le_J a = u := by
  have c0 := (abs_nonneg u).trans_lt h
  have k : |u / c| < 1 := by rwa [abs_div, abs_of_pos c0, div_lt_one c0]
  rw [abs_lt] at k
  refine ⟨tan (arcsin (u / c)), ?_⟩
  rw [eq_sin_arctan, arctan_tan (neg_pi_div_two_lt_arcsin.2 k.1) (arcsin_lt_pi_div_two.2 k.2), sin_arcsin k.1.le k.2.le,
    mul_div_cancel₀ _ c0.ne']

theorem opaque_fn_scaled_bound {c : ℝ} (h : 0 ≤ c) (a : ℝ) : |c * Q_a_le_J a| ≤ c := by
  rw [abs_mul, abs_of_nonneg h]; exact mul_le_of_le_one_right h (abs_lt_one a).le

theorem opaque_fn2_lower_bound (a : ℝ) : 1 / 3 < bound_qa_le_j_negation_vector_bounds_3 a := by rw [eq_exp_arsinh]; linarith [exp_pos (arsinh a)]
theorem opaque_fn2_inverse_bounds (a : ℝ) : 0 < (bound_qa_le_j_negation_vector_bounds_3 a)⁻¹ ∧ (bound_qa_le_j_negation_vector_bounds_3 a)⁻¹ < 3 :=
  ⟨inv_pos.2 (by linarith [opaque_fn2_lower_bound a]), inv_lt_of_inv_lt₀ three_pos (by linarith [opaque_fn2_lower_bound a])⟩

def psi_alpha (l : bound_predicate g) (a : ℝ) : ℝ :=
  l.elim (fun _ => 3 / 4 * Q_a_le_J a) fun p => if p.1.1 = p.1.2 then (bound_qa_le_j_negation_vector_bounds_3 a)⁻¹ / 2 - 1 else 3 / 4 * Q_a_le_J a
def preserves_mem (x : bound_predicate g → ℝ) : bound_predicate g → ℝ := fun l => tan (π / 2 * psi_alpha l (x l))

theorem tangent_transform_eval_at_point (x : bound_predicate g → ℝ) (l : bound_predicate g) : coefficient_true_branch (preserves_mem x l) = psi_alpha l (x l) := by
  have h := fun a => (opaque_fn_scaled_bound (c := 3 / 4) (by norm_num) a).trans_lt (show (3 / 4 : ℝ) < 1 by norm_num)
  refine scaled_arctan_tan_inverse ?_
  rcases l with p | p
  · exact h _
  · simp only [psi_alpha, Sum.elim_inr]
    split_ifs
    exacts [abs_lt.2 ⟨by linarith [(opaque_fn2_inverse_bounds (x (.inr p))).1], by linarith [(opaque_fn2_inverse_bounds (x (.inr p))).2]⟩, h _]

theorem tangent_transform_injective {x y : bound_predicate g → ℝ} (h : preserves_mem x = preserves_mem y) : x = y := funext fun l => by
  have k := (tangent_transform_eval_at_point x l).symm.trans (h ▸ tangent_transform_eval_at_point y l)
  rcases l with p | p
  · exact injective_analysis_matrix_tools (mul_left_cancel₀ (by norm_num) k)
  · simp only [psi_alpha, Sum.elim_inr] at k
    split_ifs at k
    · have : bound_qa_le_j_negation_vector_bounds_3 (x (.inr p)) = bound_qa_le_j_negation_vector_bounds_3 (y (.inr p)) := inv_injective (by linarith)
      rw [eq_exp_arsinh, eq_exp_arsinh] at this
      exact arsinh_injective (exp_injective (add_left_cancel this))
    · exact injective_analysis_matrix_tools (mul_left_cancel₀ (by norm_num) k)

theorem edge_eval_inl_formula (p : principal_element_conditions g) (x : bound_predicate g → ℝ) : off_diag_param p (preserves_mem x) = 3 / 4 * Q_a_le_J (x (.inl p)) := tangent_transform_eval_at_point x _
theorem edge_eval_inr_formula {i j : Fin g} (h : i < j) (x : bound_predicate g → ℝ) : nonunit_iff_valuation_lt_one i j (preserves_mem x) = 3 / 4 * Q_a_le_J (x (.inr ⟨(i, j), h.le⟩)) := by
  rw [nonunit_iff_valuation_lt_one, dif_pos h]; exact (tangent_transform_eval_at_point x _).trans (if_neg h.ne)
theorem diagonal_eval_formula (i : Fin g) (x : bound_predicate g → ℝ) : threshold_count i (preserves_mem x) = (bound_qa_le_j_negation_vector_bounds_3 (x (.inr ⟨(i, i), le_rfl⟩)))⁻¹ := by
  rw [threshold_count, dif_pos i.2]
  simp only [tangent_transform_eval_at_point, psi_alpha, Sum.elim_inr, if_true, Fin.eta]
  ring

theorem diag_adj_product_identity (t : bound_predicate g → ℝ) (i : Fin g) : threshold_count i t * indicator_vec i t = (exp_decay_factor i t)⁻¹ := by
  rw [indicator_vec, partial_product_recurrence, mul_inv, mul_left_comm, mul_inv_cancel₀ (factor_bounds _ t).1.ne', mul_one]

theorem adjacent_ratio_bounds (x : bound_predicate g → ℝ) : (∀ i j : Fin g, (i : ℕ) + 1 = j → indicator_vec i (preserves_mem x) ≤ 3 * indicator_vec j (preserves_mem x)) ∧
    ∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ indicator_vec i (preserves_mem x) := by
  have k : ∀ j : Fin g, (exp_decay_factor j (preserves_mem x))⁻¹ ≤ 3 * indicator_vec j (preserves_mem x) := fun j => by
    rw [← diag_adj_product_identity, diagonal_eval_formula]; exact mul_le_mul_of_nonneg_right (opaque_fn2_inverse_bounds _).2.le ((mv_poly_has_growth_bound _).pos j).le
  refine ⟨fun i j h => by have := k j; rwa [← h] at this, fun i h => ?_⟩
  have := k i
  rw [h, show exp_decay_factor 0 (preserves_mem x) = 1 from rfl, inv_one] at this
  linarith

theorem main_existence_theorem_analysis_matrix_tools {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : principal_element_conditions g → ℝ) (hX : ∀ p, |X p| < 3 / 4)
    (n1 : ∀ i, ν i i = 1) (shift_two : ∀ i j, i < j → |ν i j| ≤ 1 / 2) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i)
    (hη : ∀ i, 8 * η ≤ d i) (h : ∀ i j, i ≤ j → |closure_implies_universe_membership Y i j - d i * ν i j| ≤ η) :
    ∃ x, (∀ p, off_diag_param p (preserves_mem x) = X p) ∧ ∀ i j, i ≤ j → point_y_coordinate i j (preserves_mem x) = Y i j := by
  obtain ⟨t, a1, a2, a3⟩ := existence_of_approximating_solution X (fun p => (hX p).trans (by norm_num)) n1 shift_two d0 d1 d2 hη h
  have w : ∀ i, d i - η ≤ indicator_vec i t ∧ indicator_vec i t ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1, ← a2] at this
    constructor <;> linarith [this.1, this.2]
  have k : ∀ l, ∃ a, psi_alpha l a = coefficient_true_branch (t l) := by
    rintro (p | ⟨⟨i, j⟩, hij⟩)
    · exact opaque_fn_surjective_onto_interval (show |off_diag_param p t| < _ from a1 p ▸ hX p)
    rcases hij.eq_or_lt with e | l
    · obtain rfl : i = j := e
      have minimum_exponential_sum_implies_zero_derivative : threshold_count i t < 3 := lt_of_mul_lt_mul_right (a := indicator_vec i t) (by
        rw [diag_adj_product_identity]
        obtain ⟨_ | k, hk⟩ := i
        · rw [show exp_decay_factor _ t = 1 from rfl, inv_one]; linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]
        · have hk' := Nat.lt_of_succ_lt hk
          change indicator_vec ⟨k, hk'⟩ t < _
          linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩])
        ((mv_poly_has_growth_bound t).pos i).le
      have fin24_to_fin4_integer_table : 0 < (threshold_count i t)⁻¹ - 1 / 3 := by rw [sub_pos, one_div]; exact inv_strictAnti₀ (factor_bounds _ t).1 minimum_exponential_sum_implies_zero_derivative
      refine ⟨sinh (log ((threshold_count i t)⁻¹ - 1 / 3)), ?_⟩
      simp only [psi_alpha, Sum.elim_inr, if_true]
      rw [eq_exp_arsinh, arsinh_sinh, exp_log fin24_to_fin4_integer_table, add_sub_cancel, inv_inv, threshold_count, dif_pos i.2]
      ring
    · have l : i < j := l
      have e := cholesky_exact (teichm_ller_lift t) (mv_poly_has_growth_bound t).pos (fun i j l => (a3 i j l).symm) i j hij
      have b := abs_sub_abs_le_abs_sub (closure_implies_universe_membership Y i j) (d i * ν i j)
      have c := h i j hij
      rw [e] at b c
      rw [abs_mul, abs_mul, abs_of_pos (d0 i), abs_of_pos ((mv_poly_has_growth_bound t).pos i)] at b
      have : |nonunit_iff_valuation_lt_one i j t| < 3 / 4 := lt_of_mul_lt_mul_left (a := indicator_vec i t) (by
        linarith [(w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (shift_two i j l) (d0 i).le]) ((mv_poly_has_growth_bound t).pos i).le
      rw [nonunit_iff_valuation_lt_one, dif_pos l] at this
      simp only [psi_alpha, Sum.elim_inr, if_neg l.ne]
      exact opaque_fn_surjective_onto_interval this
  choose x hx using k
  obtain rfl : preserves_mem x = t := funext fun l => scaled_arctan_injective ((tangent_transform_eval_at_point x l).trans (hx l))
  exact ⟨x, a1, a3⟩

theorem matrix_vector_bound {Y : Matrix (Fin g) (Fin g) ℝ} {N ε : ℝ} (triangular_action_conditions : 0 < N) (h1 : ∀ i, 1 < N * Y i i)
    (h2 : ∀ m : Fin g → ℝ, m ≠ 0 → ∑ i, Y i i * m i ^ 2 < N * (m ⬝ᵥ Y *ᵥ m)) {m : Fin g → ℝ} (h : ∀ i, |(Y *ᵥ m) i| ≤ ε)
    (i : Fin g) : |m i| ≤ N ^ 2 * (g * ε) := by
  obtain ⟨a, -, ha⟩ := exists_max_image univ (fun j => |m j|) ⟨i, mem_univ i⟩
  have e0 := (abs_nonneg _).trans (h i)
  refine (ha i (mem_univ i)).trans ?_
  rcases eq_or_ne (m a) 0 with z | z
  · rw [z, abs_zero]; positivity
  have matrix_right_inverse := h2 m fun e => z (congrFun e a)
  have matrix_left_inverse := single_le_sum (f := fun i => Y i i * m i ^ 2) (fun i _ => mul_nonneg
    ((mul_pos_iff_of_pos_left triangular_action_conditions).1 (one_pos.trans (h1 i))).le (sq_nonneg _)) (mem_univ a)
  have unit_shift_lemma : m ⬝ᵥ Y *ᵥ m ≤ g * (|m a| * ε) := (le_abs_self _).trans (sum_abs_bound_analysis_matrix_tools univ (by positivity) fun j _ =>
    (abs_mul _ _).trans_le (mul_le_mul (ha j (mem_univ j)) (h j) (abs_nonneg _) (abs_nonneg _)))
  have pair_four_eq_neg_2 := mul_le_mul_of_nonneg_left ((matrix_left_inverse.trans matrix_right_inverse.le).trans (mul_le_mul_of_nonneg_left unit_shift_lemma triangular_action_conditions.le)) triangular_action_conditions.le
  have K_difference_in_span := mul_le_mul_of_nonneg_right (h1 a).le (sq_nonneg (m a))
  rw [← sq_abs] at pair_four_eq_neg_2 K_difference_in_span
  exact le_of_mul_le_mul_left (by linarith) (abs_pos.2 z)

section
variable {ι : Type} {L : List (bracket_structure ι)} (hL : ∀ l, (fun x : ι → ℝ => (√(1 + x l * x l))⁻¹) ∈ L)
include hL

theorem scaled_basis_function_in_weight_space (c : ℝ) (l : ι) : (fun x => c * Q_a_le_J (x l)) ∈ W L ^ 2 :=
  Submodule.smul_mem _ c (A.mul_mem_weierstrass_pow ((pow_one (W L)).ge (co_output_in_cone l)) (w_of_EE_identity (hL l)))

theorem basis_function_in_weight_space_three (l : ι) : (fun x => bound_qa_le_j_negation_vector_bounds_3 (x l)) ∈ W L ^ 3 :=
  have c := (pow_one (W L)).ge (co_output_in_cone l)
  add_mem (add_mem (coeq_mem_span _) (up (by norm_num) c)) (A.mul_mem_weierstrass_pow (add_mem (coeq_mem_span 1) (A.mul_mem_weierstrass_pow c c)) (w_of_EE_identity (hL l)))

theorem composed_function_in_weight_space (e : bound_predicate g → ι) (i j : Fin g) : (fun x => point_y_coordinate i j (preserves_mem (x ∘ e))) ∈ W L ^ (3 * g + 2 + 2) := by
  have a : ∀ i j, (fun x => nonunit_iff_valuation_lt_one i j (preserves_mem (x ∘ e))) ∈ W L ^ 2 := fun i j => by
    by_cases h : i < j
    · simp only [edge_eval_inr_formula h]; exact scaled_basis_function_in_weight_space hL _ _
    · rw [nonunit_iff_valuation_lt_one, dif_neg h]; exact coeq_mem_span _
  have b : ∀ k ≤ g, (fun x => (exp_decay_factor k (preserves_mem (x ∘ e)))⁻¹) ∈ W L ^ (3 * k) := fun k hk => by
    induction k with
    | zero => exact coeq_mem_span (1 : ℝ)⁻¹
    | succ k ih =>
      simp only [partial_product_recurrence, mul_inv, diagonal_eval_formula ⟨k, hk⟩, inv_inv]
      exact A.mul_mem_weierstrass_pow (ih (Nat.le_of_succ_le hk)) (basis_function_in_weight_space_three hL _)
  have c : (fun x => point_y_coordinate i j (preserves_mem (x ∘ e))) =
      ∑ k : Fin g, (fun x => (exp_decay_factor (k + 1) (preserves_mem (x ∘ e)))⁻¹) * (fun x => nonunit_iff_valuation_lt_one k i (preserves_mem (x ∘ e))) * fun x => nonunit_iff_valuation_lt_one k j (preserves_mem (x ∘ e)) :=
    funext fun x => by simp [point_y_coordinate, gram_matrix_analysis_matrix_tools, indicator_vec]
  rw [c]
  exact sum_mem fun k _ => A.mul_mem_weierstrass_pow (A.mul_mem_weierstrass_pow (up (Nat.mul_le_mul_left 3 k.2) (b _ k.2)) (a k i)) (a k j)

theorem inverse_sqrt_function_witnesses_property [Fintype ι] [DecidableEq ι] (h : ∀ f ∈ L, ∃ l, (fun x : ι → ℝ => (√(1 + x l * x l))⁻¹) = f) : list_is_alpha_good 4 L := by
  intro f hf
  obtain ⟨l, rfl⟩ := h f hf
  have p := fun a => (sqrt_pos.2 (one_plus_sq_positive a)).ne'
  refine ⟨fun k => (ContDiff.sqrt (by fun_prop) fun x => (one_plus_sq_positive _).ne').inv fun x => p _, fun j => ?_⟩
  have d : ∀ a : ℝ, HasDerivAt (fun a : ℝ => (√(1 + a * a))⁻¹)
      (-(a * ((√(1 + a * a))⁻¹ * ((√(1 + a * a))⁻¹ * (√(1 + a * a))⁻¹)))) a := fun a =>
    (((((hasDerivAt_id' a).fun_mul (hasDerivAt_id' a)).const_add 1).sqrt (one_plus_sq_positive a).ne').fun_inv (p a)).congr_deriv (by
      have := p a
      field_simp
      ring)
  have w := w_of_EE_identity (hL l)
  refine Set.mem_of_eq_of_mem (funext fun x => (chain_rule_fderiv (u := fun x => x l) (differentiableAt_apply l x) (d (x l)) _).trans
    (congrArg _ (DFunLike.congr_fun (hasFDerivAt_apply l x).fderiv _))) ?_
  exact A.mul_mem_weierstrass_pow (D' := 0) (neg_mem (A.mul_mem_weierstrass_pow ((pow_one (W L)).ge (co_output_in_cone l)) (A.mul_mem_weierstrass_pow w (A.mul_mem_weierstrass_pow w w)))) (coeq_mem_span _)
end

end approximation_growth_bounds.analysis_matrix_tools
