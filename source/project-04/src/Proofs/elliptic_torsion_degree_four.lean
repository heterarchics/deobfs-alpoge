import Proofs.height_comparison_framework
import Proofs.torsion_height_conjecture

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.compatible_valuation_family_structure
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

namespace dirichlet_l_function_rh

theorem dbl_iteration_scalar_multiple {K : Type} [Field K] {de : ℕ} (f : coprime_homogeneous_pair K de) (x : Option K) (n : ℕ) :
    ∃ c : K, c ≠ 0 ∧ f.base_tag_true^[n] (option_to_vector x) = c • option_to_vector ((mapped_sub f)^[n] x) := by
  obtain ⟨-, -, -, -, -, -, -, ne, joint_filter⟩ := M.some_property_instance_fraction_ring K de f
  induction n with
  | zero => exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  | succ n ih =>
    obtain ⟨c, hc, e⟩ := ih
    obtain ⟨a, ha, e'⟩ := valuation_ring_structure.kernel_eq_image_pi_smul (ne _ (valuation_ring_structure.vector_x_one_ne_zero ((mapped_sub f)^[n] x)))
    refine ⟨c ^ de * a⁻¹, mul_ne_zero (pow_ne_zero _ hc) (inv_ne_zero ha), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, joint_filter, mapped_sub.eq_1 f ((mapped_sub f)^[n] x), e', smul_smul,
      inv_mul_cancel_right₀ ha]

theorem periodicity_of_doubling_map {K : Type} [Field K] {de : ℕ} (f : coprime_homogeneous_pair K de) (x : Option K) {m n : ℕ} (h : m ≠ n)
    (e : (mapped_sub f)^[m] x = (mapped_sub f)^[n] x) : is_periodic_point_height_comparison_framework f x := by
  wlog hmn : m < n generalizing m n
  · exact this h.symm e.symm (by omega)
  obtain ⟨a, ha, e₁⟩ := dbl_iteration_scalar_multiple f x m
  obtain ⟨b, hb, e₂⟩ := dbl_iteration_scalar_multiple f x n
  exact ⟨m, n, hmn, b * a⁻¹, mul_ne_zero hb (inv_ne_zero ha), by rw [e₁, e₂, e, smul_smul, inv_mul_cancel_right₀ ha]⟩

theorem covering_number_bound_conjecture (de : ℕ) : polynomial_height_bound_conjecture de := by
  intro hde sigma_tendsto_at_top
  obtain ⟨c, hc, h⟩ := derivation_coefficient_uniqueness de hde sigma_tendsto_at_top
  have t := instance_m0
  have le_mul_of_pos := t.implication_chain t.m0 (t.double_poly_map anonymous_instance_construction.four_element_fin_vector t.m0)
  obtain ⟨C, -, implication_chain⟩ := le_mul_of_pos de hde
  refine ⟨2 * c, fun K _ _ f x hx => ?_⟩
  have s0 : 0 ≤ size f := (Nat.cast_nonneg _).trans (t.injective_derivative_and_divisibility_imply_size_preserving_reduction le_mul_of_pos (t.galois_division_valuation t.m0 le_mul_of_pos) de hde K f ∅).1
  have h := h K f
  rw [← Nat.cast_pow, ← Nat.cast_mul] at h
  have valuation_bound_submodule : 0 < c * finrank ℚ K ^ 1080 := Nat.mul_pos hc (pow_pos finrank_pos _)
  rw [mul_assoc]
  generalize c * finrank ℚ K ^ 1080 = N at h valuation_bound_submodule ⊢
  have D1 : (1 : ℝ) ≤ de := by exact_mod_cast (by omega : 1 ≤ de)
  have ht : ∀ n, dynamical_height f ((mapped_sub f)^[n] x) = (de : ℝ) ^ n * dynamical_height f x := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', map_eval_eq_eval_map, mapped_sub.eq_1 f ((mapped_sub f)^[n] x),
        (implication_chain K f _ ((t.m0 K de f).2.2.2.2.2.2.2.1 _ (valuation_ring_structure.vector_x_one_ne_zero _))).2.2.2.2.2, (implication_chain K f _ (valuation_ring_structure.vector_x_one_ne_zero _)).2.2.2.1,
        ← map_eval_eq_eval_map, ih, pow_succ', mul_assoc]
  by_contra hn
  have := h ((range (N + 1)).image fun n => (mapped_sub f)^[n] x) fun y hy => by
    obtain ⟨n, hn', rfl⟩ := mem_image.1 hy
    have p : (0 : ℝ) < (de : ℝ) ^ N := by positivity
    rw [ht]
    calc _ ≤ (de : ℝ) ^ N * (size f / de ^ (2 * N)) := mul_le_mul (pow_le_pow_right₀ D1 (Nat.lt_succ_iff.1
          (mem_range.1 hn'))) (not_le.1 hn).le (implication_chain K f _ (valuation_ring_structure.vector_x_one_ne_zero x)).2.1 p.le
      _ = size f / de ^ N := by rw [two_mul, pow_add, ← mul_div_assoc, mul_div_mul_left _ _ p.ne']
      _ ≤ _ := div_le_div_of_nonneg_left s0 (Nat.cast_pos.2 valuation_bound_submodule)
          (by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < de)).le)
  rw [card_image_of_injective _ fun m n e => by_contra fun hmn => hx (periodicity_of_doubling_map f x hmn e), card_range,
    Nat.cast_le] at this
  omega

open MvPolynomial in
def duplication_map_weierstrass {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] : coprime_homogeneous_pair K 4 where
  F := M.submodule_x 4 ![-W.b₈, -2 * W.b₆, -W.b₄, 0, 1]
  G := M.submodule_x 4 ![W.b₆, 2 * W.b₄, W.b₂, 4, 0]
  is_homogeneous_3 := M.homogeneous_poly_is_homogeneous_diophantine_approximation_main_2 _ _
  is_homogeneous_2 := M.homogeneous_poly_is_homogeneous_diophantine_approximation_main_2 _ _
  lie_module_property v fatou_component := by
    by_contra hn
    push Not at hn
    rw [M.homogeneous_poly_aeval, M.homogeneous_poly_aeval] at hn
    refine (W.map (algebraMap K (AlgebraicClosure K))).addSubMap_ne_zero (x := ![v 0 ^ 2, 2 * v 0 * v 1, v 1 ^ 2])
      (fun h => fatou_component (funext fun i => ?_)) (funext fun i => ?_)
    · fin_cases i
      · exact pow_eq_zero_iff two_ne_zero |>.1 (congrFun h 0)
      · exact pow_eq_zero_iff two_ne_zero |>.1 (congrFun h 2)
    · obtain ⟨h₁, h₂⟩ := hn
      simp [Fin.sum_univ_five, map_ofNat] at h₁ h₂
      fin_cases i <;> simp [WeierstrassCurve.addSubMap]
      · linear_combination h₁
      · linear_combination h₂
      · ring

theorem duplication_map_explicit_formula {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] (x z : K) : (duplication_map_weierstrass W).base_tag_true ![x, z] =
    ![x ^ 4 - W.b₄ * x ^ 2 * z ^ 2 - 2 * W.b₆ * x * z ^ 3 - W.b₈ * z ^ 4,
      4 * x ^ 3 * z + W.b₂ * x ^ 2 * z ^ 2 + 2 * W.b₄ * x * z ^ 3 + W.b₆ * z ^ 4] := by
  rw [coprime_homogeneous_pair.base_tag_true, duplication_map_weierstrass]
  simp only [M.homogeneous_poly_eval]
  congr 1
  · simp [Fin.sum_univ_five]; ring
  · congr 1; simp [Fin.sum_univ_five]; ring

open WeierstrassCurve.Affine in
theorem duplication_map_is_point_addition {K : Type} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point) :
    mapped_sub (duplication_map_weierstrass W) (slope_from_pair P.xRep) = slope_from_pair (P + P).xRep := by
  cases P with
  | zero =>
    change mapped_sub (duplication_map_weierstrass W) (slope_from_pair (option_to_vector none)) = slope_from_pair ((0 : W.toAffine.Point) + 0).xRep
    rw [valuation_ring_structure.option_to_value_roundtrip, add_zero, mapped_sub, option_to_vector, duplication_map_explicit_formula, Point.xRep_zero]
    simp [slope_from_pair]
  | some x y h =>
    have e := (equation_iff x y).1 h.1
    have g : 4 * x ^ 3 * 1 + W.b₂ * x ^ 2 * 1 ^ 2 + 2 * W.b₄ * x * 1 ^ 3 + W.b₆ * 1 ^ 4 =
        (y - W.toAffine.negY x y) ^ 2 := by
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, negY]
      linear_combination -4 * e
    rw [Point.xRep_some, show ![x, 1] = option_to_vector (some x) from rfl, valuation_ring_structure.option_to_value_roundtrip, mapped_sub, option_to_vector, duplication_map_explicit_formula, g]
    by_cases hy : y = W.toAffine.negY x y
    · rw [Point.add_self_of_Y_eq hy, Point.xRep_zero, ← hy]
      simp [slope_from_pair]
    · have hy' := sub_ne_zero.2 hy
      rw [Point.add_self_of_Y_ne hy, Point.xRep_some, slope_of_Y_ne rfl hy]
      simp only [slope_from_pair, Matrix.cons_val_one, Matrix.cons_val_zero, pow_ne_zero 2 hy', one_ne_zero, if_false, div_one,
        Option.some.injEq, addX]
      field_simp
      simp only [WeierstrassCurve.b₈, WeierstrassCurve.b₄, WeierstrassCurve.b₆, negY]
      linear_combination (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x) * e

theorem torsion_points_card_bound : torsion_point_bound_conjecture := by
  intro sigma_tendsto_at_top
  obtain ⟨c, -, h⟩ := property_height_comparison_framework_3 4 (by norm_num) sigma_tendsto_at_top
  refine ⟨2 * c, fun K _ _ _ W _ T hT => ?_⟩
  have it : ∀ (P : W.toAffine.Point) n, (mapped_sub (duplication_map_weierstrass W))^[n] (slope_from_pair P.xRep) = slope_from_pair (2 ^ n • P).xRep := fun P n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, duplication_map_is_point_addition, pow_succ', mul_smul, two_smul]
  have a := h K (duplication_map_weierstrass W) (T.image fun P => slope_from_pair P.xRep) fun x hx => by
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hx
    obtain ⟨m, -, n, -, hmn, e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo (f := fun n : ℕ => 2 ^ n • P)
      (t := (AddSubmonoid.multiples P : Set W.toAffine.Point)) (fun n _ => ⟨2 ^ n, rfl⟩) (hT P hP).finite_multiples
    exact periodicity_of_doubling_map _ _ hmn (by rw [it, it, e])
  rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le] at a
  have back : ∀ P : W.toAffine.Point, option_to_vector (slope_from_pair P.xRep) = P.xRep := fun P => by
    cases P with
    | zero => exact congrArg option_to_vector (valuation_ring_structure.option_to_value_roundtrip none)
    | some x y h => exact congrArg option_to_vector (valuation_ring_structure.option_to_value_roundtrip (some x))
  have b := card_le_mul_card_image (f := fun P : W.toAffine.Point => slope_from_pair P.xRep) T 2 fun x hx => by
    obtain ⟨P, -, rfl⟩ := mem_image.1 hx
    refine (card_le_card (t := {P, -P}) fun Q hQ => ?_).trans card_le_two
    have := congrArg option_to_vector (mem_filter.1 hQ).2
    rw [back, back] at this
    simpa using WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep this
  rw [mul_assoc]
  exact b.trans (Nat.mul_le_mul_left _ a)

end dirichlet_l_function_rh

end height_comparison_framework.compatible_valuation_family_structure

theorem height_comparison_framework.main_result_restated_2 : height_comparison_framework.torsion_point_bound_conjecture := height_comparison_framework.compatible_valuation_family_structure.dirichlet_l_function_rh.torsion_points_card_bound

theorem height_comparison_framework.polynomial_height_bound_all_degrees (de : ℕ) : height_comparison_framework.polynomial_height_bound_conjecture de := height_comparison_framework.compatible_valuation_family_structure.dirichlet_l_function_rh.covering_number_bound_conjecture de
