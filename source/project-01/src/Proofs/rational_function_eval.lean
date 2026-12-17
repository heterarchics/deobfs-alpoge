import Mathlib
import Proofs.weierstrass_curve_points
import Proofs.isogeny_rational_function_weierstrass

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

open Polynomial

noncomputable section

section polynomial_data_structure

universe u

variable {product_finite_type : Type u} [Field product_finite_type]

theorem algebra_map_polys_to_ratfunc_injective : Function.Injective (algebraMap product_finite_type[X] (RatFunc product_finite_type)) :=
  IsFractionRing.injective product_finite_type[X] (RatFunc product_finite_type)

theorem algebra_map_polys_to_ratfunc_nonzero {q : product_finite_type[X]} (hq : q ≠ 0) : algebraMap product_finite_type[X] (RatFunc product_finite_type) q ≠ 0 :=
  RatFunc.algebraMap_ne_zero hq

theorem rat_func_div_mul_eq (p q : product_finite_type[X]) (hq : q ≠ 0) :
    p * (algebraMap product_finite_type[X] (RatFunc product_finite_type) p / algebraMap product_finite_type[X] (RatFunc product_finite_type) q).denom =
      (algebraMap product_finite_type[X] (RatFunc product_finite_type) p / algebraMap product_finite_type[X] (RatFunc product_finite_type) q).num * q := by
  set z := algebraMap product_finite_type[X] (RatFunc product_finite_type) p / algebraMap product_finite_type[X] (RatFunc product_finite_type) q with hz
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have e : algebraMap product_finite_type[X] (RatFunc product_finite_type) z.num / algebraMap product_finite_type[X] (RatFunc product_finite_type) z.denom = z :=
    RatFunc.num_div_denom z
  rw [hz, div_eq_div_iff (algebra_map_polys_to_ratfunc_nonzero hd) (algebra_map_polys_to_ratfunc_nonzero hq)] at e
  apply algebra_map_polys_to_ratfunc_injective
  simp only [map_mul]
  linear_combination -e

theorem quotient_rule_via_map (p q : product_finite_type[X]) (hq : q ≠ 0) :
    rational_function_derivative_elliptic_torsion_conjecture (algebraMap product_finite_type[X] (RatFunc product_finite_type) p / algebraMap product_finite_type[X] (RatFunc product_finite_type) q) =
      algebraMap product_finite_type[X] (RatFunc product_finite_type) (derivative p * q - p * derivative q) /
        algebraMap product_finite_type[X] (RatFunc product_finite_type) q ^ 2 := by
  have h1 := rat_func_div_mul_eq p q hq
  set z := algebraMap product_finite_type[X] (RatFunc product_finite_type) p / algebraMap product_finite_type[X] (RatFunc product_finite_type) q with hz
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have h2 := congrArg derivative h1
  simp only [derivative_mul] at h2
  have H1 := congrArg (algebraMap product_finite_type[X] (RatFunc product_finite_type)) h1
  have H2 := congrArg (algebraMap product_finite_type[X] (RatFunc product_finite_type)) h2
  simp only [map_mul, map_add] at H1 H2
  unfold rational_function_derivative_elliptic_torsion_conjecture
  rw [div_eq_div_iff (pow_ne_zero 2 (algebra_map_polys_to_ratfunc_nonzero hd)) (pow_ne_zero 2 (algebra_map_polys_to_ratfunc_nonzero hq))]
  simp only [map_sub, map_mul]
  linear_combination (-(algebraMap product_finite_type[X] (RatFunc product_finite_type) z.denom * algebraMap product_finite_type[X] (RatFunc product_finite_type) q)) * H2 +
    (algebraMap product_finite_type[X] (RatFunc product_finite_type) (derivative z.denom) * algebraMap product_finite_type[X] (RatFunc product_finite_type) q +
      algebraMap product_finite_type[X] (RatFunc product_finite_type) (derivative q) * algebraMap product_finite_type[X] (RatFunc product_finite_type) z.denom) * H1

theorem ratfunc_eval_quotient {L : Type u} [Field L] (φ : product_finite_type →+* L) (a : L) (p q : product_finite_type[X])
    (hq : q.eval₂ φ a ≠ 0) :
    RatFunc.eval φ a (algebraMap product_finite_type[X] (RatFunc product_finite_type) p / algebraMap product_finite_type[X] (RatFunc product_finite_type) q) =
      p.eval₂ φ a / q.eval₂ φ a := by
  have zero_character_bounded_denominator : q ≠ 0 := by rintro rfl; simp at hq
  have h1 := rat_func_div_mul_eq p q zero_character_bounded_denominator
  set z := algebraMap product_finite_type[X] (RatFunc product_finite_type) p / algebraMap product_finite_type[X] (RatFunc product_finite_type) q with hz
  have e := congrArg (eval₂ φ a) h1
  simp only [eval₂_mul] at e
  have hden : z.denom.eval₂ φ a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e
    have hn : z.num.eval₂ φ a = 0 := by
      rcases mul_eq_zero.mp e.symm with h | h
      · exact h
      · exact absurd h hq
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom z
    have := congrArg (eval₂ φ a) huv
    simp [eval₂_mul, eval₂_add, h0, hn] at this
  unfold RatFunc.eval
  rw [div_eq_div_iff hden hq]
  linear_combination -e

def ratfunc_eval_and_deriv_pair {L : Type u} [Field L] (φ : product_finite_type →+* L) (a : L) (z : RatFunc product_finite_type) (v w : L) : Prop :=
  ∃ p q : product_finite_type[X], q.eval₂ φ a ≠ 0 ∧
    z = algebraMap product_finite_type[X] (RatFunc product_finite_type) p / algebraMap product_finite_type[X] (RatFunc product_finite_type) q ∧
    v = p.eval₂ φ a / q.eval₂ φ a ∧
    w = (derivative p * q - p * derivative q).eval₂ φ a / q.eval₂ φ a ^ 2

theorem ratfunc_eval_and_deriv_pair.eval_homogeneous {L : Type u} [Field L] {φ : product_finite_type →+* L} {a : L} {z : RatFunc product_finite_type} {v w : L}
    (h : ratfunc_eval_and_deriv_pair φ a z v w) : RatFunc.eval φ a z = v ∧ RatFunc.eval φ a (rational_function_derivative_elliptic_torsion_conjecture z) = w := by
  obtain ⟨p, q, hq, rfl, rfl, rfl⟩ := h
  have zero_character_bounded_denominator : q ≠ 0 := by rintro rfl; simp at hq
  refine ⟨ratfunc_eval_quotient φ a p q hq, ?_⟩
  rw [quotient_rule_via_map p q zero_character_bounded_denominator, ← map_pow, ratfunc_eval_quotient φ a _ _ (by rw [eval₂_pow]; exact pow_ne_zero 2 hq),
    eval₂_pow]

theorem ratfunc_eval_and_deriv_pair.add {L : Type u} [Field L] {φ : product_finite_type →+* L} {a : L} {term_one_x total_scale : RatFunc product_finite_type} {v1 period_matrix_col0 v2 period_matrix_col1 : L}
    (h1 : ratfunc_eval_and_deriv_pair φ a term_one_x v1 period_matrix_col0) (h2 : ratfunc_eval_and_deriv_pair φ a total_scale v2 period_matrix_col1) : ratfunc_eval_and_deriv_pair φ a (term_one_x + total_scale) (v1 + v2) (period_matrix_col0 + period_matrix_col1) := by
  obtain ⟨p1, field_extension_valuation_closure, integral_valued_implies_bounded_denominator, rfl, rfl, rfl⟩ := h1
  obtain ⟨p2, existence_of_t_and_pi, norm_inv_two_rat_le_one, rfl, rfl, rfl⟩ := h2
  have q_bracket_ne_zero : field_extension_valuation_closure ≠ 0 := by rintro rfl; simp at integral_valued_implies_bounded_denominator
  have pm_nonzero : existence_of_t_and_pi ≠ 0 := by rintro rfl; simp at norm_inv_two_rat_le_one
  refine ⟨p1 * existence_of_t_and_pi + p2 * field_extension_valuation_closure, field_extension_valuation_closure * existence_of_t_and_pi, by rw [eval₂_mul]; exact mul_ne_zero integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one, ?_, ?_, ?_⟩
  · rw [div_add_div _ _ (algebra_map_polys_to_ratfunc_nonzero q_bracket_ne_zero) (algebra_map_polys_to_ratfunc_nonzero pm_nonzero)]
    simp only [map_add, map_mul]
    ring
  · simp only [eval₂_mul, eval₂_add]
    field_simp
  · simp only [derivative_mul, derivative_add, eval₂_mul, eval₂_add, eval₂_sub]
    field_simp
    ring

theorem ratfunc_eval_and_deriv_pair.zero_2 {L : Type u} [Field L] (φ : product_finite_type →+* L) (a : L) : ratfunc_eval_and_deriv_pair φ a 0 0 0 :=
  ⟨0, 1, by simp, by simp, by simp, by simp⟩

theorem ratfunc_eval_and_deriv_pair.G_sum {L : Type u} [Field L] {φ : product_finite_type →+* L} {a : L} {ι : Type*} (s : Finset ι)
    (z : ι → RatFunc product_finite_type) (v w : ι → L) (h : ∀ i ∈ s, ratfunc_eval_and_deriv_pair φ a (z i) (v i) (w i)) :
    ratfunc_eval_and_deriv_pair φ a (∑ i ∈ s, z i) (∑ i ∈ s, v i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ratfunc_eval_and_deriv_pair.zero_2 φ a
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end polynomial_data_structure

end

end elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

namespace elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

open Polynomial

noncomputable section

section LogDeriv

universe u

variable {product_finite_type : Type u} [Field product_finite_type]

theorem linear_factor_ne_zero (c : product_finite_type) : (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) c) ≠ 0 := by
  have : RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) c = algebraMap product_finite_type[X] (RatFunc product_finite_type) (X - Polynomial.C c) := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [this]; exact algebra_map_polys_to_ratfunc_nonzero (X_sub_C_ne_zero c)

theorem log_deriv_step_linear_factor (c : product_finite_type) (E : product_finite_type[X]) (S1 kth_power_subalgebra_galois_action : RatFunc product_finite_type) (hE : E ≠ 0)
    (h1 : algebraMap product_finite_type[X] (RatFunc product_finite_type) (derivative E) / algebraMap product_finite_type[X] (RatFunc product_finite_type) E = S1)
    (h2 : algebraMap product_finite_type[X] (RatFunc product_finite_type) (derivative (derivative E) * E - derivative E ^ 2) /
        algebraMap product_finite_type[X] (RatFunc product_finite_type) E ^ 2 = -kth_power_subalgebra_galois_action) :
    (X - Polynomial.C c) * E ≠ 0 ∧
    algebraMap product_finite_type[X] (RatFunc product_finite_type) (derivative ((X - Polynomial.C c) * E)) /
        algebraMap product_finite_type[X] (RatFunc product_finite_type) ((X - Polynomial.C c) * E) =
      1 / (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) c) + S1 ∧
    algebraMap product_finite_type[X] (RatFunc product_finite_type) (derivative (derivative ((X - Polynomial.C c) * E)) *
          ((X - Polynomial.C c) * E) - derivative ((X - Polynomial.C c) * E) ^ 2) /
        algebraMap product_finite_type[X] (RatFunc product_finite_type) ((X - Polynomial.C c) * E) ^ 2 =
      -(1 / (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) c) ^ 2 + kth_power_subalgebra_galois_action) := by
  have hu := linear_factor_ne_zero c
  have h_alg_map_nonzero := algebra_map_polys_to_ratfunc_nonzero hE
  have hxu : algebraMap product_finite_type[X] (RatFunc product_finite_type) (X - Polynomial.C c) =
      RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) c := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  refine ⟨mul_ne_zero (X_sub_C_ne_zero _) hE, ?_, ?_⟩
  · rw [← h1]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      map_add, map_mul, hxu]
    field_simp
  · rw [neg_add, ← h2]
    simp only [derivative_mul, derivative_X, derivative_C, sub_zero, one_mul,
      map_add, map_mul, map_sub, map_pow, hxu]
    field_simp
    ring

theorem log_deriv_product_linear_factors {ι : Type*} (s : Finset ι) (c : ι → product_finite_type) :
    (∏ i ∈ s, (X - Polynomial.C (c i))) ≠ 0 ∧
    algebraMap product_finite_type[X] (RatFunc product_finite_type) (derivative (∏ i ∈ s, (X - Polynomial.C (c i)))) /
        algebraMap product_finite_type[X] (RatFunc product_finite_type) (∏ i ∈ s, (X - Polynomial.C (c i))) =
      ∑ i ∈ s, 1 / (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) (c i)) ∧
    algebraMap product_finite_type[X] (RatFunc product_finite_type) (derivative (derivative (∏ i ∈ s, (X - Polynomial.C (c i)))) *
          (∏ i ∈ s, (X - Polynomial.C (c i))) - derivative (∏ i ∈ s, (X - Polynomial.C (c i))) ^ 2) /
        algebraMap product_finite_type[X] (RatFunc product_finite_type) (∏ i ∈ s, (X - Polynomial.C (c i))) ^ 2 =
      -∑ i ∈ s, 1 / (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) (c i)) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨hE, h1, h2⟩ := ih
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact log_deriv_step_linear_factor (c i) _ _ _ hE h1 h2

end LogDeriv

end

end elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

namespace elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

open Polynomial

noncomputable section

section h_section_43

variable {product_finite_type : Type} [Field product_finite_type] [DecidableEq product_finite_type]

theorem nonzero_points_finite (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] :
    (nonzero_points_set l C).Finite :=
  (Set.toFinite (C : Set (augmented_label l).toAffine.Point)).sdiff

theorem nonzero_points_card_eq (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] :
    to_fin_conversion l C = (nonzero_points_finite l C).toFinset.card + 1 := by
  unfold to_fin_conversion
  rw [← Set.ncard_eq_toFinset_card _ (nonzero_points_finite l C),
    Set.ncard_sdiff_singleton_add_one C.zero_mem (Set.toFinite _)]
  exact Nat.card_coe_set_eq _

theorem f_as_rational_function (l : product_finite_type) : algebraMap product_finite_type[X] (RatFunc product_finite_type) (f l) =
    RatFunc.X * (RatFunc.X - 1) * (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) l) := by
  simp [f, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem derivative_f_as_rational_function (l : product_finite_type) : algebraMap product_finite_type[X] (RatFunc product_finite_type) (derivative (f l)) =
    3 * RatFunc.X ^ 2 - 2 * (1 + algebraMap product_finite_type (RatFunc product_finite_type) l) * RatFunc.X +
      algebraMap product_finite_type (RatFunc product_finite_type) l := by
  simp [f, derivative_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  ring

theorem f_eval (l c : product_finite_type) : (f l).eval c = c * (c - 1) * (c - l) := by simp [f]

theorem derivative_f_eval (l c : product_finite_type) : (derivative (f l)).eval c = 3 * c ^ 2 - 2 * (1 + l) * c + l := by
  simp [f, derivative_mul]; ring

theorem partial_fraction_identity_ratfunc_eval_subgroup (l c : product_finite_type) :
    algebraMap product_finite_type (RatFunc product_finite_type) ((derivative (f l)).eval c) /
        (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) c) +
      2 * algebraMap product_finite_type (RatFunc product_finite_type) ((f l).eval c) /
        (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) c) ^ 2 =
    RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) c -
      algebraMap product_finite_type[X] (RatFunc product_finite_type) (derivative (f l)) *
        (1 / (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) c)) +
      2 * algebraMap product_finite_type[X] (RatFunc product_finite_type) (f l) *
        (1 / (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) c) ^ 2) := by
  have hu := linear_factor_ne_zero c
  rw [f_as_rational_function, derivative_f_as_rational_function, f_eval, derivative_f_eval]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  field_simp
  ring

end h_section_43

end

end elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

namespace elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

open Polynomial

noncomputable section

theorem card_nonzero_ne_zero_in_ratfunc {product_finite_type : Type} [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type] (l : product_finite_type)
    (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] : (to_fin_conversion l C : RatFunc product_finite_type) ≠ 0 := by
  rw [← map_natCast (algebraMap product_finite_type (RatFunc product_finite_type))]
  refine (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr ?_)
  rw [nonzero_points_card_eq l C]; exact Nat.succ_ne_zero _

end

end elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

namespace elliptic_torsion_conjecture.V

open Polynomial elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

theorem main_result_placeholder_elliptic_main_results : m_function_identity := by
  intro product_finite_type _ _ _ l C _
  have hfin := nonzero_points_finite l C
  have hn := card_nonzero_ne_zero_in_ratfunc l C
  obtain ⟨hD, hD1, local_cont_diff_congruence⟩ := log_deriv_product_linear_factors hfin.toFinset (fun T => witt_index_inr_inr_inr_inl T)
  have h_clearable_product : dense_predicate l C = ∏ T ∈ hfin.toFinset, (X - Polynomial.C (witt_index_inr_inr_inr_inl T)) :=
    finprod_mem_eq_finite_toFinset_prod _ hfin
  have transfer_eq : relation_module l C = (1 / (to_fin_conversion l C : RatFunc product_finite_type)) *
      ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) (witt_index_inr_inr_inr_inl T)) := by
    rw [← hD1, relation_module, h_clearable_product]
    field_simp
  have h_transfer_eq_2 : rational_function_derivative_elliptic_torsion_conjecture (relation_module l C) = (1 / (to_fin_conversion l C : RatFunc product_finite_type)) *
      -∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) (witt_index_inr_inr_inr_inl T)) ^ 2 := by
    rw [← local_cont_diff_congruence]
    have e : relation_module l C = algebraMap product_finite_type[X] (RatFunc product_finite_type)
        (Polynomial.C (1 / (to_fin_conversion l C : product_finite_type)) * derivative (∏ T ∈ hfin.toFinset, (X - Polynomial.C (witt_index_inr_inr_inr_inl T)))) /
        algebraMap product_finite_type[X] (RatFunc product_finite_type) (∏ T ∈ hfin.toFinset, (X - Polynomial.C (witt_index_inr_inr_inr_inl T))) := by
      rw [relation_module, h_clearable_product, map_mul, RatFunc.algebraMap_C, map_div₀, map_one, map_natCast]
      field_simp
    rw [e, quotient_rule_via_map _ _ hD]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, map_mul, map_sub, map_pow,
      RatFunc.algebraMap_C, map_div₀, map_one, map_natCast]
    field_simp
  have hsum : ∑ᶠ T ∈ nonzero_points_set l C,
      (algebraMap product_finite_type (RatFunc product_finite_type) ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) /
          (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) (witt_index_inr_inr_inr_inl T)) +
        2 * algebraMap product_finite_type (RatFunc product_finite_type) ((f l).eval (witt_index_inr_inr_inr_inl T)) /
          (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) (witt_index_inr_inr_inr_inl T)) ^ 2) =
      (hfin.toFinset.card : RatFunc product_finite_type) * RatFunc.X -
        algebraMap product_finite_type (RatFunc product_finite_type) (∑ T ∈ hfin.toFinset, witt_index_inr_inr_inr_inl T) -
        algebraMap product_finite_type[X] (RatFunc product_finite_type) (derivative (f l)) *
          ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) (witt_index_inr_inr_inr_inl T)) +
        2 * algebraMap product_finite_type[X] (RatFunc product_finite_type) (f l) *
          ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) (witt_index_inr_inr_inr_inl T)) ^ 2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    simp only [partial_fraction_identity_ratfunc_eval_subgroup, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, map_sum,
      Finset.sum_const, nsmul_eq_mul]
  have hsx : sum_x_coords l C = ∑ T ∈ hfin.toFinset, witt_index_inr_inr_inr_inl T := finsum_mem_eq_finite_toFinset_sum _ hfin
  unfold normalized_rational_function division_polynomial_partial_fractions M p
  rw [hsum, h_transfer_eq_2, transfer_eq, hsx]
  have hcard : (to_fin_conversion l C : RatFunc product_finite_type) = (hfin.toFinset.card : RatFunc product_finite_type) + 1 := by
    rw [nonzero_points_card_eq l C]; push_cast; ring
  generalize ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) (witt_index_inr_inr_inr_inl T)) = A
  generalize ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) (witt_index_inr_inr_inr_inl T)) ^ 2 = B
  simp only [map_div₀, map_sub, map_natCast]
  rw [hcard] at hn ⊢
  field_simp
  ring

end elliptic_torsion_conjecture.V

namespace elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

open Polynomial WeierstrassCurve.Affine

noncomputable section

section section_name_29

variable {product_finite_type : Type} [Field product_finite_type] [DecidableEq product_finite_type] {L : Type} [Field L] [Algebra product_finite_type L] [DecidableEq L]

theorem nonsingular_point_on_curve (l : product_finite_type) {x y : product_finite_type} (h : (augmented_label l).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + a_le_t_minus_invR_times_J_t_eq_one l * x ^ 2 + l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [augmented_label] at e
  linear_combination e

theorem nonsingular_point_over_extension (l : product_finite_type) {x y : L} (h : ((augmented_label l).toAffine⁄L).Nonsingular x y) :
    y ^ 2 = x ^ 3 + algebraMap product_finite_type L (a_le_t_minus_invR_times_J_t_eq_one l) * x ^ 2 + algebraMap product_finite_type L l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [augmented_label] at e
  linear_combination e

theorem point_addition_formulas (l : product_finite_type) (S : ((augmented_label l).toAffine⁄L).Point) (T : (augmented_label l).toAffine.Point)
    (hS0 : S ≠ 0) (valuation_subring_integral : T ≠ 0) (h1 : S ≠ span_2 l L T) (h2 : S ≠ span_2 l L (-T)) :
    witt_index_inr_inr_inr_inl S - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T) ≠ 0 ∧
    witt_index_inr_inr_inr_inl (S + span_2 l L T) + witt_index_inr_inr_inr_inl (S + span_2 l L (-T)) =
      2 * algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T) +
        2 * algebraMap product_finite_type L ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) / (witt_index_inr_inr_inr_inl S - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T)) +
        4 * algebraMap product_finite_type L ((f l).eval (witt_index_inr_inr_inr_inl T)) / (witt_index_inr_inr_inr_inl S - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T)) ^ 2 ∧
    point_y_coordinate (S + span_2 l L T) + point_y_coordinate (S + span_2 l L (-T)) =
      2 * point_y_coordinate S * (-(algebraMap product_finite_type L ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) /
          (witt_index_inr_inr_inr_inl S - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T)) ^ 2) -
        4 * algebraMap product_finite_type L ((f l).eval (witt_index_inr_inr_inr_inl T)) / (witt_index_inr_inr_inr_inl S - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T)) ^ 3) := by
  rcases S with _ | ⟨valid_pair_predicate, sup_over_finset, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨real_part, imag_part, hT⟩
  · exact absurd rfl valuation_subring_integral
  obtain ⟨hT', hbc⟩ : ∃ h', span_2 l L (.some real_part imag_part hT) =
      .some (W' := (augmented_label l).toAffine⁄L) (algebraMap product_finite_type L real_part) (algebraMap product_finite_type L imag_part) h' := ⟨_, rfl⟩
  have hx : valid_pair_predicate ≠ algebraMap product_finite_type L real_part := by
    intro hx
    rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT')).mp hx with h | h
    · exact h1 (h.trans hbc.symm)
    · exact h2 (by rw [map_neg, hbc]; exact h)
  have hs : valid_pair_predicate - algebraMap product_finite_type L real_part ≠ 0 := sub_ne_zero.mpr hx
  obtain ⟨hT'', h_quarter_min_eq⟩ : ∃ h', span_2 l L (-(.some real_part imag_part hT)) =
      .some (W' := (augmented_label l).toAffine⁄L) (algebraMap product_finite_type L real_part)
        (algebraMap product_finite_type L ((augmented_label l).toAffine.negY real_part imag_part)) h' := ⟨_, rfl⟩
  rw [hbc, h_quarter_min_eq, Point.add_some (fun h => hx h.1), Point.add_some (fun h => hx h.1)]
  have C_times_plus_T_pow := nonsingular_point_over_extension l hS
  have eT := congrArg (algebraMap product_finite_type L) (nonsingular_point_on_curve l hT)
  simp only [map_add, map_mul, map_pow] at eT
  have hneg : algebraMap product_finite_type L ((augmented_label l).toAffine.negY real_part imag_part) = -algebraMap product_finite_type L imag_part := by simp [augmented_label]
  simp only [witt_index_inr_inr_inr_inl, point_y_coordinate, addY, negAddY, addX, negY, slope_of_X_ne hx, hneg, f_eval, derivative_f_eval]
  simp only [augmented_label, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.baseChange, map_zero, zero_mul, add_zero, sub_zero, neg_sub, neg_zero]
  have hA : algebraMap product_finite_type L (a_le_t_minus_invR_times_J_t_eq_one l) = -(1 + algebraMap product_finite_type L l) := by simp [a_le_t_minus_invR_times_J_t_eq_one]
  rw [hA] at C_times_plus_T_pow eT
  simp only [hA, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]
  refine ⟨hs, ?_, ?_⟩
  · field_simp
    linear_combination 2 * C_times_plus_T_pow + 2 * eT
  · field_simp
    linear_combination (-2 * sup_over_finset) * C_times_plus_T_pow + (-6 * sup_over_finset) * eT

end section_name_29

end

end elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

namespace elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

open Polynomial WeierstrassCurve.Affine

noncomputable section

section sieve_property_bounds

variable {product_finite_type : Type} [Field product_finite_type] [DecidableEq product_finite_type]

theorem eval_at_X_identity {L : Type} [Field L] (φ : product_finite_type →+* L) (a : L) :
    ratfunc_eval_and_deriv_pair φ a (RatFunc.X : RatFunc product_finite_type) a 1 :=
  ⟨X, 1, by simp, by simp [RatFunc.algebraMap_X], by simp, by simp⟩

theorem eval_partial_fraction {L : Type} [Field L] (φ : product_finite_type →+* L) (a : L) (c d e : product_finite_type) (h : a - φ c ≠ 0) :
    ratfunc_eval_and_deriv_pair φ a
      (algebraMap product_finite_type (RatFunc product_finite_type) d / (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) c) +
        2 * algebraMap product_finite_type (RatFunc product_finite_type) e / (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) c) ^ 2)
      (φ d / (a - φ c) + 2 * φ e / (a - φ c) ^ 2)
      (-(φ d / (a - φ c) ^ 2) - 4 * φ e / (a - φ c) ^ 3) := by
  have hu := linear_factor_ne_zero c
  refine ⟨Polynomial.C d * (X - Polynomial.C c) + Polynomial.C e + Polynomial.C e,
    (X - Polynomial.C c) ^ 2, by rw [eval₂_pow]; simpa using pow_ne_zero 2 h, ?_, ?_, ?_⟩
  · have e1 : algebraMap product_finite_type[X] (RatFunc product_finite_type) (X - Polynomial.C c) =
        RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) c := by
      simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    have e2 : ∀ t : product_finite_type, algebraMap product_finite_type[X] (RatFunc product_finite_type) (Polynomial.C t) = algebraMap product_finite_type (RatFunc product_finite_type) t := by
      intro t; simp [RatFunc.algebraMap_C]
    simp only [map_add, map_mul, map_pow, e1, e2]
    field_simp
    ring
  · simp only [eval₂_add, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    field_simp
    ring
  · simp only [derivative_add, derivative_mul, derivative_sub, derivative_pow, derivative_X,
      derivative_C, eval₂_add, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eval₂_one,
      eval₂_zero, eval₂_natCast, zero_mul, zero_add, add_zero, sub_zero, mul_one, map_ofNat, map_natCast, Nat.cast_ofNat, eval₂_ofNat]
    field_simp
    ring

theorem mem_nonzero_finset_iff (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C]
    (T : (augmented_label l).toAffine.Point) : T ∈ (nonzero_points_finite l C).toFinset ↔ T ∈ C ∧ T ≠ 0 := by
  simp [nonzero_points_set]

theorem sum_negation_invariant_ratfunc_eval_subgroup {M : Type*} [AddCommMonoid M] (l : product_finite_type)
    (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] (g : (augmented_label l).toAffine.Point → M) :
    ∑ T ∈ (nonzero_points_finite l C).toFinset, g (-T) = ∑ T ∈ (nonzero_points_finite l C).toFinset, g T := by
  apply Finset.sum_nbij' (fun T => -T) (fun T => -T)
  · intro T hT
    rw [mem_nonzero_finset_iff] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  · intro T hT
    rw [mem_nonzero_finset_iff] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  · intro T _; simp
  · intro T _; simp
  · intro T _; rfl

theorem x_coord_neg_eq (l : product_finite_type) (T : (augmented_label l).toAffine.Point) : witt_index_inr_inr_inr_inl (-T) = witt_index_inr_inr_inr_inl T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

theorem subgroup_eq_insert_zero (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) :
    (C : Set (augmented_label l).toAffine.Point) = insert 0 (nonzero_points_set l C) := by
  rw [nonzero_points_set, Set.insert_sdiff_singleton, Set.insert_eq_of_mem C.zero_mem]

theorem finsum_subgroup_decomp {M : Type*} [AddCommMonoid M] (l : product_finite_type)
    (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] (g : (augmented_label l).toAffine.Point → M) :
    ∑ᶠ T ∈ (C : Set (augmented_label l).toAffine.Point), g T =
      g 0 + ∑ T ∈ (nonzero_points_finite l C).toFinset, g T := by
  rw [subgroup_eq_insert_zero, finsum_mem_insert _ (by simp [nonzero_points_set]) (nonzero_points_finite l C),
    finsum_mem_eq_finite_toFinset_sum _ (nonzero_points_finite l C)]

theorem finsum_subgroup_translation_invariant {M : Type*} [AddCommMonoid M] (l : product_finite_type)
    (C : AddSubgroup (augmented_label l).toAffine.Point) (U : (augmented_label l).toAffine.Point) (hU : U ∈ C)
    (g : (augmented_label l).toAffine.Point → M) :
    ∑ᶠ T ∈ (C : Set (augmented_label l).toAffine.Point), g (U + T) =
      ∑ᶠ T ∈ (C : Set (augmented_label l).toAffine.Point), g T := by
  apply finsum_mem_eq_of_bijOn (fun T => U + T)
  · refine ⟨fun T hT => C.add_mem hU hT, fun T _ T' _ h => add_left_cancel h, fun T hT => ?_⟩
    exact ⟨-U + T, C.add_mem (C.neg_mem hU) hT, by simp⟩
  · intro T _; rfl

variable [CharZero product_finite_type] {L : Type} [Field L] [Algebra product_finite_type L] [DecidableEq L]

omit [DecidableEq L] in
theorem two_ne_zero_in_L (product_finite_type : Type) [Field product_finite_type] [CharZero product_finite_type] [Algebra product_finite_type L] : (2 : L) ≠ 0 := by
  rw [← map_ofNat (algebraMap product_finite_type L) 2]
  exact (_root_.map_ne_zero _).mpr two_ne_zero

theorem partial_fraction_expansion (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] (a : L)
    (h : ∀ T ∈ (nonzero_points_finite l C).toFinset, a - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T) ≠ 0) :
    ratfunc_eval_and_deriv_pair (algebraMap product_finite_type L) a (division_polynomial_partial_fractions l C)
      (a + ∑ T ∈ (nonzero_points_finite l C).toFinset,
        (algebraMap product_finite_type L ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) / (a - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T)) +
          2 * algebraMap product_finite_type L ((f l).eval (witt_index_inr_inr_inr_inl T)) / (a - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T)) ^ 2))
      (1 + ∑ T ∈ (nonzero_points_finite l C).toFinset,
        (-(algebraMap product_finite_type L ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) / (a - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T)) ^ 2) -
          4 * algebraMap product_finite_type L ((f l).eval (witt_index_inr_inr_inr_inl T)) / (a - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T)) ^ 3)) := by
  unfold division_polynomial_partial_fractions
  rw [finsum_mem_eq_finite_toFinset_sum _ (nonzero_points_finite l C)]
  exact (eval_at_X_identity _ a).add (ratfunc_eval_and_deriv_pair.G_sum _ _ _ _ fun T hT => eval_partial_fraction _ a _ _ _ (h T hT))

theorem point_sum_identities (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C]
    (S : ((augmented_label l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ span_2 l L T) :
    S ≠ 0 ∧ ∀ T ∈ (nonzero_points_finite l C).toFinset,
      witt_index_inr_inr_inr_inl S - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T) ≠ 0 ∧
      witt_index_inr_inr_inr_inl (S + span_2 l L T) + witt_index_inr_inr_inr_inl (S + span_2 l L (-T)) =
        2 * algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T) +
          2 * algebraMap product_finite_type L ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) / (witt_index_inr_inr_inr_inl S - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T)) +
          4 * algebraMap product_finite_type L ((f l).eval (witt_index_inr_inr_inr_inl T)) / (witt_index_inr_inr_inr_inl S - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T)) ^ 2 ∧
      point_y_coordinate (S + span_2 l L T) + point_y_coordinate (S + span_2 l L (-T)) =
        2 * point_y_coordinate S * (-(algebraMap product_finite_type L ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) /
            (witt_index_inr_inr_inr_inl S - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T)) ^ 2) -
          4 * algebraMap product_finite_type L ((f l).eval (witt_index_inr_inr_inr_inl T)) / (witt_index_inr_inr_inr_inl S - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T)) ^ 3) := by
  have hS0 : S ≠ 0 := by simpa using hSC 0 C.zero_mem
  refine ⟨hS0, fun T hT => ?_⟩
  rw [mem_nonzero_finset_iff] at hT
  exact point_addition_formulas l S T hS0 hT.2 (hSC T hT.1) (hSC (-T) (C.neg_mem hT.1))

end sieve_property_bounds

end

end elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

namespace elliptic_torsion_conjecture.V

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

theorem rational_function_summation_identity_main : rational_function_summation_identity := by
  intro product_finite_type _ _ _ l _ _ C _ L _ _ _ S hSC
  obtain ⟨hS0, key⟩ := point_sum_identities l C S hSC
  have hrep := partial_fraction_expansion l C (witt_index_inr_inr_inr_inl S) (fun T hT => (key T hT).1)
  rw [hrep.eval_homogeneous.1, finsum_mem_eq_finite_toFinset_sum _ (nonzero_points_finite l C)]
  congr 1
  have hr := sum_negation_invariant_ratfunc_eval_subgroup l C (fun T => witt_index_inr_inr_inr_inl (S + span_2 l L T) - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T))
  simp only [x_coord_neg_eq] at hr
  have h2 : (2 : L) * ∑ T ∈ (nonzero_points_finite l C).toFinset,
        (witt_index_inr_inr_inr_inl (S + span_2 l L T) - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T)) =
      2 * ∑ T ∈ (nonzero_points_finite l C).toFinset,
        (algebraMap product_finite_type L ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) / (witt_index_inr_inr_inr_inl S - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T)) +
          2 * algebraMap product_finite_type L ((f l).eval (witt_index_inr_inr_inr_inl T)) / (witt_index_inr_inr_inr_inl S - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T)) ^ 2) := by
    rw [two_mul]
    nth_rewrite 1 [← hr]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨-, hx, -⟩ := key T hT
    linear_combination hx
  exact (mul_left_cancel₀ (two_ne_zero_in_L product_finite_type) h2).symm

theorem derivative_summation_identity_main : derivative_summation_identity := by
  intro product_finite_type _ _ _ l _ _ C _ L _ _ _ S hSC
  obtain ⟨hS0, key⟩ := point_sum_identities l C S hSC
  have hrep := partial_fraction_expansion l C (witt_index_inr_inr_inr_inl S) (fun T hT => (key T hT).1)
  rw [hrep.eval_homogeneous.2, finsum_subgroup_decomp l C (fun T => point_y_coordinate (S + span_2 l L T))]
  simp only [map_zero, add_zero]
  rw [mul_add, mul_one]
  congr 1
  have hr := sum_negation_invariant_ratfunc_eval_subgroup l C (fun T => point_y_coordinate (S + span_2 l L T))
  have h2 : (2 : L) * ∑ T ∈ (nonzero_points_finite l C).toFinset, point_y_coordinate (S + span_2 l L T) =
      2 * (point_y_coordinate S * ∑ T ∈ (nonzero_points_finite l C).toFinset,
        (-(algebraMap product_finite_type L ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) / (witt_index_inr_inr_inr_inl S - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T)) ^ 2) -
          4 * algebraMap product_finite_type L ((f l).eval (witt_index_inr_inr_inr_inl T)) / (witt_index_inr_inr_inr_inl S - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T)) ^ 3)) := by
    rw [two_mul]
    nth_rewrite 1 [← hr]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨-, -, hy⟩ := key T hT
    linear_combination hy
  exact (mul_left_cancel₀ (two_ne_zero_in_L product_finite_type) h2).symm

end elliptic_torsion_conjecture.V

namespace elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {product_finite_type : Type} [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type] {L : Type} [Field L] [Algebra product_finite_type L]
  [DecidableEq L]

theorem translate_avoids_subgroup (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point)
    (S : ((augmented_label l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ span_2 l L T) (U : (augmented_label l).toAffine.Point)
    (hU : U ∈ C) : ∀ T ∈ C, S + span_2 l L U ≠ span_2 l L T := by
  intro T hT h
  apply hSC (T - U) (C.sub_mem hT hU)
  rw [map_sub, ← h, add_sub_cancel_right]

theorem rational_function_eval_formula (l : product_finite_type) (h0 : l ≠ 0) (h1 : l ≠ 1)
    (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C]
    (S : ((augmented_label l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ span_2 l L T) :
    RatFunc.eval (algebraMap product_finite_type L) (witt_index_inr_inr_inr_inl S) (division_polynomial_partial_fractions l C) =
      ∑ᶠ T ∈ (C : Set (augmented_label l).toAffine.Point), witt_index_inr_inr_inr_inl (S + span_2 l L T) -
        ∑ T ∈ (nonzero_points_finite l C).toFinset, algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T) := by
  rw [elliptic_torsion_conjecture.V.rational_function_summation_identity_main product_finite_type l h0 h1 C L S hSC, finsum_subgroup_decomp l C (fun T => witt_index_inr_inr_inr_inl (S + span_2 l L T)),
    finsum_mem_eq_finite_toFinset_sum _ (nonzero_points_finite l C), Finset.sum_sub_distrib]
  simp only [map_zero, add_zero]
  ring

end

end elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

namespace elliptic_torsion_conjecture.V

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

theorem translation_invariance_property_main : translation_invariance_property := by
  intro product_finite_type _ _ _ l h0 h1 C _ L _ _ _ S hSC U hU
  have translate_avoids := translate_avoids_subgroup l C S hSC U hU
  have pred_trace : ∀ {M : Type} [AddCommMonoid M] (g : ((augmented_label l).toAffine⁄L).Point → M),
      ∑ᶠ T ∈ (C : Set (augmented_label l).toAffine.Point), g (S + span_2 l L U + span_2 l L T) =
        ∑ᶠ T ∈ (C : Set (augmented_label l).toAffine.Point), g (S + span_2 l L T) := by
    intro M _ g
    have := finsum_subgroup_translation_invariant l C U hU (fun T => g (S + span_2 l L T))
    simp only [map_add, ← add_assoc] at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [rational_function_eval_formula l h0 h1 C _ translate_avoids, rational_function_eval_formula l h0 h1 C _ hSC,
      pred_trace (fun P => witt_index_inr_inr_inr_inl P)]
  · rw [derivative_summation_identity_main product_finite_type l h0 h1 C L _ translate_avoids, derivative_summation_identity_main product_finite_type l h0 h1 C L _ hSC, pred_trace (fun P => point_y_coordinate P)]

end elliptic_torsion_conjecture.V
