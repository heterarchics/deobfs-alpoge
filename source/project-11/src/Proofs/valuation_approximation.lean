import Proofs.valuation_residue_zero

section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace multivariate_polynomial_homogeneous.valuation_trace_derivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

private theorem valuation_bound_below_one {x : ℤᵐ⁰} (hx : x < 1) : x ≤ WithZero.exp (-1) := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at hx ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
    exact WithZero.exp_le_exp.2 (by omega)

private theorem valuation_bound_with_correction_term (P : place_type_measure_minkowski_constructions k F) {g f : F}
    (hg : P.1 g ≤ WithZero.exp 1) (hf : P.1 (f - P.u) = WithZero.exp (-2)) :
    P.1 (g - algebraMap k F (P.ev (g * P.u)) * (dual_derivation k P.u f / f)) ≤ 1 := by
  have hu0 : P.u ≠ 0 := P.valuation_uniformizer_properties.2.2
  have hu : P.1 P.u = WithZero.exp (-1) := P.valuation_uniformizer_properties.1
  set r := f - P.u with hr
  have hr0 : r ≠ 0 := fun e => by
    rw [e, map_zero] at hf
    exact WithZero.exp_ne_zero hf.symm
  have h_submodule_base_change : P.to_fin_conversion r = 2 := by
    rw [place_type_measure_minkowski_constructions.to_fin_conversion, hf, WithZero.log_exp]
    norm_num
  have hfu : f = P.u + r := by
    rw [hr]
    ring
  have hfv : P.1 f = WithZero.exp (-1) := by
    rw [hfu, P.1.map_add_eq_of_lt_left (by rw [hf, hu]; exact WithZero.exp_lt_exp.2 (by norm_num)),
      hu]
  have rational_in_zmultiples_implies_zero : f ≠ 0 := fun e => by
    rw [e, map_zero] at hfv
    exact WithZero.exp_ne_zero hfv.symm
  set s := dual_derivation k P.u r with h_s_def
  have hs : P.1 s ≤ WithZero.exp (-1) := by
    have := valuation_shift_bound_char_p_frobenius_coefficients P hr0
    rw [h_submodule_base_change] at this
    exact this.trans (WithZero.exp_le_exp.2 (by norm_num))
  have bilinear_form_action_on_basis : dual_derivation k P.u f = 1 + s := by
    rw [hfu, map_add, derivation_at_smooth_point_evaluates_to_one (unit_of_regular_function_is_smooth P)]
  set A := algebraMap k F (P.ev (g * P.u)) with hA
  have key : g - A * (dual_derivation k P.u f / f) =
      (g * P.u - A) / P.u + A * (r - P.u * s) / (P.u * f) := by
    rw [bilinear_form_action_on_basis]
    field_simp
    rw [hfu]
    ring
  have hgu : P.1 (g * P.u) ≤ 1 := by
    rw [map_mul, hu]
    calc P.1 g * WithZero.exp (-1) ≤ WithZero.exp 1 * WithZero.exp (-1) := by gcongr
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  rw [key]
  refine P.1.map_add_le ?_ ?_
  · have h1 := valuation_bound_below_one (P.valuation_sub_algebra_map_lt_one hgu)
    rw [map_div₀, hu, div_eq_mul_inv, ← WithZero.exp_neg]
    calc P.1 (g * P.u - A) * WithZero.exp (-(-1)) ≤ WithZero.exp (-1) * WithZero.exp (-(-1)) :=
          by gcongr
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  · have h2 : P.1 (r - P.u * s) ≤ WithZero.exp (-2) := by
      refine P.1.map_sub_le hf.le ?_
      rw [map_mul, hu]
      have hus : WithZero.exp (-1) * P.1 s ≤ WithZero.exp (-1) * WithZero.exp (-1) := by gcongr
      calc WithZero.exp (-1) * P.1 s ≤ WithZero.exp (-1) * WithZero.exp (-1) := hus
        _ = WithZero.exp (-2) := by rw [← WithZero.exp_add]; norm_num
    rw [map_div₀, map_mul, map_mul, hu, hfv, ← WithZero.exp_add, div_eq_mul_inv,
      ← WithZero.exp_neg]
    calc P.1 A * P.1 (r - P.u * s) * WithZero.exp (-(-1 + -1)) ≤
          1 * WithZero.exp (-2) * WithZero.exp (-(-1 + -1)) :=
          by gcongr; exact valuation_unit_bound_valuation_derivation_degree P _
      _ = 1 := by rw [one_mul, ← WithZero.exp_add]; norm_num

private theorem valuation_bound_on_scaled_quotient (P : place_type_measure_minkowski_constructions k F) (a : k) {f : F} (hf : P.1 f = 1) :
    P.1 (algebraMap k F a * (dual_derivation k P.u f / f)) ≤ 1 := by
  rw [map_mul, map_div₀, hf, div_one]
  exact mul_le_one' (valuation_unit_bound_valuation_derivation_degree P a) (residue_valuation_le_one P hf.le)

theorem approximation_existence_valuation_trace_derivations {w : F} (hw : transcendental_separable_char_p_frobenius_coefficients k w) (S : Finset (place_type_measure_minkowski_constructions k F)) {h : F}
    (hh : ∀ Q ∈ S, Q.1 (h * dual_derivation k Q.u w) ≤ WithZero.exp 1) :
    ∃ (f : place_type_measure_minkowski_constructions k F → F) (a : place_type_measure_minkowski_constructions k F → k), (∀ Q ∈ S, f Q ≠ 0) ∧ ∀ P ∈ S,
      P.1 ((h - ∑ Q ∈ S, algebraMap k F (a Q) * (dual_derivation k w (f Q) / f Q)) * dual_derivation k P.u
          w) ≤ 1 := by
  classical
  have h_exists_f : ∀ Q : place_type_measure_minkowski_constructions k F, ∃ f : F, (Q ∈ S → Q.1 (f - Q.u) = WithZero.exp (-2)) ∧
      ∀ P ∈ S, P ≠ Q → P.1 (f - 1) = WithZero.exp (-1) := fun Q => by
    obtain ⟨f, hf⟩ := approx S (fun P => if P = Q then Q.u else 1)
      (fun P => if P = Q then -2 else -1)
    exact ⟨f, fun hQ => by simpa using hf Q hQ, fun P hP hPQ => by simpa [hPQ] using hf P hP⟩
  choose f lin_indep hfP using h_exists_f
  have distinct_eval_one : ∀ Q, ∀ P ∈ S, P ≠ Q → P.1 (f Q) = 1 := fun Q P hP hPQ => by
    have boolean_component_weight := hfP Q P hP hPQ
    have hsplit : f Q = 1 + (f Q - 1) := by ring
    have hlt : P.1 (f Q - 1) < P.1 1 := by
      rw [boolean_component_weight, map_one]
      exact WithZero.exp_lt_exp.2 (by norm_num)
    rw [hsplit, P.1.map_add_eq_of_lt_left hlt, map_one]
  have ne_zero : ∀ Q ∈ S, f Q ≠ 0 := fun Q hQ e => by
    have boolean_component_weight := lin_indep Q hQ
    rw [e, zero_sub, Valuation.map_neg, Q.valuation_uniformizer_properties.1] at boolean_component_weight
    have := congrArg WithZero.log boolean_component_weight
    simp at this
  refine ⟨f, fun Q => Q.ev (h * dual_derivation k Q.u w * Q.u), ne_zero, fun P hP => ?_⟩
  have log_height_bound : ∀ Q, algebraMap k F (Q.ev (h * dual_derivation k Q.u w * Q.u)) * (dual_derivation k w (f Q) / f Q) *
      dual_derivation k P.u w = algebraMap k F (Q.ev (h * dual_derivation k Q.u w * Q.u)) *
        (dual_derivation k P.u (f Q) / f Q) := fun Q => by
    rw [derivation_chain_rule_valuation_trace_derivations (unit_of_regular_function_is_smooth P) hw (f Q)]
    ring
  rw [sub_mul, Finset.sum_mul, Finset.sum_congr rfl fun Q _ => log_height_bound Q,
    ← Finset.add_sum_erase S _ hP, ← sub_sub]
  refine P.1.map_sub_le (valuation_bound_with_correction_term P (hh P hP) (lin_indep P hP))
    (P.1.map_sum_le fun Q hQ => valuation_bound_on_scaled_quotient P _
      (distinct_eval_one Q P hP (Finset.ne_of_mem_erase hQ).symm))

end multivariate_polynomial_homogeneous.valuation_trace_derivations
