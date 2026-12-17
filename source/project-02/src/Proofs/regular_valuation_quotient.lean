module
public import Proofs.norm_height_bounds
public import Proofs.number_field_norm_bound

@[expose] public section
namespace bounded_height_framework.distance_completeness
open proper_integral_group_object_etale_derivations_galois_spectrum bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness.implication_single_b

variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}

private theorem regular_function_at_point {D : V.divisor_data} {U : V.X.affineOpens} {f : V.K} (hf : D.ratio_regular_on_affine U f)
    {x : V.X} (hx : x ∈ U.1) (hD : x ∉ D.singular_locus) : regular_and_invertible x f := by
  have hD' : regular_and_invertible x (D.eqn x) := by
    by_contra h
    exact hD h
  have h := (hf x hx).mul hD'
  rwa [div_mul_cancel₀ f (D.divisor_eqn_nonzero x)] at h

private theorem quotient_of_regular_functions {D : V.divisor_data} {y : V.X} {f g : V.K} (hf : regular_and_invertible y (f / D.eqn y))
    (hg : regular_and_invertible y (g / D.eqn y)) : regular_and_invertible y (f / g) := by
  have h := hf.mul hg.one_inv_x
  rwa [inv_div, div_mul_div_cancel₀ (D.divisor_eqn_nonzero y)] at h

private theorem specialization_respects_quotients {F : Type} [Field F] [Algebra k F] (P : V.pointed_stalk_hom F) {u v : V.K} (hu : regular_and_invertible P.pt u)
    (frame_derivative_formula : regular_and_invertible P.pt v) : P.gen_element_of_index_schanuel_main_existence (u / v) = P.gen_element_of_index_schanuel_main_existence u * (P.gen_element_of_index_schanuel_main_existence v)⁻¹ := by
  rw [div_eq_mul_inv, P.place_evaluation_multiplicative hu.2.1 frame_derivative_formula.2.2, P.evaluation_inv frame_derivative_formula]

private theorem norm_log_bound_product (hL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F] (w : valuation_subring_data_reduced_basis_valuation F) {l : ℝ}
    {u v : F} (hu : u ≠ 0) (frame_derivative_formula : v ≠ 0) {A B C : ℕ+} (hA : |l + Real.log (w.norm v)| ≤ Real.log (w.bound A))
    (hB : w.norm (u * v⁻¹) ≤ w.bound B) (hC : w.norm (v * u⁻¹) ≤ w.bound C) :
    |l + Real.log (w.norm u)| ≤ Real.log (w.bound (A * B * C)) := by
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne ((hL F).1 w x x).2.2.1 (Ne.symm fun h => hx ((((hL F).1 w x x).2.2.2.1).1 h))
  have hquot : ∀ x y : F, x ≠ 0 → y ≠ 0 →
      Real.log (w.norm (x * y⁻¹)) = Real.log (w.norm x) - Real.log (w.norm y) := fun x y hx hy => by
    rw [((hL F).1 w x y⁻¹).1, ((hL F).1 w y y).2.1, Real.log_mul (hpos x hx).ne' (inv_pos.2 (hpos y hy)).ne',
      Real.log_inv, sub_eq_add_neg]
  have hbound : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N N).1
  have hB' := Real.log_le_log (hpos _ (mul_ne_zero hu (inv_ne_zero frame_derivative_formula))) hB
  have hC' := Real.log_le_log (hpos _ (mul_ne_zero frame_derivative_formula (inv_ne_zero hu))) hC
  rw [hquot u v hu frame_derivative_formula] at hB'
  rw [hquot v u frame_derivative_formula hu] at hC'
  have log_nonneg_bound := Real.log_nonneg (hbound B)
  have h_log_nonneg_12 := Real.log_nonneg (hbound C)
  have kernel_nonzero : ∀ N : ℕ+, w.bound N ≠ 0 := fun N => (one_pos.trans_le (hbound N)).ne'
  rw [((hL F).2.1 w (A * B) C).2.1, ((hL F).2.1 w A B).2.1, Real.log_mul (mul_ne_zero (kernel_nonzero A) (kernel_nonzero B)) (kernel_nonzero C),
    Real.log_mul (kernel_nonzero A) (kernel_nonzero B)]
  rw [abs_le] at hA ⊢
  constructor <;> linarith [hA.1, hA.2]

theorem ideal_sheaf_data_main_result : implication_single_b := by
  intro hL hB hC k _ _ V D l U f s t hW hf ht N
  by_cases kernel_nonzero : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ kernel_nonzero⟩
  choose galois_descent_condition_descent_approximation_framework fx sum_x_coords commutator_defect_with_ab hxU hfx htx h_descent_approx using hW
  obtain ⟨n, xa, g, c, hreg, hsum, house_pow_le_pow_house⟩ := hC k V U (fun x => (galois_descent_condition_descent_approximation_framework x).1) kernel_nonzero hxU
  obtain ⟨M, hM⟩ := number_field_norm_bound_weight_norm_bounds hL hB ht g c (fun a y hy => (hreg a y hy).1)
    (fun a y hy => (hreg a y hy).2.1) hsum N
  have h_formally_rational_2 : ∀ x (j : Fin (sum_x_coords x)), ∀ y ∈ (galois_descent_condition_descent_approximation_framework x).1, formally_rational_at_point y (commutator_defect_with_ab x j) := fun x j =>
    (htx x (commutator_defect_with_ab x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩)
  have hquot : ∀ x, ∀ y ∈ U.1, y ∈ (galois_descent_condition_descent_approximation_framework x).1 → regular_and_invertible y (f / fx x) := fun x y hy hyx =>
    quotient_of_regular_functions (hf y hy) (hfx x y hyx)
  have regular_and_invertible_2 : ∀ x, ∀ y ∈ U.1, y ∈ (galois_descent_condition_descent_approximation_framework x).1 → regular_and_invertible y (fx x / f) := fun x y hy hyx => by
    rw [← inv_div]
    exact (hquot x y hy hyx).one_inv_x
  have chart_scheme : ∀ (a : Fin n) (h : V.K), (∀ y ∈ U.1, y ∈ (galois_descent_condition_descent_approximation_framework (xa a)).1 → formally_rational_at_point y h) → ∃ N' : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : valuation_subring_data_reduced_basis_valuation F), P.pt ∈ U.1 →
        formally_rational_at_point P.pt h → (∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.gen_element_of_index_schanuel_main_existence (g a)) →
          w.norm (P.gen_element_of_index_schanuel_main_existence h) ≤ w.bound N' := by
    intro a h hh
    obtain ⟨e, he⟩ := house_pow_le_pow_house a h hh
    exact bounded_norm_of_height_conditions hL hB ht (fun y hy => (hreg a y hy).1) he N M
  choose NT h_meet_step using fun a (j : Fin (sum_x_coords (xa a))) => chart_scheme a (commutator_defect_with_ab (xa a) j) fun y _ hy => h_formally_rational_2 _ j y hy
  choose valuation_integrality_criterion h_val_integrality using fun a => chart_scheme a (f / fx (xa a)) fun y hy hyx => (hquot _ y hy hyx).2.1
  choose reduction_step_distance_bound h_reduction_bound using fun a => chart_scheme a (fx (xa a) / f) fun y hy hyx => (regular_and_invertible_2 _ y hy hyx).2.1
  choose cross_ratio_def h_cross_ratio using fun a => h_descent_approx (xa a) (∏ j, NT a j)
  refine ⟨∏ a, cross_ratio_def a * valuation_integrality_criterion a * reduction_step_distance_bound a, fun F _ _ _ P w h_product_bound_4 h_product_bound_6 h_bound_56 => ?_⟩
  obtain ⟨a, ha⟩ := hM F P w h_product_bound_4 h_bound_56
  have hga : regular_and_invertible P.pt (g a) := by
    refine P.evaluation_nonzero_iff_valuation.1 fun h0 => ?_
    rw [h0, (((hL F).1 w 0 0).2.2.2.1).2 rfl, mul_zero] at ha
    exact absurd ha (by norm_num)
  have hPx : P.pt ∈ (galois_descent_condition_descent_approximation_framework (xa a)).1 := (hreg a P.pt h_product_bound_4).2.2 hga
  have hfP : regular_and_invertible P.pt f := regular_function_at_point hf h_product_bound_4 h_product_bound_6
  have regular_and_invertible_3 : regular_and_invertible P.pt (fx (xa a)) := regular_function_at_point (hfx _) hPx h_product_bound_6
  have applied_3 := h_cross_ratio a F P w hPx h_product_bound_6 fun j =>
    (h_meet_step a j F P w h_product_bound_4 (h_formally_rational_2 _ j _ hPx) h_bound_56 ha).trans (weight_bound_le_product hL w (NT a) j)
  have hQa := h_val_integrality a F P w h_product_bound_4 (hquot _ _ h_product_bound_4 hPx).2.1 h_bound_56 ha
  have h_main_apply := h_reduction_bound a F P w h_product_bound_4 (regular_and_invertible_2 _ _ h_product_bound_4 hPx).2.1 h_bound_56 ha
  rw [specialization_respects_quotients P hfP regular_and_invertible_3] at hQa
  rw [specialization_respects_quotients P regular_and_invertible_3 hfP] at h_main_apply
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ w.bound (cross_ratio_def a * valuation_integrality_criterion a * reduction_step_distance_bound a) := ((hL F).2.1 w _ 1).1
  exact (norm_log_bound_product hL w (P.evaluation_nonzero_iff_valuation.2 hfP) (P.evaluation_nonzero_iff_valuation.2 regular_and_invertible_3) applied_3 hQa h_main_apply).trans
    (Real.log_le_log (one_pos.trans_le house_one_le_one_house_function_and_theta_polynomials) (weight_bound_le_product hL w (fun a => cross_ratio_def a * valuation_integrality_criterion a * reduction_step_distance_bound a) a))

end bounded_height_framework.distance_completeness
