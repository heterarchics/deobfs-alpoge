import Proofs.ultraproduct_fiber_transfer

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework

namespace distinguished_element_properties

open reduced_basis_valuation Filter Polynomial

section good_function_structure_probabilistic_independence_bounds

variable {I : Type} (L : Filter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (Φ : ∀ i, F₀ → F i) (X₀ : Frame k₀ F₀)
  (D : ∀ i, Derivation k (F i) (F i))

def good_function_structure_probabilistic_independence_bounds (f : F₀) : Prop := ∀ᶠ i in L, D i (Φ i f) = Φ i (X₀.D f) * D i (Φ i X₀.x)

variable {L Φ} (hΦ : almost_everywhere_ring_hom_scheme_height_bounds L Φ)
include hΦ

theorem derivation_property_additive {a b : F₀} (ha : good_function_structure_probabilistic_independence_bounds L Φ X₀ D a) (hb : good_function_structure_probabilistic_independence_bounds L Φ X₀ D b) : good_function_structure_probabilistic_independence_bounds L Φ X₀ D (a + b) := by
  filter_upwards [ha, hb, hΦ.add a b, hΦ.add (X₀.D a) (X₀.D b)] with i h1 h2 h3 h4
  rw [h3, map_add, h1, h2, map_add X₀.D, h4]
  ring

theorem integral_polynomial_mul {a b : F₀} (ha : good_function_structure_probabilistic_independence_bounds L Φ X₀ D a) (hb : good_function_structure_probabilistic_independence_bounds L Φ X₀ D b) : good_function_structure_probabilistic_independence_bounds L Φ X₀ D (a * b) := by
  filter_upwards [ha, hb, hΦ.mul a b, hΦ.add (a * X₀.D b) (b * X₀.D a), hΦ.mul a (X₀.D b),
    hΦ.mul b (X₀.D a)] with i h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
  rw [h3, Derivation.leibniz, Derivation.leibniz X₀.D, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    h4, h5, reduction_coordinate_height_dichotomy, h1, h2]
  ring

theorem algebra_map_is_distinguished {φ : I → k₀ → k} (hc : ∀ c, ∀ᶠ i in L, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)) (c : k₀) :
    good_function_structure_probabilistic_independence_bounds L Φ X₀ D (algebraMap k₀ F₀ c) := by
  filter_upwards [hc c, hΦ.zero_2] with i h1 h2
  rw [h1, Derivation.map_algebraMap, Derivation.map_algebraMap, h2, zero_mul]

theorem x_is_distinguished : good_function_structure_probabilistic_independence_bounds L Φ X₀ D X₀.x := by
  filter_upwards [hΦ.one] with i h1
  rw [X₀.hD, h1, one_mul]

theorem phi_preserves_polynomial_eval (s : Finset ℕ) (g : ℕ → F₀) (f : F₀) :
    ∀ᶠ i in L, Φ i (∑ j ∈ s, g j * f ^ j) = ∑ j ∈ s, Φ i (g j) * Φ i f ^ j := by
  filter_upwards [hΦ.map_finset_sum_mul s g fun j => f ^ j, (eventually_all_finset s).mpr fun j _ => hΦ.pow f j]
    with i h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun j hj => by rw [h2 j hj]

theorem implicit_function_element_distinguished (s : Finset ℕ) (c : ℕ → F₀) (f : F₀) (hc : ∀ j ∈ s, good_function_structure_probabilistic_independence_bounds L Φ X₀ D (c j))
    (h0 : ∑ j ∈ s, c j * f ^ j = 0) (h1 : ∑ j ∈ s, c j * j * f ^ (j - 1) ≠ 0) : good_function_structure_probabilistic_independence_bounds L Φ X₀ D f := by
  set A := ∑ j ∈ s, c j * j * f ^ (j - 1) with hA
  set B := ∑ j ∈ s, X₀.D (c j) * f ^ j with hB
  have hD : B + A * X₀.D f = 0 := by
    calc B + A * X₀.D f = ∑ j ∈ s, (X₀.D (c j) * f ^ j + c j * j * f ^ (j - 1) * X₀.D f) := by
          rw [hA, hB, Finset.sum_mul, ← Finset.sum_add_distrib]
      _ = ∑ j ∈ s, X₀.D (c j * f ^ j) := Finset.sum_congr rfl fun j _ => by
          rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
          ring
      _ = 0 := by rw [← map_sum, h0, map_zero]
  filter_upwards [hΦ.map_ne_zero_2 h1, (eventually_all_finset s).mpr hc, phi_preserves_polynomial_eval hΦ s c f, hΦ.zero_2,
    phi_preserves_polynomial_eval hΦ s (fun j => X₀.D (c j)) f, hΦ.add B (A * X₀.D f), hΦ.mul A (X₀.D f),
    hΦ.map_finset_sum_mul s (fun j => c j * j) fun j => f ^ (j - 1),
    (eventually_all_finset s).mpr fun j _ => hΦ.mul (c j) (j : F₀),
    (eventually_all_finset s).mpr fun j _ => hΦ.natCast j,
    (eventually_all_finset s).mpr fun j _ => hΦ.pow f (j - 1)] with i e1 e2 eval_one_neg_three_sum_twelve eval_one_plus_three_sum_twelve eval_zero_neg_poly_eq_t_minus_three_sq eval_zero_neg_poly_eq_three_t_minus_one_sq h_weight_4 opaque_ten_hypothesis_implication_chain bilinear_vanishing_main_implication frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant h_block_one
  have poly_f : ∑ j ∈ s, Φ i (c j) * Φ i f ^ j = 0 := by rw [← eval_one_neg_three_sum_twelve, h0, eval_one_plus_three_sum_twelve]
  have r1 := congrArg (D i) poly_f
  rw [map_sum, map_zero] at r1
  have r2 : ∑ j ∈ s, D i (Φ i (c j) * Φ i f ^ j) =
      Φ i B * D i (Φ i X₀.x) + Φ i A * D i (Φ i f) := by
    rw [eval_zero_neg_poly_eq_t_minus_three_sq, hA, opaque_ten_hypothesis_implication_chain, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
      e2 j hj, bilinear_vanishing_main_implication j hj, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant j hj, h_block_one j hj]
    ring
  have real_inequality_convexity : Φ i B + Φ i A * Φ i (X₀.D f) = 0 := by rw [← h_weight_4, ← eval_zero_neg_poly_eq_three_t_minus_one_sq, hD, eval_one_plus_three_sum_twelve]
  rw [r2] at r1
  apply mul_left_cancel₀ e1
  have : Φ i B = -(Φ i A * Φ i (X₀.D f)) := eq_neg_of_add_eq_zero_left real_inequality_convexity
  rw [this] at r1
  linear_combination r1

theorem inverse_is_distinguished {φ : I → k₀ → k} (hc : ∀ c, ∀ᶠ i in L, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)) {a : F₀}
    (ha : good_function_structure_probabilistic_independence_bounds L Φ X₀ D a) : good_function_structure_probabilistic_independence_bounds L Φ X₀ D a⁻¹ := by
  by_cases h : a = 0
  · simpa [h] using algebra_map_is_distinguished X₀ D hΦ hc 0
  · refine implicit_function_element_distinguished X₀ D hΦ (Finset.range 2) (fun j => if j = 0 then -1 else a) a⁻¹ (fun j _ => ?_) ?_ ?_
    · split_ifs
      · simpa using algebra_map_is_distinguished X₀ D hΦ hc (-1)
      · exact ha
    · simp [Finset.sum_range_succ, mul_inv_cancel₀ h]
    · simpa [Finset.sum_range_succ] using h

def distinguished_intermediate_field {φ : I → k₀ → k} (hc : ∀ c, ∀ᶠ i in L, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)) :
    IntermediateField k₀ F₀ where
  carrier := {f | good_function_structure_probabilistic_independence_bounds L Φ X₀ D f}
  mul_mem' := integral_polynomial_mul X₀ D hΦ
  one_mem' := by simpa using algebra_map_is_distinguished X₀ D hΦ hc 1
  add_mem' := derivation_property_additive X₀ D hΦ
  zero_mem' := by simpa using algebra_map_is_distinguished X₀ D hΦ hc 0
  algebraMap_mem' := algebra_map_is_distinguished X₀ D hΦ hc
  inv_mem' _ ha := inverse_is_distinguished X₀ D hΦ hc ha

theorem all_elements_distinguished [alg_closed_char_zero_with_transcendental_ext k₀ F₀] (hP : valuation_degree_formula_reduced_basis_valuation) {φ : I → k₀ → k}
    (hc : ∀ c, ∀ᶠ i in L, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)) (f : F₀) :
    good_function_structure_probabilistic_independence_bounds L Φ X₀ D f := by
  have hx : ∀ c : k₀, X₀.x ≠ algebraMap k₀ F₀ c := fun c h => by
    have h1 := X₀.hD
    rw [h, Derivation.map_algebraMap] at h1
    exact zero_ne_one h1
  have := (hP k₀ F₀ X₀.x hx).1
  have hK : IntermediateField.adjoin k₀ {X₀.x} ≤ distinguished_intermediate_field X₀ D hΦ hc :=
    IntermediateField.adjoin_simple_le_iff.mpr (x_is_distinguished X₀ D hΦ)
  have hint : IsIntegral (IntermediateField.adjoin k₀ {X₀.x}) f := IsIntegral.of_finite _ f
  have : CharZero k₀ := alg_closed_char_zero_with_transcendental_ext.char_zero_k (F := F₀)
  have : CharZero F₀ := (RingHom.charZero_iff (algebraMap k₀ F₀).injective).mp inferInstance
  have : CharZero (IntermediateField.adjoin k₀ {X₀.x}) :=
    (RingHom.charZero_iff (algebraMap (IntermediateField.adjoin k₀ {X₀.x}) F₀).injective).mpr inferInstance
  have hsep := PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  set q := (minpoly (IntermediateField.adjoin k₀ {X₀.x}) f).map
    (algebraMap (IntermediateField.adjoin k₀ {X₀.x}) F₀) with hq
  refine implicit_function_element_distinguished X₀ D hΦ q.support q.coeff f (fun j _ => ?_) ?_ ?_
  · rw [hq, Polynomial.coeff_map]
    exact hK (Subtype.property _)
  · have h0 : q.eval f = 0 := by rw [hq, eval_map_algebraMap, minpoly.aeval]
    rwa [eval_eq_sum, Polynomial.sum_def] at h0
  · have h1 : q.derivative.eval f ≠ 0 := by
      rw [hq, derivative_map, eval_map_algebraMap]
      exact hsep.aeval_derivative_ne_zero (minpoly.aeval _ f)
    rwa [derivative_eval, Polynomial.sum_def] at h1

end good_function_structure_probabilistic_independence_bounds

end distinguished_element_properties

theorem lift_preserves_prop_k_holds : implication_main_to_base := by
  intro hL I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ h_intro_130 X₀ D f
  exact distinguished_element_properties.all_elements_distinguished X₀ D h_intro_130.hom hL.derivation_negativity_degree h_intro_130.comm f

end bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework
