module
public import Proofs.regular_lift_coord_map
public import Proofs.lift_vanishing_valuation
public import Proofs.derivative_quotient_lift_identity
public import Proofs.valuation_recurrence_id
public import Proofs.trace_coefficient_formula

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial witt_vector_length_two IntermediateField
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (witt_vector_length_two p k) A] [CharP K p] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K]

variable {M : perfect_ring_data p k K A} {E : α → A}

omit [CharP K p] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
structure data_structure_linear_recurrence_and_polynomial_bounds_3.triple_lattice_condition (D : data_structure_linear_recurrence_and_polynomial_bounds_3 p k) (c c' : witness_data_linear_recurrence_and_polynomial_bounds M E) : Prop where
  G_expand_sum : D.G = c.G
  half_module : transcendental_pair_structure (M.red c.x) (M.red c.y) (restrict_witt_vector_polynomial c.G)
  mul_den : c'.x * aevalAeval c.x c.y D.den = aevalAeval c.x c.y D.num
  monic : D.m.Monic
  ne_zero : D.n ≠ 0
  bezout_identity_for_norm_derivative : D.m ∣ 1 - D.a * D.n
  good : ∀ P : place_type_measure_minkowski_constructions k K, P.1 (M.red c.x) ≤ 1 → P.1 (aeval (M.red c.x) D.n) = 1 → c.good_function_structure_probabilistic_independence_bounds P
  h_good_bound : ∀ P : place_type_measure_minkowski_constructions k K, ¬(P.1 (M.red c.x) ≤ 1 ∧ P.1 (aeval (M.red c.x) D.n) = 1) → c'.good_function_structure_probabilistic_independence_bounds P
  wronskian : aevalAeval (M.red c.x) (M.red c.y)
    (ternary_op (restrict_witt_vector_polynomial D.G) (restrict_witt_vector_polynomial D.den) (restrict_witt_vector_polynomial D.num) * D.U) = aeval (M.red c.x) (D.n * D.m)

theorem regular_lift_structure.eval_function_on_good_pair (F : regular_lift_structure M E) (hx : dual_separation_condition k M.pair_def) {D : data_structure_linear_recurrence_and_polynomial_bounds_3 p k}
    {c c' : witness_data_linear_recurrence_and_polynomial_bounds M E} (hD : D.triple_lattice_condition c c') {h : K} (hh : h ∈ def_zsmul_submodule k M.pair_def (p + 1)) {B : k[X][Y]} {r : ℕ}
    (hr : r ≤ 2 * p) (hB : h / dual_derivation k M.pair_def (M.red c.x) ^ (p + 1) * aeval (M.red c.x) D.n ^ r =
      aevalAeval (M.red c.x) (M.red c.y) B) : F.scaled_coord_function h = D.branch_scalar B r := by
  classical
  set x := M.red c.x
  set y := M.red c.y
  have hxt : Transcendental k x := hD.half_module.transcendental
  have kernel_nonzero : ∀ q : k[X], q ≠ 0 → aeval x q ≠ 0 := fun q hq h0 => hq (transcendental_iff.mp hxt q h0)
  have hnx : aeval x D.n ≠ 0 := kernel_nonzero _ hD.ne_zero
  have h_deriv_on_ratfunc : aeval x D.m ≠ 0 := kernel_nonzero _ hD.monic.ne_zero
  have hx0 : x ≠ 0 := fun h0 => hxt (h0 ▸ isAlgebraic_zero)
  obtain ⟨φ, hφ⟩ := c.exists_lift_vanishing_at_point
  obtain ⟨φ', hφ'⟩ := c'.exists_lift_vanishing_at_point
  let ψ : place_type_measure_minkowski_constructions k K → M.Lift := fun P => if P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1 then φ else φ'
  have hψ : ∀ P, M.is_integral_over_adjoin E P (ψ P) := fun P => by
    by_cases hP : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · simp only [ψ, hP, and_self, ite_true]
      exact (hD.good P hP.1 hP.2).integral_lift_vanishing (by rw [hφ, map_zero]; exact zero_le)
    · simp only [ψ, hP, ite_false]
      exact (hD.h_good_bound P hP).integral_lift_vanishing (by rw [hφ', map_zero]; exact zero_le)
  have hc : ∀ P, M.exponential_value_achieved E P := fun P => by
    by_cases hP : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · exact (hD.good P hP.1 hP.2).membership_in_span hx
    · exact (hD.h_good_bound P hP).membership_in_span hx
  have hfin : {P | (ψ P).digit_value c.x ≠ 0}.Finite := by
    refine ((polys_coeff_ne_one_finite (k := k) hx0).union (polys_coeff_ne_one_finite (k := k) hnx)).subset fun P hP => ?_
    by_cases h1 : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · exact absurd (by simp only [ψ, h1, and_self, ite_true, hφ]) hP
    · by_cases h2 : P.1 x = 1
      · exact Or.inr fun h3 => h1 ⟨h2.le, h3⟩
      · exact Or.inl h2
  rw [F.map_formula_via_lifts hx hc hh c.coordinate_field_transcendental_separable hψ hfin]
  set g := h / dual_derivation k M.pair_def x ^ (p + 1) * φ'.digit_value c.x
  have hoff : ((h / dual_derivation k M.pair_def x ^ (p + 1)) • fun P => (ψ P).digit_value c.x) = conditional_zero_or_g_valuation_function x (aeval x D.n) g := by
    funext P
    simp only [Pi.smul_apply, smul_eq_mul, conditional_zero_or_g_valuation_function, ψ]
    split_ifs <;> first | rfl | simp [hφ]
  rw [hoff]
  obtain ⟨q, hq⟩ := hD.bezout_identity_for_norm_derivative
  have hab : D.a * D.n + q * D.m = 1 := by linear_combination (-1 : k[X]) * hq
  have bound_monotone_exponent := quotient_lift_identity (M := M) (differential_at_tangent_vector_of_unit hx) ((tangent_vector_iff_differential_nonzero hx).1 c.coordinate_field_transcendental_separable)
    c.aeval_eq_zero hD.mul_den hφ'
  rw [← hD.G_expand_sum] at bound_monotone_exponent
  have hw := hD.wronskian
  simp only [map_mul] at hw
  have hW : (aevalAeval x y (ternary_op (restrict_witt_vector_polynomial D.G) (restrict_witt_vector_polynomial D.den) (restrict_witt_vector_polynomial D.num)) *
      aevalAeval x y D.U) ^ p = (aeval x D.n * aeval x D.m) ^ p := by rw [hw]
  have v_le_bound_expr : g * aeval x D.n ^ (r + p) * aeval x D.m ^ p =
      -aevalAeval x y (B * quotient_cross_derivative D.G D.num D.den * D.U ^ p) := by
    simp only [map_mul, map_pow]
    linear_combination (φ'.digit_value c.x * (aeval x D.n * aeval x D.m) ^ p) * hB -
      (aevalAeval x y B * φ'.digit_value c.x) * hW + (aevalAeval x y B * aevalAeval x y D.U ^ p) * bound_monotone_exponent
  have hg : ∀ P : place_type_measure_minkowski_constructions k K, P.1 x ≤ 1 → P.1 (g * aeval x D.n ^ (r + p) * aeval x D.m ^ p) ≤ 1 := fun P hP => by
    rw [v_le_bound_expr, Valuation.map_neg]
    exact valuation_le_one_on_aevalAeval P hP (valuation_y_bound_from_monic_poly P (map_preserves_monic c.monic) c.aeval_G_is_zero_lifting_and_vanishing_conditions hP) _
  rw [identity_linear_recurrence_and_polynomial_bounds c.coordinate_field_transcendental_separable hab (by omega) hg]
  have eval_rename_sum_inr_eq_aeval_map : aeval x D.n ^ (3 * p) = aeval x D.n ^ (2 * p - r) * aeval x D.n ^ (r + p) := by
    rw [← pow_add]; congr 1; omega
  have hfm : aeval x (D.a * D.n) ^ (3 * p) * g * aeval x D.m ^ p = -aevalAeval x y (D.cramer_vector B r) := by
    simp only [data_structure_linear_recurrence_and_polynomial_bounds_3.cramer_vector, map_mul, map_pow, aevalAeval_C] at v_le_bound_expr ⊢
    linear_combination (aeval x D.a ^ (3 * p) * aeval x D.n ^ (2 * p - r)) * v_le_bound_expr +
      (aeval x D.a ^ (3 * p) * g * aeval x D.m ^ p) * eval_rename_sum_inr_eq_aeval_map
  have h_swap_eq_sum : transcendental_pair_structure x y (restrict_witt_vector_polynomial D.G) := hD.G_expand_sum ▸ hD.half_module
  set ξ := IntermediateField.AdjoinSimple.gen k x
  have hξ : ∀ q : k[X], algebraMap k⟮x⟯ K (aeval ξ q) = aeval x q := fun q => by
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]
  have h_last_25 : aeval ξ D.m ≠ 0 := fun h0 => h_deriv_on_ratfunc (by rw [← hξ, h0, map_zero])
  have hf : aeval x (D.a * D.n) ^ (3 * p) * g = algebraMap k⟮x⟯ K ((aeval ξ D.m ^ p)⁻¹) *
      aevalAeval x y (-D.cramer_vector B r) := by
    rw [map_inv₀, map_pow, hξ, map_neg, ← hfm]
    field_simp
  have pred_trace : Algebra.trace k⟮x⟯ K (aeval x (D.a * D.n) ^ (3 * p) * g) =
      aeval ξ (-((D.cramer_vector B r * derivative (restrict_witt_vector_polynomial D.G)) %ₘ restrict_witt_vector_polynomial D.G).coeff
        ((restrict_witt_vector_polynomial D.G).natDegree - 1)) / aeval ξ (D.m ^ p) := by
    rw [hf, ← Algebra.smul_def, LinearMap.map_smul, h_swap_eq_sum.trace_product_derivative_coefficient c.coordinate_field_transcendental_separable, smul_eq_mul, neg_mul,
      neg_modByMonic, coeff_neg, map_pow, div_eq_inv_mul]
  rw [trace_to_remainder_coefficient c.coordinate_field_transcendental_separable (hD.monic.pow p) pred_trace, neg_modByMonic, coeff_neg, neg_neg]
  rfl

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
