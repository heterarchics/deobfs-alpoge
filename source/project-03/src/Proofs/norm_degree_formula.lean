module
public import Proofs.valuation_polynomial_roots
public import Proofs.transcendental_separable_extensions
public import Proofs.valuation_norm_multiplicative

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [transcendental_extension_class_valuation_derivation_degree k L] {x u : L} {c : k[X]}

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
private theorem abs_value_of_polynomial_eval {K : Type} [Field K] [Algebra k K] {P : place_type_measure_minkowski_constructions k K} {z : K}
    (hz : 1 < P.1 z) {q : k[X]} (hq : q ≠ 0) : P.1 (aeval z q) = P.1 z ^ q.natDegree := by
  have norm_nonneg_z : z ≠ 0 := by rintro rfl; simp at hz
  have htop :
      P.1 (aeval z (monomial q.natDegree (q.coeff q.natDegree))) = P.1 z ^ q.natDegree := by
    rw [aeval_monomial, map_mul, map_pow, ← leadingCoeff, P.2.2 _ (leadingCoeff_ne_zero.2 hq),
      one_mul]
  rw [P.v_as_polynomial_in_V norm_nonneg_z, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hz
  conv_lhs => rw [q.as_sum_range' (q.natDegree + 1) (Nat.lt_succ_self _)]
  rw [map_sum, Finset.sum_range_succ, Valuation.map_add_eq_of_lt_right, htop]
  rw [htop]
  refine Valuation.map_sum_lt _ (by simp [norm_nonneg_z]) fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [aeval_monomial, map_mul, map_pow]
  calc _ ≤ 1 * P.1 z ^ i := by gcongr; exact valuation_unit_bound_valuation_derivation_degree P _
    _ < _ := by
      rw [one_mul, P.v_as_polynomial_in_V norm_nonneg_z, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_lt_exp,
        nsmul_eq_mul, nsmul_eq_mul]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hi) hz

theorem norm_nonvanishing_at_unit_ball (hx : dual_separation_condition k x) (hc : Algebra.norm k⟮x⟯ u = aeval (AdjoinSimple.gen k x) c) {a : k}
    (h : ∀ Q : place_type_measure_minkowski_constructions k L, Q.1 (x - algebraMap k L a) < 1 → Q.1 u = 1) : c.eval a ≠ 0 := by
  have := transcendental_restrict_scalars_finite_dim_applied (k := k) hx
  obtain ⟨b, ⟨hb, -⟩, -⟩ := property_of_element_c hx a
  have hb1 : b.1 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ a) < 1 :=
    (b.valuation_of_over_prime_positive fun e => by simp [e, place_type_measure_minkowski_constructions.valuation_log_val] at hb).1 hb
  have hn : b.1 ((adjoin_simple_to_algebraic_closure (k := k) x).index_shift_fn u) = 1 :=
    norm_eq_one_of_val_eq_one (adjoin_simple_to_algebraic_closure x) fun Q hQ => h Q <| by
      have h0 := (truncated_statement_placeholder hx a Q b hb).1 hQ
      exact (Q.valuation_of_over_prime_positive fun e => by simp [e, place_type_measure_minkowski_constructions.valuation_log_val] at h0).1 h0
  change b.1 (Algebra.norm k⟮x⟯ u) = 1 at hn
  rw [hc] at hn
  intro h0
  obtain ⟨d, hd⟩ := dvd_iff_isRoot.2 h0
  rw [hd, map_mul, map_mul, map_sub, aeval_X, aeval_C] at hn
  exact lt_irrefl _ (hn ▸ (mul_le_of_le_one_right' (valuation_polynomial_eval_bound_valuation_derivation_degree b (valuation_element_bound b hb1) d)).trans_lt hb1)

theorem norm_degree_formula (hx : dual_separation_condition k x) (hc : Algebra.norm k⟮x⟯ u = aeval (AdjoinSimple.gen k x) c) {D : ℕ}
    (h : ∀ Q : place_type_measure_minkowski_constructions k L, 1 < Q.1 x → Q.1 u = Q.1 x ^ D) : c ≠ 0 ∧ c.natDegree = finrank k⟮x⟯ L * D := by
  have := transcendental_restrict_scalars_finite_dim_applied (k := k) hx
  have := transcendental_finite_dimensional_valuation_derivation_degree hx.1
  obtain ⟨b, ⟨hb, hb1⟩, -⟩ := private_main_claim_field_extensions hx
  have degree_bound_eq_2 : ∀ Q, (adjoin_simple_to_algebraic_closure (k := k) x).project_x Q = b → 1 < Q.1 x := fun Q hQ => by
    have := (property_of_valuation_subring hx Q b hb).1 hQ
    exact not_le.1 fun h' => by have := (Q.valuation_le_one_implies_int_val_nonneg x).2 h'; omega
  obtain ⟨Q, hQ⟩ := (adjoin_simple_to_algebraic_closure (k := k) x).mmap_fiber_map_surjective b
  have h_q_plus_one_bound := degree_bound_eq_2 Q hQ
  have hx0 : x ≠ 0 := by rintro rfl; simp at h_q_plus_one_bound
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := h Q h_q_plus_one_bound
    rw [map_zero] at this
    exact pow_ne_zero D ((_root_.map_ne_zero _).2 hx0) this.symm
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact Algebra.norm_ne_zero_iff.2 hu0 hc
  refine ⟨hc0, ?_⟩
  have hn : b.1 ((adjoin_simple_to_algebraic_closure (k := k) x).index_shift_fn (u * (x ^ D)⁻¹)) = 1 :=
    norm_eq_one_of_val_eq_one (adjoin_simple_to_algebraic_closure x) fun Q' hQ' => by
      rw [map_mul, map_inv₀, map_pow, h Q' (degree_bound_eq_2 Q' hQ'),
        mul_inv_cancel₀ (pow_ne_zero D ((_root_.map_ne_zero _).2 hx0))]
  change b.1 (Algebra.norm k⟮x⟯ (u * (x ^ D)⁻¹)) = 1 at hn
  have e : (x ^ D)⁻¹ = algebraMap k⟮x⟯ L ((AdjoinSimple.gen k x ^ D)⁻¹) := by
    rw [map_inv₀, map_pow, AdjoinSimple.algebraMap_gen]
  have xi_ne_zero : AdjoinSimple.gen k x ≠ 0 := by rintro h0; simp [h0, place_type_measure_minkowski_constructions.valuation_log_val] at hb1
  have hξ : b.1 (AdjoinSimple.gen k x) = WithZero.exp 1 := by rw [b.v_as_polynomial_in_V xi_ne_zero, hb1, neg_neg]
  rw [e, map_mul, Algebra.norm_algebraMap, hc, map_mul, map_pow, map_inv₀, map_pow,
    abs_value_of_polynomial_eval (hξ ▸ by decide) hc0, hξ, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul,
    ← WithZero.exp_neg, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero,
    WithZero.exp_inj] at hn
  simp only [nsmul_eq_mul, mul_one] at hn
  have : (c.natDegree : ℤ) = finrank k⟮x⟯ L * D := by linarith
  exact_mod_cast this

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
theorem monic_poly_eval_norm_one {χ : k[X][Y]} (hχ : χ.Monic) (h0 : aevalAeval x u χ = 0) {P : place_type_measure_minkowski_constructions k L}
    (hx : P.1 x ≤ 1) (h : P.1 (aeval x (χ.coeff 0)) = 1) : P.1 u = 1 := by
  have hu := valuation_y_bound_from_monic_poly P hχ h0 hx
  refine hu.antisymm (not_lt.1 fun hlt => ?_)
  have e := congrArg (aevalAeval x u) (divX_mul_X_add χ)
  rw [map_add, map_mul, aevalAeval_C, aevalAeval_Y, h0] at e
  have e' : aeval x (χ.coeff 0) = -(aevalAeval x u χ.divX * u) := eq_neg_of_add_eq_zero_right e
  rw [e', Valuation.map_neg, map_mul] at h
  exact lt_irrefl _ (h ▸ (mul_le_of_le_one_left'
    (valuation_le_one_on_aevalAeval P hx hu _)).trans_lt hlt)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
