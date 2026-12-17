import Proofs.k_data_bundle_prop
import Proofs.valuation_height_comap

set_option autoImplicit false
open IntermediateField Set derivation_approximation_framework derivation_approximation_framework.valuation_membership_derivation_extension transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J

namespace ideal_saturation_main_theorems.K

theorem tau_le_W.iff {k K : Type} [Field k] [Field K] [Algebra k K] (fg : field_extension_finitely_generated k K) {n : ℕ} {O : ValuationSubring K} {u : Fin n → K}
    {i : Fin n} {D : Fin n → Derivation k K K} : finite_bertini_kolmogorov.transcendence_basis_jacobian_condition O u i D ↔ transcendence_basis_special_element k O u i ∧ proper_analytic_action_data O (u i) ∧ tangent_space_structure u D := by
  refine ⟨fun ⟨tb, du, un, real_span_lie⟩ => ?_, fun ⟨adjugate_times_eval, un, G_composition⟩ => ⟨adjugate_times_eval.1, Matrix.ext fun a b => (G_composition.dual a b).trans Matrix.one_apply.symm,
    fun a => Iff.trans ⟨un.2.2 a, fun h => h.trans_lt un.2.1⟩ (divisibility_iff_dvd O un.1).symm, adjugate_times_eval.2.2⟩⟩
  have n0 := tb.1.ne_zero i
  have l : O.valuation (u i) < 1 := (un _).2 (by rw [div_self n0]; exact O.one_mem)
  exact ⟨⟨tb, l, real_span_lie⟩, ⟨n0, l, fun a h => (divisibility_iff_dvd O n0).1 ((un a).1 h)⟩, fg, tb,
    fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩

theorem implies_derivation_valuation_framework_3 : k_data_bundle_structure → main_valuation_theorem_finite_bertini_kolmogorov → finite_bertini_kolmogorov.main_valuation_theorem_finite_bertini_kolmogorov := by
  intro o tb k K _ _ _ _ n m q z y μ π monotone_in_g_independence_valuation top fin2_to_int_embedding m1 fin pi_ne_zero_3 t0 t1
  have := mv_poly_zero_coeff (AlgebraicClosure ℚ) k
  have fg : field_extension_finitely_generated k K := fg_def.2 ⟨_, finite_range y, top⟩
  obtain ⟨D, G_composition⟩ := adjugate_matrix_from_b o.main_result_6_2 fg fin2_to_int_embedding
  obtain ⟨M, M0, g, g_at_base, hg⟩ := tb k K n q z D y μ G_composition ⟨top, m1, fin⟩ n m z π monotone_in_g_independence_valuation fin2_to_int_embedding.isAlgebraic_field pi_ne_zero_3
    fun O u i D' adjugate_times_eval un cross_product_pair_polynomial_degree_height_tower I => by
      obtain ⟨β, hβ, index_three, e⟩ := height_attained z O
      have d := (tau_le_W.iff fg).2 ⟨adjugate_times_eval, un, cross_product_pair_polynomial_degree_height_tower⟩
      beta_reduce
      rw [← e, ← map_inv₀, ← divisibility_iff_dvd O (inv_ne_zero index_three), div_inv_eq_mul]
      rcases hβ with rfl | ⟨a, rfl⟩
      · rw [mul_one]
        exact t0 O u i D' d I _ rfl
      · convert t1 a O u i D' d I (wt I i) rfl using 1
        simp only [rel_prod_x, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        ring
  have key : ∀ a, (∀ O : ValuationSubring K, O.valuation a ≤ ht z O) → finite_bertini_kolmogorov.periodicity_data k μ z M (g * a) := by
    intro a ha O u i D' d
    obtain ⟨adjugate_times_eval, un, cross_product_pair_polynomial_degree_height_tower⟩ := (tau_le_W.iff fg).1 d
    have height_data_distance := (o.valuation_extension_property_instance k K fg _ O u i adjugate_times_eval).1
    have h := ((o.height_function_diameter_properties_from_analyticity k K fg _ z D G_composition O height_data_distance).2.1 u i M _ _ adjugate_times_eval un).1
      ((hg O height_data_distance _ un).smul (mul_inv_le_one_of_le₀ (ha O) zero_le))
    obtain ⟨ring_int_embedding, pair_element⟩ := valuation_ratio_of_bases o.main_result_6_2 G_composition cross_product_pair_polynomial_degree_height_tower
    have aeval_ring_hom_transcendence_composite_result : wronskian_2x2 D z = 1 := by
      rw [wronskian_2x2, ← Matrix.det_one (n := Fin n)]
      exact congrArg _ (Matrix.ext fun a b => (G_composition.dual a b).trans Matrix.one_apply.symm)
    rw [one_mul, ← map_pow, ← divisibility_iff_dvd O (pow_ne_zero _ ring_int_embedding)] at h
    convert h using 1
    rw [show (Matrix.of fun a b => D' a (z b)).det = (wronskian_2x2 D u)⁻¹ from eq_inv_of_mul_eq_one_right ((pair_element z).symm.trans aeval_ring_hom_transcendence_composite_result)]
    ring
  exact ⟨M, M0, g, g_at_base, by simpa using key 1 fun O => (map_one _).trans_le (height_one_le_derivation_approximation_framework _ _), fun a => key _ fun O => valuation_le_height z O a⟩

end ideal_saturation_main_theorems.K
