module
public import Proofs.root_approx_galois_descent

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_remaining_13⟩ := hx
  exact ⟨H, h_alg_indep_apply, step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding h h_second_component_16, h_remaining_13⟩

private theorem one_is_approximable_at_every_degree {σ : Type} (g : ℕ) : bounded_height_number_field_structure g (1 : MvPolynomial σ ℤ) := by
  simpa using step_base_weak_bound.size_bound_constant (σ := σ) (g := g) 1 (by simpa using Nat.one_le_two_pow)

private theorem alg_indep_eval_injective {ν K : Type} [Field K] [CharZero K] {v : ν → K} (boolean_component_weight : AlgebraicIndependent ℚ v) :
    Function.Injective (aeval v : MvPolynomial ν ℤ →ₐ[ℤ] K) := by
  intro p q hpq
  refine map_injective (algebraMap ℤ ℚ) (fun a b h => by simpa using h)
    (algebraicIndependent_iff_injective_aeval.1 boolean_component_weight ?_)
  rw [aeval_map_algebraMap, aeval_map_algebraMap]
  exact hpq

theorem iterated_approximation_transfer {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) {K τ ν : Type} [Field K] [CharZero K] [Finite τ]
    (y : τ → K) (hy : AlgebraicIndependent ℚ y) (v : ν → K) (boolean_component_weight : AlgebraicIndependent ℚ v) {g m : ℕ}
    (hgm : g ≤ m) (hvs : ∀ t, bounded_dependence_with_constant m y (v t)) (x : K)
    (hx : bounded_dependence_with_constant g v x) : bounded_dependence_with_constant (G^[4] m) y x := by
  classical
  have := Fintype.ofFinite τ
  have h_intro_var_38 : size_bound_class.number_field_p_adic_transfer G := hT.1.2.1
  let E : alg_indep_data_algebraic_independence_bounding := { K := K, τ := τ, y := y, indep := hy }
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_remaining_13⟩ := hx
  let φ : MvPolynomial ν ℤ →+* K := ((aeval v : MvPolynomial ν ℤ →ₐ[ℤ] K) : MvPolynomial ν ℤ →+* K)
  let Q := optionEquivLeft ℤ ν H
  have hQb : poly_of_mv_poly_bounded_bounded_model_framework g Q := step_base_weak_bound.g_tightness_option_equiv h_second_component_16
  let R : Polynomial K := Q.map φ
  have r_nonneg : R ≠ 0 := by
    intro h
    refine h_alg_indep_apply ((optionEquivLeft ℤ ν).injective ?_)
    rw [map_zero]
    exact Polynomial.map_injective φ (alg_indep_eval_injective boolean_component_weight) (h.trans (Polynomial.map_zero φ).symm)
  have total_coeff_degree : R.natDegree ≤ G m := Polynomial.natDegree_map_le.trans (hQb.1.trans (hgm.trans (hG.lower_tail_sup m).le))
  have homogeneous_form_eval_diophantine_approximation_main_2 : R.eval x = 0 := by
    rw [Polynomial.eval_map, step_base_weak_bound.eval_optionEquivLeft_aeval]
    exact h_remaining_13
  have h_deg : ∀ i, bounded_dependence_with_constant (G m) E.y (R.coeff i) := by
    intro i
    rw [Polynomial.coeff_map]
    refine (h_intro_var_38 E m ν).1 v (φ (Q.coeff i)) hvs
      ⟨Q.coeff i, 1, step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding hgm (hQb.2 i), one_is_approximable_at_every_degree m, ?_, ?_⟩
    · simp
    · simp [φ]
  have bounded_integral_power_and_root := algebraic_element_is_ramified hT E (G m) R x r_nonneg total_coeff_degree h_deg homogeneous_form_eval_diophantine_approximation_main_2
  refine evaluation_divisibility_monotone ?_ bounded_integral_power_and_root
  have h1 : 2 * G m + 2 ≤ G^[2] m := by
    have h := hG.iterate_grow_power_bound (i := 1) (b := m) (x := G^[1] m + 2) (y := 2) le_rfl (by omega)
    rw [Function.iterate_one] at h
    nlinarith
  exact (hG.iterate_bound_apply_g h1).trans (hG.lift_iterate_monotone (by norm_num) le_rfl)

end valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
