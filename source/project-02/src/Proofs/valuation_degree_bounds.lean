import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.transcendence_valuation_subring

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace degree_bound_valuation_aeval

theorem evaluation_divisibility_monotone {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨P, hP, hb, h0⟩ := hx
  exact ⟨P, hP, (bounded_poly_closure_properties_holds _ Empty g g' P P).1 h hb, h0⟩

theorem valuation_aeval_bound_integrality_adjoin_valuation {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ} (τ : Fin n → K)
    (l : Fin n) (hτ : ∀ k, k ≠ l → τ k ∈ O) (hl : 1 ≤ O.valuation (τ l))
    (P : MvPolynomial (Fin n) ℤ) :
    O.valuation (aeval τ P) ≤ O.valuation (τ l) ^ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  apply Valuation.map_sum_le
  intro d hd
  rw [map_mul, map_prod]
  have h1 : O.valuation (algebraMap ℤ K (P.coeff d)) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff]
    simp
  have h2 : ∏ i ∈ d.support, O.valuation (τ i ^ d i) ≤
      O.valuation (τ l) ^ P.totalDegree := by
    calc ∏ i ∈ d.support, O.valuation (τ i ^ d i)
        ≤ ∏ i ∈ d.support, O.valuation (τ l) ^ d i := by
          apply Finset.prod_le_prod
          intro i _
          rw [map_pow]
          apply pow_le_pow_left'
          by_cases hi : i = l
          · rw [hi]
          · exact ((O.valuation_le_one_iff _).2 (hτ i hi)).trans hl
      _ = O.valuation (τ l) ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := pow_le_pow_right₀ hl (le_totalDegree hd)
  calc _ ≤ 1 * O.valuation (τ l) ^ P.totalDegree := mul_le_mul' h1 h2
    _ = _ := one_mul _

end degree_bound_valuation_aeval

theorem degree_bound_valuation_aeval : lift_preserves_property_b_lift_preservation_main_theorems := by
  intro hPL G G' h_inj_result intro_hypothesis_2 h_aeval_nonzero_2 h_intro_param_4 g d m X hy hm
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_obtained_result⟩ := h_aeval_nonzero_2 g d X hy
  have hG : good_function_structure_probabilistic_independence_bounds G := h_inj_result.1
  have hg₁ : g ≤ g * G g := Nat.le_mul_of_pos_right g (by have := hG.lower_tail_sup g; omega)
  have hy₁ : X.good_tuple_structure_truncated_gauge_approximation (g * G g) X.y :=
    ⟨hy.1.trans hg₁, fun i => degree_bound_valuation_aeval.evaluation_divisibility_monotone hg₁ (hy.2 i)⟩
  obtain ⟨N, e, he, h_deformation⟩ := h_intro_param_4 (g * G g) d X hy₁
  have g_nonzero_tau : ∀ i, X.τ i ≠ 0 := fun i => X.basis.1.ne_zero i
  have hc : aeval X.τ H ≠ 0 := by
    rw [← MvPolynomial.aeval_map_algebraMap ℚ]
    intro h0
    apply h_alg_indep_apply
    have := (injective_iff_map_eq_zero _).1 X.basis.1 _ h0
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using this)
  have key : ∀ f, X.period_matrix_structure m f → ∀ l O, inverse_update_valuation_condition X.τ l O →
      aeval X.τ H ^ m * f / X.τ l ^ (g * G g) ∈ O := by
    intro f hf l O hO
    obtain ⟨gauss_valuation_on_polynomials, nonvanishing_log_representation⟩ := (hPL d X O).2 l hO
    obtain ⟨u, -, hu⟩ := hf O gauss_valuation_on_polynomials
    have hf1 : O.valuation f ≤ 1 :=
      hu.trans (pow_le_one' ((O.valuation_le_one_iff _).2 (nonvanishing_log_representation u)) m)
    obtain ⟨⟨-, hz⟩, h_eval_vanishes, -⟩ := hO 0
    have h_tau_fixed : ∀ k, k ≠ l → X.τ k ∈ O := fun k hk => by
      simpa [Function.update_of_ne hk] using hz k
    have h_zeta_prop : O.valuation (X.τ l)⁻¹ < 1 := by simpa using h_eval_vanishes
    have hl : 1 ≤ O.valuation (X.τ l) := le_of_lt ((Valuation.one_lt_val_iff _ (g_nonzero_tau l)).2 h_zeta_prop)
    have hH := degree_bound_valuation_aeval.valuation_aeval_bound_integrality_adjoin_valuation O X.τ l h_tau_fixed hl H
    have total_coeff_degree : H.totalDegree * m ≤ g * G g := by
      rw [Nat.mul_comm g]; exact Nat.mul_le_mul h_second_component_24.1 hm
    have hle : O.valuation (aeval X.τ H) ^ m * O.valuation f ≤
        O.valuation (X.τ l) ^ (g * G g) :=
      calc _ ≤ (O.valuation (X.τ l) ^ H.totalDegree) ^ m * 1 :=
            mul_le_mul' (pow_le_pow_left' hH m) hf1
        _ = O.valuation (X.τ l) ^ (H.totalDegree * m) := by rw [mul_one, pow_mul]
        _ ≤ _ := pow_le_pow_right₀ hl total_coeff_degree
    rw [← O.valuation_le_one_iff, map_div₀, map_mul, map_pow, map_pow]
    have hpos : 0 < O.valuation (X.τ l) ^ (g * G g) :=
      lt_of_lt_of_le zero_lt_one (one_le_pow₀ hl)
    exact (div_le_one₀ hpos).2 hle
  set c := aeval X.τ H ^ m with h_c_def_4
  have hc' : c ≠ 0 := pow_ne_zero _ hc
  let E : alg_indep_data_algebraic_independence_bounding := alg_indep_data_algebraic_independence_bounding.mk (K := X.K) (τ := Fin X.n) X.τ X.basis.1
  have h_extra_48 : has_nat_size.inverse_and_integer_relation_preservation G := intro_hypothesis_2.1
  have h_intro_var_49 : has_nat_size.number_field_p_adic_transfer G := intro_hypothesis_2.2.1
  have h_tendsto_8 : ∀ k, bounded_dependence_with_constant (G (g * G g)) X.τ (X.τ k) := fun k =>
    (h_extra_48 E (g * G g) (X.y 0) (X.y 0) (hy₁.2 0) (hy₁.2 0)).2.2.2.2.1 k
  have exponential_size_bound : G g ≤ G^[1] g := le_rfl
  have index_three : g ≤ G^[1] g := hG.le_iterate_self 1 g
  have product_le_exponential : g * G g ≤ G^[2] g := hG.entropy_subadditive index_three exponential_size_bound
  have card_le_two_pow_threshold : G (g * G g) ≤ G^[3] g := hG.iterate_bound_apply_g product_le_exponential
  have complex_expression_le_bound : G (G (g * G g)) ≤ G^[4] g := hG.iterate_bound_apply_g card_le_two_pow_threshold
  have b_le_approximation : bounded_height_number_field_structure (G (g * G g)) (H ^ m) := by
    have := (bounded_poly_closure_properties_holds _ Empty (G g) 0 H H).2.2.2.2.2.2.2.1 h_second_component_24 m
    refine (bounded_poly_closure_properties_holds _ Empty _ _ (H ^ m) (H ^ m)).1 ?_ this
    calc m * G g ≤ g * G g := Nat.mul_le_mul_right _ hm
      _ ≤ G (g * G g) := (hG.lower_tail_sup _).le
  refine ⟨N, fun i => e i * c⁻¹,
    ⟨he.1.trans ((hG.le_iterate_self 0 _).trans ?_), fun i => ?_⟩, ?_⟩
  · exact h_inj_result.le (i := 3) card_le_two_pow_threshold (by norm_num)
  · let w : Option (Fin X.n) → X.K := fun o => o.elim (e i) X.τ
    have hw : ∀ o, bounded_dependence_with_constant (G (g * G g)) E.y (w o) := by
      intro o; cases o with
      | none => exact he.2 i
      | some k => exact h_tendsto_8 k
    have hq : bounded_rational_expression (G (g * G g)) w (e i * c⁻¹) := by
      refine ⟨MvPolynomial.X none, rename some (H ^ m), ?_, 
        (bounded_poly_closure_properties_holds (Fin X.n) (Option (Fin X.n)) (G (g * G g)) 0 (H ^ m)
          (H ^ m)).2.2.2.2.2.2.2.2.2.1
          b_le_approximation some,
        ?_, ?_⟩
      · have h1 := (bounded_poly_closure_properties_holds (Option (Fin X.n)) Empty 0 0 0 0).2.2.1 none
        exact (bounded_poly_closure_properties_holds _ Empty 1 _ (MvPolynomial.X none) (MvPolynomial.X none)).1
          (by have := hG.lower_tail_sup (g * G g); omega) h1
      · rw [aeval_rename]; simpa [w, Function.comp_def, h_c_def_4] using hc'
      · rw [aeval_rename, MvPolynomial.aeval_X]
        have : aeval (w ∘ some) (H ^ m) = c := by simp [w, Function.comp_def, h_c_def_4]
        rw [this]; simp [w]; field_simp
    have := (h_intro_var_49 E (G (g * G g)) (Option (Fin X.n))).1 w (e i * c⁻¹) hw hq
    exact degree_bound_valuation_aeval.evaluation_divisibility_monotone (h_inj_result.le (i := 4) complex_expression_le_bound (by norm_num)) this
  · intro f hf
    have hx := h_deformation (c * f) (h_obtained_result m f hf) (key f hf)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨a, ?_⟩
    have : f = (c * f) * c⁻¹ := by field_simp
    rw [this, ← ha, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
