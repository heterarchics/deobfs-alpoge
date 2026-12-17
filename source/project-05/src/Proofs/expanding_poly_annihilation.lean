module
public import Proofs.poly_decomposition_option
public import Proofs.mv_polynomial_l1_norm_2
public import Proofs.algebraic_independence_bounding
public import Proofs.double_exponential_growth_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence.schmidt_bunnell_jacobian
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem g_is_expanding {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem double_g_preserves_relation {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (h_intro_var_38 : size_bound_class.number_field_p_adic_transfer G)
    (E : alg_indep_data_algebraic_independence_bounding) {ι κ : Type} (W : ι → E.K) (m : ℕ) (hW : ∀ l, bounded_dependence_with_constant (G m) E.y (W l))
    (a : κ → E.K) (ha : ∀ j, bounded_rational_expression (algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m) W (a j)) (j : κ) :
    bounded_dependence_with_constant (G (G (algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m))) E.y (a j) :=
  (h_intro_var_38 E (G (algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m)) ι).1 W (a j) (fun l ↦ bounded_dependence_with_constant.mono (hG.1 (algebraic_independence_bounding.tower_double_exponential_lower_bound m)) (hW l))
    (bounded_rational_expression.mono (g_is_expanding hG _).le (ha j))

theorem in_set_iterate_2 {G : ℕ → ℕ} (h_bounded_3 : good_function_structure_probabilistic_independence_bounds G) (h_intro_var_38 : size_bound_class.number_field_p_adic_transfer G) (E : alg_indep_data_algebraic_independence_bounding)
    {ι κ : Type} (W : ι → E.K) (m : ℕ) (hW : ∀ l, bounded_dependence_with_constant (G m) E.y (W l))
    (a : κ → E.K) (ha : ∀ j, bounded_rational_expression (algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m) W (a j)) (j : κ) :
    bounded_dependence_with_constant (algebraic_independence_bounding.iterated_triple_apply G m) E.y (a j) :=
  bounded_dependence_with_constant.mono (h_bounded_3.1 (g_is_expanding h_bounded_3 _).le)
    (double_g_preserves_relation h_bounded_3 h_intro_var_38 E W m hW a ha j)

theorem existence_of_polynomial_annihilation {G : ℕ → ℕ} (h_bounded_3 : good_function_structure_probabilistic_independence_bounds G) (h_intro_var_38 : size_bound_class.number_field_p_adic_transfer G)
    (h_intro_ctx : size_bound_class.non_indep_bounded_is_small G) (E : alg_indep_data_algebraic_independence_bounding) {ι κ : Type} [Fintype κ] (W : ι → E.K)
    (m : ℕ) (hτ : Fintype.card E.τ ≤ m) (hW : ∀ l, bounded_dependence_with_constant (G m) E.y (W l))
    (hκ : Fintype.card κ ≤ algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m) (a : κ → E.K)
    (ha : ∀ j, bounded_rational_expression (algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m) W (a j)) (y : E.K) (hy_witness : bounded_dependence_with_constant (G m) E.y y)
    (hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) y) :
    ∃ (L : ℕ) (A : Fin (L + 1) → MvPolynomial κ ℤ), L ≤ algebraic_independence_bounding.iterated_triple_apply G m ∧
      (∀ j, bounded_height_number_field_structure (algebraic_independence_bounding.iterated_triple_apply G m) (A j)) ∧
      aeval a (A (Fin.last L)) ≠ 0 ∧ ∑ j, aeval a (A j) * y ^ (j : ℕ) = 0 := by
  classical
  set g₂ := G (G (algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m))
  have hf : algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m < G (algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m) := g_is_expanding h_bounded_3 _
  have hf₂ : G (algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m) < g₂ := g_is_expanding h_bounded_3 _
  have filter_eval_clear_denominator : m ≤ g₂ := (algebraic_independence_bounding.tower_double_exponential_lower_bound m).trans (hf.trans hf₂).le
  have measurable_g : G m ≤ g₂ := (h_bounded_3.1 (algebraic_independence_bounding.tower_double_exponential_lower_bound m)).trans hf₂.le
  obtain ⟨s, hs⟩ := (AlgebraicIndependent.matroid ℚ E.K).exists_isBasis (Set.range a)
  obtain ⟨hind, hsub, -⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hs
  have h_yh : IsAlgebraic (Algebra.adjoin ℚ s) y :=
    (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis hs).mpr
      (IntermediateField.isAlgebraic_adjoin_iff.mp hy)
  choose e he using fun x : s ↦ hsub x.2
  have hae : a ∘ e = ((↑) : s → E.K) := funext he
  have e_injective_2 : Function.Injective e := fun x x' h ↦ Subtype.ext (by rw [← he x, ← he x', h])
  have : Fintype s := Fintype.ofInjective e e_injective_2
  have hcard : Fintype.card s ≤ Fintype.card κ := Fintype.card_le_of_injective e e_injective_2
  have aeval_injective : AlgebraicIndependent ℚ ((↑) : s → E.K) := hind
  have not_indep_x : ¬ AlgebraicIndependent ℚ (fun o : Option s ↦ o.elim y ((↑) : s → E.K)) := by
    rw [AlgebraicIndependent.option_iff, Subtype.range_coe]
    exact fun h ↦ h.2 h_yh
  have weighted_monomial_function : E.good_tuple_structure_truncated_gauge_approximation g₂ (fun o : Option s ↦ o.elim y ((↑) : s → E.K)) := by
    refine ⟨hτ.trans filter_eval_clear_denominator, ?_, ?_⟩
    · rw [Fintype.card_option]
      omega
    · rintro (_ | x)
      · exact bounded_dependence_with_constant.mono measurable_g hy_witness
      · obtain ⟨j, hj⟩ := hsub x.2
        change bounded_dependence_with_constant g₂ E.y (x : E.K)
        rw [← hj]
        exact double_g_preserves_relation h_bounded_3 h_intro_var_38 E W m hW a ha j
  obtain ⟨H, hH, h_second_component_16, h_coeff_degree_3⟩ := h_intro_ctx E g₂ (Option s) _ weighted_monomial_function not_indep_x
  obtain ⟨L, A, hL, hA, hlast, hsum⟩ :=
    option_polynomial_decomposition _ aeval_injective y H hH h_coeff_degree_3
  refine ⟨L, fun j ↦ rename e (A j), hL.trans h_second_component_16.1, fun j ↦ ?_, ?_, ?_⟩
  · dsimp only
    rw [hA j]
    exact bounded_height_number_field_structure.rename e (bounded_height_number_field_structure.v_bound_preserved_under_coeff_extraction h_second_component_16 j)
  · rwa [aeval_rename, hae]
  · simpa only [aeval_rename, hae] using hsum

end valuation_height_bounds_4.derivations_and_power_series_independence.schmidt_bunnell_jacobian
