import Proofs.valuation_bound_implication_chain
import Proofs.kaehler_valuation_bounds

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.schneider_transcendence_height

namespace bounded_height_framework.valuation_bound_main_theorem.valuation_subring_approximation_3

def restrict_embedding_to_smaller_subalgebra (G : MvPolynomial (Fin 2) ℚ) : Polynomial ℚ := aeval ![1, Polynomial.X] G

theorem aeval_eq_univariate_aeval {A : Type} [CommRing A] [Algebra ℚ A] (G : MvPolynomial (Fin 2) ℚ) (a : A) :
    aeval ![1, a] G = Polynomial.aeval a (restrict_embedding_to_smaller_subalgebra G) := by
  have h : (fun i => Polynomial.aeval a ((![1, Polynomial.X] : Fin 2 → Polynomial ℚ) i)) = ![1, a] := by
    funext i
    fin_cases i <;> simp
  rw [restrict_embedding_to_smaller_subalgebra, MvPolynomial.comp_aeval_apply, h]

theorem eval_zero_implies_univariate_conversion_zero {G : MvPolynomial (Fin 2) ℚ} (h : aeval line_chart.x G = 0) : restrict_embedding_to_smaller_subalgebra G = 0 :=
  transcendental_iff.1 (RatFunc.transcendental_X (K := ℚ)) _ (by rw [← aeval_eq_univariate_aeval]; exact h)

theorem transcendence_predicate_at_point_one_t {F : Type} [Field F] [CharZero F] (t : F) : is_special_point_height_valuation_transfer line_chart (![1, t] : Fin 2 → F) := by
  refine ⟨fun h => one_ne_zero (congrFun h 0), fun G _ _ hG => ?_⟩
  exact (aeval_eq_univariate_aeval G t).trans (by rw [eval_zero_implies_univariate_conversion_zero hG, map_zero])

theorem valuation_bound_implies_approximation_criterion {F : Type} [Field F] [CharZero F] (t : F)
    (ht : ∀ O : ValuationSubring F, O.valuation 6 = 1 → O.valuation (t ^ 6 - 1) < 1 →
      ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2) :
    test_equation.valuation_subring_condition_schneider_transcendence_height ({1 / 6} : Finset F) (![1, t] : Fin 2 → F) := by
  show ∀ O : ValuationSubring F, (∀ c ∈ ({1 / 6} : Finset F), c ∈ O) → ∀ (_ : Fin 1) (b : Fin 2),
    (![1, t] : Fin 2 → F) b ≠ 0 → (∀ i : Fin 2, (![1, t] : Fin 2 → F) i / (![1, t] : Fin 2 → F) b ∈ O) →
      (∃ _ : Fin 1, 1 ≤ O.valuation (aeval (![1, t] : Fin 2 → F) x1_pow6_minus_x0_pow6 / (![1, t] : Fin 2 → F) b ^ 6)) ∨
        ∃ x, O.valuation x < 1 ∧ ∀ _ : Fin 1,
          O.valuation (aeval (![1, t] : Fin 2 → F) x1_pow6_minus_x0_pow6 / (![1, t] : Fin 2 → F) b ^ 6) ^ 1 ≤ O.valuation x ^ 2
  intro O hO _ b hb hbO
  have reduction_coordinate_height_dichotomy : O.valuation 6 = 1 := valuation_of_unit_eq_one O (b := 1 / 6) (by simp) (hO _ (by simp)) (by norm_num)
  have hT : aeval (![1, t] : Fin 2 → F) x1_pow6_minus_x0_pow6 = t ^ 6 - 1 := by simp [x1_pow6_minus_x0_pow6]
  suffices key : 1 ≤ O.valuation ((t ^ 6 - 1) / (![1, t] : Fin 2 → F) b ^ 6) ∨
      (O.valuation ((t ^ 6 - 1) / (![1, t] : Fin 2 → F) b ^ 6) ≤ O.valuation (t ^ 6 - 1) ∧
        O.valuation (t ^ 6 - 1) < 1) by
    rw [hT]
    rcases key with key | ⟨hle, hlt⟩
    · exact Or.inl ⟨0, key⟩
    · obtain ⟨ξ, hξ, h_mem_t_2⟩ := ht O reduction_coordinate_height_dichotomy hlt
      exact Or.inr ⟨ξ, hξ, fun _ => by rw [pow_one]; exact hle.trans h_mem_t_2⟩
  have hunit : ∀ r : F, O.valuation r = O.valuation (t ^ 6 - 1) →
      1 ≤ O.valuation r ∨ (O.valuation r ≤ O.valuation (t ^ 6 - 1) ∧ O.valuation (t ^ 6 - 1) < 1) := by
    intro r hr
    by_cases hlt : O.valuation (t ^ 6 - 1) < 1
    · exact Or.inr ⟨hr.le, hlt⟩
    · exact Or.inl (hr ▸ not_lt.1 hlt)
  fin_cases b
  · exact hunit _ (by simp)
  · have height_of_finite_family_nonneg : t ≠ 0 := by simpa using hb
    have hinv : O.valuation     t⁻¹ ≤ 1 := (O.valuation_le_one_iff _).2 (by simpa using hbO 0)
    rw [map_inv₀, inv_le_one₀   (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 height_of_finite_family_nonneg))] at hinv
    rcases hinv.eq_or_lt with   h1 | h1
    · exact hunit _ (by simp    [map_div₀, ← h1])
    · refine Or.inl (le_of_eq   ?_)
      have h_val_ineq_3 : O.valuation 1 < O.valuation (t ^ 6) := by
        rw [map_pow, map_one]
        exact one_lt_pow₀ h1    (by norm_num)
      simp [map_div₀, Valuation.map_sub_eq_of_lt_left _ h_val_ineq_3, map_pow,
        pow_ne_zero 6 ((Valuation.ne_zero_iff _).2 height_of_finite_family_nonneg)]

theorem aeval_X_eq_coeff (i : Fin 2) :
    aeval (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) (X i : MvPolynomial (Fin 2) ℚ) = x_pow_6_minus_1 * coeff i := by
  fin_cases i <;> simp [coeff, x_pow_6_minus_1_ne_zero, mul_div_cancel₀ _ x_pow_6_minus_1_ne_zero]

theorem opaque_hypothesis_implies_main_result (h : schneider_transcendence_height.finite_solution_set_property_schneider_transcendence_height_2) : bounded_valuation_set_finite := by
  intro F _ _ hF
  obtain ⟨G, g, -, hG, hfin⟩ := h ℚ (RatFunc ℚ) line_chart test_equation 1 2 1 lift_to_extended_index coeff (fun i => X i) x_pow_6_minus_1
    ⟨∅, eq_top_iff.2 fun x _ => by simpa using SubfieldClass.ratCast_mem (⊥ : IntermediateField ℚ ℚ) x⟩
    coeff_weight_property x_pow_6_minus_1_ne_zero (fun i => ⟨isHomogeneous_X ℚ i, aeval_X_eq_coeff i⟩)
  have hP : restrict_embedding_to_smaller_subalgebra G ≠ 0 := fun h0 => hG ((aeval_eq_univariate_aeval G RatFunc.X).trans (by rw [h0, map_zero]))
  refine ((Polynomial.finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := algebraMap ℚ F) hP)).union
    ((hfin F {1 / 6} hF).image fun v => v 0)).subset fun t ht => ?_
  by_cases h0 : aeval (![1, t] : Fin 2 → F) G = 0
  · left
    show Polynomial.IsRoot _ t
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (aeval_eq_univariate_aeval G t).symm.trans h0
  · right
    refine ⟨fun _ => t, ⟨![1, t], transcendence_predicate_at_point_one_t t, h0, valuation_bound_implies_approximation_criterion t ht, fun i => ?_⟩, rfl⟩
    fin_cases i
    show t * aeval (![1, t] : Fin 2 → F) (X 0 : MvPolynomial (Fin 2) ℚ) =
      aeval (![1, t] : Fin 2 → F) (X 1 : MvPolynomial (Fin 2) ℚ)
    simp

end bounded_height_framework.valuation_bound_main_theorem.valuation_subring_approximation_3

namespace bounded_height_framework.valuation_bound_main_theorem

theorem corollary_of_main_proposition : implies_valuation_bound_main_theorem :=
  valuation_subring_approximation_3.opaque_hypothesis_implies_main_result

end bounded_height_framework.valuation_bound_main_theorem
