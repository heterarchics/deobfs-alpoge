module
public import Proofs.height_bound_auxiliary
public import Proofs.poly_coeff_height_bounds_2
public import Proofs.local_valuation_factorization
public import Proofs.derivation_nonsingular_matrix
public import Proofs.resultant_valuation_ratio

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift
open diophantine_approximation_height_bounds bounded_height_framework.height_bound_counting_lift.resultant_valuation_derivations

private theorem sum_product_division_rewrite {K : Type*} [Field K] {t m : ℕ} (c : Fin t → K)
    (w : Fin t → Fin m → K) (J : K) :
    (∑ a, c a * ∏ e, w a e) / J ^ m = ∑ a, c a * ∏ e, (w a e / J) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_div_assoc]

private theorem valuation_unit_existence_height_bound_counting_lift (P : Pair) (O : ValuationSubring P.K) (b i : Fin (P.M + 1))
    (hi : P.x i / P.x b ∈ O) :
    ∃ e : Fin 2, O.valuation (pair_key_from_index P (pair_index_equiv P.M (e, b, i))) = 1 ∧
      ∀ j, P.shift_deriv j (pair_key_from_index P (pair_index_equiv P.M (e, b, i))) = P.shift_deriv j (P.x i / P.x b) := by
  by_cases h : O.valuation (P.x i / P.x b) = 1
  · exact ⟨0, by rw [pair_ratio_case_zero]; exact ⟨h, fun _ => rfl⟩⟩
  · refine ⟨1, ?_⟩
    rw [pair_ratio_case_one]
    refine ⟨Valuation.map_one_add_of_lt _
      (lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr hi) h), fun j => ?_⟩
    rw [map_add, Derivation.map_one_eq_zero, zero_add]

theorem trivial_pair_integrality_implies_good_auxiliary_existence : resultant_valuation_derivations := by
  intro P m k N f hf
  obtain ⟨⟨j, hj⟩, nonvanishing_log_representation⟩ := hf
  refine ⟨2 * (P.M + 1) ^ 2, le_rfl, pair_key_from_index P, pair_index_satisfies_property P, ?_⟩
  intro O b hQ hx
  obtain ⟨q, hq⟩ := grid_element_is_image P O b hQ hx
  obtain ⟨σ₁, h₁⟩ := pair_matrix_nonsingular_det P b
  obtain ⟨σ₀, h_convolution⟩ := Finite.exists_max fun σ : Fin P.n → Fin (P.M + 1) =>
    O.valuation (Matrix.of fun i j => P.shift_deriv j (P.x (σ i) / P.x b)).det
  have h₀ : (Matrix.of fun i j => P.shift_deriv j (P.x (σ₀ i) / P.x b)).det ≠ 0 := by
    intro h
    have h' := h_convolution σ₁
    simp only [h, map_zero] at h'
    exact h₁ ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  choose e he using fun i => valuation_unit_existence_height_bound_counting_lift P O b (σ₀ i) (hx _)
  let I : Fin P.n → Fin (2 * (P.M + 1) ^ 2) := fun i => pair_index_equiv P.M (e i, b, σ₀ i)
  have hu : ∀ i, O.valuation ((pair_key_from_index P ∘ I) i) = 1 := fun i => (he i).1
  have hdu : ∀ i j, P.shift_deriv j ((pair_key_from_index P ∘ I) i) = P.shift_deriv j (P.x (σ₀ i) / P.x b) :=
    fun i => (he i).2
  refine ⟨I, resultant_nonzero_under_valuation P O b σ₀ h₀ _ hu hdu, fun i => ?_, fun _ => hu⟩
  obtain ⟨t, c, w, hc, hw, heq⟩ := nonvanishing_log_representation i b q
  rw [← div_div, heq, sum_product_division_rewrite]
  refine sum_mem fun a _ =>
    mul_mem (element_in_subring_from_local_valuation_condition P O b hQ hx q hq (hc a)) (prod_mem fun l _ => ?_)
  have hw' := fun i => unit_valuation_eq_one_and_factorization P O b hQ hx q hq hj (hw a l i)
  exact resultant_ratio_in_valuation_ring P O b hQ hx σ₀ h_convolution h₀ _ hu hdu (w a l) (fun i => (hw' i).1)
    fun i => (hw' i).2

end bounded_height_framework.height_bound_counting_lift
