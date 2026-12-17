import Proofs.valuation_module_induction
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K Y : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup Y] [Module Ω Y]
  {t : Ω} {Λ : ValuationSubring K → Set Y}

theorem ring_like_structure_on_relation.growth_bound_finset_sum (h : ring_like_structure_on_relation Ω Λ) {V : ValuationSubring K} {b : Valuation Ω ℝ≥0} (hV : valuation_subring_condition_valuation_module_main_theorems b V) {S : Finset Y}
    {c : Y → Ω} (hc : ∀ s ∈ S, b (c s) ≤ 1) (hS : ∀ s ∈ S, s ∈ Λ V) : ∑ s ∈ S, c s • s ∈ Λ V :=
  Finset.sum_induction _ (· ∈ Λ V) (fun a b ha hb => (h V).2.1 a ha b hb) (h V).1 fun s hs =>
    (h V).2.2 _ (hV _ (hc s hs)) _ (hS s hs)

theorem span_valuation_bound_valuation_module_main_theorems (hG : subadditive_monotone_functional) (ht : transcendental_extension_setup L t) (h : ring_like_structure_on_relation Ω Λ) (S : Finset Y)
    (hS : ∀ V, Over L Ω V → ∀ s ∈ S, s ∈ Λ V) :
    bounded_to_subring Λ (fun b : ring_hom_data L t => norm_closure b.1 (S : Set Y)) (.span Ω (S : Set Y)) ∧
      adjoin_simple_condition (fun b : ring_hom_data L t => norm_closure b.1 (S : Set Y)) (.span Ω (S : Set Y)) S := by
  obtain ⟨g1, g2⟩ := hG L Ω t ht Y S
  refine ⟨⟨g1, fun b V hV φ hφ hn => ?_⟩, fun s hs => ⟨Submodule.subset_span hs, fun b => ?_⟩⟩
  · obtain ⟨c, hc, rfl⟩ := (g2 b φ hφ 1).mp hn
    exact h.growth_bound_finset_sum hV hc (hS V hV.over)
  · refine (g2 b s (Submodule.subset_span hs) 1).mpr ⟨fun z => if z = s then 1 else 0, fun z _ => ?_, ?_⟩
    · by_cases h : z = s <;> simp [h]
    · simp [ite_smul, Finset.mem_coe.mp hs]

theorem linear_map_span_valuation_bound (hG : subadditive_monotone_functional) (ht : transcendental_extension_setup L t) (S : Finset Y) (f : Y →ₗ[Ω] Y) {ν : ring_hom_data L t → Y → ℝ≥0}
    {U : Submodule Ω Y} (hU : admissible_norm ν U) (hS : ∀ s ∈ S, f s ∈ U ∧ ∀ b, ν b (f s) ≤ 1) :
    ∀ φ ∈ Submodule.span Ω (S : Set Y), f φ ∈ U ∧ ∀ b, ν b (f φ) ≤ norm_closure b.1 (S : Set Y) φ := fun φ hφ => by
  refine ⟨(Submodule.span_le (p := U.comap f)).mpr (fun s hs => (hS s hs).1) hφ, fun b => ?_⟩
  obtain ⟨c, hc, e⟩ := ((hG L Ω t ht Y S).2 b φ hφ _).mp le_rfl
  generalize norm_closure b.1 (S : Set Y) φ = r at hc
  rw [e, map_sum]
  refine norm_sum_le_bound (hU.1 b) _ fun s hs => ?_
  rw [map_smul, nu_is_homogeneous (hU.1 b) _ (hS s hs).1]
  exact ⟨U.smul_mem _ (hS s hs).1, (mul_le_of_le_one_right' ((hS s hs).2 b)).trans (hc s hs)⟩

theorem sum_log_terms_bounded (b : ring_hom_data L t) (c : L) : b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

end

theorem conjecture_13_secondary_result : conjecture_13 := by
  intro ⟨hC, hA⟩ hG h_extra_35 h_integrality_bounds h_gen_result h_piecewise L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ ⟨j₀⟩ S₀ S hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := h_integrality_bounds L Ω K t x ht hx B hB F y hy
  have hD := h_gen_result L Ω K t x ht hx B hB F y hy E l hL
  have sc_J_pow_floor : ∀ j, finset_nontrivial (S j) := fun j => (hW j).2.1
  have n0 := (hW j₀).1
  obtain ⟨C, h_span_ideal⟩ := h_piecewise L Ω K t x ht hx B hB F y hy J S₀ S hW
  refine ⟨max C (scaled_finrank_bilinear_form Ω y B (norm_of_finset K S₀) (norm_of_finset K S₀) / 2 -
    volume_of_submodule (fun b : ring_hom_data L t => norm_closure b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F))), fun α => ?_⟩
  induction α using finsupp_induction with
  | h0 =>
    intro ν U hI hH
    have hP := local_bound_for_weighted_sum h_extra_35 hL hW j₀ 0
    have e0 : tag_of K S₀ S 0 = norm_of_finset K S₀ := by simp [tag_of, mono]
    have e1 : cross_product_finset S₀ S 0 = S₀ := by simp [cross_product_finset]
    rw [e0] at hP hI ⊢
    rw [e1] at hH
    obtain ⟨d1, d2⟩ := hD _ hP
    rw [(hL.cl _ n0).1, ← (hW j₀).2.2.1] at d1 d2
    have k := linear_map_span_valuation_bound hG ht S₀ LinearMap.id hI.1 hH
    have nat_equiv_unit_finsupp : U = Submodule.span Ω (S₀ : Set F) := le_antisymm (d2 ν U hI).1 fun φ h => (k φ h).1
    have degree_formula_local_embedding_approximation := bounded_norm_injective_inequality hA ht (ν' := ν) LinearMap.id (hG L Ω t ht F S₀).1 (by rw [Submodule.map_id, ← nat_equiv_unit_finsupp]; exact hI.1)
      (fun b v frame_derivative_formula => (k v frame_derivative_formula).2 b) fun _ _ h => h
    rw [Submodule.map_id] at degree_formula_local_embedding_approximation
    refine ⟨nat_equiv_unit_finsupp ▸ d1, ?_⟩
    simp only [Finsupp.zero_apply, Nat.cast_zero, Finset.sum_const_zero, zero_add, mul_one]
    rw [nat_equiv_unit_finsupp]
    linarith [le_max_right C (scaled_finrank_bilinear_form Ω y B (norm_of_finset K S₀) (norm_of_finset K S₀) / 2 -
      volume_of_submodule (fun b : ring_hom_data L t => norm_closure b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F)))]
  | h α j ih =>
    intro ν U hI hH
    obtain ⟨c, a, ha, h⟩ := h_span_ideal j
    obtain ⟨g1, g2⟩ := span_valuation_bound_valuation_module_main_theorems hG ht (norm_is_integral_smooth (tag_of K S₀ S α)) (cross_product_finset S₀ S α) fun V hV s hs =>
      element_in_valuation_subring_valuation_module_main_theorems n0 sc_J_pow_floor α hV hs
    obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := ih _ _ g1 g2
    obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := h α _ rfl _ ν _ U g1 choice_I2_lower_bound hI (linear_map_span_valuation_bound hG ht _ (LinearMap.mulLeft Ω a) hI.1 fun s hs => by
      have q : ∀ r : S j, algebraMap L Ω (c r) • (s * r) ∈ U ∧ ∀ b, ν b (algebraMap L Ω (c r) • (s * r)) ≤ 1 := fun r => by
        obtain ⟨q_bracket_bound, pm_identity⟩ := hH (s * r) (by rw [ideal_mul_single_index]; exact Finset.mul_mem_mul hs r.2)
        exact ⟨U.smul_mem _ q_bracket_bound, fun b => by
          rw [nu_is_homogeneous (hI.1.1 b) _ q_bracket_bound]; exact mul_le_one' (sum_log_terms_bounded b _) (pm_identity b)⟩
      have e : LinearMap.mulLeft Ω a s = ∑ r : S j, algebraMap L Ω (c r) • (s * r) := by
        rw [LinearMap.mulLeft_apply, ha, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by rw [Algebra.smul_def]; ring
      rw [e]
      exact ⟨sum_mem fun r _ => (q r).1, fun b => norm_sum_le_bound (hI.1.1 b) _ fun r _ => ⟨(q r).1, (q r).2 b⟩⟩) hH
    refine ⟨ceiling_quotient_formula, ?_⟩
    have e : ∑ i, ((α + Finsupp.single j 1 : J →₀ ℕ) i : ℝ) = ∑ i, (α i : ℝ) + 1 := by
      simp [Finset.sum_add_distrib, Finsupp.single_apply]
    rw [e]
    linarith [le_max_left C (scaled_finrank_bilinear_form Ω y B (norm_of_finset K S₀) (norm_of_finset K S₀) / 2 -
      volume_of_submodule (fun b : ring_hom_data L t => norm_closure b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F)))]

end bounded_height_framework.scheme_height_bounds.integral_element_structure
