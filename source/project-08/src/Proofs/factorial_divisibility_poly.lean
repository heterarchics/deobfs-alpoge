module
public import Proofs.schwarz_lemma_heights

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler

open MvPolynomial bounded_height_framework.V

private lemma valuation_preserves_homogeneity {F L A : Type} [Field F] [Field L] (z : valuation_data_diophantine_approximation_framework_2 L F)
    {H : MvPolynomial A L} {n : ℕ} (hH : H.IsHomogeneous n) : (one_point_to_dual z H).IsHomogeneous n := by
  unfold one_point_to_dual
  refine IsHomogeneous.sum _ _ _ fun β hβ => isHomogeneous_monomial _ ?_
  have h := hH (mem_support_iff.1 hβ)
  rw [Finsupp.degree_eq_weight_one]
  exact h

private lemma aeval_shift_by_zero_is_identity {F A : Type} [Field F] (H : MvPolynomial A F) :
    aeval (fun a => X a + C ((0 : A → F) a)) H = H := by
  simp only [Pi.zero_apply, map_zero, add_zero]
  exact aeval_X_left_apply H

public theorem main_factorial_divisibility_result : factorial_divisibility_implication := by
  classical
  intro hT G is_open_n F K _ _ _ _ 𝓑 P₀ y g D₀ H q P z hS hq hN hz h_eventually_2
  set D₁ := G (g + D₀)
  have total_coeff_degree : ∀ e D, D₀ ≤ D → D ≤ D₁ →
      (one_point_to_dual z (normalized_derivation_polynomial P e D) ^ (D₁.factorial ^ 2 / D ^ 2)).IsHomogeneous
        (D₁.factorial ^ 2) := by
    intro e D hD hD'
    have hpos : 0 < D := lt_of_lt_of_le h_eventually_2 hD
    have hdvd : D ^ 2 ∣ D₁.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hpos hD') 2
    have hH := valuation_preserves_homogeneity z ((hT F K 𝓑 Empty P).2 e D).1
    have hp := hH.pow (D₁.factorial ^ 2 / D ^ 2)
    rwa [Nat.mul_div_cancel' hdvd] at hp
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨⟨e, D⟩, hp, rfl⟩ := Finset.mem_image.1 hR
    obtain ⟨-, hD⟩ := Finset.mem_product.1 hp
    obtain ⟨hD, hD'⟩ := Finset.mem_Icc.1 hD
    exact total_coeff_degree e D hD hD'
  · intro R _ w hw
    rw [Submodule.mem_bot] at hw
    subst hw
    exact aeval_shift_by_zero_is_identity R
  · intro v boolean_component_weight
    have h0 : v = 0 := by
      refine is_open_n F K 𝓑 P₀ y g D₀ H q P z hS hq hN hz v fun e he D hD hD' => ?_
      have h1 := boolean_component_weight _ (Finset.mem_image.2 ⟨(e, D), Finset.mem_product.2
        ⟨Finset.mem_range.2 (Nat.lt_succ_of_le he), Finset.mem_Icc.2 ⟨hD, hD'⟩⟩, rfl⟩)
      rw [map_pow] at h1
      exact pow_eq_zero_iff'.1 h1 |>.1
    rw [h0]
    exact Submodule.zero_mem _

end valuation_height_bounds_4.heights_valuations_kahler
