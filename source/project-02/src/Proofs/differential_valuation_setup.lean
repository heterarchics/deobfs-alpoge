import Proofs.valuation_chart_existence
import Proofs.valuation_order_reduction
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem setup_implies_differential_and_valuation_properties : conjecture_implies_main_result := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM S' M' hM' e he x
  have hC := G.def_X
  let φ : (S.ι → L) →ₗ[L] ∀ i, S.K i := .pi fun i => Algebra.linearMap L (S.K i) ∘ₗ .proj i
  let D : divisor_data Ω F := Finsupp.single x (S.n + genus_2 Ω F : ℤ)
  have hD : D.degree_2 = S.n + genus_2 Ω F := Finsupp.sum_single_index rfl
  have h1 := hC.linear_dim_growth Ω F X D
  have h2 := φ.finrank_range_le
  rw [finrank_fintype_fun_eq_card] at h2
  obtain ⟨q, hq, q_bracket_bound, pm_identity⟩ : ∃ q ∈ bounded_element_submodule Ω D, (∀ i, M.v i q ≤ 1) ∧ (fun i => M.red i q) ∉ LinearMap.range φ := by
    by_contra h
    have := (W.reduce L Ω F t hB X b S M hM 1 (bounded_element_submodule Ω D) (LinearMap.range φ)
      (fun h => one_ne_zero (congrFun h S.pos.some)) (hC.h_finite_dim_7 _ _ _) inferInstance fun q hq h1 => by
        simp only [Pi.one_apply, mul_one] at h1 ⊢
        exact not_not.mp fun h2 => h ⟨q, hq, h1, h2⟩).1
    change _ ≤ S.n at h2
    omega
  obtain ⟨γ, hγ⟩ : ∃ γ : S.dependent_pair_type, ¬γ.2.upper_tail_sup 0 (M.red γ.1 q) := by
    by_contra h
    choose c hc using fun i => hC.valuation_ring_implies_base_2 L (S.K i) (M.red i q) fun P => not_not.mp fun h' => h ⟨⟨i, P⟩, h'⟩
    exact pm_identity ⟨c, funext fun i => (hc i).symm⟩
  have reg : ∀ y, y ≠ x → y.upper_tail_sup 0 q := fun y hy => by
    simpa [D, Finsupp.single_eq_of_ne hy] using (hC.valuation_ring_membership _ _ _ q).mp hq y
  refine ⟨γ, not_not.mp fun h => hγ ((K.fill L Ω F t hB X b S M hM).value γ q
    ⟨fun y hy => reg y fun e => h (e ▸ hy), q_bracket_bound _, q_bracket_bound _⟩).1, not_not.mp fun h => hγ (.inr ?_)⟩
  obtain ⟨δ, hδ⟩ := e.surjective (S'.H_dominates_image (e γ))
  rw [← ((he γ).2 q (q_bracket_bound _)).1]
  rcases ((K.fill L Ω F t hB X b S' M' hM').value (e γ) q ⟨fun y hy => reg y fun e => h (e ▸ hy), (he γ).1 ▸ q_bracket_bound _, by
    rw [← hδ, (he δ).1]
    exact q_bracket_bound _⟩).1 with h | h
  · rw [h, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero]
  · exact h

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
