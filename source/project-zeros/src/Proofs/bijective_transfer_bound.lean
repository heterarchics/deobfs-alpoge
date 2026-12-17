module

public import Proofs.zmod_lift_equidistribution
public import Proofs.zmod_sieve_equidistribution
public import Proofs.free_lattice_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.measure_discrepancy_and_crt_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem bijective_action_implies_surj {Γ₀ h_delta_7 : Type} [Fintype Γ₀] [Fintype h_delta_7] {f : Γ₀ → h_delta_7 → Γ₀}
    (hf : ∀ d, Function.Bijective fun a => f a d) : uniform_fiber_cardinality (fun p : Γ₀ × h_delta_7 => f p.1 p.2) := by
  intro c
  have e : {p : Γ₀ × h_delta_7 // f p.1 p.2 = c} ≃ h_delta_7 :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(((hf d).2 c).choose, d), ((hf d).2 c).choose_spec⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, hp⟩
        apply Subtype.ext
        exact Prod.ext ((hf d).1 (((hf d).2 c).choose_spec.trans hp.symm)) rfl
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem transfer_le_bound_via_bijections {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {act' : Γ' → Δ' → Γ'} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ S Λ e τ : ℝ}
    (h : Le act ξ y δ) (hξ : valuation_ordering_property ξ S Λ e) (g_nonzero_tau : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (g₁ : Γ' → Γ) (hg₁ : uniform_fiber_cardinality g₁) (g₂ : Δ' → Δ) (hg₂ : uniform_fiber_cardinality g₂)
    (h_act_def : ∀ d, Function.Bijective fun a => act' a d)
    (hU : ∀ (P : product_finite_type → Γ') (R : product_finite_type → Δ'), uniform_random_variable (fun o => (P o, R o)) →
      uniform_random_variable (fun o => (g₁ (P o), g₂ (R o))))
    (hw : ∀ (P : product_finite_type → Γ') (R : product_finite_type → Δ'), uniform_random_variable (fun o => (P o, R o)) →
      probability_x (fun o => g₁ (act' (P o) (R o)) ≠ act (g₁ (P o)) (g₂ (R o))) ≤ τ) :
    Le act' (preimage_2 g₁ hg₁ ξ) (preimage_2 g₂ hg₂ y) (δ + e + Λ * sqrt_three_tau_power_plus_tau_h τ S) := by
  refine ⟨h_act_def, fun P R hPR => ?_⟩
  have h_mul_le_16 := hU P R hPR
  have h1 := h.2 (fun o => g₁ (P o)) (fun o => g₂ (R o)) h_mul_le_16
  have hX1 : uniform_random_variable fun o => act (g₁ (P o)) (g₂ (R o)) :=
    composition_preserves_property_predicate_height_bounds (bijective_action_implies_surj h.1) (fun o => (g₁ (P o), g₂ (R o))) h_mul_le_16
  have hX2 : uniform_random_variable fun o => g₁ (act' (P o) (R o)) :=
    composition_preserves_property_predicate_height_bounds hg₁ _ (composition_preserves_property_predicate_height_bounds (bijective_action_implies_surj h_act_def) (fun o => (P o, R o)) hPR)
  have hm := hξ _ _ hX2 hX1 τ g_nonzero_tau hτ1 (hw P R hPR)
  show dist (ξ.Y (fun o => g₁ (P o)) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o))) ⊞₂ y.Y (fun o => g₂ (R o))) ≤ δ + e + Λ * sqrt_three_tau_power_plus_tau_h τ S
  have h3 := normed_smul_metric_space.op_lipschitz (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o)))) (y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o)))) (y.Y (fun o => g₂ (R o)))
  rw [dist_self, add_zero] at h3
  linarith [dist_triangle (ξ.Y (fun o => g₁ (P o)) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o))) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o))) ⊞₂ y.Y (fun o => g₂ (R o))),
    dist_comm (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o)))) (ξ.Y (fun o => g₁ (act' (P o) (R o))))]

end spectral_character_approximation.sieve_equidistribution.measure_discrepancy_and_crt_bounds
