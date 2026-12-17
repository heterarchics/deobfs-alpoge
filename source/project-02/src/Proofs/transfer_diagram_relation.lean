import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

theorem transfer_condition_implies_diagram_relation : implication_chain_six_hypotheses_to_diagram_relation_equivalence := by
  intro centre torsion_subgroup_trivial chain_seven_to_transfer val_transfer_bound valuation_to_dependence_transfer baseField
    L K _ _ _ _ X Δ n p m τ f hΔ
  constructor
  · rintro ⟨hp, hr, ht⟩
    refine ⟨hp, hr, fun i O hO => ?_⟩
    obtain ⟨b, q, hq, hsub⟩ := centre L K X O hO
    obtain ⟨z, ι, block_sign_matrix, h_pow_le⟩ := ht i b q hq
    exact val_transfer_bound L K X Δ n p m b q z ι _ O hΔ.2.2.1 block_sign_matrix h_pow_le hsub
  · intro hF
    obtain ⟨E, τ₀, f₀, hE, -, h_tau0_nonneg, hτ, hf⟩ := baseField L K X Δ p m τ f hF
    obtain rfl : (fun a => (τ₀ a : K)) = τ := funext hτ
    obtain rfl : (fun i => (f₀ i : K)) = f := funext hf
    obtain ⟨Y, -, hY⟩ := torsion_subgroup_trivial L K X E hΔ.2.1 hE
    refine ⟨hF.1, hF.2.1, fun i b q hq => ?_⟩
    obtain ⟨z, ι, block_sign_matrix⟩ := hΔ.2.2.2 b q hq
    exact ⟨z, ι, block_sign_matrix, chain_seven_to_transfer L K X Δ n p m E Y τ₀ (f₀ i) b q z ι hΔ hY h_tau0_nonneg
      (valuation_to_dependence_transfer L K X Δ p m E Y τ₀ f₀ ⟨τ₀, h_tau0_nonneg⟩ hF i) hq block_sign_matrix⟩

end bounded_height_framework.height_valuation_transfer
