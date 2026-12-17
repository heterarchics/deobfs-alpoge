import Proofs.sieve_approximation_implications

namespace bounded_height_framework_2.E.homogeneous_eval_membership_relation.approximation_transfer_3.approximation_surjectivity_implication
open bounded_height_framework_2.E bounded_height_framework_2.E.homogeneous_eval_membership_relation

theorem prop_a_implies_b_implies_approximation_surjective : axioms_hypotheses_imply_surjective_composition := by
  intro hV _ A d n S σ _ _ τ _ _ Z Y v y e p m m' Φ hT hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP theta_in_nonunits E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at theta_in_nonunits
    obtain ⟨hs, hc⟩ := hM P hP theta_in_nonunits.2
    exact hT P hP theta_in_nonunits.1 _ (hH _ Z E p Y (Φ P) hE hs hc)

end bounded_height_framework_2.E.homogeneous_eval_membership_relation.approximation_transfer_3.approximation_surjectivity_implication
