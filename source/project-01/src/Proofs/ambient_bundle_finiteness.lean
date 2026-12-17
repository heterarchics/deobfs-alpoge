import Proofs.good_valuation_transfer
import Proofs.compatible_ring_equiv

set_option autoImplicit false

namespace ideal_saturation_main_theorems.B
theorem ambient_bundle_implies_finiteness : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → finiteness_of_family_statement := by
  intro _ K Ω R _ _ _ _ _ _ _ _ _ T 𝓕 sum_is_type_fn f _ h u
  obtain ⟨M, _, hM⟩ := sum_is_type_fn Ω T (Nat.card (R ≃ₐ[Ω] R)) f
  exact analytic_diophantine_approximation.homogeneous_independent_count_bound (fun W m => analytic_diophantine_approximation.ex (h W m).2.1 (h W m).2.2) (I := fun σ => ∃ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) ∧ derivation_frame_existence.galois_ramification_condition O σ)
    (fun W m W' m' σ α β ⟨O, a, b⟩ l l' => u W m W' m' O σ α β a b (fun c => ⟨l.1 c, l'.1 c⟩) l.2 l'.2) M fun y d v => hM y d fun O a σ b => v σ ⟨O, a, b⟩
end ideal_saturation_main_theorems.B
