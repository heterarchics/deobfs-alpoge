import Proofs.gauge_data_framework
import Proofs.compatible_ring_equiv
import Proofs.galois_automorphism_cardinality
set_option autoImplicit false

namespace ideal_saturation_main_theorems.C
open ideal_saturation_main_theorems.B

theorem structure_gauge_data_implies_intermediate_field_bound : structure_gauge_data → intermediate_field_family_bound := by
  intro _ K Ω R _ _ _ _ _ _ _ _ _ T 𝓕 c 𝓛 hL hc h u
  obtain ⟨_, hc⟩ := galois_module_rank_bound.fin hc
  have ex := fun W m => analytic_diophantine_approximation.ex (h W m).2.1 (h W m).2.2
  exact galois_module_rank_bound.homogeneous_independent_count_bound (V := fun σ α => ∀ a, α (algebraMap Ω R a) = algebraMap Ω R (σ a)) (fun σ τ α β p q a => (congrArg β (p a)).trans (q _))
    (fun W m => (ex W m).1.elim fun κ p => p.elim fun B b => ⟨κ, B, b, fun σ α l => analytic_diophantine_approximation.co B b l⟩) (fun W m => (ex W m).2) (fun W W' σ α β l l' => analytic_diophantine_approximation.rel_iff_char_equiv (W := W) (W' := W') l l')
    (I := fun σ => ∃ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) ∧ derivation_frame_existence.galois_ramification_condition O σ)
    (fun W m W' m' σ α β ⟨O, a, b⟩ l l' => u W m W' m' O σ α β a b (fun c => ⟨l.1 c, l'.1 c⟩) l.2 l'.2) hc fun L d v => hL L d fun y n O a σ b => v y n σ ⟨O, a, b⟩
end ideal_saturation_main_theorems.C
