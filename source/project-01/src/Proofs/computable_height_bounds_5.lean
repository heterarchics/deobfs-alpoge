import Proofs.bounded_coeff_dependence
import Proofs.adjoin_fraction_derivative
set_option autoImplicit false

open Filter

namespace derivation_frame_existence.primcodable_structure

theorem implication_to : bounded_coefficient_characterization → conditions := by
  intro wd ι L _ _ _ y t
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨P, Q, h0, e⟩ := main_rank_bound.isomorphic_extension_criterion y h
    filter_upwards [(wd ι P 0).2.1, (wd ι Q 0).2.1] with b hP hQ
    exact ⟨_, h0, ⟨Q, hQ, rfl⟩, P, hP, e⟩
  obtain ⟨q, h0, h1⟩ := main_rank_bound.alg_closed_adjoint_single y h
  refine ⟨?_, ?_⟩
  · filter_upwards [(wd ι 0 0).2.1, (eventually_all_finset q.support).2 fun k _ => (wd ι (q.coeff k) 0).2.1,
      eventually_gt_atTop q.natDegree] with b hz hs hb
    refine ⟨_, (main_rank_bound.adjoin_algebraic_of_algebraically_independent y q h0 h1 hb).1, fun k => ⟨q.coeff k, ?_, rfl⟩, (main_rank_bound.adjoin_algebraic_of_algebraically_independent y q h0 h1 hb).2⟩
    by_cases hk : (k : ℕ) ∈ q.support
    · exact hs k hk
    · rw [Polynomial.notMem_support_iff.1 hk]; exact hz
  · intro _ D hD
    obtain ⟨R, e, f⟩ := main_rank_bound.opt y t q
    filter_upwards [(wd (Option ι) R 0).2.1] with b hR
    refine ⟨R, hR, e.trans h0, f ▸ h1, fun a => (main_rank_bound.parametrized_family_existence y t (D a) a (hD a) R).trans ?_⟩
    rw [e, h0, map_zero]

end derivation_frame_existence.primcodable_structure
