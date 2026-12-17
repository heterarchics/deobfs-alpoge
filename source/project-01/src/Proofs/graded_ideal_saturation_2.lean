import Proofs.ideal_saturation_main_2
import Proofs.hilbert_function_stability

set_option autoImplicit false
namespace ideal_saturation_main_theorems

theorem implies_to_ideal_saturation_main_theorems_2 : graded_system_axioms → independent_pair_structure := fun gb N A E J _ _ _ _ _ _ G d hd => by
  obtain ⟨-, a, -, b⟩ := gb N A J G
  obtain ⟨u, n, u0, h⟩ := homogeneous_ideal_hilbert_function.from_avg (gen G) (a d hd).1
  refine ⟨u, u0, fun L _ φ hφ k => ?_⟩
  rw [(b L φ).1, (b E (algebraMap A E)).1]
  exact (h L φ hφ k).trans (h E (algebraMap A E) ((map_ne_zero_iff _ (IsFractionRing.injective A E)).2 u0) k).symm

end ideal_saturation_main_theorems
