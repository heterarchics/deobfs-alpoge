import Proofs.ideal_saturation_main_2
import Proofs.uniform_degree_bound
set_option autoImplicit false
open MvPolynomial
namespace ideal_saturation_main_theorems
theorem graded_system_axioms_implies_saturation : graded_system_axioms → saturation_by_linear_form := fun gb N E J _ _ _ G d hd => by
  obtain ⟨e, he⟩ := congruence_adic_lifting.cubic_growth_dominance (I := gen G) (S := saturation_2 (gen G)) (fun _ h => h) ((gb N E J G).2.1 d hd).1
  obtain ⟨l, hl⟩ := congruence_adic_lifting.eval_2 (S := saturation_2 (gen G)) fun f h i => by
    obtain ⟨u, hu⟩ := h i i
    exact ⟨u + 1, by rwa [pow_succ, mul_assoc]⟩
  exact ⟨l, e, fun k hk f hf h => he k hk f (hl f fun _ => ⟨0, by simpa using h⟩) hf⟩
end ideal_saturation_main_theorems
