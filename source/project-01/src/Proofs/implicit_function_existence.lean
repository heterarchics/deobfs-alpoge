import Proofs.good_valuation_transfer
import Proofs.primitive_element

namespace ideal_saturation_main_theorems.B

theorem ambient_hypotheses_imply_implicit_function_existence : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → mordell_heights_and_laurent_derivatives :=
  fun _ _ _ _ _ _ _ _ _ τ _ ⟨_, _, _, top, h⟩ => primitive_element.from_avg _ (fun i => ⟨.X i, MvPolynomial.aeval_X τ i⟩) top h

end ideal_saturation_main_theorems.B
