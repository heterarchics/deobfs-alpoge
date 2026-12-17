module
public import Proofs.etale_lift_valuation_2
import Proofs.ring_hom_pairing
import Proofs.truncated_polynomial_ring
import Proofs.artin_hasse_symmetry

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.etale_lift_valuation_closing
open MvPolynomial descent_data_frobenius_lifting

public theorem is_etale_lift_valuation_closing : standard_etale_lift_exists := by
  intro p _ σ S _ _ P x ξ
  have ring := main_result_placeholder_trivial artin_schreier_axioms_hold
  obtain ⟨V, _, first, second, hj, hb⟩ := ring p S 1
  choose v boolean_component_weight using fun j => hb.2 (x (algebraMap (MvPolynomial σ ℤ) P.Ring (X j)), ξ j)
  let h := eval₂Hom (Int.castRingHom V) v
  have e : ∀ a, first (h a) = x.comp (algebraMap _ P.Ring) a := fun a => RingHom.congr_fun (f := first.comp h)
    (MvPolynomial.ringHom_ext (fun r => by simp) fun j => by simpa [h] using congrArg Prod.fst (boolean_component_weight j)) a
  obtain ⟨δ, h₁, h₂⟩ := implication_b_to_lifting_holds ring p (MvPolynomial σ ℤ) P.Ring S x 1 (fun a => second (h a))
    ⟨fun a b => by rw [map_add, hj.map_add, e, e], fun a b => by rw [map_mul, hj.map_mul, e, e]⟩
  exact ⟨δ, h₁, fun j => by simpa [h, h₂] using congrArg Prod.snd (boolean_component_weight j)⟩

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.etale_lift_valuation_closing
