import Proofs.homogeneous_ideal_properties
import Proofs.integral_element_ideal_power
set_option autoImplicit false

namespace ideal_saturation_main_theorems.W
open MvPolynomial IsLocalRing derivation_frame_existence.primcodable_structure

theorem auxiliary_implies_main_implication : auxiliary_data_spectral_sl2_analytic → closure_under_arithmetic → filtration_data_structure_module_map_teichmuller := by
  intro _ _ N A B _ _ _ ι I S ξ hI h0 h i
  let _ := ι.toAlgebra
  obtain ⟨n, hn⟩ := smoothness_elimination_density.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz (Ideal.span (((I : Set (exponential_map_posdef N A)) ∪ X '' S) ∪ C '' (maximalIdeal A : Set A)))
    (fun a u => Ideal.subset_span (Or.inr ⟨a, u, rfl⟩)) fun k _ φ x u => by_contra fun x0 => by
      obtain ⟨j, m, e⟩ := h k φ x ⟨x0, fun f v => u f (Ideal.subset_span (Or.inl (Or.inl v)))⟩
      exact e ((eval₂_X _ x j).symm.trans (u _ (Ideal.subset_span (Or.inl (Or.inr ⟨j, m, rfl⟩)))))
  refine smoothness_elimination_density.from_avg I S ξ (fun f u m => h0 _ (hI f u m)) hn _ (fun a => Subring.subset_closure (Or.inl ⟨a, rfl⟩))
    (fun j m => Subring.subset_closure (Or.inr ⟨j, m, rfl⟩)) (fun z m => ?_) i
  refine (Subring.closure_le (t := (eval₂Hom ι ξ).range)).2 ?_ m
  rintro _ (⟨a, rfl⟩ | ⟨j, -, rfl⟩)
  exacts [⟨C a, eval₂_C ι ξ a⟩, ⟨X j, eval₂_X ι ξ j⟩]

end ideal_saturation_main_theorems.W
