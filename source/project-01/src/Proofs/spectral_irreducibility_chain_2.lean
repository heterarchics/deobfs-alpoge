import Proofs.irreducibility_framework
import Proofs.field_extension_root_constructions

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ideal_saturation_main_theorems

theorem implication_chain_8 : auxiliary_data_spectral_sl2_analytic → irreducibility_data → derivation_frame_implies_property := by
  intro o _ N n d E R J _ _ _ _ _ G l S x D _ hp a b hm α hα
  obtain ⟨P, hP, local_hyp_2, -⟩ := hm.integral (AlgebraicClosure E) (algebraMap E _)
  obtain ⟨f1, f2, pair_three_eq_not⟩ := o.field N E (AlgebraicClosure E) (saturation_2 (gen G))
  have hP' : P = (saturation_2 (gen G)).map (map (algebraMap E (AlgebraicClosure E))) := by
    rw [(o.sat N E (gen G)).2.1] at f2
    rw [← f2]
    exact Ideal.ext local_hyp_2
  refine field_extension_root_constructions.index_type_constructor x l hp.one hp.top (saturation_2 (gen G)) hp.build_monic_poly.2 P (fun f => ?_) (fun u v β h => ?_) α hα
  · rw [hP', ← Ideal.mem_comap, f1]
  · obtain ⟨π, hπ⟩ := field_extension_root_constructions.proj E (AlgebraicClosure E)
    obtain ⟨g, h1, h2⟩ := pair_three_eq_not (Fin 2) Unit (fun _ => ![u, -v]) ![C 1, C β] π fun _ => by
      rw [← hP', Fin.sum_univ_two]
      simpa [sub_eq_add_neg] using h
    have h3 := h2 ()
    rw [Fin.sum_univ_two, field_extension_root_constructions.const π 1 (g 0) (h1 0), field_extension_root_constructions.const π β (g 1) (h1 1), hπ] at h3
    exact ⟨π β, by simpa [sub_eq_add_neg] using h3⟩

end ideal_saturation_main_theorems
