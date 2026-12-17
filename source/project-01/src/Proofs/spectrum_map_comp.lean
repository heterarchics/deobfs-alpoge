import Proofs.additive_spec_hom

namespace axiom_bundle.zero_sum_existence

open galois_stabilizer_arithmetic CategoryTheory AlgebraicGeometry Limits MonObj

theorem spectrum_map_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (g : S →+* T)
    (f : R →+* S) : spec_map_of_ring_hom_abelian_variety_classification g ≫ spec_map_of_ring_hom_abelian_variety_classification f = spec_map_of_ring_hom_abelian_variety_classification (g.comp f) := by
  simp only [spec_map_of_ring_hom_abelian_variety_classification, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

theorem spectrum_map_coordinate_composition {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {i : K →+* R} (P : valuation_ring_structure A i) : P.additive_spec_hom_left_component ≫ A.X.hom = spec_map_of_ring_hom_abelian_variety_classification i :=
  Over.w P.hom

variable {i : K →+* F} {a : K →+* R} {b : F →+* R}
end

variable {K F : field_structure_def}
end axiom_bundle.zero_sum_existence
