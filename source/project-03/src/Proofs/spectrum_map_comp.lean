import Proofs.additive_spec_hom

namespace kz_exponential_property.spectrum_map_composition

open galois_stabilizer_arithmetic CategoryTheory AlgebraicGeometry Limits MonObj

theorem spec_preserves_composition {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (g : S →+* T)
    (f : R →+* S) : spec_map_of_ring_hom_galois_stabilizer_spec g ≫ spec_map_of_ring_hom_galois_stabilizer_spec f = spec_map_of_ring_hom_galois_stabilizer_spec (g.comp f) := by
  simp only [spec_map_of_ring_hom_galois_stabilizer_spec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

theorem spectrum_map_coordinate_composition {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {i : K →+* R} (P : tree_truncation_data A i) : P.additive_spec_hom_left_component ≫ A.X.hom = spec_map_of_ring_hom_galois_stabilizer_spec i :=
  Over.w P.hom

variable {i : K →+* F} {a : K →+* R} {b : F →+* R}
end

variable {K F : intermediate_field_Q_galois_stabilizer_arithmetic}
end kz_exponential_property.spectrum_map_composition
