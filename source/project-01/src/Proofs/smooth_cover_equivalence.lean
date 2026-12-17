import Proofs.abelian_variety_realizability

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec NumberField CategoryTheory AlgebraicGeometry

def has_proper_smooth_cover_matrix_quadratic_forms_2 {K : field_structure_def} [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (w : rule_entry K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (germ_image_set w)))), IsProper G.X.hom ∧ Smooth G.X.hom ∧ GeometricallyConnected G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (spec_map_of_ring_hom_abelian_variety_classification (germ_image_set w).subtype)).mapGrp.obj G)

def cover_equivalence_prop : Prop := ∀ (K : field_structure_def) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (w : rule_entry K), ramification_condition_ramification_uniformization A w ↔ has_proper_smooth_cover_matrix_quadratic_forms_2 A w

end matrix_quadratic_forms_2
