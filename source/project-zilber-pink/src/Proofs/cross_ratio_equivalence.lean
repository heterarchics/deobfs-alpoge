module
public import Proofs.cross_ratio_height_forms
public import Proofs.nondegenerate_form_lift

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def composition_of_equiv_relations_height_conjectures_and_cross_ratio_2 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g h : homogeneous_form_data F δ) (M N : GL (Fin 2) F), f.filtered_module_data g M → g.filtered_module_data h N → f.filtered_module_data h (N * M)

def gl2_matrix_properties : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g : homogeneous_form_data F δ) (M : GL (Fin 2) F), f.filtered_module_data g M →
    ∀ x, g.has_degenerate_orbit ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) ↔ f.has_degenerate_orbit x

def equiv_preserves_height_conjectures_and_cross_ratio_3 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g : homogeneous_form_data F δ) (M : GL (Fin 2) F) (B : ℕ), f.filtered_module_data g M → (g.bounded_degenerate_points B ↔ f.bounded_degenerate_points B)

def gl2_projective_action : Prop := gl2_matrix_properties → nondegenerate_scalar_invariance → equiv_preserves_height_conjectures_and_cross_ratio_3

def existence_of_equiv_transform : Prop := ∀ (F : Type) [Field F] (δ : ℕ) (f : homogeneous_form_data F δ) (M : GL (Fin 2) F), ∃ g : homogeneous_form_data F δ, f.filtered_module_data g M

def existence_equiv_with : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : homogeneous_form_data F δ) (a b c : Fin 2 → F), f.has_degenerate_orbit a → f.has_degenerate_orbit b →
    f.has_degenerate_orbit c → commutator_preserves_commuting a b ≠ 0 → commutator_preserves_commuting a c ≠ 0 → commutator_preserves_commuting b c ≠ 0 →
      ∃ (g : homogeneous_form_data F δ) (M : GL (Fin 2) F), f.filtered_module_data g M ∧ g.gaussian_convexity_structure

def matrix_from_triple : Prop := existence_of_equiv_transform → gl2_matrix_properties → nondegenerate_scalar_invariance → existence_equiv_with

end bounded_height_framework.height_conjectures_and_cross_ratio
