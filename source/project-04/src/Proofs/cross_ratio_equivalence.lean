module
public import Proofs.cross_ratio_height_forms
public import Proofs.nondegenerate_form_lift

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def composition_of_equiv_relations_height_conjectures_and_cross_ratio_2 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g h : coprime_homogeneous_pair F δ) (M N : GL (Fin 2) F), f.frobenius_data_unitary_approximation_setup g M → g.frobenius_data_unitary_approximation_setup h N → f.frobenius_data_unitary_approximation_setup h (N * M)

def gl2_matrix_properties : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g : coprime_homogeneous_pair F δ) (M : GL (Fin 2) F), f.frobenius_data_unitary_approximation_setup g M →
    ∀ x, g.degenerate_orbit_condition ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) ↔ f.degenerate_orbit_condition x

def equiv_preserves_height_conjectures_and_cross_ratio_3 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g : coprime_homogeneous_pair F δ) (M : GL (Fin 2) F) (B : ℕ), f.frobenius_data_unitary_approximation_setup g M → (g.degenerate_orbit_count_bound B ↔ f.degenerate_orbit_count_bound B)

def gl2_projective_action : Prop := gl2_matrix_properties → nondegenerate_scalar_invariance → equiv_preserves_height_conjectures_and_cross_ratio_3

def existence_of_equiv_transform : Prop := ∀ (F : Type) [Field F] (δ : ℕ) (f : coprime_homogeneous_pair F δ) (M : GL (Fin 2) F), ∃ g : coprime_homogeneous_pair F δ, f.frobenius_data_unitary_approximation_setup g M

def existence_equiv_with : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : coprime_homogeneous_pair F δ) (a b c : Fin 2 → F), f.degenerate_orbit_condition a → f.degenerate_orbit_condition b →
    f.degenerate_orbit_condition c → pair_determinant_height_conjectures_and_cross_ratio a b ≠ 0 → pair_determinant_height_conjectures_and_cross_ratio a c ≠ 0 → pair_determinant_height_conjectures_and_cross_ratio b c ≠ 0 →
      ∃ (g : coprime_homogeneous_pair F δ) (M : GL (Fin 2) F), f.frobenius_data_unitary_approximation_setup g M ∧ g.gaussian_space_structure

def matrix_from_triple : Prop := existence_of_equiv_transform → gl2_matrix_properties → nondegenerate_scalar_invariance → existence_equiv_with

end bounded_height_framework.height_conjectures_and_cross_ratio
