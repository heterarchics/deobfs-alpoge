module
public import Proofs.cross_ratio_height_forms
public import Proofs.nondegenerate_form_lift
public import Proofs.cross_ratio_equivalence
public import Proofs.minimal_form_height_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.height_conjectures_and_cross_ratio

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def log_height_entry_bounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (X : ℝ), {s : ℝ | s ≤ X ∧ ∃ g : coprime_homogeneous_pair F δ, g.size = s}.Finite

def reduction_to_good_form_conjecture : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (f : coprime_homogeneous_pair F δ), ¬ f.bounded_degenerate_points 2 →
    ∃ (g : coprime_homogeneous_pair F δ) (M : GL (Fin 2) F), f.frobenius_data_unitary_approximation_setup g M ∧ minimal_size_form g

def main_conjecture_chain_height_conjectures_and_cross_ratio_2 : Prop := log_height_entry_bounds → existence_equiv_with → composition_of_equiv_relations_height_conjectures_and_cross_ratio_2 → reduction_to_good_form_conjecture

def periodic_point_monotone : Prop := equiv_preserves_height_conjectures_and_cross_ratio_3 → reduction_to_good_form_conjecture → minimal_bounded_implies_bounded

end bounded_height_framework_2.height_conjectures_and_cross_ratio
