module
public import Proofs.shifted_box_lattice_injectivity
public import Proofs.gaussian_theta_ideals

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

def modular_inverse_implies_coprime_gaussian_theta_transformations_2 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), range_membership_from_ae_constancy g M hM → algebraic_element_in_base_field_gaussian_theta_transformations_2 g M hM

end bounded_height_framework_2.gaussian_theta_transformations
