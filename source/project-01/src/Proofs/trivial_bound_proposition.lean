module
public import Proofs.effective_nullstellensatz_11

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

def trivial_bound_proposition : Prop :=
  ∀ T C : ℕ → ℕ, effective_nullstellensatz_gaussian_theta_transformations_4 T C →
    effective_p_adic_elimination (bound_T_k T) (bound_TC_k T C)
      (fun _ _ => 0)

end bounded_height_framework_2.gaussian_theta_transformations
