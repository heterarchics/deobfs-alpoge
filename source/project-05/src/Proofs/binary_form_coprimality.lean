module
public import Proofs.hilbert_irreducibility_chain
public import Proofs.homogeneous_poly_factorization_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

theorem relative_primality_property_main : relative_primality_property := fun F _ δ f =>
  coprime_from_nonvanishing_2 F (f.form 0) (f.form 1) δ δ (f.homogeneous 0) (f.homogeneous 1)
    fun x h₀ h₁ => f.coprime x fun e => by fin_cases e <;> assumption

end bounded_height_framework.height_conjectures_and_cross_ratio
