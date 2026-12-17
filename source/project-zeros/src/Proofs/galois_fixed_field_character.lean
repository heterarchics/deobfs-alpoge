module

public import Proofs.artin_l_function_series

@[expose] public section

namespace spectral_character_approximation.galois_l_function.euler_product_convergence

open NumberField IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

open IntermediateField

noncomputable def gal_fixed_field_equiv (H : Subgroup Gal(M/ℚ)) : Gal(M/fixedField H) ≃* H :=
  (fixingSubgroupEquiv (fixedField H)).symm.trans
    (MulEquiv.subgroupCongr (fixingSubgroup_fixedField H))

noncomputable def character_lift_via_gal_equiv (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) : Gal(M/fixedField H) →* ℂˣ :=
  ψ.comp (gal_fixed_field_equiv H).toMonoidHom

theorem galois_group_fixed_field (H : Subgroup Gal(M/ℚ)) : decomposition_subgroup (fixedField H) M = H := by
  refine Eq.trans ?_ (fixingSubgroup_fixedField H)
  ext σ
  show (∀ x : fixedField H, σ (algebraMap (fixedField H) M x) = algebraMap (fixedField H) M x) ↔
    (∀ x : (fixedField H : Set M), σ • (x : M) = x)
  exact ⟨fun h x => h ⟨x, x.2⟩, fun h x => h ⟨x, x.2⟩⟩

theorem character_equality_via_galois (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    induced_character H ψ = induced_function (decomposition_subgroup (fixedField H) M) (phi_eval_on_decomposition (fun g => (character_lift_via_gal_equiv H ψ g : ℂ))) := by
  have e := galois_group_fixed_field H
  funext g
  unfold induced_character induced_function
  have hc : Nat.card (decomposition_subgroup (fixedField H) M) = Nat.card H := by rw [e]
  rw [hc]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hm : x⁻¹ * g * x ∈ H
  · have hm' : x⁻¹ * g * x ∈ decomposition_subgroup (fixedField H) M := by rw [e]; exact hm
    rw [dif_pos hm, dif_pos hm']
    unfold phi_eval_on_decomposition character_lift_via_gal_equiv
    simp only [MonoidHom.comp_apply]
    congr 2
  · have hm' : x⁻¹ * g * x ∉ decomposition_subgroup (fixedField H) M := by rw [e]; exact hm
    rw [dif_neg hm, dif_neg hm']

end spectral_character_approximation.galois_l_function.euler_product_convergence
