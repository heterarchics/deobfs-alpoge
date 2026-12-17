module
public import Proofs.derivation_existence_frobenius

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

open MvPolynomial

theorem trivial_proposition_instance_descent_data_frobenius_lifting : consequence_of_setup_and_nonvanishing_implies_target := by
  intro h p _ k _ _ 𝒮 𝒜 P hP A _ x t f ⟨a, y, hy, ⟨e, he⟩, β, hβ⟩ hW
  obtain ⟨δ, chosen_elem, ϖ, -, hϖ, hPl⟩ := hP.2 a
  have : Nontrivial (𝒜.Loc a) := y.domain_nontrivial
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom
    (f := (algebraMap (𝒜.Loc a) (𝒜.loc a).Total).comp (algebraMap k (𝒜.Loc a)))
    ((𝒜.loc a).polynomial_dual_number_geometry.injective.comp (algebraMap k (𝒜.Loc a)).injective) p
  have hε : y ((𝒜.loc a).polynomial_dual_number_geometry.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) ≠ 0 := by
    rw [(𝒜.loc a).base_eq_coord, map_pow, hy]
    exact pow_ne_zero p hW
  obtain ⟨γ, hγ⟩ := h p _ _ _ _ _ _ _ _ _ _ _ _ _ (𝒜.loc a).polynomial_dual_number_geometry (𝒜.loc a).dual_number_component_extraction _ _ _
    (chosen_elem f) (ϖ f) y t e β (𝒜.split a) (hϖ f).1 (hϖ f).2 hε he hβ
  refine ⟨(β, γ), ?_⟩
  rwa [← hPl (β, γ) f, eval₂_map, show y.comp ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) = x from
    RingHom.ext hy] at hγ

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
