module

public import Proofs.derivation_existence_frobenius

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting

open MvPolynomial

private theorem localization_away_equality {A : Type} [CommRing A] {s : Set A} (hs : Ideal.span s = ⊤)
    {u v : A} (h : ∀ c ∈ s, algebraMap A (Localization.Away c) u = algebraMap A _ v) :
    u = v :=
  Localization.algebraMap_injective_of_span_eq_top s hs (funext fun c => h c c.2)

private theorem jacobian_power_equality_in_localization (left_kernel_of_one_minus_eps : lifting_property_formally_smooth) (hP : char_p_evaluation_invariance_descent_data_frobenius_lifting_2) {p : ℕ}
    [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p] {𝒮 : torsion_valuation_setup k} {𝒜 : atlas_data 𝒮}
    {P : 𝒮.rational_approximation_data → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red} (hD : 𝒜.algebra_has_derivations p P) (l : 𝒮.rational_approximation_data)
    {A : Type} [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A)
    (hδ : p_derivative_structure p (x.comp 𝒮.red) 1 δ) (c : A) (a : 𝒜.Index)
    (y : 𝒜.Loc a →+* Localization.Away c)
    (hy : ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w)) (f f' : 𝒮.Frame) :
    algebraMap A (Localization.Away c)
        (x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.pullback_section_to_ring x δ f (P l f)) =
      algebraMap A (Localization.Away c)
        (x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.pullback_section_to_ring x δ f' (P l f')) := by
  nontriviality Localization.Away c
  have := y.domain_nontrivial
  have : CharP (𝒜.Loc a) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have : CharP (Localization.Away c) p := (CharP.charP_iff_prime_eq_zero hp.out).2 <| by
    rw [← map_natCast y, CharP.cast_eq_zero, map_zero]
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom (𝒜.loc a).lattice_polarization_property.injective p
  have := (𝒜.loc a).formally_smooth_5
  have hyx : y.comp ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) =
      (algebraMap A (Localization.Away c)).comp x := RingHom.ext hy
  obtain ⟨δ', h_delta_prime_bound, group_morphism_eq_of_hom_eq⟩ := left_kernel_of_one_minus_eps p 𝒮.Base (𝒜.loc a).poly_system_type (Localization.Away c)
    (y.comp (𝒜.loc a).lattice_polarization_property.base) 1 (fun t => algebraMap A _ (δ t)) <| by
      convert hδ.map (algebraMap A (Localization.Away c)) using 2
      · ext t; simp [(𝒜.loc a).base_eq_coord, hy]
      · exact (map_one _).symm
  obtain ⟨δ₀, chosen_elem, ϖ, hδ₀, hF, h_varpi⟩ := hD.2 a
  have key := hP p _ _ _ _ _ _ _ _ _ _ _ _ _ (𝒜.loc a).lattice_polarization_property (𝒜.loc a).dual_number_component_extraction _ _ _ _
    ((𝒜.loc a).comm_ring_polynomial_derivative_structure f) ((𝒜.loc a).comm_ring_polynomial_derivative_structure f') δ₀ (chosen_elem f) (chosen_elem f') (ϖ f) (ϖ f') y δ' l.1 l.2
    (𝒜.loc a).unit_valued_at_one hδ₀ (hF f) (hF f') h_delta_prime_bound
  rw [← h_varpi, ← h_varpi, eval₂_map, eval₂_map, hyx] at key
  simp only [(𝒜.loc a).base_eq_coord, hy, group_morphism_eq_of_hom_eq] at key
  simpa only [map_mul, map_pow, torsion_valuation_setup.pullback_section_to_ring, eval₂_comp_left, Function.comp_def] using key

theorem main_theorem_jacobian_property : jacobian_weighted_evaluation_consequence := by
  intro left_kernel_of_one_minus_eps hP p _ k _ _ 𝒮 𝒜 P hD l A _ x δ ⟨s, hs, hc⟩ hδ f f'
  refine localization_away_equality hs fun c hcs => ?_
  obtain ⟨a, y, hy⟩ := hc c hcs
  exact jacobian_power_equality_in_localization left_kernel_of_one_minus_eps hP hD l x δ hδ c a y hy f f'

end bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting
