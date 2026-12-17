import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

section prop_long_chain_one_theorem
open AlgebraicGeometry

theorem valuation_unit_is_one {K : Type} [Field K] (W : ValuationSubring K) {s : K}
    (hs : s ≠ 0) (h1 : s ∈ W) (h2 : s⁻¹ ∈ W) : W.valuation s = 1 := by
  have hu : IsUnit (⟨s, h1⟩ : W) :=
    ⟨⟨⟨s, h1⟩, ⟨s⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ hs),
      Subtype.ext (inv_mul_cancel₀ hs)⟩, rfl⟩
  exact (W.valuation_eq_one_iff _).1 hu

theorem generic_point_in_open_field_extension_valuation {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{0}} [IsIntegral X] (e : X.functionField ≃+* K) {U : X.Opens} {B : Subalgebra R K}
    (hB : (B : Set K) = e '' automorphic_product_span U) : genericPoint X ∈ U := by
  have h1 : (1 : K) ∈ (B : Set K) := B.one_mem
  rw [hB] at h1
  obtain ⟨f, ⟨h, _, _⟩, _⟩ := h1
  exact h

theorem open_subset_comap_valuation {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{0}} [IsIntegral X] (e : X.functionField ≃+* K) {U : X.Opens} {B : Subalgebra R K}
    (hB : (B : Set K) = e '' automorphic_product_span U) (W : ValuationSubring K) (h_wronskian_vanish : (B : Set K) ⊆ W) :
    automorphic_product_span U ⊆ (W.comap e.toRingHom : Set X.functionField) := by
  intro f hf
  rw [SetLike.mem_coe, ValuationSubring.mem_comap]
  exact h_wronskian_vanish (hB ▸ ⟨f, hf, rfl⟩)

end prop_long_chain_one_theorem

theorem prop_long_chain_one_theorem : algebraic_independence_and_divisors := by
  intro hC hS hE R K _ _ _ X _ t _ _ e he
  refine ⟨{c | ∃ U : X.Opens, AlgebraicGeometry.IsAffineOpen U ∧
    (c.1 : Set K) = e '' automorphic_product_span U ∧ chart_covering_bijection c.1 c.2}, ⟨?_, ?_, ?_⟩⟩
  · rintro c ⟨U, -, -, h⟩
    exact h
  · intro W hW
    have hO : ∀ a, kernel_derivation_subfield t a ∈ W.comap e.toRingHom := fun a => by
      rw [ValuationSubring.mem_comap]
      show e (kernel_derivation_subfield t a) ∈ W
      rw [he]
      exact hW a
    obtain ⟨x, hx, -⟩ := hC R X t _ hO
    obtain ⟨U, B, z, hxU, hU, hB, hc⟩ := hE R K X t e he x
    refine ⟨(B, z), ⟨U, hU, hB, hc⟩, ?_⟩
    intro b hb
    have hb' : b ∈ e '' automorphic_product_span U := hB ▸ hb
    obtain ⟨f, hf, rfl⟩ := hb'
    have hgen := generic_point_in_open_field_extension_valuation e hB
    have hfx : f ∈ stalk_subring_function_field x := ((hS R X t U hgen).2.1 f).1 hf x hxU
    exact ValuationSubring.mem_comap.1 (hx.1 hfx)
  · rintro W c ⟨U, hU, hB, -⟩ c' ⟨U', hU', hB', -⟩ s_comp_c_eq h_in_base_preimage b hb
    have g := generic_point_in_open_field_extension_valuation e hB
    have g' := generic_point_in_open_field_extension_valuation e hB'
    have hsU := open_subset_comap_valuation e hB W s_comp_c_eq
    have h_comap_val := open_subset_comap_valuation e hB' W h_in_base_preimage
    have hO : ∀ a, kernel_derivation_subfield t a ∈ W.comap e.toRingHom := fun a =>
      hsU ((hS R X t U g).1 a)
    obtain ⟨x, hxU, hx⟩ := ((hS R X t U g).2.2 hU).2 _ hsU
    obtain ⟨x', h_x_in_u, hx'⟩ := ((hS R X t U' g').2.2 hU').2 _ h_comap_val
    have hxx : x' = x := (hC R X t _ hO).unique hx' hx
    subst hxx
    have hb' : b ∈ e '' automorphic_product_span U' := hB' ▸ hb
    obtain ⟨f, hf, rfl⟩ := hb'
    have hfx : f ∈ stalk_subring_function_field x' := ((hS R X t U' g').2.1 f).1 hf x' h_x_in_u
    obtain ⟨s, hs, hs0, hsi, approximation_bound_transfer⟩ := ((hS R X t U g).2.2 hU).1 x' hxU f hfx
    have transcendence_linear_dependence_from_unique_derivation : e s ∈ (c.1 : Set K) := hB ▸ ⟨s, hs, rfl⟩
    have h_mem_set : e (s * f) ∈ (c.1 : Set K) := hB ▸ ⟨s * f, approximation_bound_transfer, rfl⟩
    refine ⟨e s, transcendence_linear_dependence_from_unique_derivation, ?_, by rw [← map_mul]; exact h_mem_set⟩
    refine valuation_unit_is_one W (by simpa using hs0) (s_comp_c_eq transcendence_linear_dependence_from_unique_derivation) ?_
    rw [← map_inv₀]
    exact ValuationSubring.mem_comap.1 (hx'.1 hsi)

end bounded_height_framework.smooth_proper_integral_curve
