module
public import Proofs.transcendence_basis_kahler
public import Proofs.kaehler_differential_span

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry NumberField Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding V_structure

private theorem integrality_degree_monotone_polynomial_homogenization_lift {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P)
    (hg : g ≤ g') : main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem approx_monotone_in_bound_v2 {g g' : ℕ} {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (h : bounded_rational_expression g w x) (hg : g ≤ g') : bounded_rational_expression g' w x := by
  obtain ⟨a, b, ha, hb, kernel_nonzero, hab⟩ := h
  exact ⟨a, b, integrality_degree_monotone_polynomial_homogenization_lift ha hg, integrality_degree_monotone_polynomial_homogenization_lift hb hg, kernel_nonzero, hab⟩

private theorem property_monotone_degree_transcendence_basis_existence_3_3 {g g' : ℕ} {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (h : bounded_dependence_with_constant g w x) (hg : g ≤ g') : bounded_dependence_with_constant g' w x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift hb hg, hz⟩

private theorem mv_polynomial_exists_decomposition {σ : Type} (P : MvPolynomial σ ℤ) : ∃ g, main_estimates_and_descent g P := by
  refine ⟨P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs, by omega, ?_⟩
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs :=
        Nat.le_add_left _ _
    _ ≤ 2 ^ (P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs) := Nat.lt_two_pow_self.le


private theorem exterior_power_spanning_vector {K Ω : Type*} [Field K] [AddCommGroup Ω] [Module K Ω]
    {n : ℕ} (v : Fin n → Ω) (boolean_component_weight : Submodule.span K (Set.range v) = ⊤) (ω : ⋀[K]^n Ω) :
    ∃ f : K, ω = f • exteriorPower.ιMulti K n v := by
  have h_deformation := exteriorPower.ιMulti_family_span_of_span (n := n) K boolean_component_weight
  have hsub : Set.range (exteriorPower.ιMulti_family K n v) ⊆
      {exteriorPower.ιMulti K n v} := by
    rintro x ⟨s, rfl⟩
    rw [Set.mem_singleton_iff, exteriorPower.ιMulti_family]
    congr 1
    have fiber_product_construction := (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono.eq_id
    rw [fiber_product_construction]
    rfl
  have hmem : ω ∈ Submodule.span K {exteriorPower.ιMulti K n v} := by
    have := Submodule.span_mono (R := K) hsub
    rw [h_deformation, top_le_iff] at this
    rw [this]
    exact Submodule.mem_top
  obtain ⟨f, hf⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨f, hf.symm⟩


theorem main_result_covering_from_hypotheses : covering_from_hypotheses := by
  intro h_product_bound_3 k_div_r_nonneg _ h_intro_5 algebra_map_injective k _ _ V D hD N ω
  obtain ⟨d⟩ := h_product_bound_3 k V D hD
  obtain ⟨T, hind, halg, h_deformation⟩ := existence_of_algebraically_independent_kahler_basis k_div_r_nonneg V d.θ d.adjoin_normalized_coords_eq_top
  obtain ⟨t, u, hu⟩ := existence_of_generating_tuple_kahler_differential_scheme_theory h_intro_5 algebra_map_injective V D hD
  choose gb hgb using halg
  choose unit_determinant_in_group hgu using fun l => element_in_ratio_field_when_adjoin_full d.adjoin_normalized_coords_eq_top (u l)
  choose f hf using fun i => exterior_power_spanning_vector _ h_deformation (ω i)
  choose product_at_index_definition hgf using fun i => element_in_ratio_field_when_adjoin_full d.adjoin_normalized_coords_eq_top (f i)
  choose gp hgp using fun j => mv_polynomial_exists_decomposition (d.g j)
  have sum_bound_by_pow_T {n : ℕ} (c : Fin n → ℕ) (i : Fin n) : c i ≤ ∑ j, c j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨(2 * V.M + 1) + d.r + N + t + ∑ b, gb b + ∑ l, unit_determinant_in_group l + ∑ i, product_at_index_definition i + ∑ j, gp j, d, T,
    ⟨⟨?_, hind, fun b => property_monotone_degree_transcendence_basis_existence_3_3 (hgb b) ?_, fun j => integrality_degree_monotone_polynomial_homogenization_lift (hgp j) ?_⟩, ?_,
      ⟨t, ?_, u, fun l => approx_monotone_in_bound_v2 (hgu l) ?_, hu⟩,
      fun i => ⟨f i, approx_monotone_in_bound_v2 (hgf i) ?_, hf i⟩⟩⟩
  · change 2 * V.M + 1 + d.r ≤ _
    omega
  · have := sum_bound_by_pow_T gb b
    omega
  · have := sum_bound_by_pow_T gp j
    omega
  · omega
  · omega
  · have := sum_bound_by_pow_T unit_determinant_in_group l
    omega
  · have := sum_bound_by_pow_T product_at_index_definition i
    omega

end bounded_height_framework.V.extended_scheme_height_properties
