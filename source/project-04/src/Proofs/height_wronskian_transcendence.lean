import Proofs.valuation_wronskian_bound_2
import Proofs.dvr_transcendence_basis

set_option autoImplicit false
namespace derivation_approximation_framework.wronskian_resultant_transcendence_invariance
open IntermediateField transcendence_bounded_freeness.dual_pair_separation.J

theorem sub_2 (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (s0 : derivation_approximation_framework.height_bound_via_algebraic_map_derivation_approximation_framework) (sigma_tendsto_at_top : derivation_approximation_framework.height_reduction_statement) : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework := by
  classical
  intro k F L _ _ _ _ _ _ _ _ K _ _ j hG fg halg
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨exponential_growth_bound_height_bound_thue_siegel, n, z, D, m, g, tb, du, m0, degree_bound_s, poly_f, r1⟩ := hG
  have hz : tangent_space_structure z D := ⟨exponential_growth_bound_height_bound_thue_siegel, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have al := algebraic_composition_transitivity j z tb.isAlgebraic_field halg
  obtain ⟨τ, _, y, hy⟩ := transcendence_basis_exists_field_embedding_algebraic_transfer _ al
  obtain ⟨D', hD, -⟩ := (lifted_char_poly_eval F L fg τ y hy).1
  obtain ⟨φ, phi_is_nonzero, hφ⟩ := s0 k F L K j (Fin n) τ z D y D' hz hD halg
  refine (sigma_tendsto_at_top F L fg τ y D' hD (Fin n) (j ∘ z)).2 al m m0 (φ ^ m * j g)
    (mul_ne_zero (pow_ne_zero _ phi_is_nonzero) ((map_ne_zero j).2 degree_bound_s)) fun O hO => ?_
  have key : ∀ g', GT.integrality_condition_valuation_transcendence D m g' → ∃ v : τ → L, (∀ i, v i ∈ O) ∧
      O.valuation (φ ^ m * j g') ≤ O.valuation (wronskian_det_derivation_valuation_bounds_6 D' v) ^ m := by
    intro g' r
    have ex : ∃ (a : K) (u : Fin n → K), j a ∈ O ∧ (∀ i, j (u i) ∈ O) ∧ g' = a * wronskian_det_derivation_valuation_bounds_6 D u ^ m := by
      rcases valuation_ring_comap_dichotomy O hO.1 (j : K →+* L) with h | h
      · refine ⟨g', z, h _, fun i => h _, ?_⟩
        unfold wronskian_det_derivation_valuation_bounds_6
        rw [du, Matrix.det_one, one_pow, mul_one]
      · obtain ⟨a, u, e⟩ := r _ h fun c => by
          show j (algebraMap k K c) ∈ O
          rw [j.commutes, IsScalarTower.algebraMap_apply k F L]
          exact hO.2 _
        exact ⟨a, fun i => u i, a.2, fun i => (u i).2, e⟩
    obtain ⟨a, u, ha, hu, rfl⟩ := ex
    obtain ⟨v, fatou_component, h⟩ := hφ O hO u hu
    rw [one_mul, pow_one] at h
    refine ⟨v, fatou_component, ?_⟩
    rw [map_mul j, map_pow j, mul_left_comm, ← mul_pow, map_mul, map_pow]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans (pow_le_pow_left' h m)
  show cone_small_valuation D' O m _ (max 1 (reduction_valuation_roth.value_group_of_family O (j ∘ z)))⁻¹
  rcases le_or_gt (reduction_valuation_roth.value_group_of_family O (j ∘ z)) 1 with c | c
  · obtain ⟨v, fatou_component, h⟩ := key g poly_f
    exact ⟨v, fatou_component, by rwa [max_eq_left c, inv_one, one_mul]⟩
  · obtain ⟨i₀, -, -⟩ := Finset.lt_sup_iff.1 c
    obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩ fun i => O.valuation ((j ∘ z) i)
    have e' : reduction_valuation_roth.value_group_of_family O (j ∘ z) = O.valuation (j (z i)) := e
    obtain ⟨v, fatou_component, h⟩ := key _ (r1 i)
    refine ⟨v, fatou_component, ?_⟩
    rw [max_eq_right c.le, le_inv_mul_iff₀ (one_pos.trans c), e', mul_comm, ← map_mul, mul_assoc, ← map_mul]
    exact h

end derivation_approximation_framework.wronskian_resultant_transcendence_invariance
