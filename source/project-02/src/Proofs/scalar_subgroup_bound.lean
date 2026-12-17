module
public import Proofs.specialization_transcendence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.schuel_schanuel_height_transfer
open Pointwise

theorem subgroup_le_smul (S : number_field_setup) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {P : S.G.pointed_stalk_hom K} {H : AddSubgroup (S.G.pointed_stalk_hom S.E)} (hH : H ≤ S.stabilizer_subgroup_transcendence_setup P)
    (gauss_valuation_on_polynomials : divisible_subgroup H) {R : ℕ} (hR : R ≠ 0) : H ≤ S.stabilizer_subgroup_transcendence_setup (R • P) := by
  obtain ⟨K₀, P₀, hgen, rfl⟩ := S.exists_base_change_polynomial P
  intro s hs
  obtain ⟨s', s'_witness, rfl⟩ := gauss_valuation_on_polynomials R hR s hs
  have h_base : s' ∈ S.stabilizer_subgroup_transcendence_setup P₀ := by
    have h := hH s'_witness
    rwa [number_field_setup.stabilizer_subgroup_transcendence_setup, S.degree_invariant_under_map] at h
  obtain ⟨τ, hτ⟩ := number_field_setup.is_denominator.exists_aut_translating S hgen
  have key : S.G.map S.homogeneous ((τ (.ofAdd ⟨s', h_base⟩) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (R • P₀) =
      R • P₀ + S.const K₀ (R • s') := by
    rw [map_nsmul, hτ, nsmul_add, map_nsmul]
  rw [number_field_setup.stabilizer_subgroup_transcendence_setup, AddAction.mem_stabilizer_iff, ← map_nsmul, S.degree_invariant_under_map,
    ← number_field_setup.stabilizer_translation.add_const_2, ← key, S.degree_invariant_under_map]

end valuation_height_bounds_3.derivation_height_main.schuel_schanuel_height_transfer
