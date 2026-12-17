import Proofs.lattice_approximation_construction_2

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace equivariant_height_invariance

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Q : ℕ} {Δ : Type}

theorem equivariant_local_height_invariance {Z : saturation_set → Δ} {x : Δ → ZMod Q} {a : W.M.F} (l : ℝ≥0) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (ha : stabilizer_of_coloring Z a)
    {V : saturation_set → ℤ} (hV : Loc V) {g : equiv_relabeling_as_monodromy_matrix} (hg : loc_action g Z = Z) :
    g • construct_equivariant_map Z x a l V = construct_equivariant_map Z x a l (loc_action g V) := by
  have loc : Loc (coprimality_of_Z_up (x ∘ Z) V) := (one_point_weighted_sum_probabilistic_independence_bounds.pair_height_add hV).pair_relation_base fun ω ω' h => by
    simp only [pair_height_add, coprimality_of_Z_up, Function.comp, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
  rw [construct_equivariant_map, construct_equivariant_map, barycenter_equivariance_probabilistic_independence_bounds_3, smul_add_distributive, ha g hg, smul_comm, W_equivariance g loc]
  have move : loc_action g (coprimality_of_Z_up (x ∘ Z) V) = coprimality_of_Z_up (x ∘ loc_action g Z) (loc_action g V) := rfl
  rw [move, hg]

end equivariant_height_invariance

open equivariant_height_invariance in
theorem existence_of_approximating_element_lattice_approximation_construction_2 : equivariant_height_invariance := by
  intro p _ _ W _ j Q _ Δ l J m Z x a hs
  obtain ⟨E₀, h₀, i₀⟩ := integer_module_rank_bound (ZMod (p ^ j)) hs.loc
  have stabilizer_fixed_point : stabilizer_of_coloring E₀ (construct_equivariant_map Z x a l (inv_apply_2 E₀)) :=
    (holds_for_shifted (inv_apply_2 E₀) _).mono fun ω ω' h => by simp only [inv_apply_2, h]
  obtain ⟨eqv, -⟩ := section_action_is_equiv_and_identity h₀ stabilizer_fixed_point
  refine ⟨transport_y_along_coloring E₀ (construct_equivariant_map Z x a l (inv_apply_2 E₀)), eqv, fun E hE residue_field_alg_instance => ?_⟩
  obtain ⟨g, hg⟩ := conj' (i₀.1.pair_height_add i₀.2.1) (residue_field_alg_instance.1.pair_height_add residue_field_alg_instance.2.1)
    (independent_family_measure.measurable_pair_preservation i₀ residue_field_alg_instance (independent_family_measure.independent_implies h₀ hE) fun _ => rfl)
  have mem_pow_mul_E : loc_action g E₀ = E := congrArg (Prod.fst ∘ ·) hg
  have seq_toM : loc_action g Z = Z := congrArg (Prod.snd ∘ ·) hg
  rw [← mem_pow_mul_E, section_action_gives_group_action stabilizer_fixed_point, equivariant_local_height_invariance l hs.loc hs.fix (i₀.1.pair_relation_base fun ω ω' h => by simp only [inv_apply_2, h]) seq_toM]
  rfl

end bounded_height_framework.E.lattice_approximation_construction
