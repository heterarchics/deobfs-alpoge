import Proofs.lattice_approximation_construction_2

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace equivariant_height_invariance

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Q : ℕ} {Δ : Type}

theorem equivariant_local_height_invariance {Z : product_finite_type → Δ} {x : Δ → ZMod Q} {a : W.M.F} (l : ℝ≥0) (morphism_evaluation_at_points : Loc Z) (ha : stabilizer_of_fixed_point Z a)
    {V : product_finite_type → ℤ} (hV : Loc V) {g : equiv_relabeling_as_monodromy_matrix} (hg : loc_rename g Z = Z) :
    g • construct_equivariant_map Z x a l V = construct_equivariant_map Z x a l (loc_rename g V) := by
  have loc : Loc (shift_label (x ∘ Z) V) := (morphism_evaluation_at_points.computable_pair_computable_function_closure_5_2 hV).pair_is_dependent fun ω ω' h => by
    simp only [computable_pair_computable_function_closure_5_2, shift_label, Function.comp, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
  rw [construct_equivariant_map, construct_equivariant_map, barycenter_equivariance_probabilistic_independence_bounds_2, smul_add_2, ha g hg, smul_comm, group_action_on g loc]
  have move : loc_rename g (shift_label (x ∘ Z) V) = shift_label (x ∘ loc_rename g Z) (loc_rename g V) := rfl
  rw [move, hg]

end equivariant_height_invariance

open equivariant_height_invariance in
theorem existence_of_approximating_element_lattice_approximation_construction_2 : equivariant_height_invariance := by
  intro p _ _ W _ j Q _ Δ l J m Z x a hs
  obtain ⟨E₀, h₀, i₀⟩ := exists_independent_surjective (ZMod (p ^ j)) hs.loc
  have stabilizer_fixed_point : stabilizer_of_fixed_point E₀ (construct_equivariant_map Z x a l (zmod_to_int_lift E₀)) :=
    (projection_is_fixed_point (zmod_to_int_lift E₀) _).mono fun ω ω' h => by simp only [zmod_to_int_lift, h]
  obtain ⟨eqv, -⟩ := equiv_and_proj_fixed_point h₀ stabilizer_fixed_point
  refine ⟨transport_point_along_coloring E₀ (construct_equivariant_map Z x a l (zmod_to_int_lift E₀)), eqv, fun E hE residue_field_alg_instance => ?_⟩
  obtain ⟨g, hg⟩ := conj' (i₀.1.computable_pair_computable_function_closure_5_2 i₀.2.1) (residue_field_alg_instance.1.computable_pair_computable_function_closure_5_2 residue_field_alg_instance.2.1)
    (independent_family_measure.independent_pair_equivalence i₀ residue_field_alg_instance (independent_family_measure.sigma_finite_independence_unique h₀ hE) fun _ => rfl)
  have next_n_formula : loc_rename g E₀ = E := congrArg (Prod.fst ∘ ·) hg
  have seq_toM : loc_rename g Z = Z := congrArg (Prod.snd ∘ ·) hg
  rw [← next_n_formula, satisfies_eval_eq_smul stabilizer_fixed_point, equivariant_local_height_invariance l hs.loc hs.fix (i₀.1.pair_is_dependent fun ω ω' h => by simp only [zmod_to_int_lift, h]) seq_toM]
  rfl

end bounded_height_framework.E.lattice_approximation_construction
