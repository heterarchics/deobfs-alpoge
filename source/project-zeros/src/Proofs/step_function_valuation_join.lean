module
public import Proofs.modular_action_finiteness
import Proofs.lattice_rank_sup_inf
import Proofs.shifted_step_subobject
import Proofs.solution_construction_preservation
import Proofs.measure_convergence_supremum
import Proofs.submodule_relation_properties

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

namespace normalization_structure

private theorem Z_J_of_pair_eq_join (Z : normalization_structure) {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) (β β' : ℝ) :
    Z.J (zeta_measure_structure.iterate_reduction x β x' β') = ((Z.F x).translate_step β ⊔ (Z.F x').translate_step β').step_mean := by
  have boolean_component_weight : has_standard_column_property (zeta_measure_structure.iterate_reduction x β x' β').v := fun _ => ⟨false, fun _ => by simp [zeta_measure_structure.iterate_reduction]⟩
  rw [← Z.rep.deg _ (zeta_measure_structure.pair_construction_preserves_Q hx hx' β β'), eval_eq_integral_decomposition, scalar_shift Z.rep.mass boolean_component_weight,
    eq_shifted_step_val Z.rep.mass boolean_component_weight]
  congr 1 with b
  simp [step_subobject_eval, weighted_sup_of_submodules, iSup_bool_eq, zeta_measure_structure.iterate_reduction, matroid_structure_entropy_decomposition_determinant_4.Sub.one_is_id, sup_comm]

namespace modular_action_structure
variable {Z : normalization_structure} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.modular_action_structure ℓ)
include hℓ

private theorem d_f_u {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) : D.T_structure_bundle.integral_as_lub (Z.F x) (D.R.U x) := by
  simpa only [sub_module_morphism_entropy_decomposition_determinant.integral_as_lub, D.uniform_avg_eq_upper x _ hx] using
    D.R.range_subset_upper_bound is_entropy_decomposition_determinant_3 (Z.model.relation_Q_J_Delta_prime_holds hℓ).f_prime_additive (Z.delta_satisfies_condition_modular_action_jacobian_3 hℓ D.R) hx

private theorem to_join_shifts {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) (β β' : ℝ) :
    D.R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (D.R.T.power_2 (-β) (D.R.U x) ⊔ D.R.T.power_2 (-β') (D.R.U x')) =
      ((Z.F x).translate_step β ⊔ (Z.F x').translate_step β').step_mean := by
  rw [← Z_J_of_pair_eq_join Z hx hx', Z.model.derivative_region.f_prime_additive.pair_f_value_decomposition hx hx', ← Z.delta_equals_jacobian hℓ D.R hx hx',
    ← (Z.model.relation_Q_J_Delta_prime_holds hℓ).f_prime_additive.pair_f_value_decomposition hx hx', ← D.R.value _ (zeta_measure_structure.pair_construction_preserves_Q hx hx' β β'),
    matroid_structure_entropy_decomposition_determinant_4.Sub.bool_indexed_sup_decomposition]
  simp [zeta_measure_structure.iterate_reduction, matroid_structure_entropy_decomposition_determinant_4.Sub.one_is_id]

private theorem step_join_le_R_join {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) (b b' t : ℝ) :
    D.T_structure_bundle.stab_preserved_under ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.valuation_sub_level_set x b t ⊔ D.R.valuation_sub_level_set x' b' t := by
  obtain ⟨ξ, xi_ne_zero⟩ : ∃ ξ : ℝ≥0, (ξ : ℝ) = Real.exp t := ⟨⟨_, (Real.exp_pos t).le⟩, rfl⟩
  have hξ : ξ ≠ 0 := by
    rw [← NNReal.coe_ne_zero, xi_ne_zero]
    positivity
  have step_eq : ∀ {z : path_x pair_index_type_entropy_decomposition_determinant}, z.is_admissible_path_admissible_path_inner_product → ∀ c,
      (Z.F (z.scaling (Real.exp t))).step (Real.exp t * c) = (Z.F z).step c := fun hz c => by
    rw [← xi_ne_zero, Z.rep.F_map_scaling is_entropy_decomposition_determinant_3 Z.model hz hξ, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hξ,
      mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hξ)]
  have hX := is_entropy_decomposition_determinant_3.scale hx (Real.exp_pos t)
  have hX' := is_entropy_decomposition_determinant_3.scale hx' (Real.exp_pos t)
  have h := ((d_f_u hℓ D hX).translate_step (-(Real.exp t * b))).valuation_sup_le_sup_valuation Z.rep.mass
    ((d_f_u hℓ D hX').translate_step (-(Real.exp t * b'))) (to_join_shifts hℓ D hX hX' _ _).ge
  simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, zero_sub, neg_neg, step_eq hx, step_eq hx'] at h
  exact h.trans (sup_le_sup (inf_comm _ _).le (inf_comm _ _).le)

private theorem D_RT_tendsto_atTop_of_step {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (b φ : ℝ) :
    D.R.T.todistance_structure_entropy_decomposition_determinant.corner_distance_structure atTop (D.R.valuation_sub_level_set x b) fun _ => D.R.T.shift_join φ (D.R.upper_set x b) := by
  exact (ring_like_structure_on_relation.antitone_chain_sup_and_limit (fun t => (D.R.T.C Unit).inf_mem
      (ring_like_structure_on_relation.sub_pow_unit_eq_id D.R.T.o ▸ ring_like_structure_on_relation.pow_in_class)
      (D.R.T.power_in_span_2 _ _ (D.R.mem _ (is_entropy_decomposition_determinant_3.scale hx (Real.exp_pos t)))))
    (D.R.ray_antitone is_entropy_decomposition_determinant_3 (Z.model.relation_Q_J_Delta_prime_holds hℓ).f_prime_additive
    (Z.delta_satisfies_condition_modular_action_jacobian_3 hℓ D.R) hx b)).2 φ

theorem D_step_join_distributes {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) (b b' : ℝ) :
    D.T_structure_bundle.stab_preserved_under ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.T_structure_bundle.stab_preserved_under ((Z.F x).step b) ⊔ D.T_structure_bundle.stab_preserved_under ((Z.F x').step b') := by
  refine le_antisymm ?_ (D.T_structure_bundle.stab_preserved_under.monotone.le_map_sup _ _)
  rw [D.uniform_avg_eq_upper x b hx, D.uniform_avg_eq_upper x' b' hx']
  have ball_bounded_prop : ∀ {z : path_x pair_index_type_entropy_decomposition_determinant}, z.is_admissible_path_admissible_path_inner_product → ∀ c, D.R.upper_set z c ∈ D.R.T.C Unit := fun hz c =>
    (D.R.limit_norm_characterization is_entropy_decomposition_determinant_3 (Z.model.relation_Q_J_Delta_prime_holds hℓ).f_prime_additive (Z.delta_satisfies_condition_modular_action_jacobian_3 hℓ D.R) hz c).1.1
  refine ring_like_structure_on_relation.le_of_shift_le (D.T_structure_bundle.pure _).1.1 ((D.R.T.C Unit).sup_mem (ball_bounded_prop hx b) (ball_bounded_prop hx' b'))
    fun φ => strict_complete_distance.converges_const_imp_le D.R.T.tostrict_complete_distance (l := atTop)
      (((D_RT_tendsto_atTop_of_step hℓ D hx b φ).sup_2 (D_RT_tendsto_atTop_of_step hℓ D hx' b' φ)).mono
    (.of_forall (step_join_le_R_join hℓ D hx hx' b b'))
    (.of_forall fun _ => (sup_sup_distrib_right _ _ _).ge))

theorem D_RT_matrix_substitution {m : ℕ} (c : decomposition_data_entropy_decomposition_determinant m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → path_x pair_index_type_entropy_decomposition_determinant) (a : κ → ℝ) (h : ∀ i j, (x i j).is_valid_path (c.I j)) :
    D.R.T.rank_in_subset (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => D.R.upper_set (c.pow (x i)) (a i)) =
      D.R.T.rank_in_subset (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => D.R.upper_set (path_x.list_sum_admissible_path_inner_product (List.ofFn (x i))) (a i)) := by
  let x₀ : Option κ → path_x pair_index_type_entropy_decomposition_determinant :=
      fun o => o.elim path_x.zero_2 fun i => path_x.list_sum_admissible_path_inner_product (List.ofFn (x i))
  let x₁ : Option κ → path_x pair_index_type_entropy_decomposition_determinant := fun o => o.elim path_x.zero_2 fun i => c.pow (x i)
  have key := D.R.scaling_identity_linear_combination is_entropy_decomposition_determinant_3 (Z.model.relation_Q_J_Delta_prime_holds hℓ).f_prime_additive
    (Z.delta_satisfies_condition_modular_action_jacobian_3 hℓ D.R) x₀ x₁ (fun o => o.rec is_entropy_decomposition_determinant_3.zero fun i => (c.pow_ofFn_support (h i)).2)
    (fun o => o.rec is_entropy_decomposition_determinant_3.zero fun i => (c.pow_ofFn_support (h i)).1) ⟨none, rfl, rfl⟩ 1 one_pos
    ?_ v some a zero_le_one
  · simp only [one_mul] at key
    exact key
  intro ρ' κ' _ _ _ v' a' ξ β hξ hv'
  let y : κ' → Fin m → path_x pair_index_type_entropy_decomposition_determinant := fun i j => ((a' i).elim path_x.zero_2 fun k => x k j).scaling (ξ i)
  have hy : ∀ i j, (y i j).is_valid_path (c.I j) := fun i j => by
    refine .scaling ?_ (hξ i)
    cases a' i
    exacts [path_x.monotone_on_empty, h _ j]
  have e : ∀ i, (x₁ (a' i)).scaling (ξ i) = c.pow (y i) ∧
      (x₀ (a' i)).scaling (ξ i) = path_x.list_sum_admissible_path_inner_product (List.ofFn (y i)) := fun i => by
    simp only [x₀, x₁, y]
    cases a' i <;>
      simp only [Option.elim, path_x.scale_zero_fixed (hξ i), c.pow_zero_is_zero, c.pow_smul_commute (hξ i),
        and_self]
  simpa only [one_mul, e] using Z.h_jacobian_compat ℓ hℓ c v' y β hv' hy
end modular_action_structure
end normalization_structure

end entropy_decomposition_determinant
