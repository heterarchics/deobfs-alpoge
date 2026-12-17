module
public import Proofs.weighted_digit_lift
import Proofs.stochastic_independence
import Proofs.approximation_independence
import Proofs.finset_sum_pair_ops
import Proofs.finset_sum_binary_operation
import Proofs.equidistribution_relabeling

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.shifted_sum_trilinear
open _root_.entropy_decomposition_determinant
open normed_smul_metric_space probabilistic_independence_bounds

section decomposition_data_entropy_decomposition_determinant
variable {Γ Δ : Type}

private theorem indep_from_shifted_family {Z : saturation_set → Γ} {joint_eigenvector : ℕ → saturation_set → Δ} {g : ℕ → equiv_relabeling_as_monodromy_matrix} (h : independent_shift_structure Z joint_eigenvector g)
    (N : ℕ) : Indep (fun ω (l : Fin (N + 1)) => joint_eigenvector l ω) Z := by
  induction N with
  | zero =>
    refine (renaming_stabilizer_and_projections.indep_of_indep_pair_fst (h.ind 0)).mono (fun _ _ e => funext fun l => ?_) fun _ _ e => e
    rw [Fin.fin_one_eq_zero l]
    exact e
  | succ N ih =>
    refine ((h.ind (N + 1)).shift_associativity ih.symm).2.symm.mono (fun _ _ e => funext fun l => ?_)
      fun _ _ e => e
    refine Fin.lastCases ?_ (fun l => ?_) l
    exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) l]

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] [Fintype Δ]

theorem entropy_inequality_via_independence {Z : saturation_set → Γ} {e : saturation_set → Δ} (he : proper_analytic_action_data e) (ind : Indep e Z) {Ξ x a b : W.M.F}
    (h_stabilizer_15 : stabilizer_of_coloring Z Ξ) (hx : stabilizer_of_coloring (pair_height_add Z e) x) (hN : is_nonpositive_on_special_set a) (ha : stabilizer_of_coloring e a) (hb : stabilizer_of_coloring Z b)
    (Z_satisfies_relation : witt_congruence_pair Ξ x (a ⊞₂ b))
    (weight_inverse_exists : ∀ {Θ : Type} (V : saturation_set → Θ), Indep V Z →
      ∃ h_dense_subspace, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace b ∧ ∀ y, stabilizer_of_coloring V y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace y) :
    p_adic_norm_formula (preserves_truncation Z x) ≤ p_adic_norm_formula b := by
  obtain ⟨joint_eigenvector, g, rfl, h⟩ := weight_data_structure_analytic_structural_axioms.exists_shifted_independent he ind
  have ly := (independent_shift_averaging_convergence h (weight_data_structure_analytic_structural_axioms.predicate_closed_under_addition_sieve_projection_bounds (ha.mono (renaming_stabilizer_and_projections.Z_satisfies_property_with_shift Z _))
    (hb.mono (renaming_stabilizer_and_projections.array_satisfies_property_with_shift _ (joint_eigenvector 0))))).2
  rw [projection_ignores_independent_summand ind (fun _ _ e => e) hN ha hb, weight_data_structure_analytic_structural_axioms.fixed_point_implies_projection_identity hb] at ly
  have bound := sc_butterfly_convolution.limit_inequality_with_pairing (Ξ := Ξ) (independent_shift_averaging_convergence h hx).2 ly fun N => by
    obtain ⟨h_dense_subspace, o, bound_composed, period_domain_implies_product_expansion⟩ := weight_inverse_exists _ (indep_from_shifted_family h N)
    refine ⟨Ξ, h_dense_subspace, o, fun i hi => ⟨?_, ?_⟩, le_rfl⟩
    · rw [smul_add_distributive, hb _ (h.keep i)]
      refine (modular_pair_constructions.relation_set_nonempty o).box _ (period_domain_implies_product_expansion _ ?_) _ bound_composed
      have proper_subgroup_existence : stabilizer_of_coloring (joint_eigenvector i) (g i • a) := by simpa only [h.move] using ha.smul (g i)
      exact proper_subgroup_existence.mono fun ω ω' e => congrFun e ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [witt_congruence_pair, ← h_stabilizer_15 _ (h.keep i), sc_butterfly_convolution.triple_product_group_action_invariant]
      exact Z_satisfies_relation
  nlinarith [norm_nonneg_normed_cone_structure_3 (preserves_truncation Z x), norm_nonneg_normed_cone_structure_3 b, sq_nonneg (shifted_distance_infimum Ξ (preserves_truncation Z x) b)]

end decomposition_data_entropy_decomposition_determinant

section Top
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {j : ℕ} {L : saturation_set → ZMod (p ^ (j + 1))}

private theorem injective_decomposition_mod_p_pow :
    Function.Injective fun x : ZMod (p ^ (j + 1)) => (distribution_concentration_property p j x, truncated_composition_in_kernel p j x) := fun x y e =>
  convex_finset_sum_and_digit_independence.digits_determine_zmod fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact (convex_finset_sum_and_digit_independence.truncation_iff_low_digits_agree j.le_succ).1 (congrArg Prod.snd e) i hi
    · exact congrArg Prod.fst e

private theorem bijective_decomposition_mod_p_pow :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (distribution_concentration_property p j x, truncated_composition_in_kernel p j x) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨injective_decomposition_mod_p_pow, by simp only [Fintype.card_prod, ZMod.card, pow_succ, mul_comm]⟩

theorem indep_shifted_maps_under_L (hL : proper_analytic_action_data L) : Indep (distribution_concentration_property p j ∘ L) (truncated_composition_in_kernel p j ∘ L) :=
  sc_butterfly_convolution.joint_valid_implies_independent (convex_finset_sum_and_digit_independence.bijective_map_preserves_independent hL bijective_decomposition_mod_p_pow)

theorem shifted_maps_satisfy_condition (L : saturation_set → ZMod (p ^ (j + 1))) :
    measurable_wrt L (pair_height_add (truncated_composition_in_kernel p j ∘ L) (distribution_concentration_property p j ∘ L)) :=
  fun _ _ e => injective_decomposition_mod_p_pow (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))

theorem valid_map_relation (hL : proper_analytic_action_data L) : stabilizer_of_coloring (truncated_composition_in_kernel p j ∘ L) (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L) :=
  (fixed_set_of_cocycle_nonempty_closed _).1.span_of_finset_pairwise fun i hi => (W_Z_satisfies_predicate (hL.1.comp _)).mono fun _ _ e => by
    have hi := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simpa only [Function.comp, reduction_transitive_probabilistic_independence_bounds hi j.le_succ] using congrArg (truncated_composition_in_kernel p i) e

variable [W.IsDense] {γ : ℕ → ℝ → ℝ≥0}

theorem recursive_decomposition_D_shifted_sum_trilinear_3 (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (hL : proper_analytic_action_data L) :
    digit_weighted_sum D (j + 1) γ L = D.convolution_decomposition_under_partition (γ j) (distribution_concentration_property p j ∘ L) ⊞₂ digit_weighted_sum D j γ (truncated_composition_in_kernel p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (convex_finset_sum_and_digit_independence.multivariate_to_univariate hL)
  unfold digit_weighted_sum
  rw [convex_finset_sum_and_digit_independence.finsum_range_succ flat fun i hi => mem (γ i) ⟨i, hi⟩ (hγ i), op_commutativity]
  refine congrArg _ (modular_pair_constructions.finite_sum_congruence_scaled_grid_lattice_3 fun i hi => congrArg _ (funext fun ω => ?_))
  exact (digit_of_reduction (Finset.mem_range.1 hi) j.le_succ _).symm

theorem exists_complement_with_bounds (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (hL : proper_analytic_action_data L) {Θ : Type} (V : saturation_set → Θ)
    (hV : Indep V (truncated_composition_in_kernel p j ∘ L)) : ∃ h_dense_subspace, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L) h_dense_subspace ∧
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L) h_dense_subspace (digit_weighted_sum D j γ (truncated_composition_in_kernel p j ∘ L)) ∧
      ∀ y, stabilizer_of_coloring V y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L) h_dense_subspace y := by
  obtain ⟨I, hI⟩ := hV.1.pair_height_add hV.2.1
  obtain ⟨d, J, hIJ, hd, dep⟩ := weight_data_structure_analytic_structural_axioms.exists_independent_complement (ZMod p) I
  have h_indep_5 := indep_of_disjoint_index_sets dep hI hIJ.symm
  let f := (Equiv.ofBijective _ (bijective_decomposition_mod_p_pow (p := p) (j := j))).symm
  let L' := fun ω => f (d ω, truncated_composition_in_kernel p j (L ω))
  have low : truncated_composition_in_kernel p j ∘ L' = truncated_composition_in_kernel p j ∘ L := funext fun ω => congrArg Prod.snd (f.symm_apply_apply _)
  have hL' : proper_analytic_action_data L' := sc_butterfly_convolution.equiv_preserves_valid_config
    (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hd, hL.comp (reduction_injective_probabilistic_independence_bounds j.le_succ), renaming_stabilizer_and_projections.indep_of_indep_pair_snd h_indep_5⟩) f
  have h_indep_13 : Indep L' V :=
    ((h_indep_5.shift_associativity hV).2.mono (renaming_stabilizer_and_projections.Z_independent_of_itself V) (renaming_stabilizer_and_projections.measurable_function_is_renaming f _)).symm
  obtain ⟨B, hB, off⟩ := hL'.dep_surjective_index h_indep_13
  obtain ⟨o, -, -, h_orthogonal_levels_3, h_box_sum_prop⟩ := main_decomposition_properties (D := D) hL' hB
  have evaluated_family_in_kernel : weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L' = weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L := by
    rw [(weighted_sum_recurrence (W := W) hL').2, (weighted_sum_recurrence (W := W) hL).2, low]
  rw [← evaluated_family_in_kernel, ← low]
  refine ⟨_, o, ?_, fun y hy => h_box_sum_prop y (hy.identity_lift_in_equivalence_class off)⟩
  rw [show digit_weighted_sum D j γ (truncated_composition_in_kernel p j ∘ L') = _ from distribution_up_truncation j.le_succ hγ hL']
  exact h_orthogonal_levels_3 _ fun i => by split_ifs; exacts [hγ i, measurable_bdd_above_on_Ico.const 0]

theorem height_inequality_bound_shifted_sum_trilinear (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (hL : proper_analytic_action_data L) {x : W.M.F} (hx : stabilizer_of_coloring L x)
    (Z_satisfies_relation : witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L) x (digit_weighted_sum D (j + 1) γ L)) :
    p_adic_norm_formula (preserves_truncation (truncated_composition_in_kernel p j ∘ L) x) ≤ p_adic_norm_formula (digit_weighted_sum D j γ (truncated_composition_in_kernel p j ∘ L)) := by
  have he : proper_analytic_action_data (distribution_concentration_property p j ∘ L) := convex_finset_sum_and_digit_independence.digit_preserves_equidistribution hL j.lt_succ_self
  obtain ⟨𝒦, -, mem, valid_implies_well_formed, -⟩ := D.flat (convex_finset_sum_and_digit_independence.multivariate_to_univariate hL)
  rw [recursive_decomposition_D_shifted_sum_trilinear_3 hγ hL] at Z_satisfies_relation
  exact entropy_inequality_via_independence he (indep_shifted_maps_under_L hL) (valid_map_relation hL) (hx.mono (shifted_maps_satisfy_condition L))
    (valid_implies_well_formed _ (mem (γ j) ⟨j, j.lt_succ_self⟩ (hγ j))).1 ((D.eqv _ (hγ j)).span_implies he)
    ((weight_family_is_admissible hγ).eqv.span_implies (hL.comp (reduction_injective_probabilistic_independence_bounds j.le_succ))) Z_satisfies_relation
    fun V hV => exists_complement_with_bounds hγ hL V hV

end Top

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.shifted_sum_trilinear
