module
public import Proofs.digit_weighted_lifts
import Proofs.stochastic_independence
import Proofs.approximation_independence
import Proofs.finset_sum_pair_ops
import Proofs.convex_set_binary_op
import Proofs.equidistribution_relabeling

@[expose] public section
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.shifted_sum_trilinear
open normed_smul_metric_space probabilistic_independence_bounds

section decomposition_data_entropy_decomposition_determinant
variable {Γ Δ : Type}

private theorem indep_from_shifted_family {Z : product_finite_type → Γ} {joint_eigenvector : ℕ → product_finite_type → Δ} {g : ℕ → equiv_relabeling_as_monodromy_matrix} (h : independent_shift_structure Z joint_eigenvector g)
    (N : ℕ) : Indep (fun ω (l : Fin (N + 1)) => joint_eigenvector l ω) Z := by
  induction N with
  | zero =>
    refine (renaming_stabilizer_and_projections.indep_of_indep_pair_fst (h.ind 0)).mono (fun _ _ e => funext fun l => ?_) fun _ _ e => e
    rw [Fin.fin_one_eq_zero l]
    exact e
  | succ N ih =>
    refine ((h.ind (N + 1)).associativity_x ih.symm).2.symm.mono (fun _ _ e => funext fun l => ?_)
      fun _ _ e => e
    refine Fin.lastCases ?_ (fun l => ?_) l
    exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) l]

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] [Fintype Δ]

theorem entropy_inequality_via_independence {Z : product_finite_type → Γ} {e : product_finite_type → Δ} (he : uniform_random_variable e) (ind : Indep e Z) {Ξ x a b : W.M.F}
    (h_stabilizer_36 : stabilizer_of_coloring Z Ξ) (hx : stabilizer_of_coloring (shifted_pair Z e) x) (hN : is_nonpositive_on_special_set a) (ha : stabilizer_of_coloring e a) (hb : stabilizer_of_coloring Z b)
    (Z_satisfies_relation : corner_distance_structure Ξ x (a ⊞₂ b))
    (top_relation : ∀ {Θ : Type} (V : product_finite_type → Θ), Indep V Z →
      ∃ h_dense_subspace, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace b ∧ ∀ y, stabilizer_of_coloring V y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace y) :
    norm_from_origin (preserves_truncation Z x) ≤ norm_from_origin b := by
  obtain ⟨joint_eigenvector, g, rfl, h⟩ := iterated_step.exists_shifted_independent he ind
  have ly := (independent_shift_averaging_convergence h (iterated_step.indep_add_mem (ha.mono (renaming_stabilizer_and_projections.indep_right Z _))
    (hb.mono (renaming_stabilizer_and_projections.indep_left _ (joint_eigenvector 0))))).2
  rw [projection_ignores_independent_summand ind (fun _ _ e => e) hN ha hb, iterated_step.fixed_point_implies_projection_identity hb] at ly
  have bound := sc_butterfly_convolution.limit_inequality_with_pairing (Ξ := Ξ) (independent_shift_averaging_convergence h hx).2 ly fun N => by
    obtain ⟨h_dense_subspace, o, index_degree, span_decomposition_modular⟩ := top_relation _ (indep_from_shifted_family h N)
    refine ⟨Ξ, h_dense_subspace, o, fun i hi => ⟨?_, ?_⟩, le_rfl⟩
    · rw [smul_add_distributive, hb _ (h.keep i)]
      refine (modular_pair_constructions.relation_set_nonempty o).box _ (span_decomposition_modular _ ?_) _ index_degree
      have proper_subgroup_existence : stabilizer_of_coloring (joint_eigenvector i) (g i • a) := by simpa only [h.move] using ha.smul (g i)
      exact proper_subgroup_existence.mono fun ω ω' e => congrFun e ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [corner_distance_structure, ← h_stabilizer_36 _ (h.keep i), sc_butterfly_convolution.triple_product_group_action_invariant]
      exact Z_satisfies_relation
  nlinarith [norm_nonneg_normed_cone_structure_3 (preserves_truncation Z x), norm_nonneg_normed_cone_structure_3 b, sq_nonneg (shifted_distance_infimum Ξ (preserves_truncation Z x) b)]

end decomposition_data_entropy_decomposition_determinant

section Top
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {j : ℕ} {L : product_finite_type → ZMod (p ^ (j + 1))}

private theorem injective_decomposition_mod_p_pow :
    Function.Injective fun x : ZMod (p ^ (j + 1)) => (tensor_decomposition_constrained p j x, residual_map p j x) := fun x y e =>
  convex_finset_sum_and_digit_independence.digits_determine_zmod fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact (convex_finset_sum_and_digit_independence.truncation_iff_low_digits_agree j.le_succ).1 (congrArg Prod.snd e) i hi
    · exact congrArg Prod.fst e

private theorem bijective_decomposition_mod_p_pow :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (tensor_decomposition_constrained p j x, residual_map p j x) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨injective_decomposition_mod_p_pow, by simp only [Fintype.card_prod, ZMod.card, pow_succ, mul_comm]⟩

theorem indep_shifted_maps_under_L (hL : uniform_random_variable L) : Indep (tensor_decomposition_constrained p j ∘ L) (residual_map p j ∘ L) :=
  sc_butterfly_convolution.joint_valid_implies_independent (convex_finset_sum_and_digit_independence.bijective_map_preserves_independent hL bijective_decomposition_mod_p_pow)

theorem shifted_maps_satisfy_condition (L : product_finite_type → ZMod (p ^ (j + 1))) :
    measurable_wrt L (shifted_pair (residual_map p j ∘ L) (tensor_decomposition_constrained p j ∘ L)) :=
  fun _ _ e => injective_decomposition_mod_p_pow (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))

theorem valid_map_relation (hL : uniform_random_variable L) : stabilizer_of_coloring (residual_map p j ∘ L) (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L) :=
  (fixed_set_of_cocycle_nonempty_closed _).1.span_of_finset_pairwise fun i hi => (W_Z_satisfies_predicate (hL.1.comp _)).mono fun _ _ e => by
    have hi := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simpa only [Function.comp, reduction_transitive_probabilistic_independence_bounds hi j.le_succ] using congrArg (residual_map p i) e

variable [W.IsDense] {γ : ℕ → ℝ → ℝ≥0}

theorem recursive_decomposition_D_shifted_sum_trilinear_3 (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (hL : uniform_random_variable L) :
    digit_weighted_sum D (j + 1) γ L = D.filter_set_def (γ j) (tensor_decomposition_constrained p j ∘ L) ⊞₂ digit_weighted_sum D j γ (residual_map p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (convex_finset_sum_and_digit_independence.multivariate_to_univariate hL)
  unfold digit_weighted_sum
  rw [convex_finset_sum_and_digit_independence.finsum_range_succ flat fun i hi => mem (γ i) ⟨i, hi⟩ (hγ i), op_commutativity]
  refine congrArg _ (modular_pair_constructions.finset_sum_congr_modular_pair_constructions fun i hi => congrArg _ (funext fun ω => ?_))
  exact (digit_of_reduction (Finset.mem_range.1 hi) j.le_succ _).symm

theorem cone_image_coverage (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (hL : uniform_random_variable L) {Θ : Type} (V : product_finite_type → Θ)
    (hV : Indep V (residual_map p j ∘ L)) : ∃ h_dense_subspace, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L) h_dense_subspace ∧
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L) h_dense_subspace (digit_weighted_sum D j γ (residual_map p j ∘ L)) ∧
      ∀ y, stabilizer_of_coloring V y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L) h_dense_subspace y := by
  obtain ⟨I, hI⟩ := hV.1.shifted_pair hV.2.1
  obtain ⟨d, J, hIJ, hd, dep⟩ := iterated_step.exists_independent_complement (ZMod p) I
  have h_indep_14 := indep_of_disjoint_index_sets dep hI hIJ.symm
  let f := (Equiv.ofBijective _ (bijective_decomposition_mod_p_pow (p := p) (j := j))).symm
  let L' := fun ω => f (d ω, residual_map p j (L ω))
  have low : residual_map p j ∘ L' = residual_map p j ∘ L := funext fun ω => congrArg Prod.snd (f.symm_apply_apply _)
  have hL' : uniform_random_variable L' := sc_butterfly_convolution.indep_equiv_map
    (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hd, hL.comp (reduction_injective_probabilistic_independence_bounds j.le_succ), renaming_stabilizer_and_projections.indep_of_indep_pair_snd h_indep_14⟩) f
  have h_indep_27 : Indep L' V :=
    ((h_indep_14.associativity_x hV).2.mono (renaming_stabilizer_and_projections.indep_self V) (renaming_stabilizer_and_projections.loc_composed_measurable f _)).symm
  obtain ⟨B, hB, off⟩ := hL'.indep_implies_exists_basis h_indep_27
  obtain ⟨o, -, -, h_orthogonal_levels_5, h_box_sum_prop⟩ := main_decomposition_properties (D := D) hL' hB
  have evaluated_family_in_kernel : weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L' = weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L := by
    rw [(weighted_sum_recurrence (W := W) hL').2, (weighted_sum_recurrence (W := W) hL).2, low]
  rw [← evaluated_family_in_kernel, ← low]
  refine ⟨_, o, ?_, fun y hy => h_box_sum_prop y (hy.sqrt_2 off)⟩
  rw [show digit_weighted_sum D j γ (residual_map p j ∘ L') = _ from distribution_up_truncation j.le_succ hγ hL']
  exact h_orthogonal_levels_5 _ fun i => by split_ifs; exacts [hγ i, measurable_bdd_above_on_Ico.const 0]

theorem height_inequality_bound_shifted_sum_trilinear (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (hL : uniform_random_variable L) {x : W.M.F} (hx : stabilizer_of_coloring L x)
    (Z_satisfies_relation : corner_distance_structure (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L) x (digit_weighted_sum D (j + 1) γ L)) :
    norm_from_origin (preserves_truncation (residual_map p j ∘ L) x) ≤ norm_from_origin (digit_weighted_sum D j γ (residual_map p j ∘ L)) := by
  have he : uniform_random_variable (tensor_decomposition_constrained p j ∘ L) := convex_finset_sum_and_digit_independence.digit_map_measurable hL j.lt_succ_self
  obtain ⟨𝒦, -, mem, apply_satisfies, -⟩ := D.flat (convex_finset_sum_and_digit_independence.multivariate_to_univariate hL)
  rw [recursive_decomposition_D_shifted_sum_trilinear_3 hγ hL] at Z_satisfies_relation
  exact entropy_inequality_via_independence he (indep_shifted_maps_under_L hL) (valid_map_relation hL) (hx.mono (shifted_maps_satisfy_condition L))
    (apply_satisfies _ (mem (γ j) ⟨j, j.lt_succ_self⟩ (hγ j))).1 ((D.eqv _ (hγ j)).span_implies he)
    ((weight_family_is_admissible hγ).eqv.span_implies (hL.comp (reduction_injective_probabilistic_independence_bounds j.le_succ))) Z_satisfies_relation
    fun V hV => cone_image_coverage hγ hL V hV

end Top

end entropy_decomposition_determinant.module_map_teichmuller.shifted_sum_trilinear
