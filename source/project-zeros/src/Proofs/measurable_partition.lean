module

public import Proofs.box_lift_integral_sums
public import Proofs.cell_distance_bound
public import Proofs.sieve_weighted_measure
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.multidim_sieve_data
public import Proofs.sieve_reindex_partition
public import Proofs.box_projection_surjective
public import Proofs.uniform_independence_norm
public import Proofs.zmod_lift_independence
public import Proofs.product_metric_decomp
public import Proofs.finset_sum_pairing_identities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.measurable_counting_partition

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

private theorem measurable_map_finite_index {σ κ : Type} [Fintype σ] [Fintype κ] {Γ : σ → Type} {Y : ∀ α, product_finite_type → Γ α}
    (hY : mutually_independent Y) (b : σ → κ) {Δ : κ → Type} (X : ∀ k, product_finite_type → Δ k) (hL : ∀ k, Loc (X k))
    (hX : ∀ k ω ω', (∀ α, b α = k → Y α ω = Y α ω') → X k ω = X k ω') : mutually_independent X := by
  classical
  obtain ⟨g, I, hd, hI⟩ := hY.cardinality_injection_bound
  let I' : κ → Finset pair_index_type_entropy_decomposition_determinant := fun k => (Finset.univ.filter fun α => b α = k).biUnion I
  have h1 : mutually_independent fun k => loc_action g (X k) := by
    refine mutually_indep_of_disjoint_supports (I := I') (fun k => ?_) ?_
    · intro ω ω' hω
      apply hX k
      intro α hα
      apply hI α
      intro n hn
      apply hω
      simp only [I', Finset.coe_biUnion, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_iUnion,
        Finset.mem_coe, exists_prop]
      exact ⟨α, hα, hn⟩
    · intro k k' hkk'
      simp only [I']
      rw [Finset.disjoint_biUnion_left]
      intro α hα
      rw [Finset.disjoint_biUnion_right]
      intro α' hα'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα hα'
      exact hd (fun h => hkk' (by rw [← hα, ← hα', h]))
  refine ⟨hL, fun c => ?_⟩
  have key := h1.2 c
  have homogeneous_form_eval_diophantine_approximation_main_2 : Loc fun ω => ∀ k, X k ω = c k := (Loc.iInf_mem_x hL).comp (fun y : ∀ k, Δ k => ∀ k, y k = c k)
  rw [show (fun ω => ∀ k, loc_action g (X k) ω = c k) = loc_action g (fun ω => ∀ k, X k ω = c k) from rfl,
    prob_action_invariant g homogeneous_form_eval_diophantine_approximation_main_2] at key
  rw [key]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show (fun ω => loc_action g (X k) ω = c k) = loc_action g (fun ω => X k ω = c k) from rfl]
  exact prob_action_invariant g (show Loc fun ω => X k ω = c k from (hL k).comp (fun y => y = c k))

theorem counting_expansion_by_partition {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ]
    [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)]
    (J : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α))) (u : ℤ) (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N) (h_omega_bound_2 : uniform_random_variable (shifted_pair B' Z)) :
    inner_product_form ((lift_zmod_to_box e J u).Y (fun o => zmod_shift_add (B' o) (Z o))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') =
      ∑ π, inner_product_form ((lift_zmod_to_box partition_equidistribution.unit_empty_equiv_fin_two (fun i => J (partition_equidistribution.index_pair_from_pi e π i)) u).Y
          (fun o => zmod_shift_add (fun i => B' o (partition_equidistribution.index_pair_from_pi e π i)) (fun i => Z o (partition_equidistribution.index_pair_from_pi e π i))))
          (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o i => B' o (partition_equidistribution.index_pair_from_pi e π i)) +
        ∑ i : h_pl_type, inner_product_form ((J (e (Sum.inr i))).Y (fun o => zmod_shift_add (B' o) (Z o) (e (Sum.inr i))))
          (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => B' o (e (Sum.inr i))) := by
  classical
  set V : product_finite_type → Box Q := fun o => zmod_shift_add (B' o) (Z o) with h_eval_2
  have hV : uniform_random_variable V := matrix_word_data.composition_preserves_property_predicate_height_bounds (box_pair_to_product_map (Q := Q) (N := N)) _ h_omega_bound_2
  have hS : uniform_random_variable fun o => e.rel_update u (V o) := matrix_word_data.composition_preserves_property_predicate_height_bounds (e.box_translation_preserves_uniform_fiber_cardinality u) _ hV
  set is_bounded_element_bounded_integer_matrix_constructions : ∀ α, product_finite_type → ZMod (Q α) := fun α o => e.rel_update u (V o) α with hXs
  have sc_bound_coefficient_mem := indep_pi_iff.1 (show uniform_random_variable fun ω α => is_bounded_element_bounded_integer_matrix_constructions α ω from hS)
  set x : σ → w.A.M.F := fun α => (J α).Y (is_bounded_element_bounded_integer_matrix_constructions α) with h_x_def
  have h_alpha_coord_eq : ∀ α, is_nonpositive_on_special_set (x α) ∧ stabilizer_of_coloring (is_bounded_element_bounded_integer_matrix_constructions α) (x α) := fun α =>
    ⟨zero_norm_implies_special_property ((J α).mean _ (sc_bound_coefficient_mem.1 α)), (J α).fix _ (sc_bound_coefficient_mem.1 α)⟩
  obtain ⟨𝒦, cone_indep_bounds, h_convex_set, -⟩ := exists_normed_set_containing_family sc_bound_coefficient_mem.2 h_alpha_coord_eq
  have apply_extension : (lift_zmod_to_box e J u).Y V = span_of_finset_pairwise Finset.univ x := rfl
  let block_diagonal_matrix_house_bound_infrastructure : Pl ⊕ h_pl_type → w.A.M.F := fun k =>
    Sum.elim (fun π => span_of_finset_pairwise Finset.univ fun i : Fin 2 => x (partition_equidistribution.index_pair_from_pi e π i)) (fun i => x (e (Sum.inr i))) k
  have eval_map_in_k : ∀ k, block_diagonal_matrix_house_bound_infrastructure k ∈ 𝒦 := by
    intro k
    cases k with
    | inl π => exact cone_indep_bounds.finsum_mem_cone fun i _ => h_convex_set _
    | inr i => exact h_convex_set _
  have hreg : span_of_finset_pairwise Finset.univ x = span_of_finset_pairwise Finset.univ block_diagonal_matrix_house_bound_infrastructure := by
    refine cone_indep_bounds.sum_equality_from_pairing (fun α _ => h_convex_set α) (fun k _ => eval_map_in_k k) fun z hz => ?_
    rw [Fintype.sum_sum_type]
    simp only [block_diagonal_matrix_house_bound_infrastructure, Sum.elim_inl, Sum.elim_inr]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [cone_indep_bounds.pairing_finset_sum hz fun i _ => h_convex_set _]
    rfl
  let term_ptvhrw : Pl ⊕ h_pl_type → Type := Sum.elim (fun π => (∀ i : Fin 2, ZMod (Q (partition_equidistribution.index_pair_from_pi e π i))) ×
      (∀ i : Fin 2, ZMod (N (partition_equidistribution.index_pair_from_pi e π i)))) (fun i => ZMod (Q (e (Sum.inr i))) × ZMod (N (e (Sum.inr i))))
  let set_mapped_x : ∀ k, product_finite_type → term_ptvhrw k := fun k => match k with
    | .inl π => fun o => ((fun i => B' o (partition_equidistribution.index_pair_from_pi e π i)), (fun i => Z o (partition_equidistribution.index_pair_from_pi e π i)))
    | .inr i => fun o => (B' o (e (Sum.inr i)), Z o (e (Sum.inr i)))
  let h_integral_valuation_lift : Pl ⊕ h_pl_type → Type := Sum.elim (fun π => ∀ i : Fin 2, ZMod (Q (partition_equidistribution.index_pair_from_pi e π i)))
      (fun i => ZMod (Q (e (Sum.inr i))))
  let matrix_block_diagonal_support : ∀ k, product_finite_type → h_integral_valuation_lift k := fun k => match k with
    | .inl π => fun o i => B' o (partition_equidistribution.index_pair_from_pi e π i)
    | .inr i => fun o => B' o (e (Sum.inr i))
  have proper_action_data_5 : uniform_random_variable fun ω α => (B' ω α, Z ω α) := by
    let f : Box Q × Box N ≃ ∀ α, ZMod (Q α) × ZMod (N α) :=
      { toFun := fun p α => (p.1 α, p.2 α), invFun := fun t => (fun α => (t α).1, fun α => (t α).2),
        left_inv := fun p => rfl, right_inv := fun t => rfl }
    exact indep_equiv_map h_omega_bound_2 f
  have hY := (indep_pi_iff.1 proper_action_data_5).2
  have h_local_analytic_frac : Loc (shifted_pair B' Z) := h_omega_bound_2.1
  have h_measurable_shifted_8 : ∀ k, measurable_wrt (set_mapped_x k) (shifted_pair B' Z) := by
    intro k ω ω' h
    simp only [shifted_pair, Prod.mk.injEq] at h
    cases k with
    | inl π =>
      show ((fun i => B' ω (partition_equidistribution.index_pair_from_pi e π i)), (fun i => Z ω (partition_equidistribution.index_pair_from_pi e π i))) =
        ((fun i => B' ω' (partition_equidistribution.index_pair_from_pi e π i)), (fun i => Z ω' (partition_equidistribution.index_pair_from_pi e π i)))
      rw [h.1, h.2]
    | inr i =>
      show (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i)))
      rw [h.1, h.2]
  have pair_dependent : ∀ k, Loc (set_mapped_x k) := fun k => h_local_analytic_frac.pair_relation_base (h_measurable_shifted_8 k)
  have four_k_eq : mutually_independent set_mapped_x := by
    refine measurable_map_finite_index hY (fun α => (e.symm α).elim (fun t => Sum.inl t.1) Sum.inr) set_mapped_x pair_dependent ?_
    intro k ω ω' h
    cases k with
    | inl π =>
      have hi : ∀ i : Fin 2, B' ω (partition_equidistribution.index_pair_from_pi e π i) = B' ω' (partition_equidistribution.index_pair_from_pi e π i) ∧
          Z ω (partition_equidistribution.index_pair_from_pi e π i) = Z ω' (partition_equidistribution.index_pair_from_pi e π i) := fun i => by
        have := h (partition_equidistribution.index_pair_from_pi e π i) (by simp [partition_equidistribution.index_pair_from_pi])
        simpa using this
      show ((fun i => B' ω (partition_equidistribution.index_pair_from_pi e π i)), (fun i => Z ω (partition_equidistribution.index_pair_from_pi e π i))) =
        ((fun i => B' ω' (partition_equidistribution.index_pair_from_pi e π i)), (fun i => Z ω' (partition_equidistribution.index_pair_from_pi e π i)))
      exact Prod.ext (funext fun i => (hi i).1) (funext fun i => (hi i).2)
    | inr i =>
      have := h (e (Sum.inr i)) (by simp)
      simp only [Prod.mk.injEq] at this
      show (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i)))
      rw [this.1, this.2]
  have h_measurable_support : ∀ k, measurable_wrt (matrix_block_diagonal_support k) (set_mapped_x k) := by
    intro k ω ω' h
    cases k with
    | inl π =>
      have h' : ((fun i => B' ω (partition_equidistribution.index_pair_from_pi e π i)), (fun i => Z ω (partition_equidistribution.index_pair_from_pi e π i))) =
        ((fun i => B' ω' (partition_equidistribution.index_pair_from_pi e π i)), (fun i => Z ω' (partition_equidistribution.index_pair_from_pi e π i))) := h
      exact congrArg Prod.fst h'
    | inr i =>
      have h' : (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i))) := h
      exact congrArg Prod.fst h'
  have hb_cast_k : mutually_independent matrix_block_diagonal_support := mutually_independent.equidistribution_transfer_additive_combinatorics_sieve four_k_eq h_measurable_support
  have h_block_diagonal_loc : ∀ k, Loc (matrix_block_diagonal_support k) := fun k => (pair_dependent k).pair_relation_base (h_measurable_support k)
  have h_witness_60 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B' = span_of_finset_pairwise Finset.univ fun k => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (matrix_block_diagonal_support k) := by
    rw [additive_combinatorics_sieve.product_of_local_spaces w.A hb_cast_k h_block_diagonal_loc]
    refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext α
      obtain ⟨t, rfl⟩ := e.surjective α
      rcases t with ⟨π, i⟩ | i
      · have := congrFun (congrFun h (Sum.inl π)) i
        exact this
      · exact congrFun h (Sum.inr i)
    · funext k
      cases k with
      | inl π => exact funext fun i => congrFun h _
      | inr i => exact congrFun h _
  have log_bound_imp : ∀ π, ¬ e.is_up (e.lo π) := by
    rintro π ⟨π', h⟩
    have := e.injective h
    simp at this
  have h_not_up : ∀ i, ¬ e.is_up (e (Sum.inr i)) := by
    rintro i ⟨π', h⟩
    have := e.injective h
    simp at this
  have h_val_lt_one_7 : ¬ partition_equidistribution.unit_empty_equiv_fin_two.is_up (1 : Fin 2) := by
    rintro ⟨π, h⟩
    cases π
    exact absurd h (by decide)
  have h_swap_eq_sum : ∀ π, (lift_zmod_to_box partition_equidistribution.unit_empty_equiv_fin_two (fun i => J (partition_equidistribution.index_pair_from_pi e π i)) u).Y
      (fun o => zmod_shift_add (fun i => B' o (partition_equidistribution.index_pair_from_pi e π i)) (fun i => Z o (partition_equidistribution.index_pair_from_pi e π i))) =
      block_diagonal_matrix_house_bound_infrastructure (Sum.inl π) := by
    intro π
    refine finset_sum_congr_modular_pair_constructions fun i _ => ?_
    show (J (partition_equidistribution.index_pair_from_pi e π i)).Y _ = (J (partition_equidistribution.index_pair_from_pi e π i)).Y (is_bounded_element_bounded_integer_matrix_constructions (partition_equidistribution.index_pair_from_pi e π i))
    congr 1
    funext o
    fin_cases i
    · exact (root_continuity_and_factorization.box_translation_upper_bound_shift partition_equidistribution.unit_empty_equiv_fin_two u _ ()).trans (root_continuity_and_factorization.box_translation_upper_bound_shift e u (V o) π).symm
    · exact (root_continuity_and_factorization.box_translation_fixes_unconstrained partition_equidistribution.unit_empty_equiv_fin_two u _ 1 h_val_lt_one_7).trans
        (root_continuity_and_factorization.box_translation_fixes_unconstrained e u (V o) (e.lo π) (log_bound_imp π)).symm
  have h_prop_6 : ∀ i, (J (e (Sum.inr i))).Y (fun o => zmod_shift_add (B' o) (Z o) (e (Sum.inr i))) = block_diagonal_matrix_house_bound_infrastructure (Sum.inr i) := by
    intro i
    show (J (e (Sum.inr i))).Y _ = (J (e (Sum.inr i))).Y (is_bounded_element_bounded_integer_matrix_constructions (e (Sum.inr i)))
    congr 1
    funext o
    exact (root_continuity_and_factorization.box_translation_fixes_unconstrained e u (V o) (e (Sum.inr i)) (h_not_up i)).symm
  have h_covering_2 : ∀ π, uniform_random_variable fun o => zmod_shift_add (fun i => B' o (partition_equidistribution.index_pair_from_pi e π i))
      (fun i => Z o (partition_equidistribution.index_pair_from_pi e π i)) := fun π =>
    matrix_word_data.composition_preserves_property_predicate_height_bounds (box_pair_to_product_map (Q := fun i => Q (partition_equidistribution.index_pair_from_pi e π i))
      (N := fun i => N (partition_equidistribution.index_pair_from_pi e π i))) _ (partition_equidistribution.partition_preserves_property e h_omega_bound_2 π)
  have v_continuous_on := (indep_pi_iff.1 (show uniform_random_variable fun ω α => V ω α from hV)).1
  have hx : ∀ k, (block_diagonal_matrix_house_bound_infrastructure k).step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (set_mapped_x k) (block_diagonal_matrix_house_bound_infrastructure k) := by
    intro k
    cases k with
    | inl π =>
      rw [← h_swap_eq_sum π]
      refine ⟨approximation_data_field_sieve_construction.mean _ _ (h_covering_2 π), (approximation_data_field_sieve_construction.fix _ _ (h_covering_2 π)).mono ?_⟩
      intro ω ω' h
      have h' : ((fun i => B' ω (partition_equidistribution.index_pair_from_pi e π i)), (fun i => Z ω (partition_equidistribution.index_pair_from_pi e π i))) =
        ((fun i => B' ω' (partition_equidistribution.index_pair_from_pi e π i)), (fun i => Z ω' (partition_equidistribution.index_pair_from_pi e π i))) := h
      simp only [Prod.mk.injEq] at h'
      show zmod_shift_add _ _ = zmod_shift_add _ _
      rw [h'.1, h'.2]
    | inr i =>
      rw [← h_prop_6 i]
      refine ⟨approximation_data_field_sieve_construction.mean _ _ (v_continuous_on _), (approximation_data_field_sieve_construction.fix _ _ (v_continuous_on _)).mono ?_⟩
      intro ω ω' h
      have h' : (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i))) := h
      simp only [Prod.mk.injEq] at h'
      show zmod_shift_add (B' ω) (Z ω) (e (Sum.inr i)) = zmod_shift_add (B' ω') (Z ω') (e (Sum.inr i))
      simp only [zmod_shift_add, h'.1, h'.2]
  have hy : ∀ k, (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (matrix_block_diagonal_support k)).step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (set_mapped_x k) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (matrix_block_diagonal_support k)) :=
    fun k => ⟨(w.A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid (h_block_diagonal_loc k))).1, (W_Z_satisfies_predicate (h_block_diagonal_loc k)).mono (h_measurable_support k)⟩
  obtain ⟨-, -, hip⟩ := additive_combinatorics_sieve.block_2 four_k_eq hx hy
  rw [apply_extension, hreg, h_witness_60, hip, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun π _ => by rw [h_swap_eq_sum π]; rfl
  · exact Finset.sum_congr rfl fun i _ => by rw [h_prop_6 i]; rfl

end spectral_character_approximation.measurable_counting_partition
