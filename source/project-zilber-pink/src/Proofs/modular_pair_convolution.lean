module

public import Proofs.equidistribution_convolution
public import Proofs.bilinear_independence_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions (field_data fin2_sum_eq_binary_op disjoint_add_left_cancels relation_set_nonempty relation_reflexivity_modular_pair_constructions carrier_eq)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions (relation_composition_modular_pair_constructions)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure (is_iff_ker_eq_independent_family_measure_3 reindex_is_local)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (orthogonal_positive_inner_product_zero exists_normed_set_containing_family weighted_avg_insert_decompose indexed_fixed_set_nonempty_closed shifted_distance_infimum integer_module_rank_bound)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (is_probabilistic_independence_bounds_3 generators_are_independent indep_finset_family indep_pi_iff)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

theorem two_le_p_pow_succ_scaled_grid_lattice_3 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
theorem unit_matrix_preserves_relation {R : Type} [CommRing R] [Fintype R] {E₁ E₂ : saturation_set → R} (h : proper_analytic_action_data (pair_height_add E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) R} (hg : IsUnit g) :
    proper_analytic_action_data (pair_height_add (linear_combination_of_evaluations (g 0) ![E₁, E₂]) (linear_combination_of_evaluations (g 1) ![E₁, E₂])) := by
  convert bijective_map_preserves_independent h (f := fun x => (g.mulVec ![x.1, x.2] 0, g.mulVec ![x.1, x.2] 1))
    (Finite.injective_iff_bijective.1 fun x y e => by
      have := Matrix.mulVec_injective_of_isUnit hg (funext fun i => by
        fin_cases i; exacts [congrArg Prod.fst e, congrArg Prod.snd e])
      exact Prod.ext (congrFun this 0) (congrFun this 1)) using 1
  funext ω
  simp [linear_combination_of_evaluations, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private theorem teichmuller_lift_of_zero_is_one : distribution_concentration_property p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  haveI : Fact (1 < p ^ (j + 1)) := ⟨two_le_p_pow_succ_scaled_grid_lattice_3 p j⟩
  simp [distribution_concentration_property, ZMod.val_one]
section refined_local_solution_data
variable [W.IsDense] (D : dense_data_structure W) {E₁ E₂ : saturation_set → ZMod (p ^ (j + 1))}
theorem unit_matrix_convolution_bound (hp : 3 ≤ p) (h : proper_analytic_action_data (pair_height_add E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))}
    (hg : IsUnit g) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (hγ' : ∀ i, measurable_bdd_above_on_Ico p (γ' i)) :
    witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) E₁ ⊞₂ weighted_sum_construction_probabilistic_independence_bounds W (j + 1) E₂)
      (digit_weighted_sum D (j + 1) γ (linear_combination_of_evaluations (g 0) ![E₁, E₂]) ⊞₂ digit_weighted_sum D (j + 1) γ' (linear_combination_of_evaluations (g 1) ![E₁, E₂]))
      (digit_weighted_sum D (j + 1) γ (filter_add_step (distribution_concentration_property p 0 (g 0 0)) (distribution_concentration_property p 0 (g 0 1)) E₁ E₂) ⊞₂
        digit_weighted_sum D (j + 1) γ' (filter_add_step (distribution_concentration_property p 0 (g 1 0)) (distribution_concentration_property p 0 (g 1 1)) E₁ E₂)) := by
  obtain ⟨u₀, u₁, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (unit_matrix_preserves_relation h hg)
  have := p_adic_lift_bound (D := D) (pairwise_distinct_preserved_under_swap h) g hg ![γ, γ'] (fun α => by fin_cases α <;> assumption)
    (fun α => digit_weighted_sum D (j + 1) (![γ, γ'] α) (linear_combination_of_evaluations (g α) ![E₁, E₂]))
    (fun α => by fin_cases α; exacts [(weight_family_is_admissible hγ).eqv.span_implies u₀, (weight_family_is_admissible hγ').eqv.span_implies u₁])
    (fun α => relation_reflexivity_modular_pair_constructions _ _) hp
  simp [multilinear_form_from_evaluations, fin2_sum_eq_binary_op] at this
  convert this using 2 <;>
  · unfold digit_weighted_sum
    refine finite_sum_congruence_scaled_grid_lattice_3 fun i hi => ?_
    rw [digit_of_linear_combination _ _ _ _ (Finset.mem_range.1 hi)]
    congr 1
    funext ω
    simp [mod_p_linear_combination, linear_combination_of_evaluations, Fin.sum_univ_two]
theorem sum_convolution_bound (hp : 3 ≤ p) (h : proper_analytic_action_data (pair_height_add E₁ E₂)) : witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) E₁ ⊞₂ weighted_sum_construction_probabilistic_independence_bounds W (j + 1) E₂)
    (gamma_condition W fun ω => E₁ ω + E₂ ω) (gamma_condition W (filter_add_step 1 1 E₁ E₂)) := by
  obtain ⟨D⟩ := dirichlet_data_nonempty (W := W)
  have d₀ : distribution_concentration_property p 0 (0 : ZMod (p ^ (j + 1))) = 0 := by simp [distribution_concentration_property]
  have hg : IsUnit (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) := by
    simp [Matrix.isUnit_iff_isUnit_det]
  obtain ⟨u₀, u₁, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (unit_matrix_preserves_relation h hg)
  have v₀ := (indep_pair_iff_probabilistic_independence_bounds_3.1 (linear_comb_independence one_ne_zero 1 h)).1
  have v₁ := (indep_pair_iff_probabilistic_independence_bounds_3.1 (linear_comb_independence one_ne_zero 0 h)).1
  have := unit_matrix_convolution_bound D hp h hg (γ := fun _ => 1) (γ' := 0) (fun _ => measurable_bdd_above_on_Ico.const 1)
    (fun _ => measurable_bdd_above_on_Ico.const 0)
  simp [teichmuller_lift_of_zero_is_one, d₀] at this u₀ u₁
  rw [product_distribution_zero_weight D u₁, product_distribution_zero_weight D v₁, op_zero_right, op_zero_right, unit_weight_recovers_W u₀, unit_weight_recovers_W v₀] at this
  convert this using 2
  funext ω
  simp [linear_combination_of_evaluations, Fin.sum_univ_two]
end refined_local_solution_data

abbrev pair_index_with_even_embedding (p j l : ℕ) : pair_index_type_entropy_decomposition_determinant := trace_JAJA (p ^ (j + 1)) (even_embedding l)
abbrev modular_function_lifted_from_index (p j l : ℕ) : saturation_set → ZMod (p ^ (j + 1)) := lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p j)
def pair_index_finset (p j a b : ℕ) : Finset pair_index_type_entropy_decomposition_determinant := {pair_index_with_even_embedding p j a} ∪ {pair_index_with_even_embedding p j b}

omit [Fact p.Prime] in
theorem encoding_injective_modular_pair_constructions {a b : ℕ} : pair_index_with_even_embedding p j a = pair_index_with_even_embedding p j b ↔ a = b :=
  ⟨fun e => even_embedding.injective (congrArg Prod.snd e :), fun e => e ▸ rfl⟩
omit [Fact p.Prime] in
theorem evaluation_formula_modular_pair_constructions (l : ℕ) : modular_function_lifted_from_index p j l = submodule_finite_support_basis _ (even_embedding l) := eval_single_probabilistic_independence_bounds even_embedding l
theorem coeff_of_single (l : ℕ) : reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p j) = Finsupp.single l 1 := by
  rw [reduce_mod_p_probabilistic_independence_bounds_3, Finsupp.mapRange_single, teichmuller_lift_of_zero_is_one]
theorem teichmuller_nonzero (l : ℕ) : reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p j) ≠ 0 := by
  rw [coeff_of_single]
  exact Finsupp.single_ne_zero.2 one_ne_zero
theorem coset_membership_single_index (l : ℕ) : field_data {pair_index_with_even_embedding p j l} (modular_function_lifted_from_index p j l) := by
  refine ⟨nonzero_implies_independent (teichmuller_nonzero l), ?_⟩
  rw [evaluation_formula_modular_pair_constructions]
  exact is_probabilistic_independence_bounds_3 (two_le_p_pow_succ_scaled_grid_lattice_3 p j) _
theorem distinct_cosets_dependence_pair {a b : ℕ} (h : a ≠ b) : field_data (pair_index_finset p j a b) (pair_height_add (modular_function_lifted_from_index p j a) (modular_function_lifted_from_index p j b)) :=
  (coset_membership_single_index a).pair_height_add (coset_membership_single_index b) (Finset.disjoint_singleton.2 fun e => h (encoding_injective_modular_pair_constructions.1 e))
omit [Fact p.Prime] in
theorem cosets_disjoint {a b c d : ℕ} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    Disjoint (pair_index_finset p j a b) (pair_index_finset p j c d) := by
  simp [pair_index_finset, encoding_injective_modular_pair_constructions]
  tauto
structure dense_subfield_structure_def (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j d : ℕ) (Ξ h_dense_subspace : W.M.F) : Prop where
  weight_inverse_exists : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace
  inv : ∀ x : W.M.F, global_stabilizer x → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace x ∧ fin_sum_inclusion Ξ x = 0
  two : ∀ a < d, ∀ b < d, a ≠ b → ∀ x y : W.M.F, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (pair_index_finset p j a b) x →
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (pair_index_finset p j a b) y →
    shifted_distance_infimum Ξ x y = shifted_distance_infimum (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) (modular_function_lifted_from_index p j a) ⊞₂ weighted_sum_construction_probabilistic_independence_bounds W (j + 1) (modular_function_lifted_from_index p j b)) x y
  distribution_concentration_property : ∀ (D : dense_data_structure W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, measurable_bdd_above_on_Ico p (γ i)) → ∀ L, proper_analytic_action_data L →
    (∀ i < j + 1, measurable_wrt (distribution_concentration_property p i ∘ L) fun ω (α : Fin d) => distribution_concentration_property p i (modular_function_lifted_from_index p j α ω)) →
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (digit_weighted_sum D (j + 1) γ L)
  neg : ∀ I ⊆ character_set_range (p ^ (j + 1)) even_embedding d, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (indexed_module_construction W I)

variable [W.IsDense]
theorem dense_set_properties {n : ℕ} {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) :
    is_nonpositive_on_special_set (weighted_sum_construction_probabilistic_independence_bounds W n E) ∧ stabilizer_of_coloring E (weighted_sum_construction_probabilistic_independence_bounds W n E) := by
  obtain ⟨E', -, ind⟩ := integer_module_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.dep_surjective_index ind.symm
  exact (main_decomposition_properties (D := dirichlet_data_nonempty.some) hE hB).2.1
theorem dense_subfield_exists (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (j d : ℕ) : ∃ Ξ h_dense_subspace, dense_subfield_structure_def W j d Ξ h_dense_subspace := by
  classical
  have hq := two_le_p_pow_succ_scaled_grid_lattice_3 p j
  haveI : NeZero (p ^ (j + 1)) := ⟨by omega⟩
  have hE : proper_analytic_action_data fun ω (α : Fin d) => modular_function_lifted_from_index p j α ω := by
    simpa [evaluation_formula_modular_pair_constructions] using slice_preserves_validity hq (Fin.valEmbedding.trans even_embedding)
  obtain ⟨h_dense_subspace, weight_inverse_exists, ⟨h_complement_2, h_dominates_image⟩, ⟨h_complement_decomp, h_image_dom⟩, -, h_final_4⟩ :=
    p_adic_function_decomposition (W := W) hE (by simpa [evaluation_formula_modular_pair_constructions] using generators_are_independent even_embedding hq d)
  have upper_triangular_forces_zero_column := fun (y : W.M.F) => orthogonal_positive_inner_product_zero (p := y) weight_inverse_exists ⟨h_complement_2, h_dominates_image.field_ext_property_implies⟩ ⟨h_complement_decomp, h_image_dom.field_ext_property_implies⟩
  obtain ⟨D⟩ := dirichlet_data_nonempty (W := W)
  have seq_q_param_toM : ∀ I, field_data I (coordinate_projection_probabilistic_independence_bounds I) := fun I => ⟨indep_finset_family I, independent_family_measure.is_iff_ker_eq_independent_family_measure_3.2 (ker_indicator_eq_partition I)⟩
  have khatri_rao_transpose : ∀ I ⊆ character_set_range (p ^ (j + 1)) even_embedding d,
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W (j + 1) fun α : Fin d => modular_function_lifted_from_index p j α) h_dense_subspace (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I)) := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact fun _ => (upper_triangular_forces_zero_column _ fun g => W_Z_satisfies_predicate
        (independent_family_measure.reindex_is_local ∅) g (funext fun _ => funext fun ⟨_, h⟩ => absurd h (by simp))).1
    | insert n I hn ih =>
      intro hI
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (hI (Finset.mem_insert_self _ _))
      have shifted_finsupp_construction := coset_membership_single_index (p := p) (j := j) l
      have hd := Finset.disjoint_singleton_left.2 hn
      rw [Finset.insert_eq, show gamma_condition W (coordinate_projection_probabilistic_independence_bounds ({pair_index_with_even_embedding p j l} ∪ I)) = _ from
        (shifted_finsupp_construction.pair_height_add (seq_q_param_toM I) hd).is.top.trans (indep_pair_map_add_and_orthogonal (shifted_finsupp_construction.indep_2 (seq_q_param_toM I) hd)).1]
      exact (relation_set_nonempty weight_inverse_exists).box _ (unit_weight_recovers_W (D := D) shifted_finsupp_construction.equiv_extension_preserves_injectivity ▸ (relation_set_nonempty weight_inverse_exists).span_of_finset_pairwise
        fun i hi => by
          rw [Finset.mem_range] at hi
          exact h_final_4 i hi _ (((D.eqv _ (measurable_bdd_above_on_Ico.const 1)).span_implies (shifted_finsupp_construction.equiv_extension_preserves_injectivity.comp (digit_injective hi))).mono
            fun _ _ e => congrFun e ⟨l, Finset.mem_range.1 hl⟩)) _
        (ih fun m hm => hI (Finset.mem_insert_of_mem hm))
  have line_condition : ∀ α : ℕ, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {pair_index_with_even_embedding p j α} (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) (modular_function_lifted_from_index p j α)) := fun α =>
    (coset_membership_single_index α).indep_implies_determined (dense_set_properties (coset_membership_single_index α).equiv_extension_preserves_injectivity).2
  refine ⟨_, h_dense_subspace, weight_inverse_exists, fun x hx => (upper_triangular_forces_zero_column x hx).imp_right And.left,
    fun a ha b hb hab x y hx hy => ?_, fun D γ hγ L hL h_bit_decode_eq => (relation_set_nonempty weight_inverse_exists).span_of_finset_pairwise
      fun i hi => by
        rw [Finset.mem_range] at hi
        exact h_final_4 i hi _ (((D.eqv _ (hγ i)).span_implies (hL.comp (digit_injective hi))).mono (h_bit_decode_eq i hi)),
    fun I hI => ?_⟩
  · obtain ⟨𝒦, flat, mem, valid_implies_well_formed⟩ := exists_normed_set_containing_family (indep_pi_iff.1 hE).2
      (x := fun α : Fin d => weighted_sum_construction_probabilistic_independence_bounds W (j + 1) (modular_function_lifted_from_index p j α)) fun α => dense_set_properties ((indep_pi_iff.1 hE).1 α)
    have cone : convex_cone_with_addition 𝒦 := ⟨flat.zero, flat.smul, flat.box⟩
    have := convex_hull_like_set.box_add_rearrangement flat (mem ⟨a, ha⟩) flat.zero (mem ⟨b, hb⟩)
      (cone.span_of_finset_pairwise (s := (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩) fun α _ => mem α)
    rw [op_zero_right, midpoint_zero_left] at this
    rw [multilinear_form_from_evaluations, ← Finset.insert_erase (Finset.mem_univ (⟨a, ha⟩ : Fin d)), ← Finset.insert_erase
      (Finset.mem_erase.2 ⟨fun e => hab (congrArg Fin.val e).symm,
        Finset.mem_univ (⟨b, hb⟩ : Fin d)⟩),
      weighted_avg_insert_decompose flat (by simp [Fin.ext_iff, hab]) fun i _ => mem i,
      weighted_avg_insert_decompose flat (by simp) fun i _ => mem i]
    refine (congrArg (shifted_distance_infimum · x y) this).trans (disjoint_add_left_cancels
      (J := ((Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩).image fun α : Fin d => pair_index_with_even_embedding p j (α : ℕ)) ?_
      (valid_implies_well_formed _ (cone.span_of_finset_pairwise fun α _ => mem α)) ((indexed_fixed_set_nonempty_closed _).1.span_of_finset_pairwise fun α hα =>
        (line_condition α).mono (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hα)))
      ((indexed_fixed_set_nonempty_closed _).1.box _ ((line_condition a).mono Finset.subset_union_left) _
        ((line_condition b).mono Finset.subset_union_right)) hx hy)
    simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_erase, pair_index_finset, Finset.mem_union,
      Finset.mem_singleton]
    rintro _ ⟨α, ⟨h₁, h₂, -⟩, rfl⟩ (e | e)
    exacts [h₂ (Fin.ext (encoding_injective_modular_pair_constructions.1 e)), h₁ (Fin.ext (encoding_injective_modular_pair_constructions.1 e))]
  ·
    rw [(seq_q_param_toM (character_set_range (p ^ (j + 1)) even_embedding d \ I)).I_decomposition Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hI]
    refine (relation_set_nonempty weight_inverse_exists).box _ (khatri_rao_transpose _ Finset.sdiff_subset) _ ?_
    have top := (weight_inverse_exists.bilinear_form_tau_equivalence _).1 (khatri_rao_transpose _ subset_rfl)
    have p₁ := relation_composition_modular_pair_constructions (partition_block.weight_inverse_exists _) (partition_block.predicate_implies_measure_equality (W := W) h_dominates_image)
    have p₂ := relation_composition_modular_pair_constructions (partition_block.weight_inverse_exists _) (partition_block.predicate_implies_measure_equality (W := W) h_image_dom)
    simp only [normed_smul_metric_space.valid_params_probabilistic_independence_bounds, carrier_eq,
      show ∀ I, (partition_block.image_finset_under_embedding_dense_module_evaluation I).top W = gamma_condition W (coordinate_projection_probabilistic_independence_bounds I) from fun _ => rfl] at p₁ p₂
    rw [Set.mem_setOf_eq, weight_inverse_exists.bilinear_form_tau_equivalence, hermitian_trace_form_symmetric (indexed_module_construction W _), hermitian_trace_form_symmetric (indexed_module_construction W _)]
    rw [hermitian_trace_form_symmetric (gamma_condition W _), hermitian_trace_form_symmetric (gamma_condition W _)] at top
    linarith
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
