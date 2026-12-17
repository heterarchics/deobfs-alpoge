module

public import Proofs.pair_map_hypercontractivity
public import Proofs.adjugate_matrix_norm_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

theorem prime_pow_ge_two (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem character_sum_unit_factor {R : Type} [CommRing R] [Fintype R] {E₁ E₂ : product_finite_type → R} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) R} (hg : IsUnit g) : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (linear_map_preserves_reduction (g 0) ![E₁, E₂]) (linear_map_preserves_reduction (g 1) ![E₁, E₂])) := by
  have bij : Function.Bijective g.mulVec :=
    Finite.injective_iff_bijective.1 (Matrix.mulVec_injective_of_isUnit hg)
  exact (bijective_image_preserves_property (independence_pair_to_vector h) bij).comp (equiv_preserves_independence_probabilistic_independence_bounds (finTwoArrowEquiv R))

section refined_local_solution_data
variable [W.IsDense] (D : dense_data_structure W) {E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))}
theorem dual_gluing_condition (hp : 3 ≤ p) (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂)) {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))}
    (hg : IsUnit g) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bdd_above_condition p (γ i)) (hγ' : ∀ i, measurable_bdd_above_condition p (γ' i)) :
    witt_congruence_pair (taylor_expand_map W (j + 1) E₁ ⊞₂ taylor_expand_map W (j + 1) E₂)
      (digit_weighted_sum D (j + 1) γ (linear_map_preserves_reduction (g 0) ![E₁, E₂]) ⊞₂ digit_weighted_sum D (j + 1) γ' (linear_map_preserves_reduction (g 1) ![E₁, E₂]))
      (digit_weighted_sum D (j + 1) γ (prime_subgroup (zmod_digit_extraction p 0 (g 0 0)) (zmod_digit_extraction p 0 (g 0 1)) E₁ E₂) ⊞₂
        digit_weighted_sum D (j + 1) γ' (prime_subgroup (zmod_digit_extraction p 0 (g 1 0)) (zmod_digit_extraction p 0 (g 1 1)) E₁ E₂)) := by
  obtain ⟨u, u', -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (character_sum_unit_factor h hg)
  have invariant_extends_to_all_levels : ∀ α i, measurable_bdd_above_condition p (![γ, γ'] α i) := Fin.forall_fin_two.2 ⟨hγ, hγ'⟩
  have := fin2_decompose (D := D) (independence_pair_to_vector h) g hg ![γ, γ'] invariant_extends_to_all_levels
    (fun α => digit_weighted_sum D (j + 1) (![γ, γ'] α) (linear_map_preserves_reduction (g α) ![E₁, E₂]))
    (fun α => (weighted_measure_well_defined (invariant_extends_to_all_levels α)).eqv.holds_operator_norm_indicator_properties ((Fin.forall_fin_two (p := fun α => proper_analytic_action_data (linear_map_preserves_reduction (g α) ![E₁, E₂]))).2
      ⟨u, u'⟩ α)) (fun _ => approximate_low_rank_exists_reflexive _ _) hp
  rw [m_f_from_family, finsum_fin_two, finsum_fin_two, finsum_fin_two] at this
  have e : ∀ α (γ : ℕ → ℝ → ℝ≥0), (box_finset_sum (Finset.range (j + 1)) fun i => D.convolution_identity_D (γ i) (mod_p_truncated_combination i (g α) ![E₁, E₂])) =
      digit_weighted_sum D (j + 1) γ (prime_subgroup (zmod_digit_extraction p 0 (g α 0)) (zmod_digit_extraction p 0 (g α 1)) E₁ E₂) := fun α γ => finsum_congr_probabilistic_independence_bounds fun i hi => by
    rw [linear_comb_coeff_linearity _ _ _ _ (Finset.mem_range.1 hi)]
    congr 1
    funext ω
    simp [mod_p_truncated_combination, linear_map_preserves_reduction]
  rwa [e, e] at this

theorem additive_relation_special_case (hp : 3 ≤ p) (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂)) : witt_congruence_pair (taylor_expand_map W (j + 1) E₁ ⊞₂ taylor_expand_map W (j + 1) E₂)
    (algebraic_zeros_property W fun ω => E₁ ω + E₂ ω) (algebraic_zeros_property W (prime_subgroup 1 1 E₁ E₂)) := by
  obtain ⟨D⟩ := exp_tower_bound (W := W)
  have hg : IsUnit (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) := by
    rw [Matrix.isUnit_iff_isUnit_det]; simp
  have one : zmod_digit_extraction p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
    have : Fact (1 < p ^ (j + 1)) := ⟨prime_pow_ge_two p j⟩
    simp [zmod_digit_extraction, ZMod.val_one]
  have zero : zmod_digit_extraction p 0 (0 : ZMod (p ^ (j + 1))) = 0 := by simp [zmod_digit_extraction]
  obtain ⟨u, u', -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (character_sum_unit_factor h hg)
  have := dual_gluing_condition D hp h hg (γ := fun _ => 1) (γ' := 0) (fun _ => measurable_bdd_above_condition.const 1) fun _ => measurable_bdd_above_condition.const 0
  have e : prime_subgroup 0 1 E₁ E₂ = E₂ := funext fun ω => by simp [prime_subgroup]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one, zero, e] at this
  rw [multi_convolution_zero_profile D u', multi_convolution_zero_profile D (indep_pair_iff_probabilistic_independence_bounds_2.1 h).2.1, infop_zero_right, infop_zero_right, weighted_measure_ones_equals_plain u,
    weighted_measure_ones_equals_plain (indep_pair_iff_probabilistic_independence_bounds_2.1 (linear_comb_preserves_independence_modular_pair_constructions one_ne_zero 1 h)).1] at this
  convert this using 2
  funext ω
  simp [linear_map_preserves_reduction]
end refined_local_solution_data

abbrev param_b_k (p j l : ℕ) : pair_index_type_entropy_decomposition_determinant := valuation_subring_not_mem_iff (p ^ (j + 1)) (even_embedding l)
abbrev modular_function_lifted_from_index (p j l : ℕ) : product_finite_type → ZMod (p ^ (j + 1)) := lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p j)
def pair_index_finset (p j a b : ℕ) : Finset pair_index_type_entropy_decomposition_determinant := {param_b_k p j a} ∪ {param_b_k p j b}

omit [Fact p.Prime] in
theorem index_injective_modular_pair_constructions {a b : ℕ} : param_b_k p j a = param_b_k p j b ↔ a = b :=
  ⟨fun h => even_embedding.injective (congrArg Prod.snd h), fun h => h ▸ rfl⟩
omit [Fact p.Prime] in
theorem modular_function_expansion (l : ℕ) : modular_function_lifted_from_index p j l = coeff_in_W_of_sum_mem _ (even_embedding l) := eval_single_basis _ l
theorem single_image (l : ℕ) : reduce_mod_p_probabilistic_independence_bounds_2 (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p j) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (j + 1)) := ⟨prime_pow_ge_two p j⟩
  simp [reduce_mod_p_probabilistic_independence_bounds_2, zmod_digit_extraction, ZMod.val_one]
theorem nonzero_on_basis (l : ℕ) : reduce_mod_p_probabilistic_independence_bounds_2 (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p j) ≠ 0 := by simp [single_image]
theorem singleton_relation (l : ℕ) : field_data {param_b_k p j l} (modular_function_lifted_from_index p j l) :=
  ⟨nonzero_a_gives_independent (nonzero_on_basis l), modular_function_expansion (p := p) (j := j) l ▸ specific_block_is_configuration (prime_pow_ge_two p j) _⟩
theorem pair_relation_modular_pair_constructions {a b : ℕ} (h : a ≠ b) : field_data (pair_index_finset p j a b) (computable_pair_computable_function_closure_5_2 (modular_function_lifted_from_index p j a) (modular_function_lifted_from_index p j b)) :=
  (singleton_relation a).computable_pair_computable_function_closure_5_2 (singleton_relation b) (by simpa [index_injective_modular_pair_constructions] using h)
omit [Fact p.Prime] in
theorem disjoint_pair_finsets {a b c d : ℕ} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) : Disjoint (pair_index_finset p j a b) (pair_index_finset p j c d) := by
  simp only [pair_index_finset, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_singleton, ne_eq, index_injective_modular_pair_constructions]
  tauto

structure dense_subspace_structure (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j d : ℕ) (Ξ h_dense_subspace : W.M.F) : Prop where
  H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace
  inv : ∀ x : W.M.F, pointwise_stabilizer x → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace x ∧ inner_product_def Ξ x = 0
  two : ∀ a < d, ∀ b < d, a ≠ b → ∀ x y : W.M.F, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (pair_index_finset p j a b) x → renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (pair_index_finset p j a b) y →
    transport_cost_probabilistic_independence_bounds Ξ x y = transport_cost_probabilistic_independence_bounds (taylor_expand_map W (j + 1) (modular_function_lifted_from_index p j a) ⊞₂ taylor_expand_map W (j + 1) (modular_function_lifted_from_index p j b)) x y
  zmod_digit_extraction : ∀ (D : dense_data_structure W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, measurable_bdd_above_condition p (γ i)) → ∀ L, proper_analytic_action_data L →
    (∀ i < j + 1, measurable_wrt (zmod_digit_extraction p i ∘ L) fun ω (α : Fin d) => zmod_digit_extraction p i (modular_function_lifted_from_index p j α ω)) →
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (digit_weighted_sum D (j + 1) γ L)
  neg : ∀ I ⊆ variable_set_upto_n (p ^ (j + 1)) even_embedding d, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (indexed_module_construction W I)

variable [W.IsDense]
theorem dense_subspace_exists_for_zmod {n : ℕ} {E : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data E) : is_nonpositive_on_special_set (taylor_expand_map W n E) ∧ stabilizer_of_fixed_point E (taylor_expand_map W n E) := by
  obtain ⟨D⟩ := exp_tower_bound (W := W)
  obtain ⟨E', -, i⟩ := integer_module_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.indep_exists_block i.symm
  exact (base_and_box_sum_properties (D := D) hE hB).2.1

theorem dense_subspace_existence (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (j d : ℕ) : ∃ Ξ h_dense_subspace, dense_subspace_structure W j d Ξ h_dense_subspace := by
  have hE : proper_analytic_action_data fun ω (α : Fin d) => modular_function_lifted_from_index p j α ω := independent_family_from_embedding_probabilistic_independence_bounds_2 (1 : transfer_structure_congruence p j) Fin.valEmbedding
  have hB : (partition_block.identity_basis (variable_set_upto_n (p ^ (j + 1)) even_embedding d)).Is fun ω (α : Fin d) => modular_function_lifted_from_index p j α ω := by
    simpa only [modular_function_expansion] using variables_are_independent even_embedding (prime_pow_ge_two p j) d
  obtain ⟨h_dense_subspace, H_dominates_image, h_stabilizer_3, dominates_image_bound, -, zmod_digit_extraction⟩ := existence_of_dual_with_bounded_properties (W := W) hE hB
  have exists_measurable : ∀ l, is_nonpositive_on_special_set (taylor_expand_map W (j + 1) (modular_function_lifted_from_index p j l)) ∧ stabilizer_of_fixed_point (modular_function_lifted_from_index p j l) (taylor_expand_map W (j + 1) (modular_function_lifted_from_index p j l)) := fun l =>
    dense_subspace_exists_for_zmod (singleton_relation l).bool_generator
  have h_dense_data_bound : ∀ (D : dense_data_structure W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, measurable_bdd_above_condition p (γ i)) → ∀ L, proper_analytic_action_data L →
      (∀ i < j + 1, measurable_wrt (probabilistic_independence_bounds.zmod_digit_extraction p i ∘ L) fun ω (α : Fin d) => probabilistic_independence_bounds.zmod_digit_extraction p i (modular_function_lifted_from_index p j α ω)) →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (m_f_from_family W (j + 1) fun α : Fin d => modular_function_lifted_from_index p j α) h_dense_subspace (digit_weighted_sum D (j + 1) γ L) := fun D γ hγ L hL h =>
    (filter_rel_image_nonempty H_dominates_image).box_finset_sum fun i hi => zmod_digit_extraction i (Finset.mem_range.1 hi) _
      (((D.eqv _ (hγ i)).holds_operator_norm_indicator_properties (hL.comp (digit_map_injective (Finset.mem_range.1 hi)))).mono (h i (Finset.mem_range.1 hi)))
  refine ⟨_, h_dense_subspace, H_dominates_image, fun x hx => ?_, fun a ha b hb hab x y hx hy => ?_, h_dense_data_bound, fun I hI => ?_⟩
  · have := orthogonal_complement_projection_zero H_dominates_image ⟨h_stabilizer_3.1, h_stabilizer_3.2.fixes_implies_periodic⟩ ⟨dominates_image_bound.1, dominates_image_bound.2.fixes_implies_periodic⟩ hx
    exact ⟨this.1, this.2.1⟩
  · obtain ⟨𝒦, flat, mem, phi_satisfies_property⟩ := exists_convex_set_containing_family (indep_pi_family_iff.1 hE).2 fun α : Fin d => exists_measurable α
    let s : Finset (Fin d) := (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩
    have cone : cone_structure_probabilistic_independence_bounds 𝒦 := ⟨flat.zero, flat.smul, flat.box⟩
    have kernel_nonzero : (⟨b, hb⟩ : Fin d) ≠ ⟨a, ha⟩ := by simpa using hab.symm
    have e : Finset.univ = insert ⟨a, ha⟩ (insert ⟨b, hb⟩ s) := by
      rw [Finset.insert_erase (by simpa using kernel_nonzero), Finset.insert_erase (Finset.mem_univ _)]
    rw [m_f_from_family, e, finset_barycenter_insert flat (by simp [s, kernel_nonzero.symm]) fun i _ => mem i,
      finset_barycenter_insert flat (by simp [s]) fun i _ => mem i,
      ← flat.shift_assoc (mem _) (mem _) (cone.box_finset_sum fun i _ => mem i)]
    refine distance_independent_addition_invariance (J := s.image fun α : Fin d => param_b_k p j α) ?_ (phi_satisfies_property _ (cone.box_finset_sum fun i _ => mem i))
      ((indexed_set_nonempty_closed _).1.box_finset_sum fun α hα => ((singleton_relation α).atom_in_empty_support (exists_measurable α).2).mono
        (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hα)))
      ((indexed_set_nonempty_closed _).1.box _ (((singleton_relation a).atom_in_empty_support (exists_measurable a).2).mono Finset.subset_union_left) _
        (((singleton_relation b).atom_in_empty_support (exists_measurable b).2).mono Finset.subset_union_right)) hx hy
    simp +contextual [index_injective_modular_pair_constructions, s, Fin.ext_iff]
  · obtain ⟨D⟩ := exp_tower_bound (W := W)
    have all : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate _ h_dense_subspace (indexed_module_construction W (variable_set_upto_n (p ^ (j + 1)) even_embedding d)) := (H_dominates_image.step_decomposition_iff _).2 (by
      rw [← eq_modular_pair_constructions, ← normed_smul_metric_space.sieve_parameter_conditions.norm_add_distrib (plus_top_eq_zero _) (top_plus_implies h_stabilizer_3.2).symm (top_plus_implies dominates_image_bound.2).symm, H_dominates_image,
        inner_zero_left_normed_cone_structure_2])
    have step : ∀ J ⊆ variable_set_upto_n (p ^ (j + 1)) even_embedding d, Disjoint I J →
        step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (m_f_from_family W (j + 1) fun α : Fin d => modular_function_lifted_from_index p j α) h_dense_subspace (indexed_module_construction W (I ∪ J)) →
        step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (m_f_from_family W (j + 1) fun α : Fin d => modular_function_lifted_from_index p j α) h_dense_subspace (indexed_module_construction W I) := fun J => by
      induction J using Finset.induction_on with
      | empty => simp
      | insert n J hn ih =>
        intro sub hd h
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (sub (Finset.mem_insert_self _ _))
        rw [Finset.disjoint_insert_right] at hd
        refine ih ((Finset.subset_insert _ _).trans sub) hd.2 ?_
        rw [(singleton_relation (p := p) (j := j) l).outer_measure_decomposition (by simp [hn, hd.1]), ← weighted_measure_ones_equals_plain (D := D) (singleton_relation l).bool_generator]
        refine (filter_rel_image_nonempty H_dominates_image).box _ (h_dense_data_bound D _ (fun _ => measurable_bdd_above_condition.const 1) _ (singleton_relation l).bool_generator
          fun i _ _ _ e => congrFun e ⟨l, Finset.mem_range.1 hl⟩) _ ?_
        rwa [Finset.union_assoc, Finset.union_comm J, ← Finset.insert_eq]
    exact step (_ \ I) Finset.sdiff_subset Finset.disjoint_sdiff (by rwa [Finset.union_sdiff_of_subset hI])

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
