module

public import Proofs.span_decomposition_properties

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

namespace conditional_lift_independence
private def p_adic_series_construction (D : dense_data_structure W) (η l : ℝ) (G : reduction_structure_residue_map_module_structure W j) (g : transfer_structure_congruence p j) (i : ℕ) (t : Finset ℕ) : W.M.F :=
  (box_finset_sum t (fun a => frame_point_map G (a ≠ i) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g a))) ⊞₂ box_finset_sum t fun a => computable_function_closure_3 D η l j (lift_to_zmod_p_pow (derivation_wronskian_property_transfer 1 a))) ⊞₂
    indexed_module_construction W (mapped_finset_image (p ^ (j + 1)) even_embedding t)

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : sieve_parameter_conditions p η l) {G : reduction_structure_residue_map_module_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {g : transfer_structure_congruence p j}
  {i : ℕ} {t : Finset ℕ}
include h hG
private theorem p_adic_valuation_bound_independent_family_triangular_decomposition (hg : ∀ a, (derivation_wronskian_property_transfer g a).support ⊆ {a, i}) (hi : i ∈ t) :
    stabilizer_of_fixed_point (main_implication_from_degree (mapped_finset_image (p ^ (j + 1)) even_embedding t)) (box_finset_sum t fun a => frame_point_map G (a ≠ i) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g a))) ∧
      stabilizer_of_fixed_point (main_implication_from_degree (mapped_finset_image (p ^ (j + 1)) even_embedding t)) (box_finset_sum t fun a => computable_function_closure_3 D η l j (lift_to_zmod_p_pow (derivation_wronskian_property_transfer 1 a))) :=
  ⟨(support_subset_implies_conjunction h hG g t _ fun a ha => (hg a).trans (Finset.insert_subset ha (by simpa using hi))).2,
    (sum_over_support_subset_has_properties h hG 1 t fun _ ha => Finsupp.support_single_subset.trans (by simpa using ha)).2⟩
private theorem support_subset_coefficient_relation (hg : ∀ a, (derivation_wronskian_property_transfer g a).support ⊆ {a, i}) (hi : i ∈ t) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (mapped_finset_image (p ^ (j + 1)) even_embedding t) (p_adic_series_construction D η l G g i t) :=
  have cone := (indexed_set_nonempty_closed (X := W.M.F) (mapped_finset_image (p ^ (j + 1)) even_embedding t)).1
  cone.box _ (cone.box _ ((p_adic_valuation_bound_independent_family_triangular_decomposition h hG hg hi).1.atom_in_empty_support (reindex_depends_on _)) _
    ((p_adic_valuation_bound_independent_family_triangular_decomposition h hG hg hi).2.atom_in_empty_support (reindex_depends_on _))) _ (eq_independent_family_triangular_decomposition (W := W) _ ▸ membership_iff_independent_family_triangular_decomposition.1 (partition_block.top_and _).2)
private theorem insert_element_preserves_coefficient (hg : ∀ a, (derivation_wronskian_property_transfer g a).support ⊆ {a, i}) (hi : i ∈ t) {a : ℕ} (ha : a ∉ t)
    (e : derivation_wronskian_property_transfer g a = single_finsupp_probabilistic_independence_bounds a) : p_adic_series_construction D η l G g i (insert a t) = p_adic_series_construction D η l G g i t := by
  obtain ⟨f₁, f₂⟩ := p_adic_valuation_bound_independent_family_triangular_decomposition h hG hg hi
  have u : uniform_random_variable (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds a : localization_at_prime_derivation_existence_localization p j)) := ghost_component_is_unit_or_zero 1 a
  have h_predicate_holds := opaque_predicate_holds_for_construction h hG u
  have flat : independent_family_independent_family_triangular_decomposition (insert a t) fun a => computable_function_closure_3 D η l j (lift_to_zmod_p_pow (derivation_wronskian_property_transfer 1 a)) :=
    pi_conjugate_pair_of_members (Z := fun a => lift_to_zmod_p_pow (derivation_wronskian_property_transfer 1 a)) (finite_product_ghost_components 1 _) fun a _ => constructed_element_has_two_properties h hG (ghost_component_is_unit_or_zero 1 a)
  have top : kernel_quotient_path_construction W (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds a : localization_at_prime_derivation_existence_localization p j)) = kernel_quotient_path_construction W (main_implication_from_degree (mapped_finset_image (p ^ (j + 1)) even_embedding {a})) := by
    rw [of_decomposition_independent_family_triangular_decomposition, independent_family_singleton, lift_to_zmod_p_pow, eval_single_basis, ← (specific_block_is_configuration (linear_le_two_pow p j) _).top, top_eq_of_construction]
  have names : mapped_finset_image (p ^ (j + 1)) even_embedding (insert a t) = mapped_finset_image (p ^ (j + 1)) even_embedding t ∪ mapped_finset_image (p ^ (j + 1)) even_embedding {a} := by
    rw [← Finset.image_union, Finset.union_comm, ← Finset.insert_eq]
  have order_bound := (((config_range_nonempty_closed _).1.box _ f₁ _ f₂).atom_in_empty_support (reindex_depends_on _)).mono (names.ge.trans' Finset.subset_union_left)
  have h_support_bound := ((satisfies_probabilistic_independence_bounds_2 (W := W) ⟨_, reindex_depends_on _⟩).atom_in_empty_support (reindex_depends_on _)).mono
    (names.ge.trans' Finset.subset_union_right)
  rw [p_adic_series_construction, p_adic_series_construction, (of_g_and_s h hG g _ (· ≠ i)).good_set_insert ha, flat.good_set_insert ha,
    conditional_lift_true_case G (c := a ≠ i) fun e => ha (e ▸ hi), e,
    show derivation_wronskian_property_transfer (1 : transfer_structure_congruence p j) a = single_finsupp_probabilistic_independence_bounds a from rfl,
    (pythagorean_independent_families (indep_of_construction ha) h_predicate_holds.phi_satisfies_property h_predicate_holds.nonpos_on_special h_predicate_holds.box h_predicate_holds.fix h_predicate_holds.fix' f₁ f₂).2.2, hG.lifted_G_plus_D_equals_W h u, top,
    add2_comm (kernel_quotient_path_construction W _), ← associativity_with_span_shift order_bound h_support_bound, names, ← outer_measure_decomposition (disjointness_preserved_under_image (by simpa using ha))]
private theorem subset_preserves_coefficient (hg : ∀ a, (derivation_wronskian_property_transfer g a).support ⊆ {a, i}) (hi : i ∈ t) (e : ∀ a ∉ t, derivation_wronskian_property_transfer g a = single_finsupp_probabilistic_independence_bounds a)
    {t' : Finset ℕ} (ht : t ⊆ t') : p_adic_series_construction D η l G g i t' = p_adic_series_construction D η l G g i t := by
  rw [← Finset.union_eq_right.2 ht]
  clear ht
  induction t' using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert a r _ ih =>
    rw [Finset.union_insert]
    by_cases ha : a ∈ t ∪ r
    · rw [Finset.insert_eq_of_mem ha, ih]
    · rw [insert_element_preserves_coefficient h hG hg (Finset.mem_union_left r hi) ha (e a fun ha' => ha (Finset.mem_union_left r ha')), ih]

private theorem existence_of_giving_element_and_finite_set {φ : witt_vector_height_bounds p} (hφ : is_nonzero_vanishing_eventually p φ) : ∃ (g : transfer_structure_congruence p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ a, a ∈ t ↔ φ (Finsupp.single a 1) ≠ 0) ∧ derivation_wronskian_property_transfer g i = single_finsupp_probabilistic_independence_bounds i ∧ (∀ a, (derivation_wronskian_property_transfer g a).support ⊆ {a, i}) ∧
    ∀ d, (∀ a, d ≤ a → φ (Finsupp.single a 1) = 0) → kernel_constrained_lift D η l G 1 φ d = p_adic_series_construction D η l G g i t := by
  obtain ⟨g, i, t, hi, ht, off, self, supp, ad⟩ := kernel_generator_construction (j := j) hφ
  refine ⟨g, i, t, hi, ht, self, supp, fun d hd => ?_⟩
  have sub : t ⊆ Finset.range d := fun a ha => Finset.mem_range.2 (lt_of_not_ge fun hda => (ht a).1 ha (hd a hda))
  have z : choose_good_lift G (LinearMap.ker φ ⊓ transitive_property_def p d) d = box_finset_sum (Finset.range d) fun a => frame_point_map G (a ≠ i) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g a)) :=
    (equals_probabilistic_independence_bounds_2 h hG (ad d sub)).trans (finsum_congr_probabilistic_independence_bounds fun a ha => if_congr (by simp [ha]) rfl rfl)
  obtain ⟨f₁, f₂⟩ := p_adic_valuation_bound_independent_family_triangular_decomposition h hG supp (sub hi)
  rw [← subset_preserves_coefficient h hG supp hi off sub, kernel_constrained_lift, z, diagonal_plus_convolution_lift, p_adic_series_construction]
  exact associativity_with_span_shift (f₁.atom_in_empty_support (reindex_depends_on _)) (f₂.atom_in_empty_support (reindex_depends_on _))
end conditional_lift_independence
open conditional_lift_independence

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : sieve_parameter_conditions p η l) {G : reduction_structure_residue_map_module_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {d : ℕ}
include h hG
variable {φ : witt_vector_height_bounds p} (hφ : is_nonzero_vanishing_eventually p φ)
include hφ
theorem full_functional_equals_truncation (hd : ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0) : eventually_vanishing_lift D η l G φ = kernel_constrained_lift D η l G 1 φ d := by
  obtain ⟨g, i, t, -, -, -, -, e⟩ := existence_of_giving_element_and_finite_set h hG hφ
  have ex : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 := ⟨d, hd⟩
  rw [eventually_vanishing_lift, dite_eq_left ex, e _ ex.choose_spec, e d hd]
theorem functional_is_coefficient_and_supported : is_nonpositive_on_special_set (eventually_vanishing_lift D η l G φ) ∧ ∀ s : Finset ℕ, (∀ i ∉ s, φ (Finsupp.single i 1) = 0) →
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (s.image fun i => norm_map_2 (p ^ (j + 1)) (even_embedding i)) (eventually_vanishing_lift D η l G φ) := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 hφ.2
  rw [full_functional_equals_truncation h hG hφ hd]
  refine ⟨?_, fun s hs => ?_⟩
  · obtain ⟨H_dominates_image, phi_satisfies_property, on, step_bound_transfer, -⟩ := main_construction_properties_probabilistic_independence_bounds_2 h hG (identity_is_triangular d)
    simpa [kernel_constrained_lift] using (orthogonal_complement_add_preserves_norm H_dominates_image ⟨(properties_triple h hG le_rfl).1, _, submodule_membership_under_bound h hG le_rfl⟩ ⟨phi_satisfies_property, _, on⟩
      (properties_triple h hG inf_le_right).1 (step_bound_transfer (LinearMap.ker φ ⊓ transitive_property_def p d) d inf_le_right le_rfl) 1).2
  · obtain ⟨g, i, t, hi, ht, -, supp, e⟩ := existence_of_giving_element_and_finite_set h hG hφ
    rw [e d hd]
    exact (support_subset_coefficient_relation h hG supp hi).mono (Finset.image_subset_image fun a ha => not_not.1 (mt (hs a) ((ht a).1 ha)))
theorem eventually_vanishes_at_infinity : ∀ᶠ d in atTop, inner_product_form (mf_truncation G d) (eventually_vanishing_lift D η l G φ) = 0 := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  obtain ⟨H_dominates_image, -, -, step_bound_transfer, -⟩ := main_construction_properties_probabilistic_independence_bounds_2 h hG (identity_is_triangular d)
  have par : ∀ term_index_type ≤ transitive_property_def p d, normed_smul_metric_space.sieve_parameter_conditions (diagonal_plus_convolution_lift D η l 1 d) (canonical_lift G d) (choose_good_lift G term_index_type d) := fun term_index_type hB =>
    normed_smul_metric_space.sieve_parameter_conditions.symm ((H_dominates_image.step_decomposition_iff _).1 (step_bound_transfer term_index_type d hB le_rfl))
  have bot := par ⊥ bot_le
  rw [full_functional_equals_truncation h hG hφ fun i hi => hd₀ i (hd.trans hi), kernel_constrained_lift, ← bot_eq_x h hG,
    normed_smul_metric_space.sieve_parameter_conditions.inner_add_le_right ((add2_comm _ _).trans H_dominates_image) (par _ inf_le_right) bot, (pair_formula_and_meet_join h hG bot_le inf_le_right).1]
  rw [normed_smul_metric_space.sieve_parameter_conditions, canonical_lift, (pair_formula_and_meet_join h hG bot_le le_rfl).1] at bot
  rw [bot_inf_eq] at bot ⊢
  linarith
omit hφ in
theorem lapply_functional_decomposition (i : ℕ) : eventually_vanishing_lift D η l G (Finsupp.lapply i) =
    G.up (j + 1) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds i)) ⊞₂ (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).rel_neg_x W) := by
  have val : ∀ a, (Finsupp.lapply i : witt_vector_height_bounds p) (Finsupp.single a 1) ≠ 0 ↔ a = i := fun a => by
    simp [Finsupp.single_apply]
  have tail_span : ∀ a, i + 1 ≤ a → (Finsupp.lapply i : witt_vector_height_bounds p) (Finsupp.single a 1) = 0 := fun a ha =>
    not_not.1 (mt (val a).1 (by omega))
  have hφ : is_nonzero_vanishing_eventually p (Finsupp.lapply i) :=
    ⟨fun e => (val i).2 rfl (by rw [e, LinearMap.zero_apply]), eventually_atTop.2 ⟨i + 1, tail_span⟩⟩
  obtain ⟨g, i', t, hi, ht, self, supp, e⟩ := existence_of_giving_element_and_finite_set h hG hφ
  obtain rfl : i' = i := (val i').1 ((ht i').1 hi)
  obtain rfl : t = {i'} := Finset.ext fun a => by rw [ht, val, Finset.mem_singleton]
  obtain ⟨f₁, f₂⟩ := p_adic_valuation_bound_independent_family_triangular_decomposition h hG supp hi
  rw [full_functional_equals_truncation h hG hφ tail_span, e _ tail_span, p_adic_series_construction, ← associativity_with_span_shift (f₁.atom_in_empty_support (reindex_depends_on _)) (f₂.atom_in_empty_support (reindex_depends_on _)),
    independent_family_singleton, independent_family_singleton, conditional_lift_false_case G (by simp), self, mapped_finset_image, Finset.image_singleton, partition_block.rel_neg_x, mk_pair_via_embedding, map_one,
    one_smul]
  rfl

end entropy_decomposition_determinant.probabilistic_independence_bounds
