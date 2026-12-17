module

public import Proofs.dense_data_automorphic
public import Proofs.equivariant_embedding_endomorphism
import Proofs.index_agreement_congruence

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
open normed_smul_metric_space
variable {p : ℕ} [hp : Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ}

abbrev all : ℕ ↪ ℕ := Function.Embedding.refl ℕ
def multi_poly_index_map (g : eventually_basis_fixing_subgroup p) : equiv_relabeling_as_monodromy_matrix := density_x p all g
theorem perm_commutes_with_map (g : eventually_basis_fixing_subgroup p) (d : finsupp_zmod_p p) : loc_rename (multi_poly_index_map g) (submodule_x p all d) = submodule_x p all (g.1 d) :=
  renaming_hom_commutes_with_eval all hp.out.two_le g d

theorem low_degree_in_span {d : finsupp_zmod_p p} (h : support_bounded_by_range_probabilistic_independence_bounds_2 p i d) : d ∈ Submodule.span (ZMod p) (e p '' Set.Iio i) := by
  have : d ∈ Finsupp.supported (ZMod p) (ZMod p) (Set.Iio i) := fun l hl => Finset.mem_range.1 (h hl)
  rwa [Finsupp.supported_eq_span_single] at this
theorem perm_preserves_bounded_degree {g : eventually_basis_fixing_subgroup p} (hg : eventually_stabilizing_equiv.stabilized_up_to_n (R := ZMod p) g i) {d : finsupp_zmod_p p} (h : support_bounded_by_range_probabilistic_independence_bounds_2 p i d) : support_bounded_by_range_probabilistic_independence_bounds_2 p i (g.1 d) := by
  have : Submodule.span (ZMod p) (e p '' Set.Iio i) ≤
      (Finsupp.supported (ZMod p) (ZMod p) (Finset.range i)).comap g.1.toLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hg.2 l hl)
  exact this (low_degree_in_span h)

structure permutation_agreement_data (i : ℕ) (u u' : ℕ ↪ ℕ) where
  σ : Equiv.Perm ℕ
  fin : ∀ᶠ n in atTop, σ n = n
  eq : ∀ m < i, σ (u m) = u' m
theorem permutation_agreement_data.nonempty_when_card_le_j (i : ℕ) (u u' : ℕ ↪ ℕ) : Nonempty (permutation_agreement_data i u u') := by
  induction i with
  | zero => exact ⟨1, .of_forall fun _ => rfl, by simp⟩
  | succ i ih =>
    obtain ⟨c⟩ := ih
    refine ⟨Equiv.swap (c.σ (u i)) (u' i) * c.σ, (c.fin.and (swap_eventually_identity_probabilistic_independence_bounds_3 (c.σ (u i)) (u' i))).mono fun n hn => ?_,
      fun m hm => ?_⟩
    · rw [Equiv.Perm.mul_apply, hn.1, hn.2]
    · rcases (Nat.lt_succ_iff.1 hm).eq_or_lt with rfl | hm
      · exact Equiv.swap_apply_left _ _
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simpa using hm.ne)
          (by rw [c.eq m hm]; simpa using hm.ne), c.eq m hm]
def permutation_agreement_data.product_gaussian_measure (c : permutation_agreement_data i u u') (p : ℕ) [Fact p.Prime] : eventually_basis_fixing_subgroup p := finsupp_perm_as_gl_element c.σ c.fin
theorem permutation_agreement_data.perm_action_on_basis_scaled_gamma_and_measure_construction (c : permutation_agreement_data i u u') (n : ℕ) : (c.product_gaussian_measure p).1 (e p n) = e p (c.σ n) := perm_action_on_basis_probabilistic_independence_bounds _ _ n
theorem permutation_agreement_data.perm_action_on_mapped_element (c : permutation_agreement_data i u u') {d : finsupp_zmod_p p} (h : support_bounded_by_range_probabilistic_independence_bounds_2 p i d) : (c.product_gaussian_measure p).1 (lmap_domain_finsupp u d) = lmap_domain_finsupp u' d :=
  LinearMap.eqOn_span' (f := (c.product_gaussian_measure p).1.toLinearMap ∘ₗ lmap_domain_finsupp u) (g := lmap_domain_finsupp u')
    (by rintro _ ⟨m, hm, rfl⟩; simp [c.perm_action_on_basis_scaled_gamma_and_measure_construction, c.eq m hm]) (low_degree_in_span h)
theorem vanishing_on_complement {φ : monic_homogeneous_degree_condition p} (h : ∀ l, i ≤ l → φ (e p l) = 0) {n : ℕ} (hn : ∀ m < i, u m ≠ n) :
    comap_domain_linear u φ (e p n) = 0 := by
  by_cases h' : n ∈ Set.range u
  · obtain ⟨m, rfl⟩ := h'
    rw [← embed_shift_commutes, restrict_embed_inverse, h m (not_lt.1 fun hm => hn m hm rfl)]
  · exact coeff_zero_outside_range_of_embedding φ h'
theorem permutation_agreement_data.perm_conjugates_functional (c : permutation_agreement_data i u u') {φ : monic_homogeneous_degree_condition p} (h : ∀ l, i ≤ l → φ (e p l) = 0) :
    finite_support_shift (c.product_gaussian_measure p) (comap_domain_linear u φ) = comap_domain_linear u' φ := linear_map_eq_on_basis_elements fun n => by
  obtain ⟨n, rfl⟩ := c.σ.surjective n
  have : finite_support_shift (c.product_gaussian_measure p) (comap_domain_linear u φ) (e p (c.σ n)) = comap_domain_linear u φ (e p n) := by simp [← c.perm_action_on_basis_scaled_gamma_and_measure_construction]
  rw [this]
  by_cases hn : ∃ m < i, u m = n
  · obtain ⟨m, hm, rfl⟩ := hn
    rw [c.eq m hm, ← embed_shift_commutes, ← embed_shift_commutes, restrict_embed_inverse, restrict_embed_inverse]
  · rw [vanishing_on_complement h (by simpa using hn), vanishing_on_complement h fun m hm e => hn ⟨m, hm, ?_⟩]
    exact c.σ.injective ((c.eq m hm).trans e)

omit hp in
theorem composed_map_injective : Function.Injective (index_shift_fn p) := fun _ _ e => congrArg Prod.snd e
theorem equivalence_on_finset (S : Finset ℕ) (ω ω' : product_finite_type) :
    setoid_ker_on_subset (S.image (index_shift_fn p)) ω ω' ↔ ∀ l ∈ S, single_entry_row p l ω = single_entry_row p l ω' := by
  rw [nonzero_eval_subtype.agrees_on_finset_iff, Finset.forall_mem_image]
  refine forall₂_congr fun l _ => ?_
  have : Setoid.ker (single_entry_row p l) = setoid_ker_on_subset {index_shift_fn p l} := specific_block_is_configuration hp.out.two_le l
  rw [← Setoid.ker_def, this, nonzero_eval_subtype.agrees_on_finset_iff]
  simp
theorem permutation_agreement_data.perm_moves_index_set (c : permutation_agreement_data i u u') (S : Finset ℕ) :
    (setoid_ker_on_subset (S.image (index_shift_fn p))).move (multi_poly_index_map (c.product_gaussian_measure p)).1 = setoid_ker_on_subset ((S.image c.σ).image (index_shift_fn p)) := by
  have coord : ∀ l ω, single_entry_row p l ((multi_poly_index_map (c.product_gaussian_measure p)).1.symm ω) = single_entry_row p (c.σ l) ω := fun l ω => by
    have := congrFun (perm_commutes_with_map (c.product_gaussian_measure p) (e p l)) ω
    rwa [c.perm_action_on_basis_scaled_gamma_and_measure_construction, e, e, eval_single_basis, eval_single_basis] at this
  ext ω ω'
  simp only [nonzero_eval_subtype.move_iff_symm, equivalence_on_finset, Finset.forall_mem_image, coord]
theorem permutation_agreement_data.move_image_compatibility (c : permutation_agreement_data i u u') (S : Finset ℕ) :
    (sqrt_2 (S.image (index_shift_fn p))).move (multi_poly_index_map (c.product_gaussian_measure p)).1 = sqrt_2 ((S.image c.σ).image (index_shift_fn p)) := by
  obtain ⟨n, hn, hS⟩ := ((eventually_stabilizing_equiv.stabilized_up_to_eventually (R := ZMod p) (c.product_gaussian_measure p)).and
    (tendsto_finset_range.eventually_ge_atTop S)).exists
  have multi_poly_index_map : Renaming (multi_poly_index_map (c.product_gaussian_measure p)).1 ((Finset.range n).image (index_shift_fn p)) := renaming_hom_respects_renaming all hp.out.two_le hn
  have keep : (Finset.range n).image c.σ = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun l hl => ?_)
      (Finset.card_image_of_injective _ c.σ.injective).ge
    have := hn.2 l (Finset.mem_range.1 hl)
    rw [← e, c.perm_action_on_basis_scaled_gamma_and_measure_construction] at this
    exact this (by simp [e])
  have split : ∀ S ⊆ Finset.range n, sqrt_2 (S.image (index_shift_fn p)) =
      setoid_ker_on_subset ((Finset.range n \ S).image (index_shift_fn p)) ⊓ sqrt_2 ((Finset.range n).image (index_shift_fn p)) := fun S hS => by
    rw [← closure_of_set_difference, ← Finset.image_sdiff _ _ composed_map_injective, Finset.sdiff_sdiff_eq_self hS]
  rw [split S hS, split _ ((Finset.image_subset_image hS).trans keep.le), tree_node_tree_pullback_submodule.move_inf_distributes_entropy_decomposition_determinant_2, multi_poly_index_map.perm_moves_index_set.2, c.perm_moves_index_set,
    Finset.image_sdiff _ _ c.σ.injective, keep]
theorem permutation_agreement_data.move (c : permutation_agreement_data i u u') : (setoid_ker_on_subset (variable_set_upto_n p u i)).move (multi_poly_index_map (c.product_gaussian_measure p)).1 = setoid_ker_on_subset (variable_set_upto_n p u' i) ∧
    (sqrt_2 (variable_set_upto_n p u i)).move (multi_poly_index_map (c.product_gaussian_measure p)).1 = sqrt_2 (variable_set_upto_n p u' i) := by
  have mapped_sub : ∀ u : ℕ ↪ ℕ, variable_set_upto_n p u i = ((Finset.range i).image u).image (index_shift_fn p) := fun u => by
    rw [Finset.image_image]; rfl
  have : ((Finset.range i).image u).image c.σ = (Finset.range i).image u' := by
    rw [Finset.image_image]
    exact Finset.image_congr fun m hm => c.eq m (Finset.mem_range.1 hm)
  rw [mapped_sub, mapped_sub, ← this]
  exact ⟨c.perm_moves_index_set _, c.move_image_compatibility _⟩
omit hp in
theorem disjoint_supports_for_distinct_embeddings (h : Disjoint (Set.range u) (Set.range u')) : Disjoint (variable_set_upto_n p u i) (variable_set_upto_n p u' i) := by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
  exact Set.disjoint_left.1 h ⟨m, rfl⟩ ⟨m', composed_map_injective e⟩

theorem nonzero_divisor_has_property (ι : ℕ ↪ ℕ) {d : finsupp_zmod_p p} (hd : d ≠ 0) : uniform_random_variable (submodule_x p ι d) :=
  (linear_independent_over_ZMod_p_implies_evaluation ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd)).comp
    (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.funUnique Unit _))
theorem depends_on_embedding_image (ι : ℕ ↪ ℕ) (φ : monic_homogeneous_degree_condition p) : DependsOn (dual_element_construction ι i φ) (variable_set_upto_n p ι i : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ h => funext fun d => eval_depends_on_finite_vars ι d.2.1 h

theorem valuation_truncation_decomposition {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Y : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : Y.is_pull_family I) :
    W.F (.transcendence_degree Y I) = W.F (.F Y) ⊞₂ indexed_module_construction W I := by
  have on := path_x.renaming_preserves_support_admissible_path_inner_product h
  have lift : (path_x.transcendence_degree Y I).lift ((1 : ℝ≥0) : ℝ) I = .F Y := by
    funext t
    simp only [path_x.lift, path_x.complexity_eval, path_x.transcendence_degree, path_x.F, NNReal.coe_one, tsub_le_iff_right, neg_add_cancel, zero_add]
    split_ifs
    · rw [bot_sup_eq]
      refine le_bot_iff.1 fun a b e => funext fun n => ?_
      by_cases hn : n ∈ I
      exacts [nonzero_eval_subtype.agrees_on_finset_iff.1 e.1 n hn, nonzero_eval_subtype.agree_off_iff.1 e.2 n hn]
    · refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
      have of_target : setoid_ker_on_subset I a fun n => if n ∈ I then a n else b n := nonzero_eval_subtype.agrees_on_finset_iff.2 fun n hn => (ite_eq_left hn).symm
      exact (Y ⊓ sqrt_2 I ⊔ setoid_ker_on_subset I).trans' (le_sup_right (a := Y ⊓ sqrt_2 I) of_target) (le_sup_left (b := setoid_ker_on_subset I)
        ⟨Y.trans' (Y.symm' (h of_target)) e, nonzero_eval_subtype.agree_off_iff.2 fun n hn => ite_eq_right hn⟩)
    · exact top_sup_eq _
  have step_bound_transfer := W.add_orthogonality_decomposition on (path_x.is_mono (I := ∅)) (Finset.disjoint_empty_right I)
  rw [path_x.add_zero_right, (W.basis_element_orthogonality I).step_decomposition_iff] at step_bound_transfer
  rw [← lift, W.lift 1 I _ on, one_smul, add2_comm (W.F (.F _))]
  exact (sieve_parameter_conditions.relation_descend (W.basis_element_orthogonality I) step_bound_transfer).symm

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (D : dense_data_structure W)
theorem F_one_eq_X {d : finsupp_zmod_p p} (hd : d ≠ 0) : (D.B all).F 1 d = kernel_quotient_path_construction W (submodule_x p all d) :=
  (D.link all 1 d (measurable_bdd_above_condition.const 1) hd).trans (D.one _ (nonzero_divisor_has_property all hd))
theorem basis_eval_equivariant (g : eventually_basis_fixing_subgroup p) {d : finsupp_zmod_p p} (hd : d ≠ 0) : multi_poly_index_map g • (D.B all).F 1 d = (D.B all).F 1 (g.1 d) := by
  rw [F_one_eq_X D hd, F_one_eq_X D (by simpa using hd), group_action_on _ (nonzero_divisor_has_property all hd).1, perm_commutes_with_map]
theorem higher_basis_eval_equivariant (g : eventually_basis_fixing_subgroup p) {φ : monic_homogeneous_degree_condition p} (hφ : is_nonzero_vanishing_eventually p φ) :
    multi_poly_index_map g • (D.B all).H 1 φ = (D.B all).H 1 (finite_support_shift g φ) := by
  obtain ⟨n, ⟨hg, hg'⟩, h₁, h₂⟩ := (((eventually_stabilizing_equiv.stabilized_up_to_eventually (R := ZMod p) g).and (eventually_stabilizing_equiv.stabilized_up_to_eventually (R := ZMod p) g⁻¹)).and
    ((eventually_forall_ge_atTop.2 hφ.2).and (eventually_forall_ge_atTop.2 (hφ.finite_support_shift g).2))).exists
  have multi_poly_index_map : Renaming (multi_poly_index_map g).1 (variable_set_upto_n p all n) := renaming_hom_respects_renaming all hp.out.two_le hg
  have neg : embedding_homomorphism_construction.multi_poly_index_map g • indexed_module_construction W (variable_set_upto_n p all n) = indexed_module_construction W (variable_set_upto_n p all n) :=
    (partition_block.depends_on_block_move_decomposition (B := ⟨_, _⟩) (B' := .identity_basis _) multi_poly_index_map.perm_moves_index_set.2).trans (one_smul _ _)
  have val : ∀ ω d, loc_rename (embedding_homomorphism_construction.multi_poly_index_map g) (dual_element_construction all n φ) ω d = submodule_x p all (g.1 d) ω := fun ω d =>
    congrFun (perm_commutes_with_map g d) ω
  rw [D.support_truncation all φ n h₁ hφ.1, D.support_truncation all _ n h₂ (hφ.finite_support_shift g).1, smul_add_2, neg, group_action_on _ ⟨_, depends_on_embedding_image all φ⟩]
  refine congrArg (· ⊞₂ _) (invariant_under_mutual_refinement (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun d => ?_)
  · rw [val, val]
    exact congrFun h ⟨g.1 d, perm_preserves_bounded_degree hg d.2.1, by simpa using d.2.2⟩
  · have := congrFun h ⟨g.1.symm d, perm_preserves_bounded_degree hg' d.2.1, d.2.2⟩
    rwa [val, val, LinearEquiv.apply_symm_apply] at this

structure stable_representation_structure (i : ℕ) (y : (ℕ ↪ ℕ) → W.M.F) : Prop where
  ring_component_def : ∃ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_valid_path (variable_set_upto_n p all i) ∧ W.F x = y all
  carry : ∀ u u' (c : permutation_agreement_data i u u'), multi_poly_index_map (c.product_gaussian_measure p) • y u = y u'
theorem stable_representation_structure.stable_representation_exists_preimage {y : (ℕ ↪ ℕ) → W.M.F} (h : stable_representation_structure i y) (u : ℕ ↪ ℕ) :
    ∃ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_valid_path (variable_set_upto_n p u i) ∧ W.F x = y u := by
  obtain ⟨x, on, hx⟩ := h.ring_component_def
  obtain ⟨c⟩ := permutation_agreement_data.nonempty_when_card_le_j i all u
  exact ⟨_, on.move c.move.1 c.move.2, by rw [← group_action_commutes_with_F _ ⟨_, on⟩, hx, h.carry]⟩

theorem stable_representation_eventually {d : finsupp_zmod_p p} (hd : d ≠ 0) : ∀ᶠ i in atTop, stable_representation_structure i fun u => (D.B all).F 1 (lmap_domain_finsupp u d) := by
  filter_upwards [tendsto_finset_range.eventually_ge_atTop d.support] with i hi
  refine ⟨⟨_, path_x.F_preserves_support (depends_on_iff_ker_containment.1 (eval_depends_on_finite_vars all hi)), ?_⟩, fun u u' c => ?_⟩
  · rw [show lmap_domain_finsupp all d = d from Finsupp.mapDomain_id, F_one_eq_X D hd, kernel_quotient_path_construction]
  · rw [basis_eval_equivariant D _ (embedding_preserves_nonzero_shifted_map_pairing_identities_2 hd), c.perm_action_on_mapped_element hi]
theorem stable_representation_eventually_h {φ : monic_homogeneous_degree_condition p} (hφ : is_nonzero_vanishing_eventually p φ) : ∀ᶠ i in atTop, stable_representation_structure i fun u => (D.B all).H 1 (comap_domain_linear u φ) := by
  filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with i hi
  refine ⟨⟨_, path_x.renaming_preserves_support_admissible_path_inner_product (depends_on_iff_ker_containment.1 (depends_on_embedding_image all φ)), ?_⟩, fun u u' c => ?_⟩
  · have : comap_domain_linear all φ = φ := linear_map_eq_on_basis_elements fun n => (congrArg _ (embed_shift_commutes all n).symm).trans (restrict_embed_inverse all φ _)
    rw [this, D.support_truncation all φ i hi hφ.1, valuation_truncation_decomposition (depends_on_iff_ker_containment.1 (depends_on_embedding_image all φ)), kernel_quotient_path_construction]
  · rw [higher_basis_eval_equivariant D _ (hφ.comap_domain_linear u), c.perm_conjugates_functional hi]

end entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
