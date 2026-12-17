module

public import Proofs.gauss_sum_filtration

import Proofs.eval_index_independence

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block (move neg_2)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure (is_preserved_under_move)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_row_operations_rref
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_row_operations_rref (eval_eq_iff_pointwise_eq)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_row_operations_rref
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (union_decomposition renaming_finite_support_renaming)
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

section Frames

omit [Fact p.Prime]

def apply_equiv_x (p j : ℕ) {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) : transfer_structure_congruence p j :=
  let t : localization_at_prime_derivation_existence_localization p j →ₗ[ZMod (p ^ (j + 1))] localization_at_prime_derivation_existence_localization p j :=
    (Finsupp.lapply a).smulRight (single_finsupp_probabilistic_independence_bounds b) + (Finsupp.lapply c).smulRight (single_finsupp_probabilistic_independence_bounds d)
  have tt : ∀ x, t (t x) = 0 := fun x => by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1 + t) (1 - t) (LinearMap.ext fun x => by simp [tt])
      (LinearMap.ext fun x => by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn => by
      simp [t, (max_lt_iff.1 hn).1.ne, (max_lt_iff.1 hn).2.ne]⟩

theorem unipotent_transvection_action {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) (x : localization_at_prime_derivation_existence_localization p j) :
    (apply_equiv_x p j h).1 x = x + (x a • single_finsupp_probabilistic_independence_bounds b + x c • single_finsupp_probabilistic_independence_bounds d) := rfl

def swap_linear_equiv (p j a b : ℕ) : transfer_structure_congruence p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn => by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩

theorem swap_linear_equiv_on_basis (a b l : ℕ) : (swap_linear_equiv p j a b).1 (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds (Equiv.swap a b l) := by
  simp [swap_linear_equiv]

def transvection_even_odd_pair (p j i : ℕ) : transfer_structure_congruence p j :=
  apply_equiv_x p j (a := 2 * i + 2) (b := 0) (c := 2 * i + 3) (d := 1) (by omega)

def transvection_zero_one_pair (p j i : ℕ) : transfer_structure_congruence p j :=
  apply_equiv_x p j (a := 0) (b := 2 * i + 2) (c := 1) (d := 2 * i + 3) (by omega)

def double_swap_composite (p j i : ℕ) : transfer_structure_congruence p j := swap_linear_equiv p j 0 (2 * i + 2) * swap_linear_equiv p j 1 (2 * i + 3)

theorem composition_action_on_element (g h : transfer_structure_congruence p j) (l : ℕ) : apply_group_element_at_index (g * h) l = g.1 (apply_group_element_at_index h l) := rfl

theorem eval_swap_adds_at_two_indices (i : ℕ) : apply_group_element_at_index (transvection_even_odd_pair p j i) (2 * i + 2) = single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds (2 * i + 2) ∧
    apply_group_element_at_index (transvection_even_odd_pair p j i) (2 * i + 3) = single_finsupp_probabilistic_independence_bounds 1 + single_finsupp_probabilistic_independence_bounds (2 * i + 3) ∧
    ∀ l, l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → apply_group_element_at_index (transvection_even_odd_pair p j i) l = single_finsupp_probabilistic_independence_bounds l := by
  have a₁ : 2 + 2 * i ≠ 2 * i + 3 := by omega
  have a₂ : 2 * i + 3 ≠ 2 + 2 * i := by omega
  refine ⟨?_, ?_, fun l h₁ h₂ => ?_⟩ <;>
    simp [apply_group_element_at_index, transvection_even_odd_pair, unipotent_transvection_action, Finsupp.single_apply, a₁, a₂, add_comm]
  rw [if_neg (by omega), if_neg h₂, add_zero]

theorem eval_shift_adds_at_zero_one (i : ℕ) :
    apply_group_element_at_index (transvection_zero_one_pair p j i) 0 = single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds (2 * i + 2) ∧ apply_group_element_at_index (transvection_zero_one_pair p j i) 1 = single_finsupp_probabilistic_independence_bounds 1 + single_finsupp_probabilistic_independence_bounds (2 * i + 3) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → apply_group_element_at_index (transvection_zero_one_pair p j i) l = single_finsupp_probabilistic_independence_bounds l := by
  refine ⟨?_, ?_, fun l h₁ h₂ => ?_⟩ <;> simp [apply_group_element_at_index, transvection_zero_one_pair, unipotent_transvection_action, *]

theorem eval_double_swap_swaps_four_indices (i : ℕ) :
    apply_group_element_at_index (double_swap_composite p j i) 0 = single_finsupp_probabilistic_independence_bounds (2 * i + 2) ∧ apply_group_element_at_index (double_swap_composite p j i) 1 = single_finsupp_probabilistic_independence_bounds (2 * i + 3) ∧
    apply_group_element_at_index (double_swap_composite p j i) (2 * i + 2) = single_finsupp_probabilistic_independence_bounds 0 ∧ apply_group_element_at_index (double_swap_composite p j i) (2 * i + 3) = single_finsupp_probabilistic_independence_bounds 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → apply_group_element_at_index (double_swap_composite p j i) l = single_finsupp_probabilistic_independence_bounds l := by
  refine ⟨?_, ?_, ?_, ?_, fun l h₁ h₂ h₃ h₄ => ?_⟩ <;>
    simp [double_swap_composite, composition_action_on_element, swap_linear_equiv_on_basis, Equiv.swap_apply_def, *]

end Frames

theorem map_commutes_with_apply (g : transfer_structure_congruence p j) (a : localization_at_prime_derivation_existence_localization p j) : loc_action (t_pow_r_eq _ even_embedding g) (lift_to_zmod_p_pow a) = lift_to_zmod_p_pow (g.1 a) :=
  renaming_hom_eval even_embedding (two_le_p_pow_succ_scaled_grid_lattice_3 p j) g a

def mk_pair_element (g : transfer_structure_congruence p j) (a b : ℕ) : partition_block := ⟨t_pow_r_eq _ even_embedding g, pair_index_finset p j a b⟩

private theorem map_preserves_join_of_evals (g : transfer_structure_congruence p j) (a b : ℕ) :
    loc_action (t_pow_r_eq _ even_embedding g) (pair_height_add (modular_function_lifted_from_index p j a) (modular_function_lifted_from_index p j b)) = pair_height_add (lift_to_zmod_p_pow (apply_group_element_at_index g a)) (lift_to_zmod_p_pow (apply_group_element_at_index g b)) := by
  simp only [apply_group_element_at_index, ← map_commutes_with_apply]; rfl

theorem pair_element_is_join_of_evals (g : transfer_structure_congruence p j) {a b : ℕ} (h : a ≠ b) :
    (mk_pair_element g a b).Is (pair_height_add (lift_to_zmod_p_pow (apply_group_element_at_index g a)) (lift_to_zmod_p_pow (apply_group_element_at_index g b))) := by
  simpa [partition_block.move, partition_block.image_finset_under_embedding_dense_module_evaluation, mk_pair_element, map_preserves_join_of_evals] using
    independent_family_measure.is_preserved_under_move (distinct_cosets_dependence_pair (p := p) (j := j) h).is (t_pow_r_eq _ even_embedding g)

theorem pair_element_valuation_decomposes (g : transfer_structure_congruence p j) {a b : ℕ} (h : a ≠ b) :
    (mk_pair_element g a b).neg_2 W = (mk_pair_via_embedding even_embedding g a).neg_2 W ⊞₂ (mk_pair_via_embedding even_embedding g b).neg_2 W := by
  simp only [partition_block.neg_2, mk_pair_element, mk_pair_via_embedding, pair_index_finset]
  rw [union_decomposition (by simpa [encoding_injective_modular_pair_constructions (p := p) (j := j)] using h)]
  exact W.action_preserves_addition_admissible_group_action _ _ _

theorem pair_element_join_is_witness (g : transfer_structure_congruence p j) {a b : ℕ} (h : a ≠ b) :
    proper_analytic_action_data (pair_height_add (lift_to_zmod_p_pow (apply_group_element_at_index g a)) (lift_to_zmod_p_pow (apply_group_element_at_index g b))) :=
  map_preserves_join_of_evals g a b ▸ (distinct_cosets_dependence_pair (p := p) (j := j) h).equiv_extension_preserves_injectivity.loc_action (t_pow_r_eq _ even_embedding g)

theorem pair_element_valuation_equals_target (i : ℕ) : (mk_pair_element (transvection_even_odd_pair p j i) 0 1).neg_2 W = filter_element_from_zmod_pair W j (2 * i + 2) (2 * i + 3) := by
  have left_kernel_of_one_minus_eps := distinct_cosets_dependence_pair (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have hd : Disjoint (pair_index_finset p j 0 1) (pair_index_finset p j (2 * i + 2) (2 * i + 3)) :=
    cosets_disjoint (by omega)
  have hR : Renaming (t_pow_r_eq _ even_embedding (transvection_even_odd_pair p j i)).1
      (pair_index_finset p j 0 1 ∪ pair_index_finset p j (2 * i + 2) (2 * i + 3)) := by
    refine (renaming_finite_support_renaming even_embedding (two_le_p_pow_succ_scaled_grid_lattice_3 p j) (s := {0, 1, 2 * i + 2, 2 * i + 3})
      fun l hl => ?_).mono ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      exact (eval_swap_adds_at_two_indices i).2.2 l (by omega) (by omega)
    · intro n hn
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hn
      obtain ⟨l, hl, rfl⟩ | ⟨l, ⟨k, hk, hl⟩, rfl⟩ := hn
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> simp [pair_index_finset, pair_index_with_even_embedding]
      · simp only [transvection_even_odd_pair, unipotent_transvection_action, Finsupp.mem_support_iff, Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.single_apply, Finset.mem_insert,
          Finset.mem_singleton] at hk hl
        rcases hk with rfl | rfl | rfl | rfl <;> split_ifs at hl <;> simp_all [pair_index_finset, pair_index_with_even_embedding]
  simp only [partition_block.neg_2, mk_pair_element]
  rw [left_kernel_of_one_minus_eps.I_decomposition hd]
  have product_sum_eval : t_pow_r_eq _ even_embedding (transvection_even_odd_pair p j i) • indexed_module_construction W (pair_index_finset p j 0 1 ∪ pair_index_finset p j (2 * i + 2) (2 * i + 3)) =
      indexed_module_construction W (pair_index_finset p j 0 1 ∪ pair_index_finset p j (2 * i + 2) (2 * i + 3)) :=
    (partition_block.congr_block_move_decomposition_3 (B := ⟨_, _⟩) (B' := partition_block.image_finset_under_embedding_dense_module_evaluation _) hR.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2.2).trans (one_smul _ _)
  rw [show ∀ (g : equiv_relabeling_as_monodromy_matrix) (x y : W.M.F), g • (x ⊞₂ y) = g • x ⊞₂ g • y from W.action_preserves_addition_admissible_group_action, product_sum_eval,
    W_equivariance _ left_kernel_of_one_minus_eps.is.unit_avoidance_subset, filter_element_from_zmod_pair, combined_shift_definition]
  congr 2
  rw [map_preserves_join_of_evals, (eval_swap_adds_at_two_indices i).1, (eval_swap_adds_at_two_indices i).2.1]
  funext ω
  exact Prod.ext (by simp [binary_form_additive]) (by simp [binary_form_additive])

theorem pair_element_is_target (i : ℕ) : (mk_pair_element (transvection_even_odd_pair p j i) 0 1).Is (modular_pair_from_lifted_values p j 0 1) := by
  have := pair_element_is_join_of_evals (transvection_even_odd_pair p j i) (a := 0) (b := 1) zero_ne_one
  rwa [(eval_swap_adds_at_two_indices i).2.2 0 (by omega) (by omega), (eval_swap_adds_at_two_indices i).2.2 1 (by omega) (by omega)] at this

theorem eval_eq_iff_pointwise_eq {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (x y : saturation_set) :
    submodule_finite_support_basis q l x = submodule_finite_support_basis q l y ↔ x (trace_JAJA q l) = y (trace_JAJA q l) :=
  matrix_row_operations_rref.eval_eq_iff_pointwise_eq hq

theorem pair_element_equals_construction {g : transfer_structure_congruence p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : apply_group_element_at_index g m = single_finsupp_probabilistic_independence_bounds 0)
    (h₁ : apply_group_element_at_index g m' = single_finsupp_probabilistic_independence_bounds 1) (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → apply_group_element_at_index g l = single_finsupp_probabilistic_independence_bounds l) :
    (mk_pair_element g 0 1).block_to_move_alt = identity_lift_in_equivalence_class (pair_index_finset p j m m') := by
  obtain ⟨d, hd⟩ := (eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g).exists
  set σ := (t_pow_r_eq _ even_embedding g).1.symm
  have h_sigma_eq : ∀ n, (∀ l, pair_index_with_even_embedding p j l ≠ n) → ∀ z, σ z n = z n := fun n hn z =>
    congrFun ((renaming_hom_preserves_renaming even_embedding (two_le_p_pow_succ_scaled_grid_lattice_3 p j) hd).action_preserves_membership.1 z) ⟨n, fun hm => by
      obtain ⟨l, _, e⟩ := Finset.mem_image.1 hm; exact hn l e⟩
  have exists_structure_with_range_property : ∀ {l l'}, apply_group_element_at_index g l = single_finsupp_probabilistic_independence_bounds l' → ∀ x y : saturation_set,
      (σ x (pair_index_with_even_embedding p j l) = σ y (pair_index_with_even_embedding p j l) ↔ x (pair_index_with_even_embedding p j l') = y (pair_index_with_even_embedding p j l')) := fun {l l'} e x y => by
    rw [← eval_eq_iff_pointwise_eq (two_le_p_pow_succ_scaled_grid_lattice_3 p j), ← eval_eq_iff_pointwise_eq (two_le_p_pow_succ_scaled_grid_lattice_3 p j), ← evaluation_formula_modular_pair_constructions, ← evaluation_formula_modular_pair_constructions]
    have t := map_commutes_with_apply g (single_finsupp_probabilistic_independence_bounds l)
    rw [show g.1 (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds l' from e] at t
    rw [modular_function_lifted_from_index, modular_function_lifted_from_index, ← t]; rfl
  have h_not_in_pair_index_finset : ∀ {a b n}, (∀ l, pair_index_with_even_embedding p j l ≠ n) → n ∉ pair_index_finset p j a b := fun hn => by
    simp [pair_index_finset, fun l => (hn l).symm]
  have out : ∀ {a b l}, pair_index_with_even_embedding p j l ∉ pair_index_finset p j a b ↔ l ≠ a ∧ l ≠ b := by simp [pair_index_finset, encoding_injective_modular_pair_constructions]
  ext x y
  constructor <;> intro e <;> funext ⟨n, hn⟩ <;>
    rcases em (∃ l, pair_index_with_even_embedding p j l = n) with ⟨l, rfl⟩ | hl <;>
    try (push_neg at hl; simpa [mk_pair_element, σ, h_sigma_eq n hl] using congrFun e ⟨n, h_not_in_pair_index_finset hl⟩)
  · obtain ⟨la, lb⟩ := out.1 hn
    rcases eq_or_ne l 0 with rfl | p_adic_prime_nonzero
    · exact (exists_structure_with_range_property h₀ x y).1 (congrFun e ⟨_, out.2 (by omega)⟩)
    rcases eq_or_ne l 1 with rfl | l1
    · exact (exists_structure_with_range_property h₁ x y).1 (congrFun e ⟨_, out.2 (by omega)⟩)
    exact (exists_structure_with_range_property (h l p_adic_prime_nonzero l1 la lb) x y).1 (congrFun e ⟨_, out.2 ⟨p_adic_prime_nonzero, l1⟩⟩)
  · obtain ⟨p_adic_prime_nonzero, l1⟩ := out.1 hn
    rcases eq_or_ne l m with rfl | lm
    · exact (exists_structure_with_range_property h₀ x y).2 (congrFun e ⟨_, out.2 (by omega)⟩)
    rcases eq_or_ne l m' with rfl | rho_to_e_map
    · exact (exists_structure_with_range_property h₁ x y).2 (congrFun e ⟨_, out.2 (by omega)⟩)
    exact (exists_structure_with_range_property (h l p_adic_prime_nonzero l1 lm rho_to_e_map) x y).2 (congrFun e ⟨_, out.2 ⟨lm, rho_to_e_map⟩⟩)

omit [Fact p.Prime] in
theorem eventually_disjoint_from_finite_set (I : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ m, ∀ i ≥ m, Disjoint (pair_index_finset p j (2 * i + 2) (2 * i + 3)) I := by
  have hE : ∀ l, even_embedding l = 2 * l := fun _ => rfl
  refine ⟨I.sup Prod.snd + 1, fun i hi => Finset.disjoint_left.2 fun n hn hI => ?_⟩
  have h₁ : n.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hI
  simp only [pair_index_finset, Finset.mem_union, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl <;> simp only [pair_index_with_even_embedding, trace_JAJA, hE] at h₁ <;> omega

theorem single_neg_theta_equals_scalar_valuation (g : transfer_structure_congruence p j) (a : ℕ) (θ : ℝ≥0) :
    mf_from_embedding_finsupp W even_embedding g (Finsupp.single a (-(θ : ℝ))) = θ • (mk_pair_via_embedding even_embedding g a).neg_2 W := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp [mf_from_embedding_finsupp, span_of_finset_pairwise]
  · rw [mf_from_embedding_finsupp, Finsupp.support_single_ne_zero _ (by simpa using hθ)]
    simp [span_of_finset_pairwise, tag_of, Real.toNNReal_eq_zero.2 (by simp : -(θ : ℝ) ≤ 0)]

def sum_single_finsupp (s : Finset ℕ) (ϱ : ℝ≥0) : ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)

theorem finset_indicator_eq_ite (s : Finset ℕ) (ϱ : ℝ≥0) (i : ℕ) :
    sum_single_finsupp s ϱ i = if i ∈ s then (ϱ : ℝ) else 0 := by
  simp [sum_single_finsupp, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem finset_pair_indicator_decomposition {a b : ℕ} (h : a ≠ b) (ϱ : ℝ≥0) :
    sum_single_finsupp {a, b} ϱ = Finsupp.single a (ϱ : ℝ) + Finsupp.single b (ϱ : ℝ) := by
  simp [sum_single_finsupp, Finset.sum_pair h]

abbrev multiplicative_submultiplicative (g : transfer_structure_congruence p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (apply_group_element_at_index g '' s)

omit [Fact p.Prime] in
theorem span_pair_independent_of_indices {g g' : transfer_structure_congruence p j} {a b a' b' : ℕ} (h : apply_group_element_at_index g a = apply_group_element_at_index g' a') (h' : apply_group_element_at_index g b = apply_group_element_at_index g' b') :
    multiplicative_submultiplicative g {a, b} = multiplicative_submultiplicative g' {a', b'} := by
  simp [multiplicative_submultiplicative, Set.image_insert_eq, h, h']

omit [Fact p.Prime] in
theorem generator_in_span_modular_pair_constructions (g : transfer_structure_congruence p j) {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : apply_group_element_at_index g l ∈ multiplicative_submultiplicative g s :=
  Submodule.subset_span ⟨l, h, rfl⟩

omit [Fact p.Prime] in
theorem span_mutual_containment_equality {g g' : transfer_structure_congruence p j} {s s' : Finset ℕ} (h : ∀ l ∈ s, apply_group_element_at_index g l ∈ multiplicative_submultiplicative g' s')
    (h' : ∀ l ∈ s', apply_group_element_at_index g' l ∈ multiplicative_submultiplicative g s) : multiplicative_submultiplicative g s = multiplicative_submultiplicative g' s' :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h l hl)
    (Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h' l hl)

def closure_weighted_set (G : divisibility_structure W j) (g : transfer_structure_congruence p j) (s : Finset ℕ) (ϱ : ℝ≥0) : Set W.M.F :=
  closure {x | eventually_approximation_probabilistic_independence_bounds G g (sum_single_finsupp s ϱ) x}

theorem closure_weighted_set.closure_subset_2 {G : divisibility_structure W j} {g : transfer_structure_congruence p j} {s : Finset ℕ} {ϱ : ℝ≥0} {x : W.M.F}
    (h : x ∈ closure_weighted_set G g s ϱ) : x ∈ closure_approximable_set G g :=
  closure_mono (fun y (hy : eventually_approximation_probabilistic_independence_bounds G g (sum_single_finsupp s ϱ) y) => (⟨sum_single_finsupp s ϱ, hy⟩ : ∃ β, eventually_approximation_probabilistic_independence_bounds G g β y)) h

theorem relation_implies_membership_modular_pair_constructions {G : divisibility_structure W j} {g : transfer_structure_congruence p j} {β : ℕ →₀ ℝ} {x : W.M.F} (h : eventually_approximation_probabilistic_independence_bounds G g β x) :
    x ∈ closure_approximable_set G g :=
  subset_closure ⟨_, h⟩

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : divisibility_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {g g' : transfer_structure_congruence p j} {s s' : Finset ℕ} {ϱ : ℝ≥0} {x y : W.M.F}

include h hG

theorem relation_transfer_across_spans (e : multiplicative_submultiplicative g s = multiplicative_submultiplicative g' s') (hx : eventually_approximation_probabilistic_independence_bounds G g (sum_single_finsupp s ϱ) x) : eventually_approximation_probabilistic_independence_bounds G g' (sum_single_finsupp s' ϱ) x :=
  hx.congr h hG (lift_eq_of_span_eq h hG g g' s s' e ϱ _ _ (finset_indicator_eq_ite s ϱ) (finset_indicator_eq_ite s' ϱ))

theorem closure_weighted_set.closure_transfer_across_spans (e : multiplicative_submultiplicative g s = multiplicative_submultiplicative g' s') (hx : x ∈ closure_weighted_set G g s ϱ) : x ∈ closure_weighted_set G g' s' ϱ :=
  closure_mono (fun _ hy => relation_transfer_across_spans h hG e hy) hx

theorem closure_weighted_set.move (hx : x ∈ closure_weighted_set G g s ϱ) (g' : transfer_structure_congruence p j) : t_pow_r_eq _ even_embedding g' • x ∈ closure_weighted_set G (g' * g) s ϱ :=
  map_mem_closure (isometry_smul W.M.F (t_pow_r_eq _ even_embedding g')).continuous hx fun y hy =>
    hy.move h hG g'

theorem closure_weighted_set.box (hd : Disjoint s s') (hx : x ∈ closure_weighted_set G g s ϱ) (hy : y ∈ closure_weighted_set G g s' ϱ) :
    x ⊞₂ y ∈ closure_weighted_set G g (s ∪ s') ϱ := by
  rw [closure_weighted_set, show sum_single_finsupp (s ∪ s') ϱ = sum_single_finsupp s ϱ + sum_single_finsupp s' ϱ by simp [sum_single_finsupp, Finset.sum_union hd]]
  exact map_mem_closure₂ op_continuous hx hy fun a ha b hb => ha.box h hG hb

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
