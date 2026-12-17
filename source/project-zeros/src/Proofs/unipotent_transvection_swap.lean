module

public import Proofs.digit_expansion_filter

import Proofs.eval_index_independence

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

section Frames

omit [Fact p.Prime]

def rel_update (p j : ℕ) {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) : transfer_structure_congruence p j :=
  let t : finsupp_zmod_p_pow p j →ₗ[ZMod (p ^ (j + 1))] finsupp_zmod_p_pow p j :=
    (Finsupp.lapply a).smulRight (single_finsupp_probabilistic_independence_bounds b) + (Finsupp.lapply c).smulRight (single_finsupp_probabilistic_independence_bounds d)
  have tt : ∀ x, t (t x) = 0 := fun x => by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1 + t) (1 - t) (LinearMap.ext fun x => by simp [tt])
      (LinearMap.ext fun x => by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn => by
      simp [t, (max_lt_iff.1 hn).1.ne, (max_lt_iff.1 hn).2.ne]⟩

theorem unipotent_transvection_action {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) (x : finsupp_zmod_p_pow p j) :
    (rel_update p j h).1 x = x + (x a • single_finsupp_probabilistic_independence_bounds b + x c • single_finsupp_probabilistic_independence_bounds d) := rfl

def restructure_env (p j a b : ℕ) : transfer_structure_congruence p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn => by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩

theorem swap_linear_equiv_on_basis (a b l : ℕ) : (restructure_env p j a b).1 (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds (Equiv.swap a b l) := by
  simp [restructure_env]

def transvection_even_odd_pair (p j i : ℕ) : transfer_structure_congruence p j :=
  rel_update p j (a := 2 * i + 2) (b := 0) (c := 2 * i + 3) (d := 1) (by omega)

def transvection_zero_one_pair (p j i : ℕ) : transfer_structure_congruence p j :=
  rel_update p j (a := 0) (b := 2 * i + 2) (c := 1) (d := 2 * i + 3) (by omega)

def double_swap_composite (p j i : ℕ) : transfer_structure_congruence p j := restructure_env p j 0 (2 * i + 2) * restructure_env p j 1 (2 * i + 3)

theorem composition_action_on_element (g h : transfer_structure_congruence p j) (l : ℕ) : no_bad_pair_up_to_r (g * h) l = g.1 (no_bad_pair_up_to_r h l) := rfl

theorem eval_swap_adds_at_two_indices (i : ℕ) : no_bad_pair_up_to_r (transvection_even_odd_pair p j i) (2 * i + 2) = single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds (2 * i + 2) ∧
    no_bad_pair_up_to_r (transvection_even_odd_pair p j i) (2 * i + 3) = single_finsupp_probabilistic_independence_bounds 1 + single_finsupp_probabilistic_independence_bounds (2 * i + 3) ∧
    ∀ l, l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → no_bad_pair_up_to_r (transvection_even_odd_pair p j i) l = single_finsupp_probabilistic_independence_bounds l := by
  have a₁ : 2 + 2 * i ≠ 2 * i + 3 := by omega
  have a₂ : 2 * i + 3 ≠ 2 + 2 * i := by omega
  refine ⟨?_, ?_, fun l h₁ h₂ => ?_⟩ <;>
    simp [no_bad_pair_up_to_r, transvection_even_odd_pair, unipotent_transvection_action, Finsupp.single_apply, a₁, a₂, add_comm]
  rw [if_neg (by omega), if_neg h₂, add_zero]

theorem eval_shift_adds_at_zero_one (i : ℕ) :
    no_bad_pair_up_to_r (transvection_zero_one_pair p j i) 0 = single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds (2 * i + 2) ∧ no_bad_pair_up_to_r (transvection_zero_one_pair p j i) 1 = single_finsupp_probabilistic_independence_bounds 1 + single_finsupp_probabilistic_independence_bounds (2 * i + 3) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → no_bad_pair_up_to_r (transvection_zero_one_pair p j i) l = single_finsupp_probabilistic_independence_bounds l := by
  refine ⟨?_, ?_, fun l h₁ h₂ => ?_⟩ <;> simp [no_bad_pair_up_to_r, transvection_zero_one_pair, unipotent_transvection_action, *]

theorem eval_double_swap_swaps_four_indices (i : ℕ) :
    no_bad_pair_up_to_r (double_swap_composite p j i) 0 = single_finsupp_probabilistic_independence_bounds (2 * i + 2) ∧ no_bad_pair_up_to_r (double_swap_composite p j i) 1 = single_finsupp_probabilistic_independence_bounds (2 * i + 3) ∧
    no_bad_pair_up_to_r (double_swap_composite p j i) (2 * i + 2) = single_finsupp_probabilistic_independence_bounds 0 ∧ no_bad_pair_up_to_r (double_swap_composite p j i) (2 * i + 3) = single_finsupp_probabilistic_independence_bounds 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → no_bad_pair_up_to_r (double_swap_composite p j i) l = single_finsupp_probabilistic_independence_bounds l := by
  refine ⟨?_, ?_, ?_, ?_, fun l h₁ h₂ h₃ h₄ => ?_⟩ <;>
    simp [double_swap_composite, composition_action_on_element, swap_linear_equiv_on_basis, Equiv.swap_apply_def, *]

end Frames

theorem map_commutes_with_apply (g : transfer_structure_congruence p j) (a : finsupp_zmod_p_pow p j) : loc_action (density_x _ even_embedding g) (lift_to_zmod_p_pow a) = lift_to_zmod_p_pow (g.1 a) :=
  renaming_hom_eval even_embedding (zmod_card_ge_two p j) g a

def mk_pair_element (g : transfer_structure_congruence p j) (a b : ℕ) : partition_block := ⟨density_x _ even_embedding g, pair_index_finset p j a b⟩

private theorem map_preserves_join_of_evals (g : transfer_structure_congruence p j) (a b : ℕ) :
    loc_action (density_x _ even_embedding g) (shifted_pair (modular_function_lifted_from_index p j a) (modular_function_lifted_from_index p j b)) = shifted_pair (lift_to_zmod_p_pow (no_bad_pair_up_to_r g a)) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g b)) := by
  simp only [no_bad_pair_up_to_r, ← map_commutes_with_apply]; rfl

theorem pair_element_is_join_of_evals (g : transfer_structure_congruence p j) {a b : ℕ} (h : a ≠ b) :
    (mk_pair_element g a b).Is (shifted_pair (lift_to_zmod_p_pow (no_bad_pair_up_to_r g a)) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g b))) := by
  simpa [partition_block.move, partition_block.identity_basis, mk_pair_element, map_preserves_join_of_evals] using
    independent_family_measure.is_preserved_under_move (distinct_cosets_dependence_pair (p := p) (j := j) h).is (density_x _ even_embedding g)

theorem pair_element_valuation_decomposes (g : transfer_structure_congruence p j) {a b : ℕ} (h : a ≠ b) :
    (mk_pair_element g a b).tag_negate W = (mk_pair_via_embedding even_embedding g a).tag_negate W ⊞₂ (mk_pair_via_embedding even_embedding g b).tag_negate W := by
  simp only [partition_block.tag_negate, mk_pair_element, mk_pair_via_embedding, pair_index_finset]
  rw [union_decomposition (by simpa [encoding_injective_modular_pair_constructions (p := p) (j := j)] using h)]
  exact W.action_preserves_addition_admissible_group_action _ _ _

theorem partition_preserves_property (g : transfer_structure_congruence p j) {a b : ℕ} (h : a ≠ b) :
    uniform_random_variable (shifted_pair (lift_to_zmod_p_pow (no_bad_pair_up_to_r g a)) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g b))) :=
  map_preserves_join_of_evals g a b ▸ (distinct_cosets_dependence_pair (p := p) (j := j) h).unit_interval_measure.loc_action (density_x _ even_embedding g)

theorem pair_element_valuation_equals_target (i : ℕ) : (mk_pair_element (transvection_even_odd_pair p j i) 0 1).tag_negate W = filter_element_from_zmod_pair W j (2 * i + 2) (2 * i + 3) := by
  have left_kernel_of_one_minus_eps := distinct_cosets_dependence_pair (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have hd : Disjoint (pair_index_finset p j 0 1) (pair_index_finset p j (2 * i + 2) (2 * i + 3)) :=
    cosets_disjoint (by omega)
  have hR : Renaming (density_x _ even_embedding (transvection_even_odd_pair p j i)).1
      (pair_index_finset p j 0 1 ∪ pair_index_finset p j (2 * i + 2) (2 * i + 3)) := by
    refine (renaming_finite_support_renaming even_embedding (zmod_card_ge_two p j) (s := {0, 1, 2 * i + 2, 2 * i + 3})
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
  simp only [partition_block.tag_negate, mk_pair_element]
  rw [left_kernel_of_one_minus_eps.I_decomposition hd]
  have approx_construction : density_x _ even_embedding (transvection_even_odd_pair p j i) • indexed_module_construction W (pair_index_finset p j 0 1 ∪ pair_index_finset p j (2 * i + 2) (2 * i + 3)) =
      indexed_module_construction W (pair_index_finset p j 0 1 ∪ pair_index_finset p j (2 * i + 2) (2 * i + 3)) :=
    (partition_block.congr_block_move_decomposition_3 (B := ⟨_, _⟩) (B' := partition_block.identity_basis _) hR.renaming_fixes_support_sets.2).trans (one_smul _ _)
  rw [show ∀ (g : equiv_relabeling_as_monodromy_matrix) (x y : W.M.F), g • (x ⊞₂ y) = g • x ⊞₂ g • y from W.action_preserves_addition_admissible_group_action, approx_construction,
    W_equivariance _ left_kernel_of_one_minus_eps.is.depends_on, filter_element_from_zmod_pair, combined_shift_definition]
  congr 2
  rw [map_preserves_join_of_evals, (eval_swap_adds_at_two_indices i).1, (eval_swap_adds_at_two_indices i).2.1]
  funext ω
  exact Prod.ext (by simp [binary_form_additive]) (by simp [binary_form_additive])

theorem pair_element_is_target (i : ℕ) : (mk_pair_element (transvection_even_odd_pair p j i) 0 1).Is (case_q_with_r_or_x p j 0 1) := by
  have := pair_element_is_join_of_evals (transvection_even_odd_pair p j i) (a := 0) (b := 1) zero_ne_one
  rwa [(eval_swap_adds_at_two_indices i).2.2 0 (by omega) (by omega), (eval_swap_adds_at_two_indices i).2.2 1 (by omega) (by omega)] at this

theorem eval_eq_iff_pointwise_eq {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (x y : product_finite_type) :
    crt_push_filter q l x = crt_push_filter q l y ↔ x (index_split q l) = y (index_split q l) :=
  matrix_row_operations_rref.eval_eq_iff_pointwise_eq hq

theorem pair_element_equals_construction {g : transfer_structure_congruence p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : no_bad_pair_up_to_r g m = single_finsupp_probabilistic_independence_bounds 0)
    (h₁ : no_bad_pair_up_to_r g m' = single_finsupp_probabilistic_independence_bounds 1) (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → no_bad_pair_up_to_r g l = single_finsupp_probabilistic_independence_bounds l) :
    (mk_pair_element g 0 1).block_to_move_alt = sqrt_2 (pair_index_finset p j m m') := by
  obtain ⟨d, hd⟩ := (eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g).exists
  set σ := (density_x _ even_embedding g).1.symm
  have h_sigma_eq : ∀ n, (∀ l, pair_index_with_even_embedding p j l ≠ n) → ∀ z, σ z n = z n := fun n hn z =>
    congrFun ((renaming_hom_preserves_renaming even_embedding (zmod_card_ge_two p j) hd).renaming_inv.1 z) ⟨n, fun hm => by
      obtain ⟨l, _, e⟩ := Finset.mem_image.1 hm; exact hn l e⟩
  have quotient_shifted_product : ∀ {l l'}, no_bad_pair_up_to_r g l = single_finsupp_probabilistic_independence_bounds l' → ∀ x y : product_finite_type,
      (σ x (pair_index_with_even_embedding p j l) = σ y (pair_index_with_even_embedding p j l) ↔ x (pair_index_with_even_embedding p j l') = y (pair_index_with_even_embedding p j l')) := fun {l l'} e x y => by
    rw [← eval_eq_iff_pointwise_eq (zmod_card_ge_two p j), ← eval_eq_iff_pointwise_eq (zmod_card_ge_two p j), ← evaluation_formula_modular_pair_constructions, ← evaluation_formula_modular_pair_constructions]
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
    rcases eq_or_ne l 0 with rfl | relative_measure_of_cell_submodule
    · exact (quotient_shifted_product h₀ x y).1 (congrFun e ⟨_, out.2 (by omega)⟩)
    rcases eq_or_ne l 1 with rfl | l1
    · exact (quotient_shifted_product h₁ x y).1 (congrFun e ⟨_, out.2 (by omega)⟩)
    exact (quotient_shifted_product (h l relative_measure_of_cell_submodule l1 la lb) x y).1 (congrFun e ⟨_, out.2 ⟨relative_measure_of_cell_submodule, l1⟩⟩)
  · obtain ⟨relative_measure_of_cell_submodule, l1⟩ := out.1 hn
    rcases eq_or_ne l m with rfl | lm
    · exact (quotient_shifted_product h₀ x y).2 (congrFun e ⟨_, out.2 (by omega)⟩)
    rcases eq_or_ne l m' with rfl | rho_to_e_map
    · exact (quotient_shifted_product h₁ x y).2 (congrFun e ⟨_, out.2 (by omega)⟩)
    exact (quotient_shifted_product (h l relative_measure_of_cell_submodule l1 lm rho_to_e_map) x y).2 (congrFun e ⟨_, out.2 ⟨lm, rho_to_e_map⟩⟩)

omit [Fact p.Prime] in
theorem exists_new_index_pair (I : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ m, ∀ i ≥ m, Disjoint (pair_index_finset p j (2 * i + 2) (2 * i + 3)) I := by
  have hE : ∀ l, even_embedding l = 2 * l := fun _ => rfl
  refine ⟨I.sup Prod.snd + 1, fun i hi => Finset.disjoint_left.2 fun n hn hI => ?_⟩
  have h₁ : n.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hI
  simp only [pair_index_finset, Finset.mem_union, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl <;> simp only [pair_index_with_even_embedding, index_split, hE] at h₁ <;> omega

theorem cocycle_negation_conjugation (g : transfer_structure_congruence p j) (a : ℕ) (θ : ℝ≥0) :
    V_sum W even_embedding g (Finsupp.single a (-(θ : ℝ))) = θ • (mk_pair_via_embedding even_embedding g a).tag_negate W := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp [V_sum, span_of_finset_pairwise]
  · rw [V_sum, Finsupp.support_single_ne_zero _ (by simpa using hθ)]
    simp [span_of_finset_pairwise, tag_of, Real.toNNReal_eq_zero.2 (by simp : -(θ : ℝ) ≤ 0)]

def sum_single_finsupp (s : Finset ℕ) (ϱ : ℝ≥0) : ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)

theorem finset_indicator_eq_ite (s : Finset ℕ) (ϱ : ℝ≥0) (i : ℕ) :
    sum_single_finsupp s ϱ i = if i ∈ s then (ϱ : ℝ) else 0 := by
  simp [sum_single_finsupp, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem finset_pair_indicator_decomposition {a b : ℕ} (h : a ≠ b) (ϱ : ℝ≥0) :
    sum_single_finsupp {a, b} ϱ = Finsupp.single a (ϱ : ℝ) + Finsupp.single b (ϱ : ℝ) := by
  simp [sum_single_finsupp, Finset.sum_pair h]

abbrev multiplicative_submultiplicative (g : transfer_structure_congruence p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (no_bad_pair_up_to_r g '' s)

omit [Fact p.Prime] in
theorem span_pair_independent_of_indices {g g' : transfer_structure_congruence p j} {a b a' b' : ℕ} (h : no_bad_pair_up_to_r g a = no_bad_pair_up_to_r g' a') (h' : no_bad_pair_up_to_r g b = no_bad_pair_up_to_r g' b') :
    multiplicative_submultiplicative g {a, b} = multiplicative_submultiplicative g' {a', b'} := by
  simp [multiplicative_submultiplicative, Set.image_insert_eq, h, h']

omit [Fact p.Prime] in
theorem mem_supported_iff_support_subset (g : transfer_structure_congruence p j) {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : no_bad_pair_up_to_r g l ∈ multiplicative_submultiplicative g s :=
  Submodule.subset_span ⟨l, h, rfl⟩

omit [Fact p.Prime] in
theorem span_mutual_containment_equality {g g' : transfer_structure_congruence p j} {s s' : Finset ℕ} (h : ∀ l ∈ s, no_bad_pair_up_to_r g l ∈ multiplicative_submultiplicative g' s')
    (h' : ∀ l ∈ s', no_bad_pair_up_to_r g' l ∈ multiplicative_submultiplicative g s) : multiplicative_submultiplicative g s = multiplicative_submultiplicative g' s' :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h l hl)
    (Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h' l hl)

def closure_weighted_set (G : modular_function_space W j) (g : transfer_structure_congruence p j) (s : Finset ℕ) (ϱ : ℝ≥0) : Set W.M.F :=
  closure {x | eventually_approximation_probabilistic_independence_bounds G g (sum_single_finsupp s ϱ) x}

theorem closure_weighted_set.closure_subset_2 {G : modular_function_space W j} {g : transfer_structure_congruence p j} {s : Finset ℕ} {ϱ : ℝ≥0} {x : W.M.F}
    (h : x ∈ closure_weighted_set G g s ϱ) : x ∈ closure_approximable_set G g :=
  closure_mono (fun y (hy : eventually_approximation_probabilistic_independence_bounds G g (sum_single_finsupp s ϱ) y) => (⟨sum_single_finsupp s ϱ, hy⟩ : ∃ β, eventually_approximation_probabilistic_independence_bounds G g β y)) h

theorem relation_implies_membership_modular_pair_constructions {G : modular_function_space W j} {g : transfer_structure_congruence p j} {β : ℕ →₀ ℝ} {x : W.M.F} (h : eventually_approximation_probabilistic_independence_bounds G g β x) :
    x ∈ closure_approximable_set G g :=
  subset_closure ⟨_, h⟩

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : modular_function_space W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {g g' : transfer_structure_congruence p j} {s s' : Finset ℕ} {ϱ : ℝ≥0} {x y : W.M.F}

include h hG

theorem relation_transfer_across_spans (e : multiplicative_submultiplicative g s = multiplicative_submultiplicative g' s') (hx : eventually_approximation_probabilistic_independence_bounds G g (sum_single_finsupp s ϱ) x) : eventually_approximation_probabilistic_independence_bounds G g' (sum_single_finsupp s' ϱ) x :=
  hx.congr h hG (lift_eq_of_span_eq h hG g g' s s' e ϱ _ _ (finset_indicator_eq_ite s ϱ) (finset_indicator_eq_ite s' ϱ))

theorem closure_weighted_set.q0_pow_2b_minus_1 (e : multiplicative_submultiplicative g s = multiplicative_submultiplicative g' s') (hx : x ∈ closure_weighted_set G g s ϱ) : x ∈ closure_weighted_set G g' s' ϱ :=
  closure_mono (fun _ hy => relation_transfer_across_spans h hG e hy) hx

theorem closure_weighted_set.move (hx : x ∈ closure_weighted_set G g s ϱ) (g' : transfer_structure_congruence p j) : density_x _ even_embedding g' • x ∈ closure_weighted_set G (g' * g) s ϱ :=
  map_mem_closure (isometry_smul W.M.F (density_x _ even_embedding g')).continuous hx fun y hy =>
    hy.move h hG g'

theorem closure_weighted_set.box (hd : Disjoint s s') (hx : x ∈ closure_weighted_set G g s ϱ) (hy : y ∈ closure_weighted_set G g s' ϱ) :
    x ⊞₂ y ∈ closure_weighted_set G g (s ∪ s') ϱ := by
  rw [closure_weighted_set, show sum_single_finsupp (s ∪ s') ϱ = sum_single_finsupp s ϱ + sum_single_finsupp s' ϱ by simp [sum_single_finsupp, Finset.sum_union hd]]
  exact map_mem_closure₂ op_continuous hx hy fun a ha b hb => ha.box h hG hb

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
