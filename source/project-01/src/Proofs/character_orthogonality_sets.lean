module

public import Proofs.zmod_p_pow_embeddings
import Proofs.index_agreement_congruence

@[expose] public section

open Filter
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
variable {q : ℕ} {Γ Δ : Type}

theorem rename_mul (g g' : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : loc_rename (g * g') Z = loc_rename g (loc_rename g' Z) := rfl

theorem injective_matrix_row_operations_rref {a b : ℕ} : valuation_subring_not_mem_iff q a = valuation_subring_not_mem_iff q b ↔ a = b := ⟨fun e => congrArg Prod.snd e, fun e => e ▸ rfl⟩
theorem ne_character_orthogonality_independence_2 (a b : ℕ) : even_embedding a ≠ odd_embedding b := by
  change 2 * a ≠ 2 * b + 1
  omega

theorem range_membership_iff_lt {ι : ℕ ↪ ℕ} {d : ℕ} {n : pair_index_type_entropy_decomposition_determinant} : n ∈ variable_set_upto_n q ι d ↔ ∃ l < d, valuation_subring_not_mem_iff q (ι l) = n := by
  simp [variable_set_upto_n]
theorem not_in (d l : ℕ) : valuation_subring_not_mem_iff q (odd_embedding l) ∉ variable_set_upto_n q even_embedding d := fun h =>
  let ⟨m, _, e⟩ := range_membership_iff_lt.1 h
  ne_character_orthogonality_independence_2 m l (injective_matrix_row_operations_rref.1 e)
theorem disjoint_supports_for_distinct_embeddings {ι : ℕ ↪ ℕ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : ∀ l, valuation_subring_not_mem_iff q (ι l) ∉ I) (d : ℕ) : Disjoint I (variable_set_upto_n q ι d) :=
  Finset.disjoint_right.2 fun _ hn => let ⟨l, _, e⟩ := range_membership_iff_lt.1 hn; e ▸ h l
theorem disjoint_character_orthogonality_independence_3 (d d' : ℕ) : Disjoint (variable_set_upto_n q even_embedding d) (variable_set_upto_n q odd_embedding d') := disjoint_supports_for_distinct_embeddings (not_in d) d'

theorem ghost_depends_on_ghost {I : Finset pair_index_type_entropy_decomposition_determinant} {l : ℕ} (h : valuation_subring_not_mem_iff q l ∈ I) : DependsOn (coeff_in_W_of_sum_mem q l) (I : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ e => by rw [coeff_in_W_of_sum_mem, coeff_in_W_of_sum_mem, e _ h]

theorem renaming_unique_on_index_set_character_orthogonality_independence_2 (hq : 2 ≤ q) {g g' : equiv_relabeling_as_monodromy_matrix} {I : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g.1 I) (hg' : Renaming g'.1 I)
    (h : ∀ n ∈ I, ∃ l, valuation_subring_not_mem_iff q l = n ∧ loc_rename g (coeff_in_W_of_sum_mem q l) = loc_rename g' (coeff_in_W_of_sum_mem q l)) : g = g' := by
  refine inv_injective (Subtype.ext (Equiv.ext fun ω => funext fun n => ?_))
  by_cases hn : n ∈ I
  · obtain ⟨l, rfl, e⟩ := h n hn
    have equiv_centers : Setoid.ker (coeff_in_W_of_sum_mem q l) (g.1.symm ω) (g'.1.symm ω) := congrFun e ω
    rw [specific_block_is_configuration hq l] at equiv_centers
    exact theta_non_degenerate.agrees_on_finset_iff.1 equiv_centers _ (Finset.mem_singleton_self _)
  · exact (theta_non_degenerate.agree_off_iff.1 (hg.inv_2.1 ω) n hn).trans (theta_non_degenerate.agree_off_iff.1 (hg'.inv_2.1 ω) n hn).symm

theorem renaming_linear_combination_on_finsupp {ι : ℕ ↪ ℕ} {g : equiv_relabeling_as_monodromy_matrix} {a : ℕ →₀ ZMod q} {f : ℕ → product_finite_type → ZMod q}
    (h : ∀ l ∈ a.support, loc_rename g (coeff_in_W_of_sum_mem q (ι l)) = f l) :
    loc_rename g (eval_2 q ι a) = fun ω => a.sum fun l c => c * f l ω :=
  funext fun ω => Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h l hl) ω)

theorem measurable_swap_pair [Fintype Γ] [Fintype Δ] {A : product_finite_type → Γ} {B : product_finite_type → Δ} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 A B)) : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 B A) :=
  let ⟨hA, hB, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hB, hA, hi.symm⟩
theorem independence_add_left [Fintype Γ] [AddCommGroup Γ] {A B : product_finite_type → Γ} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 A B)) :
    proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (fun ω => A ω + B ω) B) :=
  let ⟨hA, hB, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  let ⟨hA', hi'⟩ := hi.shear_map hA Equiv.addRight
  indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hA', hB, hi'⟩
theorem sigma_finite_independence_unique [Fintype Γ] {A B : product_finite_type → Γ} (hA : proper_analytic_action_data A) (hB : proper_analytic_action_data B) : vector_disagreement_negligible A B :=
  fun c => (hA.2 c).trans (hB.2 c).symm

def both (q : ℕ) (s : Finset ℕ) : Finset pair_index_type_entropy_decomposition_determinant := (s.image fun l => valuation_subring_not_mem_iff q (even_embedding l)) ∪ s.image fun l => valuation_subring_not_mem_iff q (odd_embedding l)
theorem both_mem_iff {s : Finset ℕ} {n : pair_index_type_entropy_decomposition_determinant} : n ∈ both q s ↔ ∃ l ∈ s, valuation_subring_not_mem_iff q (even_embedding l) = n ∨ valuation_subring_not_mem_iff q (odd_embedding l) = n := by
  simp only [both, Finset.mem_union, Finset.mem_image, and_or_left, exists_or]
theorem renaming_fixes_outside_index {g : equiv_relabeling_as_monodromy_matrix} {I : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g.1 I) {l : ℕ} (h : valuation_subring_not_mem_iff q l ∉ I) :
    loc_rename g (coeff_in_W_of_sum_mem q l) = coeff_in_W_of_sum_mem q l :=
  Renaming.renaming_fixes_disjoint hg (Finset.disjoint_singleton_right.2 h) (ghost_depends_on_ghost (Finset.mem_singleton_self _))

def renaming_split_condition (q : ℕ) (s : Finset ℕ) (σ : equiv_relabeling_as_monodromy_matrix) : Prop := Renaming σ.1 (both q s) ∧ ∀ l ∈ s,
  loc_rename σ (coeff_in_W_of_sum_mem q (even_embedding l)) = (fun ω => coeff_in_W_of_sum_mem q (even_embedding l) ω + coeff_in_W_of_sum_mem q (odd_embedding l) ω) ∧ loc_rename σ (coeff_in_W_of_sum_mem q (odd_embedding l)) = coeff_in_W_of_sum_mem q (odd_embedding l)
theorem iff_renaming_split_condition {p j d : ℕ} {σ : equiv_relabeling_as_monodromy_matrix} : shift_operator_data p j d σ ↔ renaming_split_condition (p ^ (j + 1)) (Finset.range d) σ := by
  simp only [shift_operator_data, renaming_split_condition, Finset.mem_range]
  rfl

theorem independence_of_indexed_families_character_orthogonality_independence_2 [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) :
    proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (fun ω (l : s) => coeff_in_W_of_sum_mem q (even_embedding l) ω) fun ω (l : s) => coeff_in_W_of_sum_mem q (odd_embedding l) ω) := by
  have dep : ∀ ι : ℕ ↪ ℕ, DependsOn (fun ω (l : s) => coeff_in_W_of_sum_mem q (ι l) ω)
      ((s.image fun l => valuation_subring_not_mem_iff q (ι l) : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := fun ι _ _ e =>
    funext fun l => ghost_depends_on_ghost (Finset.mem_image_of_mem (fun l => valuation_subring_not_mem_iff q (ι l)) l.2) e
  refine indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨well_behaved_via_embedding hq ((Function.Embedding.subtype _).trans even_embedding),
    well_behaved_via_embedding hq ((Function.Embedding.subtype _).trans odd_embedding), indep_of_disjoint_supports_probabilistic_independence_bounds (dep even_embedding) (dep odd_embedding) ?_⟩
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact ne_character_orthogonality_independence_2 a b (injective_matrix_row_operations_rref.1 e).symm

theorem exists_renaming_split_condition [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) : ∃ σ, renaming_split_condition q s σ := by
  have E : ∀ l : s, DependsOn (coeff_in_W_of_sum_mem q (even_embedding l)) (both q s : Set pair_index_type_entropy_decomposition_determinant) := fun l =>
    ghost_depends_on_ghost (both_mem_iff.2 ⟨l, l.2, .inl rfl⟩)
  have O : ∀ l : s, DependsOn (coeff_in_W_of_sum_mem q (odd_embedding l)) (both q s : Set pair_index_type_entropy_decomposition_determinant) := fun l =>
    ghost_depends_on_ghost (both_mem_iff.2 ⟨l, l.2, .inr rfl⟩)
  obtain ⟨σ, hσ, e⟩ := conj (I := both q s)
    (fun _ _ e => Prod.ext (funext fun l => E l e) (funext fun l => O l e))
    (fun _ _ e => Prod.ext (funext fun l => congrArg₂ (· + ·) (E l e) (O l e)) (funext fun l => O l e))
    (sigma_finite_independence_unique (independence_of_indexed_families_character_orthogonality_independence_2 hq s) (independence_add_left (independence_of_indexed_families_character_orthogonality_independence_2 hq s)))
  exact ⟨σ, hσ, fun l hl => ⟨funext fun ω => congrFun (congrArg Prod.fst (congrFun e ω)) ⟨l, hl⟩,
    funext fun ω => congrFun (congrArg Prod.snd (congrFun e ω)) ⟨l, hl⟩⟩⟩

namespace renaming_split_condition
variable {s t : Finset ℕ} {σ σ' : equiv_relabeling_as_monodromy_matrix}

theorem renaming_split_additive_on_finsupp (h : renaming_split_condition q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    loc_rename σ (eval_2 q even_embedding a) = fun ω => eval_2 q even_embedding a ω + eval_2 q odd_embedding a ω := by
  rw [renaming_linear_combination_on_finsupp fun l hl => (h.2 l (ha hl)).1]
  simp only [eval_2, Finsupp.sum, mul_add, Finset.sum_add_distrib]
theorem renaming_split_fixes_second_family (h : renaming_split_condition q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) : loc_rename σ (eval_2 q odd_embedding a) = eval_2 q odd_embedding a :=
  renaming_linear_combination_on_finsupp fun l hl => (h.2 l (ha hl)).2
end renaming_split_condition

theorem renaming_single_index_evaluation (hq : 2 ≤ q) (ι : ℕ ↪ ℕ) (g : eventually_stabilizing_equiv (ZMod q)) (l : ℕ) :
    loc_rename (sq_2 q ι g) (coeff_in_W_of_sum_mem q (ι l)) = eval_2 q ι (g.1 (Finsupp.single l 1)) := by
  rw [← eval_single_basis, renaming_hom_commutes_with_eval ι hq]

theorem renaming_split_condition.independent_family_Z (hq : 2 ≤ q) {d : ℕ} {σ : equiv_relabeling_as_monodromy_matrix} (h : renaming_split_condition q (Finset.range d) σ) {g : eventually_stabilizing_equiv (ZMod q)}
    (hg : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d) : σ * (sq_2 q even_embedding g * sq_2 q odd_embedding g) = sq_2 q even_embedding g * sq_2 q odd_embedding g * σ := by
  have tower_hom_eval2_substitution := renaming_hom_respects_renaming even_embedding hq hg
  have h_sub_mem := renaming_hom_respects_renaming odd_embedding hq hg
  have r : Renaming (sq_2 q even_embedding g * sq_2 q odd_embedding g).1 (both q (Finset.range d)) :=
    (tower_hom_eval2_substitution.mono Finset.subset_union_left).mul (h_sub_mem.mono Finset.subset_union_right)
  have h_reindexed_process : ∀ l < d, loc_rename (sq_2 q even_embedding g * sq_2 q odd_embedding g) (coeff_in_W_of_sum_mem q (even_embedding l)) = eval_2 q even_embedding (g.1 (Finsupp.single l 1)) :=
    fun l hl => by
      rw [rename_mul, Renaming.renaming_fixes_disjoint h_sub_mem (disjoint_character_orthogonality_independence_3 d d).symm (ghost_depends_on_ghost (range_membership_iff_lt.2 ⟨l, hl, rfl⟩)),
        renaming_single_index_evaluation hq]
  have h_reindexed_eq_3 : ∀ l < d, loc_rename (sq_2 q even_embedding g * sq_2 q odd_embedding g) (coeff_in_W_of_sum_mem q (odd_embedding l)) = eval_2 q odd_embedding (g.1 (Finsupp.single l 1)) :=
    fun l hl => by rw [rename_mul, renaming_single_index_evaluation hq, Renaming.renaming_fixes_disjoint tower_hom_eval2_substitution (disjoint_character_orthogonality_independence_3 d d) (eval_depends_on_finite_vars odd_embedding (hg.2 l hl))]
  refine renaming_unique_on_index_set_character_orthogonality_independence_2 hq (h.1.mul r) (r.mul h.1) fun n hn => ?_
  obtain ⟨l, hl, e | e⟩ := both_mem_iff.1 hn <;> refine ⟨_, e, ?_⟩ <;> have hl' := Finset.mem_range.1 hl
  · rw [rename_mul, h_reindexed_process l hl', h.renaming_split_additive_on_finsupp (hg.2 l hl'), rename_mul _ σ, (h.2 l hl).1, ← h_reindexed_process l hl', ← h_reindexed_eq_3 l hl']
    rfl
  · rw [rename_mul, h_reindexed_eq_3 l hl', h.renaming_split_fixes_second_family (hg.2 l hl'), rename_mul _ σ, (h.2 l hl).2, h_reindexed_eq_3 l hl']

def swap_2 (q d : ℕ) (n : pair_index_type_entropy_decomposition_determinant) : pair_index_type_entropy_decomposition_determinant :=
  if n.1 = q - 2 ∧ n.2 < 2 * d then (n.1, if n.2 % 2 = 0 then n.2 + 1 else n.2 - 1) else n
theorem swap_parity_toggle_maps_forward {d l : ℕ} (h : l < d) : swap_2 q d (valuation_subring_not_mem_iff q (even_embedding l)) = valuation_subring_not_mem_iff q (odd_embedding l) := by
  refine (ite_eq_left ⟨rfl, show 2 * l < 2 * d by omega⟩).trans (Prod.ext rfl (ite_eq_left ?_))
  exact Nat.mul_mod_right 2 l
theorem swap_parity_toggle_maps_backward {d l : ℕ} (h : l < d) : swap_2 q d (valuation_subring_not_mem_iff q (odd_embedding l)) = valuation_subring_not_mem_iff q (even_embedding l) := by
  refine (ite_eq_left ⟨rfl, show 2 * l + 1 < 2 * d by omega⟩).trans (Prod.ext rfl (ite_eq_right ?_))
  change ¬(2 * l + 1) % 2 = 0
  omega
theorem swap_parity_toggle_preserves_first_component (d : ℕ) (n : pair_index_type_entropy_decomposition_determinant) : (swap_2 q d n).1 = n.1 := by
  by_cases h : n.1 = q - 2 ∧ n.2 < 2 * d
  · rw [show swap_2 q d n = _ from ite_eq_left h]
  · rw [show swap_2 q d n = _ from ite_eq_right h]
theorem swap_parity_toggle_fixes_outside_set {d : ℕ} {n : pair_index_type_entropy_decomposition_determinant} (h : n ∉ both q (Finset.range d)) : swap_2 q d n = n := by
  refine ite_eq_right fun hn => h (both_mem_iff.2 ⟨n.2 / 2, Finset.mem_range.2 (by omega), ?_⟩)
  rcases Nat.mod_two_eq_zero_or_one n.2 with e | e
  · exact .inl (Prod.ext hn.1.symm (by change 2 * (n.2 / 2) = n.2; omega))
  · exact .inr (Prod.ext hn.1.symm (by change 2 * (n.2 / 2) + 1 = n.2; omega))
theorem swap_parity_toggle_is_involutive (q d : ℕ) : Function.Involutive (swap_2 q d) := fun n => by
  by_cases hn : n ∈ both q (Finset.range d)
  · obtain ⟨l, hl, rfl | rfl⟩ := both_mem_iff.1 hn <;> rw [Finset.mem_range] at hl
    · rw [swap_parity_toggle_maps_forward hl, swap_parity_toggle_maps_backward hl]
    · rw [swap_parity_toggle_maps_backward hl, swap_parity_toggle_maps_forward hl]
  · rw [swap_parity_toggle_fixes_outside_set hn, swap_parity_toggle_fixes_outside_set hn]

theorem exists_conjugating_element_with_move_property (hq : 2 ≤ q) (d : ℕ) : ∃ τ : equiv_relabeling_as_monodromy_matrix,
    (∀ g : eventually_stabilizing_equiv (ZMod q), eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d → τ * sq_2 q even_embedding g = sq_2 q odd_embedding g * τ) ∧ ∀ l < d,
      (submodule_family_from_aux {valuation_subring_not_mem_iff q (even_embedding l)}).move τ.1 = submodule_family_from_aux {valuation_subring_not_mem_iff q (odd_embedding l)} ∧ (sqrt_2 {valuation_subring_not_mem_iff q (even_embedding l)}).move τ.1 = sqrt_2 {valuation_subring_not_mem_iff q (odd_embedding l)} := by
  obtain ⟨t, ht, extract_node_data, move⟩ := size_preserving_perm_gives_renaming (swap_parity_toggle_is_involutive q d).toPerm
    (fun n => congrArg (· + 2) (swap_parity_toggle_preserves_first_component d n)) _ fun _ => swap_parity_toggle_fixes_outside_set
  let τ : equiv_relabeling_as_monodromy_matrix := ⟨t, _, ht⟩
  have co : ∀ {a b}, swap_2 q d (valuation_subring_not_mem_iff q a) = valuation_subring_not_mem_iff q b → loc_rename τ (coeff_in_W_of_sum_mem q a) = coeff_in_W_of_sum_mem q b := fun {a b} e => funext fun ω => by
    have := extract_node_data (t.symm ω) (valuation_subring_not_mem_iff q a)
    rw [t.apply_symm_apply] at this
    exact congrArg Nat.cast (this.symm.trans (congrArg (fun n => (ω n : ℕ)) e))
  refine ⟨τ, fun g hg => ?_, fun l hl => ?_⟩
  · have tower_hom_eval2_substitution := renaming_hom_respects_renaming even_embedding hq hg
    have h_sub_mem := renaming_hom_respects_renaming odd_embedding hq hg
    refine renaming_unique_on_index_set_character_orthogonality_independence_2 hq (ht.mul (tower_hom_eval2_substitution.mono Finset.subset_union_left)) ((h_sub_mem.mono Finset.subset_union_right).mul ht)
      fun n hn => ?_
    obtain ⟨l, hl, e | e⟩ := both_mem_iff.1 hn <;> refine ⟨_, e, ?_⟩ <;> rw [Finset.mem_range] at hl
    · rw [rename_mul, rename_mul, co (swap_parity_toggle_maps_forward hl), renaming_single_index_evaluation hq, renaming_single_index_evaluation hq]
      exact renaming_linear_combination_on_finsupp fun m hm => co (swap_parity_toggle_maps_forward (Finset.mem_range.1 (hg.2 l hl hm)))
    · rw [rename_mul, rename_mul, renaming_fixes_outside_index tower_hom_eval2_substitution (not_in d l), co (swap_parity_toggle_maps_backward hl),
        Renaming.renaming_fixes_disjoint h_sub_mem (disjoint_character_orthogonality_independence_3 d d).symm (ghost_depends_on_ghost (range_membership_iff_lt.2 ⟨l, hl, rfl⟩))]
  · have := move {valuation_subring_not_mem_iff q (even_embedding l)}
    rwa [Finset.image_singleton, Function.Involutive.coe_toPerm, swap_parity_toggle_maps_forward hl] at this

end entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
