module
public import Proofs.capped_ratio_index
import Proofs.modular_shift_approximation
import Proofs.zmod_approximation_equidistribution

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

private theorem digit_lift_value_in_range {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (o : saturation_set) : 0 ≤ inv_apply_2 (submodule_finite_support_basis q l) o ∧ inv_apply_2 (submodule_finite_support_basis q l) o < q := by
  have : NeZero q := ⟨by omega⟩
  refine ⟨by simp only [inv_apply_2]; positivity, ?_⟩
  simp only [inv_apply_2]
  exact_mod_cast ZMod.val_lt _

private theorem mixed_radix_index_in_range {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') (o : saturation_set) :
    0 ≤ weighted_index_function_def H N' o ∧ weighted_index_function_def H N' o < H * N' := by
  obtain ⟨h1, h2⟩ := digit_lift_value_in_range hH 0 o
  obtain ⟨h3, h4⟩ := digit_lift_value_in_range hN 1 o
  simp only [weighted_index_function_def]
  constructor <;> nlinarith

theorem mixed_radix_surjective {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') [NeZero (H * N')] :
    ∃ X : saturation_set → ZMod (H * N'), proper_analytic_action_data X ∧ inv_apply_2 X = weighted_index_function_def H N' := by
  have : NeZero H := ⟨by omega⟩
  have : NeZero N' := ⟨by omega⟩
  have hU : proper_analytic_action_data (pair_height_add (submodule_finite_support_basis H 0) (submodule_finite_support_basis N' 1)) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨modular_update_probability.eval_is_monic hH 0, modular_update_probability.eval_is_monic hN 1, modular_update_probability.eval_indep_distinct_vars (by intro h; have h2 := congrArg Prod.snd h; simp [trace_JAJA] at h2)⟩
  have hf : measurable_wrt (weighted_index_function_def H N') (pair_height_add (submodule_finite_support_basis H 0) (submodule_finite_support_basis N' 1)) := by
    intro o o' h
    simp only [Prod.mk.injEq] at h
    simp only [weighted_index_function_def, inv_apply_2, h.1, h.2]
  have complex_sign_to_zmod2 : ∀ o, ((weighted_index_function_def H N' o : ZMod (H * N')).val : ℤ) = weighted_index_function_def H N' o := by
    intro o
    obtain ⟨h1, h2⟩ := mixed_radix_index_in_range hH hN o
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt h1 (by exact_mod_cast h2)
  refine ⟨fun o => (weighted_index_function_def H N' o : ZMod (H * N')), ⟨(hU.1.pair_relation_base hf).comp _, fun c => ?_⟩, ?_⟩
  · have e1 : probability_x (fun o => (weighted_index_function_def H N' o : ZMod (H * N')) = c) =
        probability_x (fun o => ((submodule_finite_support_basis H 0 o).val : ℤ) + (H : ℤ) * ((submodule_finite_support_basis N' 1 o).val : ℤ) + 0 = (c.val : ℤ)) := by
      refine independent_family_measure.probability_congr fun o => ?_
      constructor
      · intro h
        have := complex_sign_to_zmod2 o
        rw [h] at this
        simp only [weighted_index_function_def, inv_apply_2] at this
        omega
      · intro h
        have h' : weighted_index_function_def H N' o = (c.val : ℤ) := by simp only [weighted_index_function_def, inv_apply_2]; omega
        rw [h']
        simp
    rw [e1, modular_update_probability.combined_modular_shift_averaging (Z := fun _ => ()) hU (modular_update_probability.loc_implies_indep_trivial hU.1) 0 (fun _ a => a = (c.val : ℤ))]
    have e2 : ∀ a : ℤ, probability_x (fun _ : saturation_set => a = (c.val : ℤ)) = if a = (c.val : ℤ) then 1 else 0 := by
      intro a
      split_ifs with h
      · exact independent_family_measure.probability_of_true_event fun _ => h
      · exact independent_family_measure.probability_of_false_event fun _ => h
    simp only [e2]
    rw [Finset.expect_eq_sum_div_card, Finset.sum_ite_eq']
    have hc : (c.val : ℤ) ∈ Finset.Ico (0 : ℤ) (0 + (H : ℤ) * (N' : ℤ)) := by
      simp only [Finset.mem_Ico, zero_add]
      exact ⟨by positivity, by exact_mod_cast ZMod.val_lt c⟩
    rw [ite_cond_eq_true _ _ (eq_true hc), ZMod.card, Int.card_Ico]
    have ht : ((0 + (H : ℤ) * N') - 0).toNat = H * N' := by
      rw [zero_add, sub_zero, ← Nat.cast_mul, Int.toNat_natCast]
    rw [ht]
  · funext o
    exact complex_sign_to_zmod2 o

theorem group_element_shift_property {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g (weighted_index_function_def H N') = (fun o => weighted_index_function_def H N' o + (H : ℤ) * difference_index_function_def N' o) ∧
      loc_action g (difference_index_function_def N') = fun o => -difference_index_function_def N' o := by
  classical
  let τ : ℕ → Equiv.Perm ℕ := fun k => if k = N' - 2 then Equiv.swap 1 2 else 1
  have inv : ∀ n, apply_perm_at_index τ (apply_perm_at_index τ n) = n := by
    rintro ⟨a, b⟩
    by_cases h : a = N' - 2
    · (simp only [apply_perm_at_index, τ, h, ↓reduceIte, Equiv.swap_apply_self]; try rfl)
    · (simp only [apply_perm_at_index, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have fix : ∀ n ∉ ({trace_JAJA N' 1, trace_JAJA N' 2} : Finset pair_index_type_entropy_decomposition_determinant), apply_perm_at_index τ n = n := by
    rintro ⟨a, b⟩ hn
    by_cases h : a = N' - 2
    · subst h
      have h1 : b ≠ 1 := by rintro rfl; exact hn (Finset.mem_insert_self _ _)
      have h2 : b ≠ 2 := by
        rintro rfl; exact hn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (simp only [apply_perm_at_index, τ, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h1 h2]; try rfl)
    · (simp only [apply_perm_at_index, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  let g : equiv_relabeling_as_monodromy_matrix := ⟨perm_of_family_perms τ, ⟨_, independent_family_measure.perm_renaming_from_involution inv fix⟩⟩
  have hc : ∀ (q l : ℕ) (o : saturation_set), loc_action g (submodule_finite_support_basis q l) o = ((o (apply_perm_at_index τ (trace_JAJA q l)) : ℕ) : ZMod q) := by
    intro q l o
    simp only [loc_action, Function.comp, submodule_finite_support_basis, g]
    rw [independent_family_measure.perm_symm_apply_eq]
  have e1 : apply_perm_at_index τ (trace_JAJA N' 1) = trace_JAJA N' 2 := by
    (simp only [apply_perm_at_index, trace_JAJA, τ, ↓reduceIte, Equiv.swap_apply_left]; try rfl)
  have e2 : apply_perm_at_index τ (trace_JAJA N' 2) = trace_JAJA N' 1 := by
    (simp only [apply_perm_at_index, trace_JAJA, τ, ↓reduceIte, Equiv.swap_apply_right]; try rfl)
  have e0 : apply_perm_at_index τ (trace_JAJA H 0) = trace_JAJA H 0 := by
    by_cases h : H - 2 = N' - 2
    · (simp only [apply_perm_at_index, trace_JAJA, τ, h, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne (by norm_num : (0 : ℕ) ≠ 1) (by norm_num : (0 : ℕ) ≠ 2)]; try rfl)
    · (simp only [apply_perm_at_index, trace_JAJA, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have h1 : ∀ o, inv_apply_2 (submodule_finite_support_basis N' 1) (g.1.symm o) = inv_apply_2 (submodule_finite_support_basis N' 2) o := by
    intro o
    show ((submodule_finite_support_basis N' 1 (g.1.symm o)).val : ℤ) = ((submodule_finite_support_basis N' 2 o).val : ℤ)
    have := hc N' 1 o
    rw [e1] at this
    rw [show submodule_finite_support_basis N' 1 (g.1.symm o) = loc_action g (submodule_finite_support_basis N' 1) o from rfl, this]
    rfl
  have h2 : ∀ o, inv_apply_2 (submodule_finite_support_basis N' 2) (g.1.symm o) = inv_apply_2 (submodule_finite_support_basis N' 1) o := by
    intro o
    show ((submodule_finite_support_basis N' 2 (g.1.symm o)).val : ℤ) = ((submodule_finite_support_basis N' 1 o).val : ℤ)
    have := hc N' 2 o
    rw [e2] at this
    rw [show submodule_finite_support_basis N' 2 (g.1.symm o) = loc_action g (submodule_finite_support_basis N' 2) o from rfl, this]
    rfl
  have h0 : ∀ o, inv_apply_2 (submodule_finite_support_basis H 0) (g.1.symm o) = inv_apply_2 (submodule_finite_support_basis H 0) o := by
    intro o
    show ((submodule_finite_support_basis H 0 (g.1.symm o)).val : ℤ) = ((submodule_finite_support_basis H 0 o).val : ℤ)
    have := hc H 0 o
    rw [e0] at this
    rw [show submodule_finite_support_basis H 0 (g.1.symm o) = loc_action g (submodule_finite_support_basis H 0) o from rfl, this]
    rfl
  refine ⟨g, ?_, ?_⟩
  · funext o
    simp only [loc_action, Function.comp, weighted_index_function_def, difference_index_function_def]
    rw [h0, h1]
    ring
  · funext o
    simp only [loc_action, Function.comp, difference_index_function_def]
    rw [h1, h2]
    ring

theorem approximation_error_bound_additive_combinatorics_sieve_3 {H N' m : ℕ} [NeZero m] (hH : 2 ≤ H) (hN : 2 ≤ N') (hm : 1 ≤ m) (hmN : m ≤ N') :
    ∃ E₁ E₂ : saturation_set → ZMod m, proper_analytic_action_data (pair_height_add E₁ E₂) ∧ Indep E₂ (pair_height_add (weighted_index_function_def H N') E₁) ∧
      probability_x (fun o => E₁ o ≠ real_span_lie m (weighted_index_function_def H N') o) ≤ 2 * m / N' ∧
      probability_x (fun o => E₂ o ≠ real_span_lie m (difference_index_function_def N') o) ≤ 2 * m / N' := by
  classical
  have : NeZero H := ⟨by omega⟩
  have : NeZero N' := ⟨by omega⟩
  have : NeZero (H * N') := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have valuation_bound_submodule_2 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hHN : (m : ℝ) / ((H * N' : ℕ) : ℝ) ≤ 2 * m / N' := by
    rw [Nat.cast_mul]
    have one_le_h : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
    rw [div_le_div_iff₀ (by positivity) valuation_bound_submodule_2]
    have h1 := mul_le_mul_of_nonneg_left one_le_h (mul_nonneg hm0 valuation_bound_submodule_2.le)
    nlinarith
  have hNN : (m : ℝ) / N' ≤ 2 * m / N' := by
    rw [div_le_div_iff_of_pos_right valuation_bound_submodule_2]
    linarith
  set W : saturation_set → ZMod H × ZMod N' := pair_height_add (submodule_finite_support_basis H 0) (submodule_finite_support_basis N' 1) with h_span
  let zmod_to_int : ZMod H × ZMod N' → ℤ := fun w => (w.1.val : ℤ) + (H : ℤ) * (w.2.val : ℤ)
  have hUW : weighted_index_function_def H N' = fun o => zmod_to_int (W o) := rfl
  have hW : DependsOn W ((({trace_JAJA H 0} ∪ {trace_JAJA N' 1} : Finset pair_index_type_entropy_decomposition_determinant)) : Set pair_index_type_entropy_decomposition_determinant) :=
    independent_family_measure.span_depends_on (modular_update_probability.depends_on_singleton_modular_update_probability_3 H 0) (modular_update_probability.depends_on_singleton_modular_update_probability_3 N' 1)
  have h_depends_on_10 : DependsOn (weighted_index_function_def H N') ((({trace_JAJA H 0} ∪ {trace_JAJA N' 1} : Finset pair_index_type_entropy_decomposition_determinant)) : Set pair_index_type_entropy_decomposition_determinant) := by
    rw [hUW]
    exact independent_family_measure.depends_on_rename hW (independent_family_measure.measurable_function_is_renaming W zmod_to_int)
  set V : saturation_set → ZMod m := real_span_lie m (weighted_index_function_def H N') with h_eval_3
  have h_depends_on_union_2 : DependsOn V ((({trace_JAJA H 0} ∪ {trace_JAJA N' 1} : Finset pair_index_type_entropy_decomposition_determinant)) : Set pair_index_type_entropy_decomposition_determinant) :=
    independent_family_measure.depends_on_rename h_depends_on_10 (independent_family_measure.measurable_function_is_renaming (weighted_index_function_def H N') (fun z : ℤ => (z : ZMod m)))
  have loc_instance_2 : Loc V := ⟨_, h_depends_on_union_2⟩
  obtain ⟨X, hX, h_x_le_u⟩ := mixed_radix_surjective hH hN (H := H) (N' := N')
  have h_analytic_at_3 : Indep X (fun _ => ()) := modular_update_probability.loc_implies_indep_trivial hX.1
  obtain ⟨E₀, h_disjoint_surj_3, h_independent_mod_p, indep_mod_p_map⟩ := modular_update_probability.basis_reindex_existence (m := m) (le_trans hmN (Nat.le_mul_of_pos_left N' (by omega))) hX h_analytic_at_3
  have prob_ne_bound : probability_x (fun o => E₀ o ≠ V o) ≤ 2 * m / N' := by
    refine le_trans (le_of_eq (modular_update_probability.probability_congr fun o => ?_)) (le_trans indep_mod_p_map hHN)
    have : V o = (((X o).val : ℕ) : ZMod m) := by
      rw [h_eval_3]
      simp only [real_span_lie]
      rw [← h_x_le_u]
      simp only [inv_apply_2, Int.cast_natCast]
    rw [this]
  obtain ⟨E₁, U₁, hU₁, h_approx_condition, -, h_indep_mod_p, h_witness_59⟩ :=
    modular_update_probability.independent_extension_with_bound (Z := fun _ : saturation_set => ()) loc_instance_2 h_disjoint_surj_3 h_independent_mod_p ({trace_JAJA N' 2} : Finset pair_index_type_entropy_decomposition_determinant)
  have hconst : DependsOn (fun _ : saturation_set => ()) (((∅ : Finset pair_index_type_entropy_decomposition_determinant)) : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ _ => rfl
  have h_depends_on_6 : DependsOn E₁ (((∅ ∪ ({trace_JAJA H 0} ∪ {trace_JAJA N' 1}) ∪ U₁ : Finset pair_index_type_entropy_decomposition_determinant)) : Set pair_index_type_entropy_decomposition_determinant) :=
    independent_family_measure.depends_on_rename
      (independent_family_measure.span_depends_on (independent_family_measure.span_depends_on hconst h_depends_on_union_2) (independent_family_measure.depends_on_projection U₁))
      h_witness_59
  have h_depends_on_shifted : DependsOn (pair_height_add (pair_height_add (weighted_index_function_def H N') E₁) (submodule_finite_support_basis N' 1))
      ((((({trace_JAJA H 0} ∪ {trace_JAJA N' 1}) ∪ (∅ ∪ ({trace_JAJA H 0} ∪ {trace_JAJA N' 1}) ∪ U₁)) ∪ {trace_JAJA N' 1} : Finset pair_index_type_entropy_decomposition_determinant)) : Set pair_index_type_entropy_decomposition_determinant) :=
    independent_family_measure.span_depends_on (independent_family_measure.span_depends_on h_depends_on_10 h_depends_on_6) (modular_update_probability.depends_on_singleton_modular_update_probability_3 N' 1)
  have h_pow_le_pow_30 : trace_JAJA N' 2 ≠ trace_JAJA H 0 := by
    intro h; have := congrArg Prod.snd h; simp [trace_JAJA] at this
  have h21 : trace_JAJA N' 2 ≠ trace_JAJA N' 1 := by
    intro h; have := congrArg Prod.snd h; simp [trace_JAJA] at this
  have h2U : trace_JAJA N' 2 ∉ U₁ := Finset.disjoint_left.1 hU₁ (Finset.mem_singleton_self _)
  have hdis : Disjoint ({trace_JAJA N' 2} : Finset pair_index_type_entropy_decomposition_determinant)
      ((({trace_JAJA H 0} ∪ {trace_JAJA N' 1}) ∪ (∅ ∪ ({trace_JAJA H 0} ∪ {trace_JAJA N' 1}) ∪ U₁)) ∪ {trace_JAJA N' 1}) := by
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or, not_or]
    exact ⟨⟨⟨h_pow_le_pow_30, h21⟩, ⟨h_pow_le_pow_30, h21⟩, h2U⟩, h21⟩
  have hind : Indep (submodule_finite_support_basis N' 2) (pair_height_add (pair_height_add (weighted_index_function_def H N') E₁) (submodule_finite_support_basis N' 1)) :=
    indep_of_disjoint_index_sets (modular_update_probability.depends_on_singleton_modular_update_probability_3 N' 2) h_depends_on_shifted hdis
  obtain ⟨E', h_k_exists_3, h_embedding_exists, h_map_embedding_2⟩ := modular_update_probability.basis_reindex_existence (m := m) hmN (modular_update_probability.eval_is_monic hN 2) hind
  obtain ⟨h_proper_analytic_8, upper_unipotent_result⟩ := Indep.apply_equiv_x h_k_exists_3 h_embedding_exists (fun z => Equiv.subRight (((z.2.val : ℕ)) : ZMod m))
  refine ⟨E₁, _, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_approx_condition, h_proper_analytic_8, (modular_update_probability.indep_of_measurable_left upper_unipotent_result (independent_family_measure.array_satisfies_property_with_shift _ _)).symm.mono
    (independent_family_measure.Z_satisfies_property_with_shift _ _) (independent_family_measure.Z_independent_of_itself _)⟩,
    modular_update_probability.indep_of_measurable_left upper_unipotent_result (independent_family_measure.array_satisfies_property_with_shift _ _), le_trans h_indep_mod_p prob_ne_bound, ?_⟩
  refine le_trans (modular_update_probability.density_monotone_equidistribution_zeta_properties_3 fun o h => ?_) (le_trans h_map_embedding_2 hNN)
  intro h'
  apply h
  simp only [Equiv.subRight_apply, real_span_lie, difference_index_function_def, inv_apply_2, h']
  push_cast
  rfl

end additive_combinatorics_sieve
