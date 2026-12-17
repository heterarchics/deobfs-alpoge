module

public import Proofs.local_height_pairing
public import Proofs.indexed_norm_entropy_fiber
import Proofs.basis_coordinate_extraction
import Proofs.schwarz_lemma_log_correction

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_pairing_valuation_bounds
open embedding_scheme_construction
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset Nat_index_type} {j : ℕ} (φ : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E))

open Classical in
private def matrix_entry_function_height_pairing_valuation_bounds (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ) :
    bool_or_finset_sum E → pair_type_definition ρ' κ' I j → pair_type_definition ρ κ I j × κ' → ℤ
  | .inl false, a, ((.inl i, l), m) => if a = (.inl m, l) then q i m else 0
  | .inl true, (.inr r', l'), ((.inr r, l), _) => if l' = l then p r' r else 0
  | .inr _, a, ((_, l), m) => if a = (.inl m, l) then 1 else 0
  | _, _, _ => 0

omit [Fintype ρ] [Fintype κ] [Fintype κ'] in
open Classical in
private theorem matrix_entry_product_identity {s : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'} (p : Matrix ρ' ρ ℤ)
    (q : Matrix κ κ' ℤ) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i') (m₀ : κ') (r : ρ) (i : κ)
    (ω : evaluation_continuity_factorization I j) (m : κ') (x : bool_or_finset_sum E → pair_type_definition ρ' κ' I j) :
    ∏ v, matrix_entry_function_height_pairing_valuation_bounds p q v (x v) (step_case_split_with_update s I E j r i ω v, if v ∈ pred_B E then m else m₀) =
      ∑ r', if x = step_case_split_with_update s' I E j r' m ω then p r' r * q i m else 0 := by
  by_cases hqm : q i m = 0
  · rw [prod_eq_zero (mem_univ (.inl false : bool_or_finset_sum E))]
    · simp [hqm]
    · simp [matrix_entry_function_height_pairing_valuation_bounds, step_case_split_with_update, pred_B, hqm]
  have hx := hq i m hqm
  by_cases hx' : ∃ r', x = step_case_split_with_update s' I E j r' m ω
  · obtain ⟨r', rfl⟩ := hx'
    rw [sum_eq_single r' ?_ (by simp), if_pos rfl, Fintype.prod_sum_type, Fintype.prod_bool]
    · simp [matrix_entry_function_height_pairing_valuation_bounds, step_case_split_with_update, pred_B, hx, mul_comm]
    · exact fun b _ hb => if_neg fun h => hb (entropy_determinant_bounds.basis_element_injective h).1.symm
  rw [sum_eq_zero fun r' _ => ?_]
  swap
  · exact if_neg fun h => hx' ⟨r', h⟩
  by_contra kernel_nonzero_2
  have boolean_component_weight := fun v => prod_ne_zero_iff.1 kernel_nonzero_2 v (mem_univ v)
  have ho := boolean_component_weight (.inl false)
  have ht := boolean_component_weight (.inl true)
  rcases h : x (.inl true) with ⟨_ | r', l'⟩ <;> simp [matrix_entry_function_height_pairing_valuation_bounds, step_case_split_with_update, pred_B, h] at ho ht
  refine hx' ⟨r', funext fun v => ?_⟩
  rcases v with (_ | _) | e
  · simpa [step_case_split_with_update] using ho.1
  · simp [step_case_split_with_update, h, ht.1]
  · simpa [matrix_entry_function_height_pairing_valuation_bounds, step_case_split_with_update, pred_B, hx] using boolean_component_weight (.inr e)

theorem height_bound_under_matrix_transform_height_pairing_valuation_bounds_3 {s : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (boolean_component_weight : s'.v = p * s.v * q) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i)
    (hs : s.v ≠ 0) (hs' : s'.v ≠ 0) (hj : #I ≤ j) :
    local_height_pairing φ s' I j ≤ local_height_pairing φ s I j + φ.g (pred_B E) * Real.log (Fintype.card κ') := by
  obtain ⟨m₀, -⟩ := Function.ne_iff.1 (Function.ne_iff.1 hs').choose_spec
  letI := Classical.decEq κ'
  refine ((inl_false_eval_embedding_scheme_construction φ s').symm.trans_le (val_monotone_under_matrix_bound (N := product_lattice false_in_complement_finset m₀
    (scheme_auxiliary_construction s I E j)) (N' := scheme_auxiliary_construction s' I E j) (w := fun a => extract_beta_minus_correction s I E j (.inl false) a.1) φ
    (.inl false) (matrix_entry_function_height_pairing_valuation_bounds p q) (fun u' u => if u'.2.1 = u.2 ∧ u'.2.2 = u.1.2.2 then
      p u'.1 u.1.1 * q u.1.2.1 u.2 else 0) ?_ ?_ (nonzero_coefficient_exists_height_pairing_valuation_bounds hs' hj) ?_)).trans_eq
    ((val_product_formula_height_pairing_valuation_bounds_3 φ false_in_complement_finset m₀ (nonzero_coefficient_exists_height_pairing_valuation_bounds hs hj) _).trans
      (congrArg (· + φ.g (pred_B E) * Real.log (Fintype.card κ')) (inl_false_eval_embedding_scheme_construction φ s)))
  · rintro ⟨⟨r, i, ω⟩, m⟩ x
    refine (matrix_entry_product_identity p q (fun i i' h => (hq i i' h).1) m₀ r i ω m x).trans ?_
    show _ = ∑ u' : ρ' × κ' × evaluation_continuity_factorization I j, _
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun r' _ => ?_
    rw [sum_eq_single_of_mem m (mem_univ _), sum_eq_single_of_mem ω (mem_univ _)]
    · congr 1 <;> simp
    all_goals intro b _ hb; simp [hb]
  · rintro ⟨r', m', ω'⟩
    show (s'.v r' m' : ℚ) = ∑ u : (ρ × κ × evaluation_continuity_factorization I j) × κ', _
    simp [product_lattice, scheme_auxiliary_construction, boolean_component_weight, Matrix.mul_apply, Fintype.sum_prod_type, sum_mul, ite_and]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · rintro ⟨r', m', ω'⟩ ⟨⟨r, i, ω⟩, m⟩ hk
    simp only [ne_eq, ite_eq_right_iff, not_imp] at hk
    obtain ⟨⟨rfl, rfl⟩, hk⟩ := hk
    obtain ⟨hx, hb⟩ := hq i _ (right_ne_zero_of_mul hk)
    simpa [scheme_auxiliary_construction, product_lattice, extract_beta_minus_correction, step_case_split_with_update, hx] using hb

private theorem image_cardinality_eq_under_equiv {A B : Type} [Fintype A] [DecidableEq B] (e : A ≃ A) {f g : A → B}
    (h : ∀ a b, f (e a) = f (e b) ↔ g a = g b) : #(univ.image f) = #(univ.image g) := by
  have key (k : A → B) : #(univ.image k) = Nat.card (Quotient (Setoid.ker k)) := by
    rw [Nat.card_congr (Setoid.quotientKerEquivRange k), Nat.card_eq_card_toFinset,
      Set.toFinset_range]
  have hk : Setoid.ker (f ∘ e) = Setoid.ker g := Setoid.ext h
  have h1 : #(univ.image f) = #(univ.image (f ∘ e)) := by
    classical
    rw [← image_image, image_univ_equiv]
  rw [h1, key, key, hk]

theorem height_invariant_under_renaming {g : Equiv.Perm (coordinate_function_space Nat_index_type)} (hg : Renaming g I) (x : path_x Nat_index_type) :
    weighted_integral (x.move g) I j = weighted_integral x I j := by
  obtain ⟨e, he⟩ := renaming_equiv_preserves_agreement hg j
  have key (Y : tree_node_tree_pullback_submodule Nat_index_type) : entropy_of_partition (Y.move g) I j = entropy_of_partition Y I j := by
    unfold entropy_of_partition
    rw [image_cardinality_eq_under_equiv e (he Y)]
  simp only [weighted_integral, path_x.move, key]

theorem height_invariant_under_renamed_pair (s : zeta_measure_structure Nat_index_type ρ κ) (s' : zeta_measure_structure Nat_index_type ρ' κ') {g : Equiv.Perm (coordinate_function_space Nat_index_type)}
    (hg : Renaming g I) (hs : s.v ≠ 0 ∨ s'.v ≠ 0) (hj : #I ≤ j) :
    local_height_pairing φ ((s.map_tuples (path_x.move g)).marginalize s') I j = local_height_pairing φ (s.marginalize s') I j := by
  have := evaluation_continuity_factorization.omega_S_nonempty hj
  have h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (scheme_auxiliary_construction s' I E j).c u ≠ 0 := hs.imp (fun h => by
    obtain ⟨r, hr⟩ := Function.ne_iff.1 h
    exact ⟨r, Function.ne_iff.1 hr⟩) fun h => nonzero_coefficient_exists_height_pairing_valuation_bounds h hj
  obtain ⟨e, he⟩ := renaming_equiv_preserves_agreement hg j
  unfold local_height_pairing
  rw [combined_eval φ (s.map_tuples (path_x.move g)) s' hj h, combined_eval φ s s' hj h]
  simp only [zeta_measure_structure.map_tuples, height_invariant_under_renaming hg]
  refine (growth_data_sorting_network_permutation_bounds.potential_invariant_under_equiv _ e (fun q a b => ?_) _).symm
  rcases q with _ | ⟨i, e'⟩
  · exact e.injective.eq_iff
  · exact he (s.x i e') a b

section column_update
variable [DecidableEq κ] (s : zeta_measure_structure Nat_index_type ρ κ) (i : κ) (a : ℤ) (c : ℝ)

open Classical in
private theorem weight_function_under_modification (z : bool_or_finset_sum E → pair_type_definition ρ κ I j) :
    pairing_map (s.column_update i a c) I E j z =
      (if (z (.inl false)).1 = .inl i then (a : ℚ) else 1) * pairing_map s I E j z := by
  simp only [pairing_map, mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i' _ => sum_congr rfl fun ω _ => ?_
  rw [show step_case_split_with_update (s.column_update i a c) I E j r i' ω = step_case_split_with_update s I E j r i' ω from rfl]
  by_cases hz : z = step_case_split_with_update s I E j r i' ω
  · subst hz
    by_cases hi : i' = i <;> simp [zeta_measure_structure.column_update, step_case_split_with_update, hi]
  · simp [hz]

private theorem monomial_function_under_modification (n : ℕ) (τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ) :
    coeff_sum_abbreviation (s.column_update i a c) I E j n τ = (a : ℚ) ^ tau_at_kappa τ i • coeff_sum_abbreviation s I E j n τ := by
  funext z
  simp only [coeff_sum_abbreviation, color_indicator, Pi.smul_apply, smul_eq_mul]
  split_ifs with hτ
  · simp only [power_2, weight_function_under_modification, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one]
    congr 2
    convert hτ (.inl false) (.inl i)
  · simp

private theorem exponent_sum_under_modification (τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ) :
    weighted_sum_indexed_norm_entropy_fiber (Λ := fun _ => κ ⊕ ρ) (beta_correction_function (s.column_update i a c) I E j) τ =
      weighted_sum_indexed_norm_entropy_fiber (Λ := fun _ => κ ⊕ ρ) (beta_correction_function s I E j) τ + c * tau_at_kappa τ i := by
  have key (i' : κ) : ((if i' = i then s.β i' + c else s.β i') - weighted_integral (s.x i') I j) *
      (τ (.inl false) (.inl i') : ℝ) = (s.β i' - weighted_integral (s.x i') I j) * τ (.inl false) (.inl i') +
      if i' = i then c * τ (.inl false) (.inl i') else 0 := by
    split_ifs <;> ring
  simp [weighted_sum_indexed_norm_entropy_fiber, beta_correction_function, Fintype.sum_sum_type, zeta_measure_structure.column_update, key, sum_add_distrib, tau_at_kappa]

theorem height_invariant_under_scaling (ha : a ≠ 0)
    (h : ∀ {X : bool_or_finset_sum E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      φ.val ((a : ℚ) • T) = φ.val T - 1) (hs : s.v ≠ 0) (hs' : (s.column_update i a 1).v ≠ 0)
    (hj : #I ≤ j) :
    local_height_pairing φ (s.column_update i a 1) I j = local_height_pairing φ s I j := by
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have kernel_nonzero_2 (n : ℕ) (τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ) :
      coeff_sum_abbreviation (s.column_update i a 1) I E j n τ ≠ 0 ↔ coeff_sum_abbreviation s I E j n τ ≠ 0 := by
    rw [monomial_function_under_modification]
    exact smul_ne_zero_iff_right (pow_ne_zero _ ha')
  have key (n : ℕ) (τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ) (hp : coeff_sum_abbreviation s I E j n τ ≠ 0) :
      φ.val (coeff_sum_abbreviation (s.column_update i a 1) I E j n τ) +
        weighted_sum_indexed_norm_entropy_fiber (Λ := fun _ => κ ⊕ ρ) (beta_correction_function (s.column_update i a 1) I E j) τ =
      φ.val (coeff_sum_abbreviation s I E j n τ) + weighted_sum_indexed_norm_entropy_fiber (Λ := fun _ => κ ⊕ ρ) (beta_correction_function s I E j) τ := by
    rw [monomial_function_under_modification, val_scalar_power_subtraction φ ha' h hp, exponent_sum_under_modification]
    ring
  rw [local_height_pairing, local_height_pairing, operator_decomposition_indexed_norm_entropy_fiber, operator_decomposition_indexed_norm_entropy_fiber]
  exact le_antisymm
    (phi_upper_bound_from_pointwise φ _ _ _ _ (nonzero_height_pairing_valuation_bounds hs' hj) fun n τ hp =>
      ⟨(kernel_nonzero_2 n τ).1 hp, (key n τ ((kernel_nonzero_2 n τ).1 hp)).le⟩)
    (phi_upper_bound_from_pointwise φ _ _ _ _ (nonzero_height_pairing_valuation_bounds hs hj) fun n τ hp =>
      ⟨(kernel_nonzero_2 n τ).2 hp, (key n τ hp).ge⟩)

end column_update
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_pairing_valuation_bounds
