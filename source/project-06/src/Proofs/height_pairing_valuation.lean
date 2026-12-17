module

public import Proofs.height_pairing_invariance
public import Proofs.norm_entropy_fiber
import Proofs.single_term_polynomials
import Proofs.height_log_correction

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_pairing_valuation_bounds
open embedding_scheme_construction
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset Nat_index_type} {j : ℕ}
  (φ : valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E))

open Classical in
private def matrix_entry_function_height_pairing_valuation_bounds (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ) :
    bool_or_finset_sum E → pair_type_definition ρ' κ' I j → pair_type_definition ρ κ I j × κ' → ℤ
  | .inl false, a, ((.inl i, l), m) => if a = (.inl m, l) then q i m else 0
  | .inl true, (.inr r', l'), ((.inr r, l), _) => if l' = l then p r' r else 0
  | .inr _, a, ((_, l), m) => if a = (.inl m, l) then 1 else 0
  | _, _, _ => 0

omit [Fintype ρ] [Fintype κ] [Fintype κ'] in
open Classical in
private theorem product_entry_sum_formula {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i') (m₀ : κ') (r : ρ) (i : κ) (ω : evaluation_continuity_factorization I j) (m : κ')
    (x : bool_or_finset_sum E → pair_type_definition ρ' κ' I j) :
    ∏ v, matrix_entry_function_height_pairing_valuation_bounds p q v (x v) (encode_triple s I E j r i ω v, if v ∈ lift_to_extended_index E then m else m₀) =
      ∑ r', if x = encode_triple s' I E j r' m ω then p r' r * q i m else 0 := by
  have ho : matrix_entry_function_height_pairing_valuation_bounds p q (E := E) (.inl false) (x (.inl false)) ((.inl i, ω.approximation_step_frobenius_approximation_convergence ⊥), m) =
      if x (.inl false) = (.inl m, ω.approximation_step_frobenius_approximation_convergence ⊥) then q i m else 0 := rfl
  rcases eq_or_ne (q i m) 0 with h0 | h0
  · rw [prod_eq_zero (mem_univ (.inl false)) (by simp [encode_triple, lift_to_extended_index, ho, h0])]
    simp [h0]
  by_cases hx : ∃ r', x = encode_triple s' I E j r' m ω
  · obtain ⟨r', rfl⟩ := hx
    refine Eq.trans ?_ (sum_eq_single r' (fun _ _ h => ite_eq_right fun e => h (entropy_determinant_bounds.single_term_injective e).1.symm)
      (by simp)).symm
    simp [Fintype.prod_sum_type, encode_triple, lift_to_extended_index, matrix_entry_function_height_pairing_valuation_bounds, hq i m h0]
  · refine Eq.trans ?_ (sum_eq_zero fun r' _ => ite_eq_right fun e => hx ⟨r', e⟩).symm
    by_contra kernel_nonzero
    have h := fun v => prod_ne_zero_iff.1 kernel_nonzero v (mem_univ v)
    obtain ⟨r', hr'⟩ : ∃ r', x (.inl true) = (.inr r', ω.approximation_step_frobenius_approximation_convergence ⊥) := by
      have ht := h (.inl true)
      rcases hx' : x (.inl true) with ⟨a | r', l⟩ <;> simp [hx', encode_triple, matrix_entry_function_height_pairing_valuation_bounds] at ht
      exact ⟨r', by rw [ht.1]⟩
    refine hx ⟨r', funext ?_⟩
    rintro ((_ | _) | a)
    · exact (by simpa [encode_triple, lift_to_extended_index, ho] using h (.inl false) : _ ∧ _).1
    · exact hr'
    · simpa [encode_triple, lift_to_extended_index, matrix_entry_function_height_pairing_valuation_bounds, hq i m h0] using h (.inr a)

theorem height_bound_under_matrix_transform_height_pairing_valuation_bounds_2 {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (boolean_component_weight : s'.v = p * s.v * q) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) (hs : s.v ≠ 0)
    (hs' : s'.v ≠ 0) (hj : #I ≤ j) :
    local_height_pairing φ s' I j ≤ local_height_pairing φ s I j + φ.g (lift_to_extended_index E) * Real.log (Fintype.card κ') := by
  classical
  obtain ⟨⟨-, m₀, -⟩, -⟩ := existence_of_approximate_point_with_bound (E := E) hs' hj
  rw [← val_equals_phi_plus_log_card φ false_in_complement_finset m₀ hs hj, local_height_pairing, ← scheme_evaluation_at_base_point]
  refine val_monotone_transfer (N := product_lattice false_in_complement_finset m₀ (scheme_auxiliary_construction s I E j)) (N' := scheme_auxiliary_construction s' I E j) φ _ (matrix_entry_function_height_pairing_valuation_bounds p q)
    (fun u' u => if u'.2 = (u.2, u.1.2.2) then p u'.1 u.1.1 * q u.1.2.1 u.2 else 0)
    ?_ ?_ (existence_of_approximate_point_with_bound hs' hj) ?_
  · rintro ⟨⟨r, i, ω⟩, m⟩ x
    refine (product_entry_sum_formula p q (fun i i' h => (hq i i' h).1) m₀ r i ω m x).trans ?_
    refine Eq.trans (sum_congr rfl fun r' _ => ?_) (Fintype.sum_prod_type _).symm
    rw [sum_eq_single (m, ω) (fun _ _ h => by simp [h]) (by simp)]
    simp [scheme_auxiliary_construction]
  · rintro ⟨r', m, ω⟩
    have h : s'.v r' m = ∑ r, ∑ i, p r' r * q i m * s.v r i := by
      simp only [boolean_component_weight, Matrix.mul_apply, sum_mul, mul_right_comm _ (s.v _ _)]
      exact sum_comm
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    simp [scheme_auxiliary_construction, product_lattice, Fintype.sum_prod_type, h, ite_and]
  · rintro ⟨r', m', ω'⟩ ⟨⟨r, i, ω⟩, m⟩ h
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
    obtain ⟨h3, h4⟩ := hq _ _ (right_ne_zero_of_mul h2)
    exact sub_le_sub h4 (congrArg (scaled_entropy_integral · I j) h3).le

private theorem image_card_equivariance {A B : Type} [Fintype A] [DecidableEq B] (e : A ≃ A) {f g : A → B}
    (h : ∀ a b, f (e a) = f (e b) ↔ g a = g b) : #(univ.image f) = #(univ.image g) := by
  refine card_bij (fun b hb => g (e.symm (mem_image.1 hb).choose)) (fun _ _ => mem_image_of_mem _ (mem_univ _))
    (fun b hb b' hb' hg => ?_) fun c hc => ?_
  · rw [← (mem_image.1 hb).choose_spec.2, ← (mem_image.1 hb').choose_spec.2]
    simpa using (h _ _).2 hg
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hc
    have hm : f (e a) ∈ univ.image f := mem_image_of_mem _ (mem_univ _)
    exact ⟨_, hm, (h _ _).1 (by rw [e.apply_symm_apply, (mem_image.1 hm).choose_spec.2])⟩

theorem move_preserves_indexed_value {g : Equiv.Perm (coordinate_function_space Nat_index_type)} (hg : Renaming g I) (x : path_x Nat_index_type) :
    scaled_entropy_integral (x.move g) I j = scaled_entropy_integral x I j := by
  obtain ⟨e, he⟩ := renaming_preserves hg j
  simp only [scaled_entropy_integral, entropy_of_partition, path_x.move, image_card_equivariance e (he _)]

theorem renaming_preserves_pairing (s : zeta_function_structure Nat_index_type ρ κ) (s' : zeta_function_structure Nat_index_type ρ' κ') {g : Equiv.Perm (coordinate_function_space Nat_index_type)} (hg : Renaming g I)
    (hs : s.v ≠ 0 ∨ s'.v ≠ 0) (hj : #I ≤ j) :
    local_height_pairing φ ((s.map_tuples (path_x.move g)).eval_finset_sum_valuation_height_bounds_5 s') I j = local_height_pairing φ (s.eval_finset_sum_valuation_height_bounds_5 s') I j := by
  have := evaluation_continuity_factorization.nonempty_when_card_le_j hj
  obtain ⟨e, he⟩ := renaming_preserves hg j
  have kernel_nonzero : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (scheme_auxiliary_construction s' I E j).c u ≠ 0 :=
    hs.imp (fun h => (Function.ne_iff.1 h).imp fun _ => Function.ne_iff.1) fun h => existence_of_approximate_point_with_bound h hj
  rw [local_height_pairing, local_height_pairing, scheme_evaluation_compatibility φ s s' hj kernel_nonzero, scheme_evaluation_compatibility φ (s.map_tuples _) s' hj kernel_nonzero]
  simp only [zeta_function_structure.map_tuples, move_preserves_indexed_value hg]
  refine (growth_data_sorting_network_permutation_bounds.relation_val_equiv_eq _ e ?_ _).symm
  rintro (_ | q) a b
  · exact e.injective.eq_iff
  · exact he ..

section column_update
variable [DecidableEq κ] (s : zeta_function_structure Nat_index_type ρ κ) (i : κ) (a : ℤ) (c : ℝ)

open Classical in
private theorem update_eval_single_insert (z : bool_or_finset_sum E → pair_type_definition ρ κ I j) :
    pairing_map (s.column_update i a c) I E j z = (if (z (.inl false)).1 = .inl i then (a : ℚ) else 1) * pairing_map s I E j z := by
  simp only [pairing_map, mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i' _ => sum_congr rfl fun ω _ => ?_
  by_cases h : z = encode_triple s I E j r i' ω
  · rw [ite_eq_left (by exact h), ite_eq_left h, h]
    by_cases hi : i' = i <;> simp [zeta_function_structure.column_update, encode_triple, hi]
  · rw [ite_eq_right (by exact h), ite_eq_right h, mul_zero]

private theorem update_monomial_single_insert (n : ℕ) (τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ) :
    coeff_sum_abbreviation (s.column_update i a c) I E j n τ = (a : ℚ) ^ tau_at_kappa τ i • coeff_sum_abbreviation s I E j n τ := by
  funext z
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hz : ∀ v, complexity_card_filter (fun a : pair_type_definition ρ κ I j => a.1) (z v) = τ v
  · rw [coeff_sum_abbreviation, coeff_sum_abbreviation, weighted_count_matches_when_type_matches _ _ hz, weighted_count_matches_when_type_matches _ _ hz, tau_at_kappa, ← hz]
    simp only [power_2, update_eval_single_insert, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one, complexity_card_filter]
    congr
  · rw [coeff_sum_abbreviation, coeff_sum_abbreviation, weighted_count_zero_when_type_mismatch _ _ hz, weighted_count_zero_when_type_mismatch _ _ hz, mul_zero]

private theorem update_degree_single_insert (τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ) :
    weighted_type_sum (Λ := fun _ => κ ⊕ ρ) (beta_correction_function (s.column_update i a c) I E j) τ =
      weighted_type_sum (Λ := fun _ => κ ⊕ ρ) (beta_correction_function s I E j) τ + c * tau_at_kappa τ i := by
  have h (i' : κ) : (s.column_update i a c).β i' = s.β i' + if i' = i then c else 0 := by
    by_cases hi : i' = i <;> simp [zeta_function_structure.column_update, hi]
  have hx : (s.column_update i a c).x = s.x := rfl
  simp [weighted_type_sum, Fintype.sum_sum_type, beta_correction_function, h, hx, add_sub_right_comm, add_mul, sum_add_distrib]

theorem pairing_invariant_under_update (ha : a ≠ 0)
    (h : ∀ {X : bool_or_finset_sum E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      φ.val ((a : ℚ) • T) = φ.val T - 1) (hs : s.v ≠ 0) (hs' : (s.column_update i a 1).v ≠ 0) (hj : #I ≤ j) :
    local_height_pairing φ (s.column_update i a 1) I j = local_height_pairing φ s I j := by
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have kernel_nonzero (n τ) : coeff_sum_abbreviation (s.column_update i a 1) I E j n τ ≠ 0 ↔ coeff_sum_abbreviation s I E j n τ ≠ 0 := by
    rw [update_monomial_single_insert, smul_ne_zero_iff, and_iff_right (pow_ne_zero _ ha')]
  have complex_sign_to_zmod2 (n τ) (hτ : coeff_sum_abbreviation s I E j n τ ≠ 0) :
      φ.val (coeff_sum_abbreviation (s.column_update i a 1) I E j n τ) + weighted_type_sum (Λ := fun _ => κ ⊕ ρ) (beta_correction_function (s.column_update i a 1) I E j) τ =
        φ.val (coeff_sum_abbreviation s I E j n τ) + weighted_type_sum (Λ := fun _ => κ ⊕ ρ) (beta_correction_function s I E j) τ := by
    rw [update_monomial_single_insert, update_degree_single_insert, scalar_power_val_decrement φ ha' h hτ]
    ring
  rw [local_height_pairing, local_height_pairing, unfold_indexed_norm_entropy_fiber, unfold_indexed_norm_entropy_fiber]
  exact le_antisymm
    (entropy_bound_from_multiset_sup φ _ _ _ _ (constructed_vector_nonzero hs' hj) fun n τ hτ =>
      ⟨(kernel_nonzero n τ).1 hτ, (complex_sign_to_zmod2 n τ ((kernel_nonzero n τ).1 hτ)).le⟩)
    (entropy_bound_from_multiset_sup φ _ _ _ _ (constructed_vector_nonzero hs hj) fun n τ hτ => ⟨(kernel_nonzero n τ).2 hτ, (complex_sign_to_zmod2 n τ hτ).ge⟩)

end column_update
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_pairing_valuation_bounds
