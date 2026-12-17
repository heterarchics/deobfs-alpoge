module

public import Proofs.matrix_submodule_lattice

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace concentration_distance_and_product_bounds
open adelic_structure
variable {A : adelic_structure} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem partial_rref_pivot_exists {n : ℕ} (h : Fintype.card ι = n + 1) : Nonempty (Option (Fin n) ≃ ι) :=
  ⟨Fintype.equivOfCardEq (by rw [Fintype.card_option, Fintype.card_fin, h])⟩

theorem constant_coefficient (α : ℝ) (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.sub_elimination_relation ι S (fun _ => α) 0 X (α * finite_strict_complete_distance.log_cubed_bound S) := by
  induction n with
  | zero =>
    intro ι _ hι S
    have := Fintype.card_eq_zero_iff.1 hι
    refine ⟨0, ?_⟩
    rw [submodule_eq_bot_of_isEmpty_matrix_rank_submodule_2 S, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, mul_zero]
    exact sub_elimination_relation.nil ι _ _ _
  | succ n ih =>
    intro ι _ hι S
    obtain ⟨e⟩ := partial_rref_pivot_exists hι
    obtain ⟨X, hX⟩ := ih (Fin n) (Fintype.card_fin n) (mapped_sub (option_elim_matrix e 0) S)
    have reduce_polynomial_identity_to_S := sub_elimination_relation.step e 0 S (fun _ => α) 0 X _ (fun j hj => absurd rfl hj) hX
    refine ⟨A.total_log_prime_weighted_measure (option_elim_matrix e 0) S + X, ?_⟩
    convert reduce_polynomial_identity_to_S using 1
    simp
    ring

def tau_at_rho (g : Matrix κ ι ℤ) (k : κ) : ℕ := ∑ i, if g k i = 0 then 0 else 1

open Classical in
def matrix_augment_identity {ι κ : Type} (g : Matrix κ ι ℤ) : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols g (1 : Matrix κ κ ℤ)

def option_equiv_sum_equiv {ι ι' : Type} (e : Option ι' ≃ ι) (κ : Type) : Option (ι' ⊕ κ) ≃ ι ⊕ κ where
  toFun o := o.elim (.inl (e none)) (Sum.map (fun i => e (some i)) id)
  invFun := Sum.elim (fun i => (e.symm i).map .inl) fun k => some (.inr k)
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · obtain ⟨o, rfl⟩ := e.surjective i
      cases o <;> simp
    · simp

omit [Fintype ι] in
theorem determinant_factorization_option (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) :
    matrix_augment_identity (g.submatrix id fun i => e (some i)) *
      option_elim_matrix (option_equiv_sum_equiv e κ) (Sum.elim 0 fun k => -g k (e none)) = matrix_augment_identity g := by
  classical
  ext k j
  rcases j with i | k'
  · obtain ⟨o, rfl⟩ := e.surjective i
    cases o <;> simp [Matrix.mul_apply, matrix_augment_identity, option_elim_matrix, option_equiv_sum_equiv, Matrix.one_apply]
  · simp [Matrix.mul_apply, matrix_augment_identity, option_elim_matrix, option_equiv_sum_equiv, Matrix.one_apply]

omit [Fintype κ] in
theorem row_norm_decomposition_option (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) (k : κ) :
    tau_at_rho g k = (if g k (e none) = 0 then 0 else 1) + tau_at_rho (g.submatrix id fun i => e (some i)) k := by
  rw [tau_at_rho, ← e.sum_comp, Fintype.sum_option]
  rfl

theorem lifting_bound_option_index {b : κ → ℝ} {X : ℝ≥0∞} {y : ℝ} (n : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ (g : Matrix κ ι ℤ) (S : A.M.Sub (ι ⊕ κ)) (a : ι → ℝ)
      (c : κ → ℕ), (∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) →
      finite_strict_complete_distance.log_cubed_bound (mapped_sub (matrix_augment_identity g) S) = finite_strict_complete_distance.log_cubed_bound S →
      A.sub_elimination_relation κ (mapped_sub (matrix_augment_identity g) S) b (fun k => c k + tau_at_rho g k) X y →
      ∃ X', X + A.total_log_prime_weighted_measure (matrix_augment_identity g) S ≤ X' ∧ A.sub_elimination_relation (ι ⊕ κ) S (Sum.elim a b) (Sum.elim 0 c) X' y := by
  induction n with
  | zero =>
    intro ι _ hι g S a c _ _ h
    have := Fintype.card_eq_zero_iff.1 hι
    have ht : matrix_augment_identity g = equivalence_permutation_matrix ℤ (Equiv.emptySum ι κ).symm.symm := by
      ext k j
      rcases j with i | k'
      · exact isEmptyElim i
      · by_cases hk : k = k' <;> simp [matrix_augment_identity, equivalence_permutation_matrix, hk, eq_comm]
    obtain ⟨h0, h_defect_zero⟩ := equiv_reindex_defect_zero (Equiv.emptySum ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert h_defect_zero using 1 <;> funext j <;> rcases j with i | k
    exacts [isEmptyElim i, rfl, isEmptyElim i, by simp [tau_at_rho]]
  | succ n ih =>
    intro ι _ hι g S a c hab hlg h
    obtain ⟨e⟩ := partial_rref_pivot_exists hι
    set p := option_elim_matrix (option_equiv_sum_equiv e κ) (Sum.elim 0 fun k => -g k (e none)) with hp
    set g' := g.submatrix id fun i => e (some i) with hg'
    have hmul : matrix_augment_identity g' * p = matrix_augment_identity g := determinant_factorization_option e g
    have h_zero_locus_prop : mapped_sub (matrix_augment_identity g') (mapped_sub p S) = mapped_sub (matrix_augment_identity g) S := by rw [pullback_compose, hmul]
    have h_log_cubed_eq_2 : finite_strict_complete_distance.log_cubed_bound (mapped_sub p S) = finite_strict_complete_distance.log_cubed_bound S := by
      refine le_antisymm (rank_le_of_map _ S) ?_
      rw [← hlg, ← h_zero_locus_prop]
      exact rank_le_of_map _ _
    obtain ⟨X₁, hX, h_defect_zero⟩ := ih (Fin n) (Fintype.card_fin n) g' (mapped_sub p S) (fun i => a (e (some i)))
      (fun k => c k + if g k (e none) = 0 then 0 else 1) (fun k i => hab k _) (by rw [h_zero_locus_prop, hlg, h_log_cubed_eq_2])
      (by
        rw [h_zero_locus_prop]
        convert h using 2 with k
        rw [row_norm_decomposition_option e g k, add_assoc])
    have reduce_polynomial_identity_to_S := sub_elimination_relation.step (option_equiv_sum_equiv e κ) (Sum.elim 0 fun k => -g k (e none)) S (Sum.elim a b)
      (Sum.elim 0 c) X₁ y
      (by rintro (i | k) hj
          · exact absurd rfl hj
          · simpa [option_equiv_sum_equiv] using hab k (e none) (by simpa using hj))
      (by convert h_defect_zero using 1 <;> funext j <;> cases j <;> simp [option_equiv_sum_equiv])
    refine ⟨A.total_log_prime_weighted_measure p S + X₁, ?_, ?_⟩
    · calc X + A.total_log_prime_weighted_measure (matrix_augment_identity g) S
          ≤ X + (A.total_log_prime_weighted_measure (matrix_augment_identity g') (mapped_sub p S) + A.total_log_prime_weighted_measure p S) := by
            rw [← hmul]
            exact add_le_add_right (defect_subadditive_mul _ _ S) _
        _ = A.total_log_prime_weighted_measure p S + (X + A.total_log_prime_weighted_measure (matrix_augment_identity g') (mapped_sub p S)) := by ring
        _ ≤ _ := add_le_add_right hX _
    · rw [← hp, h_log_cubed_eq_2] at reduce_polynomial_identity_to_S
      simpa [option_equiv_sum_equiv] using reduce_polynomial_identity_to_S

open Classical in
def block_matrix_isometry (ι κ μ : Type) : Matrix (ι ⊕ (κ ⊕ μ)) (ι ⊕ μ) ℤ := Matrix.fromBlocks 1 0 0 (right_inclusion_matrix κ μ)

omit [Fintype κ] in
theorem block_matrix_mulVec_decomposition (x : ι ⊕ μ → A.M.W) : base_tag_true A.M.W (matrix_map_int_to_ring ℚ (block_matrix_isometry ι κ μ)) x =
    Sum.elim (fun i => x (.inl i)) (Sum.elim (fun _ => 0) fun m => x (.inr m)) := by
  classical
  funext j
  rcases j with i | k | m <;> simp [mulVec_apply_x, block_matrix_isometry, right_inclusion_matrix, Matrix.one_apply]

theorem block_matrix_isometry_identity [DecidableEq ι] [DecidableEq μ] : (block_matrix_isometry ι κ μ).transpose * block_matrix_isometry ι κ μ = 1 := by
  classical
  ext j j'
  rcases j with i | m <;> rcases j' with i' | m' <;>
    simp [Matrix.mul_apply, block_matrix_isometry, right_inclusion_matrix, Matrix.one_apply, eq_comm]

theorem block_matrix_row_extension [DecidableEq μ] (g : Matrix κ ι ℤ) :
    matrix_augment_identity (Matrix.fromRows g (0 : Matrix μ ι ℤ)) * block_matrix_isometry ι κ μ = Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ) := by
  classical
  ext j j'
  rcases j with k | m <;> rcases j' with i' | m' <;>
    simp [Matrix.mul_apply, matrix_augment_identity, block_matrix_isometry, right_inclusion_matrix, Matrix.one_apply, eq_comm]

theorem block_matrix_sub_action (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    mapped_sub (block_matrix_isometry ι κ μ) (sub_equiv_congr S S') = sub_equiv_congr S (sub_equiv_congr (⊥ : A.M.Sub κ) S') := by
  refine sub_ext_of_mem_iff fun z => ?_
  simp only [mem_sub_map, mem_sub_sup, mem_submodule_bot_iff, block_matrix_mulVec_decomposition]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨hx, rfl, hx'⟩
  · rintro ⟨hz, h0, hz'⟩
    refine ⟨Sum.elim (fun i => z (.inl i)) fun m => z (.inr (.inr m)), ⟨hz, hz'⟩, funext fun j => ?_⟩
    rcases j with i | k | m
    exacts [rfl, (congrFun h0 k).symm, rfl]

theorem matrix_action_from_blocks [DecidableEq μ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    mapped_sub (Matrix.fromBlocks g 0 0 1) (sub_equiv_congr S S') = sub_equiv_congr (mapped_sub g S) S' := by
  have hact : ∀ x : ι ⊕ μ → A.M.W, base_tag_true A.M.W (matrix_map_int_to_ring ℚ (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ))) x =
      Sum.elim (base_tag_true A.M.W (matrix_map_int_to_ring ℚ g) fun i => x (.inl i)) fun m => x (.inr m) := by
    intro x
    funext j
    cases j <;> simp [mulVec_apply_x, Matrix.one_apply]
  refine sub_ext_of_mem_iff fun z => ?_
  simp only [mem_sub_map, mem_sub_sup, hact]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨_, hx, rfl⟩, hx'⟩
  · rintro ⟨⟨x, hx, e⟩, hz'⟩
    refine ⟨Sum.elim x fun m => z (.inr m), ⟨hx, hz'⟩, funext fun j => ?_⟩
    rcases j with k | m
    exacts [congrFun e k, rfl]

theorem subspace_assoc_reindex (S : A.M.Sub ι) (T : A.M.Sub κ) (S' : A.M.Sub μ) :
    bounded_equiv (Equiv.sumAssoc ι κ μ).symm (sub_equiv_congr S (sub_equiv_congr T S')) = sub_equiv_congr (sub_equiv_congr S T) S' := by
  have hact : ∀ x : ι ⊕ (κ ⊕ μ) → A.M.W, base_tag_true A.M.W (equivalence_permutation_matrix ℚ (Equiv.sumAssoc ι κ μ).symm) x =
      fun j => x (Equiv.sumAssoc ι κ μ j) := by
    classical
    intro x
    funext j
    simp only [mulVec_apply_x, equivalence_permutation_matrix, Equiv.symm_apply_eq, ite_smul, one_smul, zero_smul]
    simp
  refine sub_ext_of_mem_iff fun z => ?_
  simp only [mem_sub_map, mem_sub_sup, hact]
  constructor
  · rintro ⟨x, ⟨h₁, h₂, h₃⟩, rfl⟩
    exact ⟨⟨h₁, h₂⟩, h₃⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨fun j => z ((Equiv.sumAssoc ι κ μ).symm j), ⟨h₁, h₂, h₃⟩, funext fun j => by simp⟩

theorem log_sum_row_extension (g : Matrix κ ι ℤ) :
    ∑ j : κ ⊕ μ, Real.log (1 + tau_at_rho (Matrix.fromRows g (0 : Matrix μ ι ℤ)) j) = row_support_log_sum g := by
  simp [row_support_log_sum, tau_at_rho, Fintype.sum_sum_type, Finset.card_filter, ite_not]
  congr!

theorem encoding_to {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.sub_elimination_relation (κ ⊕ μ) (sub_equiv_congr (mapped_sub g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.total_log_prime_weighted_measure g S ≤ X' ∧ y - row_support_log_sum g ≤ y' ∧
      A.sub_elimination_relation ((ι ⊕ κ) ⊕ μ) (sub_equiv_congr (sub_equiv_congr S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := by
  classical
  set t : Matrix (κ ⊕ μ) (ι ⊕ (κ ⊕ μ)) ℤ := matrix_augment_identity (Matrix.fromRows g 0) with ht
  have hnew : mapped_sub t (sub_equiv_congr S (sub_equiv_congr ⊥ S')) = sub_equiv_congr (mapped_sub g S) S' := by
    rw [← block_matrix_sub_action, pullback_compose, block_matrix_row_extension, matrix_action_from_blocks]
  have hlg : finite_strict_complete_distance.log_cubed_bound (mapped_sub t (sub_equiv_congr S (sub_equiv_congr ⊥ S'))) = finite_strict_complete_distance.log_cubed_bound (sub_equiv_congr S (sub_equiv_congr (⊥ : A.M.Sub κ) S')) := by
    rw [hnew, finite_strict_complete_distance.entropy_of_sum_add, finite_strict_complete_distance.entropy_of_sum_add, finite_strict_complete_distance.entropy_of_sum_add, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, zero_add, rank_pullback_injective hg]
  have h_measure_bound_2 : A.total_log_prime_weighted_measure g S ≤ A.total_log_prime_weighted_measure t (sub_equiv_congr S (sub_equiv_congr ⊥ S')) := by
    calc A.total_log_prime_weighted_measure g S = A.total_log_prime_weighted_measure (t * block_matrix_isometry ι κ μ) (sub_equiv_congr S S') := by
          simp [ht, block_matrix_row_extension, total_log_prime_weighted_measure, smith_normal_form_block_diagonal, valuation_of_inverse_zero _ (Matrix.one_mul 1)]
      _ ≤ _ := defect_subadditive_mul _ _ _
      _ = _ := by rw [defect_zero_of_split block_matrix_isometry_identity, add_zero, block_matrix_sub_action]
  obtain ⟨y', hy, h_factorization_11⟩ := h.fiber_card (tau_at_rho (Matrix.fromRows g 0))
  rw [log_sum_row_extension] at hy
  rw [← hnew] at h_factorization_11
  obtain ⟨X', hX, h_defect_zero⟩ := lifting_bound_option_index _ ι rfl (Matrix.fromRows g 0) _ a 0
    (by rintro (k | m) i hi
        exacts [hab k i hi, absurd rfl hi]) hlg h_factorization_11
  refine ⟨X', y', (add_le_add_right h_measure_bound_2 _).trans hX, hy, ?_⟩
  have := h_defect_zero.bounded_equiv (Equiv.sumAssoc ι κ μ).symm
  rw [subspace_assoc_reindex] at this
  convert this using 1 <;> funext j <;> rcases j with (i | k) | m <;> rfl

end concentration_distance_and_product_bounds
end entropy_decomposition_determinant
