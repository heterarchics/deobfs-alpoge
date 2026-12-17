module
public import Proofs.matrix_submodule_membership

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace concentration_distance_and_product_bounds
open matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem unit_matrix_pivot_in_finset {n : ℕ} (h : Fintype.card ι = n + 1) : Nonempty (Option (Fin n) ≃ ι) :=
  ⟨(finSuccEquiv n).symm.trans (Fintype.equivFinOfCardEq h).symm⟩

private theorem exists_solution_zero_rhs (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.mordell_weil_lattice_step ι S (fun _ => 0) 0 X 0 := by
  induction n with
  | zero =>
    intro ι _ hι S
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
    exact ⟨0, mordell_weil_lattice_step.nil ι S _ _⟩
  | succ n ih =>
    intro ι _ hι S
    obtain ⟨e⟩ := unit_matrix_pivot_in_finset hι
    obtain ⟨X, hX⟩ := ih (Fin n) (Fintype.card_fin n) (g_S_bound (option_elim_matrix e 0) S)
    have hX' : A.mordell_weil_lattice_step (Fin n) (g_S_bound (option_elim_matrix e 0) S) (fun j => (fun _ => (0 : ℝ)) (e (some j)))
        (fun j => (0 : ι → ℕ) (e (some j)) + if (0 : Fin n → ℤ) j = 0 then 0 else 1) X 0 := by
      convert hX using 1
      funext j
      simp
    have hs := mordell_weil_lattice_step.step e 0 S (fun _ => (0 : ℝ)) 0 X 0 (fun j hj => absurd rfl hj) hX'
    exact ⟨_, by convert hs using 1; simp⟩

theorem sub_additive_bound_linear (α : ℝ) (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.mordell_weil_lattice_step ι S (fun _ => α) 0 X (α * finite_strict_complete_distance.is_pow_of_succ S) := by
  intro ι _ hι S
  obtain ⟨X, hX⟩ := exists_solution_zero_rhs (A := A) n ι hι S
  exact ⟨X, by simpa using hX.shift α⟩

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
theorem determinant_submatrix_option_decomp (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) :
    matrix_augment_identity (g.submatrix id fun i => e (some i)) *
      option_elim_matrix (option_equiv_sum_equiv e κ) (Sum.elim 0 fun k => -g k (e none)) = matrix_augment_identity g := by
  classical
  ext k x
  rcases x with i | k'
  · obtain ⟨o, rfl⟩ := e.surjective i
    cases o <;> simp [matrix_augment_identity, option_elim_matrix, option_equiv_sum_equiv, Matrix.mul_apply, Matrix.one_apply]
  · simp [matrix_augment_identity, option_elim_matrix, option_equiv_sum_equiv, Matrix.mul_apply, Matrix.one_apply]

omit [Fintype κ] in
theorem rank_submatrix_option_decomp (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) (k : κ) :
    tau_at_rho g k = (if g k (e none) = 0 then 0 else 1) + tau_at_rho (g.submatrix id fun i => e (some i)) k := by
  unfold tau_at_rho
  rw [← Equiv.sum_comp e, Fintype.sum_option]
  rfl

theorem solution_lift_via_matrix {b : κ → ℝ} {X : ℝ≥0∞} {y : ℝ} (n : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ (g : Matrix κ ι ℤ) (S : A.M.Sub (ι ⊕ κ)) (a : ι → ℝ)
      (c : κ → ℕ), (∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) →
      finite_strict_complete_distance.is_pow_of_succ (g_S_bound (matrix_augment_identity g) S) = finite_strict_complete_distance.is_pow_of_succ S →
      A.mordell_weil_lattice_step κ (g_S_bound (matrix_augment_identity g) S) b (fun k => c k + tau_at_rho g k) X y →
      ∃ X', X + A.total_log_prime_weighted_measure (matrix_augment_identity g) S ≤ X' ∧ A.mordell_weil_lattice_step (ι ⊕ κ) S (Sum.elim a b) (Sum.elim 0 c) X' y := by
  classical
  induction n with
  | zero =>
    intro ι _ hι g S a c _ _ h
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
    have ht : matrix_augment_identity g = equivalence_permutation_matrix ℤ (Equiv.emptySum ι κ).symm.symm := by
      ext k j
      rcases j with i | k'
      · exact isEmptyElim i
      · simp [matrix_augment_identity, equivalence_permutation_matrix, Matrix.one_apply, eq_comm]
    obtain ⟨h0, h1⟩ := transfer_vanishing_under_equiv (Equiv.emptySum ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert h1 using 1
    · funext j
      rcases j with i | k
      · exact isEmptyElim i
      · rfl
    · funext j
      rcases j with i | k
      · exact isEmptyElim i
      · simp [tau_at_rho]
  | succ n ih =>
    intro ι _ hι g S a c hab hlg h
    obtain ⟨e⟩ := unit_matrix_pivot_in_finset hι
    have h_zero_locus_prop : g_S_bound (matrix_augment_identity (g.submatrix id fun i => e (some i)))
        (g_S_bound (option_elim_matrix (option_equiv_sum_equiv e κ) (Sum.elim 0 fun k => -g k (e none))) S) = g_S_bound (matrix_augment_identity g) S := by
      rw [integer_map_map_comp, determinant_submatrix_option_decomp]
    have padic_val_bound := rank_map_leq (matrix_map_int_to_ring ℚ (matrix_augment_identity (g.submatrix id fun i => e (some i))))
      (g_S_bound (option_elim_matrix (option_equiv_sum_equiv e κ) (Sum.elim 0 fun k => -g k (e none))) S)
    have h_card_sum := rank_map_leq (matrix_map_int_to_ring ℚ (option_elim_matrix (option_equiv_sum_equiv e κ) (Sum.elim 0 fun k => -g k (e none)))) S
    have log_cubed_invariant : finite_strict_complete_distance.is_pow_of_succ (g_S_bound (option_elim_matrix (option_equiv_sum_equiv e κ) (Sum.elim 0 fun k => -g k (e none))) S) = finite_strict_complete_distance.is_pow_of_succ S := by
      change finite_strict_complete_distance.is_pow_of_succ (g_S_bound _ _) ≤ _ at padic_val_bound
      rw [h_zero_locus_prop, hlg] at padic_val_bound
      exact le_antisymm h_card_sum padic_val_bound
    have h_defect_zero : A.mordell_weil_lattice_step κ (g_S_bound (matrix_augment_identity (g.submatrix id fun i => e (some i)))
        (g_S_bound (option_elim_matrix (option_equiv_sum_equiv e κ) (Sum.elim 0 fun k => -g k (e none))) S)) b
        (fun k => (c k + if g k (e none) = 0 then 0 else 1) + tau_at_rho (g.submatrix id fun i => e (some i)) k) X y := by
      rw [h_zero_locus_prop]
      convert h using 1
      funext k
      rw [rank_submatrix_option_decomp e g k]
      ring
    obtain ⟨X₁, hX₁, h₁⟩ := ih (Fin n) (Fintype.card_fin n) (g.submatrix id fun i => e (some i))
      (g_S_bound (option_elim_matrix (option_equiv_sum_equiv e κ) (Sum.elim 0 fun k => -g k (e none))) S) (fun i => a (e (some i)))
      (fun k => c k + if g k (e none) = 0 then 0 else 1)
      (fun k i hki => hab k _ hki) (by rw [h_zero_locus_prop, hlg, log_cubed_invariant]) h_defect_zero
    have h_nilpotent_3 : ∀ j, (Sum.elim (0 : Fin n → ℤ) fun k => -g k (e none)) j ≠ 0 →
        Real.log |((Sum.elim (0 : Fin n → ℤ) fun k => -g k (e none)) j : ℝ)| ≤
          Sum.elim a b (option_equiv_sum_equiv e κ none) - Sum.elim a b (option_equiv_sum_equiv e κ (some j)) := by
      rintro (i | k) hj
      · simp at hj
      · have hk : g k (e none) ≠ 0 := by simpa using hj
        simpa [option_equiv_sum_equiv, abs_neg] using hab k (e none) hk
    have hsub : A.mordell_weil_lattice_step (Fin n ⊕ κ) (g_S_bound (option_elim_matrix (option_equiv_sum_equiv e κ) (Sum.elim 0 fun k => -g k (e none))) S)
        (fun j => Sum.elim a b (option_equiv_sum_equiv e κ (some j)))
        (fun j => Sum.elim (0 : ι → ℕ) c (option_equiv_sum_equiv e κ (some j)) +
          if (Sum.elim (0 : Fin n → ℤ) fun k => -g k (e none)) j = 0 then 0 else 1) X₁ y := by
      convert h₁ using 1
      · funext j
        rcases j with i | k <;> simp [option_equiv_sum_equiv]
      · funext j
        rcases j with i | k <;> simp [option_equiv_sum_equiv]
    have hs := mordell_weil_lattice_step.step (option_equiv_sum_equiv e κ) _ S (Sum.elim a b) (Sum.elim 0 c) X₁ y h_nilpotent_3 hsub
    refine ⟨A.total_log_prime_weighted_measure (option_elim_matrix (option_equiv_sum_equiv e κ) (Sum.elim 0 fun k => -g k (e none))) S + X₁, ?_, ?_⟩
    · calc X + A.total_log_prime_weighted_measure (matrix_augment_identity g) S
          = X + A.total_log_prime_weighted_measure (matrix_augment_identity (g.submatrix id fun i => e (some i)) *
              option_elim_matrix (option_equiv_sum_equiv e κ) (Sum.elim 0 fun k => -g k (e none))) S := by rw [determinant_submatrix_option_decomp]
        _ ≤ X + (A.total_log_prime_weighted_measure (matrix_augment_identity (g.submatrix id fun i => e (some i)))
              (g_S_bound (option_elim_matrix (option_equiv_sum_equiv e κ) (Sum.elim 0 fun k => -g k (e none))) S) +
            A.total_log_prime_weighted_measure (option_elim_matrix (option_equiv_sum_equiv e κ) (Sum.elim 0 fun k => -g k (e none))) S) := by
          gcongr
          exact matrix_product_measure_subadditivity_bound _ _ _
        _ ≤ X₁ + A.total_log_prime_weighted_measure (option_elim_matrix (option_equiv_sum_equiv e κ) (Sum.elim 0 fun k => -g k (e none))) S := by
          rw [← add_assoc]
          gcongr
        _ = _ := add_comm _ _
    · convert hs using 1
      rw [log_cubed_invariant]
      simp [option_equiv_sum_equiv]

open Classical in
def block_matrix_isometry (ι κ μ : Type) : Matrix (ι ⊕ (κ ⊕ μ)) (ι ⊕ μ) ℤ := Matrix.fromBlocks 1 0 0 (right_inclusion_matrix κ μ)

omit [Fintype κ] in
theorem sum_elim_weight_map_inl_inr (x : ι ⊕ μ → A.M.W) : base_tag_true A.M.W (matrix_map_int_to_ring ℚ (block_matrix_isometry ι κ μ)) x =
    Sum.elim (fun i => x (.inl i)) (Sum.elim (fun _ => 0) fun m => x (.inr m)) := by
  classical
  funext j
  rcases j with i | k | m <;>
    simp [entropy_decomposition_determinant.mulVec_apply_x, block_matrix_isometry, matrix_map_int_to_ring, right_inclusion_matrix, Fintype.sum_sum_type, Matrix.one_apply]

theorem sum_type_matrix_transpose_mul_self [DecidableEq ι] [DecidableEq μ] : (block_matrix_isometry ι κ μ).transpose * block_matrix_isometry ι κ μ = 1 := by
  ext a b
  rcases a with i | m <;> rcases b with i' | m' <;>
    simp [Matrix.mul_apply, block_matrix_isometry, right_inclusion_matrix, Matrix.one_apply, Fintype.sum_sum_type] <;>
    simp [eq_comm]

theorem fromRows_mul_sum_type_matrix [DecidableEq μ] (g : Matrix κ ι ℤ) :
    matrix_augment_identity (Matrix.fromRows g (0 : Matrix μ ι ℤ)) * block_matrix_isometry ι κ μ = Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ) := by
  classical
  ext a b
  rcases a with k | m <;> rcases b with i | m' <;>
    simp [matrix_augment_identity, block_matrix_isometry, right_inclusion_matrix, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem submodule_map_sum_type_compat (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    g_S_bound (block_matrix_isometry ι κ μ) (add_bounded_sub_properties S S') = add_bounded_sub_properties S (add_bounded_sub_properties (⊥ : A.M.Sub κ) S') := by
  apply submodule_extensionality
  intro x
  simp only [mem_map_iff_exists, mem_sub_sup, mem_bot_iff_x, sum_elim_weight_map_inl_inr]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, rfl, h2⟩
  · rintro ⟨h1, h0, h2⟩
    refine ⟨Sum.elim (fun i => x (.inl i)) (fun m => x (.inr (.inr m))), ⟨h1, h2⟩, ?_⟩
    funext j
    rcases j with i | k | m
    · rfl
    · exact (congrFun h0 k).symm
    · rfl

omit [Fintype κ] in
private theorem block_diag_matrix_vec [DecidableEq μ] (g : Matrix κ ι ℤ) (z : ι ⊕ μ → A.M.W) :
    base_tag_true A.M.W (matrix_map_int_to_ring ℚ (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ))) z =
      Sum.elim (base_tag_true A.M.W (matrix_map_int_to_ring ℚ g) fun i => z (.inl i)) fun m => z (.inr m) := by
  funext j
  rcases j with k | m <;> simp [entropy_decomposition_determinant.mulVec_apply_x, Fintype.sum_sum_type, Matrix.one_apply]

theorem block_matrix_sub_additivity [DecidableEq μ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    g_S_bound (Matrix.fromBlocks g 0 0 1) (add_bounded_sub_properties S S') = add_bounded_sub_properties (g_S_bound g S) S' := by
  apply submodule_extensionality
  intro x
  simp only [mem_map_iff_exists, mem_sub_sup, block_diag_matrix_vec]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨_, h1, rfl⟩, h2⟩
  · rintro ⟨⟨w, hw, hwx⟩, h2⟩
    refine ⟨Sum.elim w (fun m => x (.inr m)), ⟨hw, h2⟩, ?_⟩
    funext j
    rcases j with k | m
    · exact congrFun hwx k
    · rfl

private theorem equiv_reindex_apply {ι κ : Type} [Fintype ι] (e : ι ≃ κ) (x : ι → A.M.W) :
    base_tag_true A.M.W (equivalence_permutation_matrix ℚ e) x = fun k => x (e.symm k) := by
  funext k
  rw [entropy_decomposition_determinant.mulVec_apply_x, Finset.sum_eq_single (e.symm k)]
  · simp [equivalence_permutation_matrix]
  · intro i _ hi
    have hk : e i ≠ k := fun h => hi (by rw [← h]; simp)
    simp [equivalence_permutation_matrix, hk]
  · simp

theorem map_equiv_sum_assoc (S : A.M.Sub ι) (T : A.M.Sub κ) (S' : A.M.Sub μ) :
    equiv_index (Equiv.sumAssoc ι κ μ).symm (add_bounded_sub_properties S (add_bounded_sub_properties T S')) = add_bounded_sub_properties (add_bounded_sub_properties S T) S' := by
  apply submodule_extensionality
  intro x
  simp only [mem_map_iff_exists, mem_sub_sup, equiv_reindex_apply]
  constructor
  · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun j => x ((Equiv.sumAssoc ι κ μ).symm j), ⟨h1, h2, h3⟩, ?_⟩
    funext j
    simp

theorem log_sum_equals_log_product_g (g : Matrix κ ι ℤ) :
    ∑ j : κ ⊕ μ, Real.log (1 + tau_at_rho (Matrix.fromRows g (0 : Matrix μ ι ℤ)) j) = row_support_log_sum g := by
  simp [row_support_log_sum, tau_at_rho, Fintype.sum_sum_type, Finset.card_filter]
  congr!

theorem matrix_row_entry {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.mordell_weil_lattice_step (κ ⊕ μ) (add_bounded_sub_properties (g_S_bound g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.total_log_prime_weighted_measure g S ≤ X' ∧ y - row_support_log_sum g ≤ y' ∧
      A.mordell_weil_lattice_step ((ι ⊕ κ) ⊕ μ) (add_bounded_sub_properties (add_bounded_sub_properties S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := by
  classical
  have hsplit : (block_matrix_isometry ι κ μ).transpose * block_matrix_isometry ι κ μ = 1 := sum_type_matrix_transpose_mul_self
  have h_block_mul_vec_inj : Function.Injective (block_matrix_isometry ι κ μ).mulVec := by
    intro x x' hx
    have := congrArg (block_matrix_isometry ι κ μ).transpose.mulVec hx
    simpa [Matrix.mulVec_mulVec, hsplit] using this
  have hinj : Function.Injective (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ)).mulVec := by
    intro x x' hx
    have h1 : g.mulVec (fun i => x (.inl i)) = g.mulVec (fun i => x' (.inl i)) := by
      funext k
      have := congrFun hx (.inl k)
      simpa [Matrix.fromBlocks_mulVec, Function.comp_def] using this
    funext j
    rcases j with i | m
    · exact congrFun (hg h1) i
    · have := congrFun hx (.inr m)
      simpa [Matrix.fromBlocks_mulVec, Function.comp_def] using this
  have hA : g_S_bound (matrix_augment_identity (Matrix.fromRows g (0 : Matrix μ ι ℤ))) (add_bounded_sub_properties S (add_bounded_sub_properties (⊥ : A.M.Sub κ) S')) =
      g_S_bound (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ)) (add_bounded_sub_properties S S') := by
    rw [← submodule_map_sum_type_compat, integer_map_map_comp, fromRows_mul_sum_type_matrix]
  have hlg : finite_strict_complete_distance.is_pow_of_succ (g_S_bound (matrix_augment_identity (Matrix.fromRows g (0 : Matrix μ ι ℤ))) (add_bounded_sub_properties S (add_bounded_sub_properties (⊥ : A.M.Sub κ) S'))) =
      finite_strict_complete_distance.is_pow_of_succ (add_bounded_sub_properties S (add_bounded_sub_properties (⊥ : A.M.Sub κ) S')) := by
    rw [hA, integer_rank_map_eq_of_injective hinj, ← submodule_map_sum_type_compat, integer_rank_map_eq_of_injective h_block_mul_vec_inj]
  have hfb : A.total_log_prime_weighted_measure (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ)) (add_bounded_sub_properties S S') = A.total_log_prime_weighted_measure g S := by
    unfold matroid_structure_entropy_decomposition_determinant_3.total_log_prime_weighted_measure
    congr 1
    funext ℓ
    rw [measure_block_diag_add, measure_right_inverse_eq_zero ℓ (s := 1) (Matrix.one_mul (1 : Matrix μ μ ℤ)), add_zero]
  have h_measure_bound_3 : A.total_log_prime_weighted_measure g S ≤
      A.total_log_prime_weighted_measure (matrix_augment_identity (Matrix.fromRows g (0 : Matrix μ ι ℤ))) (add_bounded_sub_properties S (add_bounded_sub_properties (⊥ : A.M.Sub κ) S')) := by
    rw [← hfb, ← fromRows_mul_sum_type_matrix, ← submodule_map_sum_type_compat]
    exact (matrix_product_measure_subadditivity_bound _ _ _).trans_eq (by rw [integer_comap_eq_zero_of_left_inverse hsplit, add_zero])
  obtain ⟨y₁, hy₁, h₁⟩ := h.fiber_card (tau_at_rho (Matrix.fromRows g (0 : Matrix μ ι ℤ)))
  have hab' : ∀ j i, Matrix.fromRows g (0 : Matrix μ ι ℤ) j i ≠ 0 →
      Real.log |((Matrix.fromRows g (0 : Matrix μ ι ℤ) j i : ℤ) : ℝ)| ≤ a i - Sum.elim b a' j := by
    rintro (k | m) i hki
    · simpa using hab k i (by simpa using hki)
    · simp at hki
  obtain ⟨X', hX', h_defect_zero⟩ := solution_lift_via_matrix (b := Sum.elim b a') (X := X) (y := y₁) (Fintype.card ι) ι rfl
    (Matrix.fromRows g (0 : Matrix μ ι ℤ)) (add_bounded_sub_properties S (add_bounded_sub_properties (⊥ : A.M.Sub κ) S')) a 0 hab' hlg
    (by rw [hA, block_matrix_sub_additivity]; exact h₁)
  have hp := h_defect_zero.equiv_index (Equiv.sumAssoc ι κ μ).symm
  rw [map_equiv_sum_assoc] at hp
  refine ⟨X', y₁, (add_le_add le_rfl h_measure_bound_3).trans hX', ?_, ?_⟩
  · rw [← log_sum_equals_log_product_g g (μ := μ)]
    exact hy₁
  · convert hp using 1
    · funext j
      rcases j with (i | k) | m <;> rfl
    · funext j
      rcases j with (i | k) | m <;> rfl

end concentration_distance_and_product_bounds
end entropy_decomposition_determinant
