module
public import Proofs.word_quotient
public import Proofs.subadditive_bound_iteration

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_word_quotient_entropy
open matroid_structure_entropy_decomposition_determinant_3

variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem smul_invariant_matrix_word_quotient_entropy_3 {q : ℤ} (hq : q ≠ 0) (g : Matrix κ ι ℤ) : row_support_log_sum (q • g) = row_support_log_sum g := by
  simp only [row_support_log_sum, Matrix.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hq, false_or]

theorem submatrix_invariant (g : Matrix κ ι ℤ) (f : κ' ≃ κ) : row_support_log_sum (g.submatrix f id) = row_support_log_sum g :=
  Fintype.sum_equiv f _ _ fun _ => rfl

theorem fromRows_additive_matrix_word_quotient_entropy (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    row_support_log_sum (Matrix.fromRows g g') = row_support_log_sum g + row_support_log_sum g' := by
  simp only [row_support_log_sum, Fintype.sum_sum_type]
  rfl

private theorem filter_card_sum_inl {p : ι ⊕ ι' → Prop} {q : ι → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (hl : ∀ i, p (.inl i) ↔ q i) (hr : ∀ i, ¬ p (.inr i)) :
    (@Finset.filter _ p dp Finset.univ).card = (@Finset.filter _ q dq Finset.univ).card := by
  have e : @Finset.filter _ p dp Finset.univ = (@Finset.filter _ q dq Finset.univ).map Function.Embedding.inl := by
    ext j
    rcases j with i | i <;> simp [hl, hr]
  rw [e, Finset.card_map]

private theorem filter_card_sum_inr {p : ι' ⊕ ι → Prop} {q : ι → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (hl : ∀ i, ¬ p (.inl i)) (hr : ∀ i, p (.inr i) ↔ q i) :
    (@Finset.filter _ p dp Finset.univ).card = (@Finset.filter _ q dq Finset.univ).card := by
  have e : @Finset.filter _ p dp Finset.univ = (@Finset.filter _ q dq Finset.univ).map Function.Embedding.inr := by
    ext j
    rcases j with i | i <;> simp [hl, hr]
  rw [e, Finset.card_map]

theorem fromBlocks_additive (g : Matrix κ ι ℤ) (g' : Matrix κ' ι' ℤ) :
    row_support_log_sum (Matrix.fromBlocks g 0 0 g') = row_support_log_sum g + row_support_log_sum g' := by
  simp only [row_support_log_sum, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · exact congrArg (fun n : ℕ => Real.log (1 + (n : ℝ)))
      (filter_card_sum_inl (fun i => by exact Iff.rfl) (fun i => by simp))
  · exact congrArg (fun n : ℕ => Real.log (1 + (n : ℝ)))
      (filter_card_sum_inr (fun i => by simp) (fun i => by exact Iff.rfl))

theorem identity_matrix_matrix_word_quotient_entropy_3 [DecidableEq ι] : row_support_log_sum (1 : Matrix ι ι ℤ) = Fintype.card ι * Real.log 2 := by
  have e : ∀ k : ι, ({i | (1 : Matrix ι ι ℤ) k i ≠ 0} : Finset ι) = {k} := fun k => by
    ext i; simp [Matrix.one_apply, eq_comm]
  simp only [row_support_log_sum, e, Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

theorem identity_matrix_mulVec_injective [DecidableEq ι] : Function.Injective (1 : Matrix ι ι ℤ).mulVec := fun x y h => by
  simpa only [Matrix.one_mulVec] using h

omit [Fintype κ] [Fintype κ'] in
private theorem mulVec_injective_submatrix_equiv {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (f : κ' ≃ κ) :
    Function.Injective (g.submatrix f id).mulVec := fun x y h => hg <| funext fun k => by
  simpa [Matrix.mulVec, dotProduct] using congrFun h (f.symm k)

structure matrix_word_data (A : matroid_structure_entropy_decomposition_determinant_3) : Type 1 where
  {ι : Type}
  {κ₁ : Type}
  {κ₂ : Type}
  [fin : Fintype ι]
  [vanishing_eventually : Fintype κ₁]
  [h_nonzero_vanishing : Fintype κ₂]
  S : A.M.Sub ι
  word : A.sub_module_closure_inductive S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  R : ℕ
  one_le : 1 ≤ R
  bound : ∀ k i, (g k i).natAbs ≤ R
attribute [instance] matrix_word_data.fin matrix_word_data.vanishing_eventually matrix_word_data.h_nonzero_vanishing

namespace matrix_word_data
variable (p p' : matrix_word_data A)

theorem word_membership_preserved : A.sub_module_closure_inductive (g_S_bound p.g p.S) := good_closed_under_matrix_map _ p.word
def extract_from_word : matroid_isomorphism A := zmod_char_group_homomorphism p.S p.word
def combine_terms : matroid_isomorphism A :=
  zmod_char_group_homomorphism (submodule_map_sum_elim_zero (g_S_bound p.g p.S)) (good_closed_under_matrix_map _ p.word_membership_preserved) + zmod_char_group_homomorphism (flat (g_S_bound p.g p.S)) (good_closed_under_matrix_preimage _ p.word_membership_preserved)
def val : ℝ := A.delta_i p.g p.S + A.delta_i (left_inclusion_matrix p.κ₁ p.κ₂) (g_S_bound p.g p.S) - finite_strict_complete_distance.theta_log_map p.S * Real.log p.R - row_support_log_sum p.g

def scaling (q : ℕ) (hq : 1 ≤ q) : matrix_word_data A where
  S := p.S
  word := p.word
  g := (q : ℤ) • p.g
  inj x y h := p.inj <| smul_right_injective _ (show (q : ℤ) ≠ 0 by omega) <| by
    simpa only [Matrix.smul_mulVec] using h
  R := q * p.R
  one_le := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by have := p.one_le; omega))
  bound k i := by
    simpa only [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] using
      Nat.mul_le_mul_left q (p.bound k i)

private theorem val_decomposition_galois_approximation_scaling {X : A.M.Sub (p.κ₁ ⊕ p.κ₂)} (e : g_S_bound p.g p.S = X) (h : A.sub_module_closure_inductive X) :
    p.combine_terms = zmod_char_group_homomorphism (submodule_map_sum_elim_zero X) (good_closed_under_matrix_map _ h) + zmod_char_group_homomorphism (flat X) (good_closed_under_matrix_preimage _ h) := by
  subst e; rfl

theorem scale_preserves_galois_approximation_scaling_3 (q : ℕ) (hq : 1 ≤ q) : (p.scaling q hq).combine_terms = p.combine_terms :=
  ((p.scaling q hq).val_decomposition_galois_approximation_scaling (matrix_smul_nonzero_eq (show (q : ℤ) ≠ 0 by omega) p.g p.S) p.word_membership_preserved).trans rfl

theorem scale_preserves_val_galois_approximation_scaling_3 (q : ℕ) (hq : 1 ≤ q) : (p.scaling q hq).val = p.val := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hR : (p.R : ℝ) ≠ 0 := by exact_mod_cast (show p.R ≠ 0 by have := p.one_le; omega)
  show A.delta_i ((q : ℤ) • p.g) p.S + A.delta_i (left_inclusion_matrix p.κ₁ p.κ₂) (g_S_bound ((q : ℤ) • p.g) p.S) -
      finite_strict_complete_distance.theta_log_map p.S * Real.log ((q * p.R : ℕ) : ℝ) - row_support_log_sum ((q : ℤ) • p.g) = p.val
  rw [height_scalar_mul_add_log hq p.inj p.word, matrix_smul_nonzero_eq (show (q : ℤ) ≠ 0 by omega), smul_invariant_matrix_word_quotient_entropy_3 (show (q : ℤ) ≠ 0 by omega),
    Nat.cast_mul, Real.log_mul hq' hR, val]
  ring

abbrev row_at_label : (p.κ₁ ⊕ p.κ₂) ⊕ p'.κ₁ ⊕ p'.κ₂ ≃ (p.κ₁ ⊕ p'.κ₁) ⊕ p.κ₂ ⊕ p'.κ₂ := .sumSumSumComm _ _ _ _

theorem block_diagonal_submatrix_mulVec_injective : Function.Injective ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.row_at_label p').symm id).mulVec := by
  intro x y h
  have h₁ := mulVec_injective_submatrix_equiv (g := Matrix.fromBlocks p.g 0 0 p'.g) (fun x y h => ?_) (p.row_at_label p').symm h
  · exact h₁
  rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at h
  simp only [Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at h
  have l : x ∘ Sum.inl = y ∘ Sum.inl := p.inj (funext fun k => congrFun h (Sum.inl k))
  have r : x ∘ Sum.inr = y ∘ Sum.inr := p'.inj (funext fun k => congrFun h (Sum.inr k))
  funext j
  cases j with
  | inl i => exact congrFun l i
  | inr i => exact congrFun r i

def add (h : p'.R = p.R) : matrix_word_data A where
  S := finsum_is_O_of_each_is_O p.S p'.S
  word := good_closed_under_sum_type p.word p'.word
  g := (Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.row_at_label p').symm id
  inj := p.block_diagonal_submatrix_mulVec_injective p'
  R := p.R
  one_le := p.one_le
  bound k i := by
    simp only [Matrix.submatrix_apply, id]
    generalize (p.row_at_label p').symm k = k'
    rcases k' with k' | k' <;> rcases i with i | i
    · exact p.bound k' i
    · simp
    · simp
    · exact h ▸ p'.bound k' i

theorem add_g_S_eq (h : p'.R = p.R) :
    g_S_bound (p.add p' h).g (p.add p' h).S = perm_2 (p.row_at_label p') (finsum_is_O_of_each_is_O (g_S_bound p.g p.S) (g_S_bound p'.g p'.S)) := by
  show g_S_bound ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.row_at_label p').symm id) (finsum_is_O_of_each_is_O p.S p'.S) = _
  rw [matrix_submatrix_eq_comap, block_matrix_sub_additivity]

theorem add_additive (h : p'.R = p.R) : (p.add p' h).combine_terms = p.combine_terms + p'.combine_terms := by
  have e₁ : submodule_map_sum_elim_zero (g_S_bound (p.add p' h).g (p.add p' h).S) = finsum_is_O_of_each_is_O (submodule_map_sum_elim_zero (g_S_bound p.g p.S)) (submodule_map_sum_elim_zero (g_S_bound p'.g p'.S)) :=
    (congrArg submodule_map_sum_elim_zero (p.add_g_S_eq p' h)).trans (flat_commutes_with_sum_sum_comm _ _)
  have e₂ : flat (g_S_bound (p.add p' h).g (p.add p' h).S) = finsum_is_O_of_each_is_O (flat (g_S_bound p.g p.S)) (flat (g_S_bound p'.g p'.S)) :=
    (congrArg flat (p.add_g_S_eq p' h)).trans (flat_commutes_with_disjoint_union _ _)
  calc (p.add p' h).combine_terms
      = zmod_char_group_homomorphism (finsum_is_O_of_each_is_O (submodule_map_sum_elim_zero (g_S_bound p.g p.S)) (submodule_map_sum_elim_zero (g_S_bound p'.g p'.S)))
          (good_closed_under_sum_type (good_closed_under_matrix_map _ p.word_membership_preserved) (good_closed_under_matrix_map _ p'.word_membership_preserved)) +
        zmod_char_group_homomorphism (finsum_is_O_of_each_is_O (flat (g_S_bound p.g p.S)) (flat (g_S_bound p'.g p'.S)))
          (good_closed_under_sum_type (good_closed_under_matrix_preimage _ p.word_membership_preserved) (good_closed_under_matrix_preimage _ p'.word_membership_preserved)) :=
        congrArg₂ (· + ·) (quotient_congruence e₁ _ _) (quotient_congruence e₂ _ _)
    _ = p.combine_terms + p'.combine_terms := by
        rw [mk_word_add_mk_word (good_closed_under_matrix_map _ p.word_membership_preserved) (good_closed_under_matrix_map _ p'.word_membership_preserved),
          mk_word_add_mk_word (good_closed_under_matrix_preimage _ p.word_membership_preserved) (good_closed_under_matrix_preimage _ p'.word_membership_preserved)]
        exact add_add_add_comm _ _ _ _

theorem sum_decomposition_galois_approximation_scaling : left_inclusion_matrix (p.κ₁ ⊕ p'.κ₁) (p.κ₂ ⊕ p'.κ₂) =
    (Matrix.fromBlocks (left_inclusion_matrix p.κ₁ p.κ₂) 0 0 (left_inclusion_matrix p'.κ₁ p'.κ₂)).submatrix (Equiv.refl _).symm (p.row_at_label p').symm := by
  ext i j
  rcases i with i | i <;> rcases j with (j | j) | (j | j) <;>
    simp [left_inclusion_matrix, Equiv.sumSumSumComm, Matrix.fromBlocks] <;> split_ifs <;> simp_all

theorem val_map_add (h : p'.R = p.R) : (p.add p' h).val = p.val + p'.val := by
  have t₁ : A.delta_i (p.add p' h).g (p.add p' h).S = A.delta_i p.g p.S + A.delta_i p'.g p'.S := by
    have e := height_submatrix_equiv (Equiv.refl _) (p.row_at_label p') (Matrix.fromBlocks p.g 0 0 p'.g) (finsum_is_O_of_each_is_O p.S p'.S)
    rw [map_equiv_refl, height_block_diagonal_additive_matrix_word_quotient_entropy _ _ p.word p'.word] at e
    exact e
  have t₂ : A.delta_i (left_inclusion_matrix (p.add p' h).κ₁ (p.add p' h).κ₂) (g_S_bound (p.add p' h).g (p.add p' h).S) =
      A.delta_i (left_inclusion_matrix p.κ₁ p.κ₂) (g_S_bound p.g p.S) + A.delta_i (left_inclusion_matrix p'.κ₁ p'.κ₂) (g_S_bound p'.g p'.S) := by
    have e := height_submatrix_equiv (p.row_at_label p') (Equiv.refl _)
      (Matrix.fromBlocks (left_inclusion_matrix p.κ₁ p.κ₂) 0 0 (left_inclusion_matrix p'.κ₁ p'.κ₂)) (finsum_is_O_of_each_is_O (g_S_bound p.g p.S) (g_S_bound p'.g p'.S))
    rw [height_block_diagonal_additive_matrix_word_quotient_entropy _ _ p.word_membership_preserved p'.word_membership_preserved, ← sum_decomposition_galois_approximation_scaling, ← add_g_S_eq p p' h] at e
    exact e
  have l : finite_strict_complete_distance.theta_log_map (p.add p' h).S = finite_strict_complete_distance.theta_log_map p.S + finite_strict_complete_distance.theta_log_map p'.S := finite_strict_complete_distance.rank_direct_sum_additive p.S p'.S
  have m : row_support_log_sum (p.add p' h).g = row_support_log_sum p.g + row_support_log_sum p'.g :=
    (submatrix_invariant _ (p.row_at_label p').symm).trans (fromBlocks_additive _ _)
  have r : ((p.add p' h).R : ℝ) = p.R := rfl
  simp only [val, t₁, t₂, l, m, r, h]
  ring

end matrix_word_data

def growth_bound_structure (a b : matroid_isomorphism A) (v : ℝ) : Prop := ∃ p : matrix_word_data A, p.extract_from_word = a ∧ p.combine_terms = b ∧ v ≤ p.val

theorem growth_bound_structure.mono {a b : matroid_isomorphism A} {v v' : ℝ} (h : growth_bound_structure a b v) (boolean_component_weight : v' ≤ v) : growth_bound_structure a b v' :=
  let ⟨p, h₁, h₂, h₃⟩ := h
  ⟨p, h₁, h₂, boolean_component_weight.trans h₃⟩

theorem growth_bound_structure.add {a b a' b' : matroid_isomorphism A} {v v' : ℝ} (h : growth_bound_structure a b v) (h' : growth_bound_structure a' b' v') : growth_bound_structure (a + a') (b + b') (v + v') := by
  obtain ⟨p, rfl, rfl, boolean_component_weight⟩ := h
  obtain ⟨p', rfl, rfl, hv'⟩ := h'
  have hR : (p'.scaling p.R p.one_le).R = (p.scaling p'.R p'.one_le).R := Nat.mul_comm _ _
  refine ⟨(p.scaling p'.R p'.one_le).add (p'.scaling p.R p.one_le) hR, ?_, ?_, ?_⟩
  · exact mk_word_add_mk_word p.word p'.word _
  · rw [matrix_word_data.add_additive, matrix_word_data.scale_preserves_galois_approximation_scaling_3, matrix_word_data.scale_preserves_galois_approximation_scaling_3]
  · rw [matrix_word_data.val_map_add, matrix_word_data.scale_preserves_val_galois_approximation_scaling_3, matrix_word_data.scale_preserves_val_galois_approximation_scaling_3]
    linarith

private theorem log_max_n_one_eq_log_n (n : ℕ) : Real.log ((max 1 n : ℕ) : ℝ) = Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [max_eq_right hn]

theorem growth_bound_structure.g_S_bound {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) :
    growth_bound_structure (zmod_char_group_homomorphism S h) (zmod_char_group_homomorphism (matroid_structure_entropy_decomposition_determinant_3.g_S_bound g S) (good_closed_under_matrix_map _ h)) (A.delta_i g S - finite_strict_complete_distance.theta_log_map S * Real.log (matrix_max_abs_entry g) - row_support_log_sum g) := by
  let f : κ ⊕ Empty ≃ κ := Equiv.sumEmpty κ Empty
  let p : matrix_word_data A :=
    { S := S
      word := h
      g := g.submatrix f id
      inj := mulVec_injective_submatrix_equiv hg f
      R := max 1 (matrix_max_abs_entry g)
      one_le := le_max_left _ _
      bound := fun k i => le_max_of_le_right
        (Finset.le_sup (f := fun q : κ × ι => (g q.1 q.2).natAbs) (Finset.mem_univ (f k, i))) }
  have hI : matroid_structure_entropy_decomposition_determinant_3.g_S_bound p.g p.S = perm_2 f.symm (matroid_structure_entropy_decomposition_determinant_3.g_S_bound g S) := matrix_submatrix_eq_comap g f.symm S
  have e₁ : submodule_map_sum_elim_zero (matroid_structure_entropy_decomposition_determinant_3.g_S_bound p.g p.S) = matroid_structure_entropy_decomposition_determinant_3.g_S_bound g S := by
    rw [hI]
    refine submodule_extensionality fun y => ?_
    rw [sub_sum_inl_mem_iff]
    constructor
    · rintro ⟨z, hz⟩
      exact (mem_reindex_iff_comp.1 hz : _)
    · intro hy
      exact ⟨isEmptyElim, mem_reindex_iff_comp.2 hy⟩
  refine ⟨p, rfl, ?_, ?_⟩
  · show zmod_char_group_homomorphism (submodule_map_sum_elim_zero (matroid_structure_entropy_decomposition_determinant_3.g_S_bound p.g p.S)) _ + zmod_char_group_homomorphism (flat (matroid_structure_entropy_decomposition_determinant_3.g_S_bound p.g p.S)) _ = _
    rw [empty_index_map_is_zero (good_closed_under_matrix_preimage _ p.word_membership_preserved), add_zero, quotient_congruence e₁ _ (good_closed_under_matrix_map _ h)]
  · have t : A.delta_i p.g p.S = A.delta_i g S := by
      have e := height_submatrix_equiv (Equiv.refl ι) f.symm g S
      rw [map_equiv_refl] at e
      exact e
    have hn : 0 ≤ A.delta_i (left_inclusion_matrix κ Empty) (matroid_structure_entropy_decomposition_determinant_3.g_S_bound p.g p.S) := matrix_form_nonneg _ p.word_membership_preserved
    show _ ≤ A.delta_i p.g p.S + A.delta_i (left_inclusion_matrix κ Empty) (matroid_structure_entropy_decomposition_determinant_3.g_S_bound p.g p.S) - finite_strict_complete_distance.theta_log_map S * Real.log ((max 1 (matrix_max_abs_entry g) : ℕ) : ℝ) -
      row_support_log_sum (g.submatrix f id)
    rw [t, log_max_n_one_eq_log_n, submatrix_invariant]
    linarith

theorem growth_bound_structure.predicate_monotone_in_radius_v2 {S : A.M.Sub (ι ⊕ κ)} (h : A.sub_module_closure_inductive S) :
    growth_bound_structure (zmod_char_group_homomorphism S h) (zmod_char_group_homomorphism (flat S) (good_closed_under_matrix_preimage _ h) + zmod_char_group_homomorphism (submodule_map_sum_elim_zero S) (good_closed_under_matrix_map _ h))
      (A.delta_i (left_inclusion_matrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2) := by
  classical
  let p : matrix_word_data A :=
    { S := S
      word := h
      g := (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ)
      inj := identity_matrix_mulVec_injective
      R := 1
      one_le := le_rfl
      bound := fun k i => by
        rw [Matrix.one_apply]
        split_ifs <;> simp }
  have e : matroid_structure_entropy_decomposition_determinant_3.g_S_bound p.g p.S = S := action_image_one S
  refine ⟨p, rfl, ?_, ?_⟩
  · rw [p.val_decomposition_galois_approximation_scaling e h]
    exact add_comm _ _
  · have t := matrix_form_nonneg (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) h
    show _ ≤ A.delta_i (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) S + A.delta_i (left_inclusion_matrix ι κ) (matroid_structure_entropy_decomposition_determinant_3.g_S_bound p.g p.S) -
      finite_strict_complete_distance.theta_log_map S * Real.log ((1 : ℕ) : ℝ) - row_support_log_sum (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ)
    rw [e, identity_matrix_matrix_word_quotient_entropy_3, Nat.cast_one, Real.log_one, mul_zero, sub_zero]
    linarith

theorem growth_bound_structure.identity_2 (c : matroid_isomorphism A) : ∃ w, growth_bound_structure c c w := by
  classical
  induction c using matroid_isomorphism.lift_equiv with
  | h ι S h =>
    have o := growth_bound_structure.g_S_bound (identity_matrix_mulVec_injective (ι := ι)) h
    rw [quotient_congruence (action_image_one S) _ h] at o
    exact ⟨_, o⟩

theorem growth_bound_structure.integrable_zero_2 : growth_bound_structure (0 : matroid_isomorphism A) 0 0 := by
  have o := growth_bound_structure.g_S_bound (g := (0 : Matrix Empty Empty ℤ)) (fun x y _ => Subsingleton.elim x y) (bottom_submodule_is_good (A := A))
  rw [empty_index_map_is_zero (good_closed_under_matrix_map _ bottom_submodule_is_good)] at o
  refine o.mono ?_
  have t := matrix_form_nonneg (0 : Matrix Empty Empty ℤ) (bottom_submodule_is_good (A := A))
  simp only [matrix_max_abs_entry, row_support_log_sum, Finset.univ_eq_empty, Finset.sup_empty, Finset.sum_empty, Nat.bot_eq_zero,
    Nat.cast_zero, Real.log_zero, mul_zero, sub_zero]
  exact t

theorem growth_bound_structure.entropy_scalar_mult {a b : matroid_isomorphism A} {v : ℝ} (h : growth_bound_structure a b v) (n : ℕ) : growth_bound_structure (n • a) (n • b) (n * v) := by
  induction n with
  | zero => simpa using (growth_bound_structure.integrable_zero_2 : growth_bound_structure (0 : matroid_isomorphism A) 0 0)
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact (ih.add h).mono (by push_cast; linarith)

end entropy_decomposition_determinant.matrix_word_quotient_entropy
