module

public import Proofs.word_quotient_construction
public import Proofs.growth_bound_iteration

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_word_quotient_entropy
open adelic_structure

variable {A : adelic_structure} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem smul_invariant_matrix_word_quotient_entropy_2 {q : ℤ} (hq : q ≠ 0) (g : Matrix κ ι ℤ) : row_support_log_sum (q • g) = row_support_log_sum g := by
  simp [row_support_log_sum, hq]

theorem submatrix_invariant (g : Matrix κ ι ℤ) (f : κ' ≃ κ) : row_support_log_sum (g.submatrix f id) = row_support_log_sum g :=
  Fintype.sum_equiv f _ _ fun _ => rfl

theorem fromRows_additive_integer_matrix_height_bounds (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    row_support_log_sum (Matrix.fromRows g g') = row_support_log_sum g + row_support_log_sum g' := by
  simp only [row_support_log_sum, Fintype.sum_sum_type]; rfl

theorem from_blocks_additive (g : Matrix κ ι ℤ) (g' : Matrix κ' ι' ℤ) :
    row_support_log_sum (Matrix.fromBlocks g 0 0 g') = row_support_log_sum g + row_support_log_sum g' := by
  simp [row_support_log_sum, Finset.card_filter, Fintype.sum_sum_type]
  congr!

theorem identity_matrix_matrix_word_quotient_entropy_2 [DecidableEq ι] : row_support_log_sum (1 : Matrix ι ι ℤ) = Fintype.card ι * Real.log 2 := by
  have h (k : ι) : (Finset.univ.filter fun i => (1 : Matrix ι ι ℤ) k i ≠ 0) = {k} := by
    ext i; simp [Matrix.one_apply, eq_comm]
  simp only [row_support_log_sum, h, Finset.card_singleton, Nat.cast_one, one_add_one_eq_two]
  simp

theorem identity_mulVec_injective [DecidableEq ι] : Function.Injective (1 : Matrix ι ι ℤ).mulVec :=
  fun x y e => by simpa using e

structure matrix_word_data (A : adelic_structure) : Type 1 where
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

theorem word_membership_preserved : A.sub_module_closure_inductive (mapped_sub p.g p.S) := vanishing_map_forward _ p.word
def extract_from_word : structure_sigma_decomposition_and_lattice A := mk_word p.S p.word
def combine_terms : structure_sigma_decomposition_and_lattice A :=
  mk_word (invariant_2 (mapped_sub p.g p.S)) (vanishing_map_forward _ p.word_membership_preserved) + mk_word (flat (mapped_sub p.g p.S)) (vanishing_map_backward _ p.word_membership_preserved)
def val : ℝ := A.galois_action_hom p.g p.S + A.galois_action_hom (left_inclusion_matrix p.κ₁ p.κ₂) (mapped_sub p.g p.S) - finite_strict_complete_distance.log_cubed_bound p.S * Real.log p.R - row_support_log_sum p.g

def loc_scale (q : ℕ) (hq : 1 ≤ q) : matrix_word_data A where
  S := p.S
  word := p.word
  g := (q : ℤ) • p.g
  inj x y h := p.inj (by
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec] at h
    exact smul_right_injective _ (by omega) h)
  R := q * p.R
  one_le := Nat.mul_pos hq p.one_le
  bound k i := by
    rw [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left q (p.bound k i)

theorem scale_preserves_galois_approximation_scaling_2 (q : ℕ) (hq : 1 ≤ q) : (p.loc_scale q hq).combine_terms = p.combine_terms := by
  have h : mapped_sub ((q : ℤ) • p.g) p.S = mapped_sub p.g p.S := matrix_action_scalar_invariant (by omega) _ _
  exact congrArg₂ _ (mk_word_eq_of_eq (congrArg _ h) _ _) (mk_word_eq_of_eq (congrArg _ h) _ _)

theorem scale_preserves_val_galois_approximation_scaling_2 (q : ℕ) (hq : 1 ≤ q) : (p.loc_scale q hq).val = p.val := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have hR := p.one_le
  change A.galois_action_hom ((q : ℤ) • p.g) p.S + A.galois_action_hom (left_inclusion_matrix p.κ₁ p.κ₂) (mapped_sub ((q : ℤ) • p.g) p.S) -
    finite_strict_complete_distance.log_cubed_bound p.S * Real.log (q * p.R : ℕ) - row_support_log_sum ((q : ℤ) • p.g) = _
  rw [matrix_index_scalar_scaling_formula hq p.inj p.word, matrix_action_scalar_invariant hq', smul_invariant_matrix_word_quotient_entropy_2 hq', Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), val]
  ring

abbrev prodLift_x : (p.κ₁ ⊕ p.κ₂) ⊕ p'.κ₁ ⊕ p'.κ₂ ≃ (p.κ₁ ⊕ p'.κ₁) ⊕ p.κ₂ ⊕ p'.κ₂ := .sumSumSumComm _ _ _ _

theorem basis_injection_additive_galois_correspondence_rank_2 : Function.Injective ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.prodLift_x p').symm id).mulVec := by
  intro x y h
  have h' : (Matrix.fromBlocks p.g 0 0 p'.g).mulVec x = (Matrix.fromBlocks p.g 0 0 p'.g).mulVec y :=
    (p.prodLift_x p').symm.surjective.injective_comp_right h
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at h'
  rw [← Sum.elim_comp_inl_inr x, ← Sum.elim_comp_inl_inr y, p.inj (congrArg (· ∘ Sum.inl) h'),
    p'.inj (congrArg (· ∘ Sum.inr) h')]

def add (h : p'.R = p.R) : matrix_word_data A where
  S := sub_equiv_congr p.S p'.S
  word := vanishing_product p.word p'.word
  g := (Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.prodLift_x p').symm id
  inj := p.basis_injection_additive_galois_correspondence_rank_2 p'
  R := p.R
  one_le := p.one_le
  bound := by
    rintro ((k | k) | (k | k)) (i | i)
    exacts [p.bound _ _, Nat.zero_le _, Nat.zero_le _, h ▸ p'.bound _ _,
      p.bound _ _, Nat.zero_le _, Nat.zero_le _, h ▸ p'.bound _ _]

theorem add_eq_x (h : p'.R = p.R) :
    mapped_sub (p.add p' h).g (p.add p' h).S = bounded_equiv (p.prodLift_x p') (sub_equiv_congr (mapped_sub p.g p.S) (mapped_sub p'.g p'.S)) :=
  (matrix_action_submatrix_equiv _ _ _).trans (congrArg _ (matrix_action_from_blocks _ _ _ _))

theorem add_preserves_galois_approximation_scaling (h : p'.R = p.R) : (p.add p' h).combine_terms = p.combine_terms + p'.combine_terms := by
  rw [combine_terms, combine_terms, combine_terms, add_add_add_comm]
  refine congrArg₂ _ (mk_word_eq_of_eq ?_ _ _) (mk_word_eq_of_eq ?_ _ _)
  · rw [add_eq_x]; exact sum_sum_comm_swap_flat _ _
  · rw [add_eq_x]; exact flat_commutes_with_sum_comm _ _

theorem add_compat_galois_approximation_scaling : left_inclusion_matrix (p.κ₁ ⊕ p'.κ₁) (p.κ₂ ⊕ p'.κ₂) =
    (Matrix.fromBlocks (left_inclusion_matrix p.κ₁ p.κ₂) 0 0 (left_inclusion_matrix p'.κ₁ p'.κ₂)).submatrix (Equiv.refl _).symm (p.prodLift_x p').symm := by
  ext (i | i) ((j | j) | (j | j)) <;> simp [left_inclusion_matrix]
  all_goals congr 1; simp

theorem add_preserves_val (h : p'.R = p.R) : (p.add p' h).val = p.val + p'.val := by
  have h₁ : A.galois_action_hom (p.add p' h).g (p.add p' h).S = A.galois_action_hom p.g p.S + A.galois_action_hom p'.g p'.S := by
    rw [← matrix_index_from_blocks_additive _ _ p.word p'.word, ← matrix_index_submatrix_equiv_invariant (.refl _) (p.prodLift_x p'), equiv_refl_map]; rfl
  have h₂ : A.galois_action_hom (left_inclusion_matrix _ _) (mapped_sub (p.add p' h).g (p.add p' h).S) =
      A.galois_action_hom (left_inclusion_matrix _ _) (mapped_sub p.g p.S) + A.galois_action_hom (left_inclusion_matrix _ _) (mapped_sub p'.g p'.S) := by
    rw [add_eq_x, ← matrix_index_from_blocks_additive _ _ p.word_membership_preserved p'.word_membership_preserved, ← matrix_index_submatrix_equiv_invariant (p.prodLift_x p') (.refl _), ← add_compat_galois_approximation_scaling]; rfl
  have h₃ : finite_strict_complete_distance.log_cubed_bound (p.add p' h).S = finite_strict_complete_distance.log_cubed_bound p.S + finite_strict_complete_distance.log_cubed_bound p'.S := finite_strict_complete_distance.entropy_of_sum_add _ _
  have h₄ : row_support_log_sum (p.add p' h).g = row_support_log_sum p.g + row_support_log_sum p'.g :=
    (submatrix_invariant _ _).trans (from_blocks_additive _ _)
  have h₅ : (p.add p' h).R = p.R := rfl
  rw [val, val, val, h₁, h₂, h₃, h₄, h₅, h]
  ring

end matrix_word_data

def pair_valuation_existence (a b : structure_sigma_decomposition_and_lattice A) (v : ℝ) : Prop := ∃ p : matrix_word_data A, p.extract_from_word = a ∧ p.combine_terms = b ∧ v ≤ p.val

theorem pair_valuation_existence.mono {a b : structure_sigma_decomposition_and_lattice A} {v v' : ℝ} (h : pair_valuation_existence a b v) (boolean_component_weight : v' ≤ v) : pair_valuation_existence a b v' := by
  obtain ⟨p, h₁, h₂, h₃⟩ := h
  exact ⟨p, h₁, h₂, boolean_component_weight.trans h₃⟩

theorem pair_valuation_existence.add {a b a' b' : structure_sigma_decomposition_and_lattice A} {v v' : ℝ} (h : pair_valuation_existence a b v) (h' : pair_valuation_existence a' b' v') : pair_valuation_existence (a + a') (b + b') (v + v') := by
  obtain ⟨p, rfl, rfl, h⟩ := h
  obtain ⟨p', rfl, rfl, h'⟩ := h'
  have hR : (p'.loc_scale p.R p.one_le).R = (p.loc_scale p'.R p'.one_le).R := mul_comm _ _
  refine ⟨(p.loc_scale p'.R p'.one_le).add (p'.loc_scale p.R p.one_le) hR, rfl, ?_, ?_⟩
  · rw [matrix_word_data.add_preserves_galois_approximation_scaling, matrix_word_data.scale_preserves_galois_approximation_scaling_2, matrix_word_data.scale_preserves_galois_approximation_scaling_2]
  · rw [matrix_word_data.add_preserves_val, matrix_word_data.scale_preserves_val_galois_approximation_scaling_2, matrix_word_data.scale_preserves_val_galois_approximation_scaling_2]
    exact add_le_add h h'

theorem pair_valuation_existence.mapped_sub {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) :
    pair_valuation_existence (mk_word S h) (mk_word (mapped_sub g S) (vanishing_map_forward _ h)) (A.galois_action_hom g S - finite_strict_complete_distance.log_cubed_bound S * Real.log (matrix_max_abs_entry g) - row_support_log_sum g) := by
  set g' : Matrix (κ ⊕ Empty) ι ℤ := Matrix.fromRows g 0 with hg'
  have hp : left_inclusion_matrix κ Empty * g' = g := by
    ext k i; simp [Matrix.mul_apply, left_inclusion_matrix, hg']
  refine ⟨⟨S, h, g', fun x y e => hg ?_, max 1 (matrix_max_abs_entry g), le_max_left _ _, ?_⟩, rfl, ?_, ?_⟩
  · rw [← hp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  · rintro (k | k) i
    · exact le_max_of_le_right (Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (k, i)))
    · exact k.elim
  · rw [matrix_word_data.combine_terms, quotient_of_empty_index_is_zero (S := flat _), add_zero]
    exact mk_word_eq_of_eq ((minor_of_product _ g' S).symm.trans (congrArg (adelic_structure.mapped_sub · S) hp)) _ _
  · have h₁ := matrix_index_mul_bound (left_inclusion_matrix κ Empty) g' h
    have h₂ : Real.log (max 1 (matrix_max_abs_entry g) : ℕ) = Real.log (matrix_max_abs_entry g) := by
      rcases matrix_max_abs_entry g with _ | n <;> simp
    have h₃ : row_support_log_sum g' = row_support_log_sum g := by rw [hg', fromRows_additive_integer_matrix_height_bounds]; simp [row_support_log_sum]
    rw [hp] at h₁
    change _ ≤ A.galois_action_hom g' S + A.galois_action_hom (left_inclusion_matrix κ Empty) (adelic_structure.mapped_sub g' S) - finite_strict_complete_distance.log_cubed_bound S * Real.log (max 1 (matrix_max_abs_entry g) : ℕ) -
      row_support_log_sum g'
    rw [h₂, h₃]
    linarith

theorem pair_valuation_existence.step_indicator_diff_orthogonal_pair_lattice_steps {S : A.M.Sub (ι ⊕ κ)} (h : A.sub_module_closure_inductive S) :
    pair_valuation_existence (mk_word S h) (mk_word (flat S) (vanishing_map_backward _ h) + mk_word (invariant_2 S) (vanishing_map_forward _ h))
      (A.galois_action_hom (left_inclusion_matrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2) := by
  classical
  refine ⟨⟨S, h, 1, identity_mulVec_injective, 1, le_rfl, fun k i => ?_⟩, rfl, ?_, ?_⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · rw [matrix_word_data.combine_terms, add_comm]
    exact congrArg₂ _ (mk_word_eq_of_eq (congrArg _ (matrix_action_one S)) _ _) (mk_word_eq_of_eq (congrArg _ (matrix_action_one S)) _ _)
  · have h₁ := matrix_index_nonneg (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) h
    change _ ≤ A.galois_action_hom 1 S + A.galois_action_hom (left_inclusion_matrix ι κ) (adelic_structure.mapped_sub 1 S) - finite_strict_complete_distance.log_cubed_bound S * Real.log (1 : ℕ) - row_support_log_sum 1
    rw [matrix_action_one, identity_matrix_matrix_word_quotient_entropy_2, Nat.cast_one, Real.log_one]
    linarith

theorem pair_valuation_existence.Le_refl (c : structure_sigma_decomposition_and_lattice A) : ∃ w, pair_valuation_existence c c w := by
  classical
  induction c using structure_sigma_decomposition_and_lattice.ite_one_zero with | _ ι S h
  have h₁ := pair_valuation_existence.mapped_sub identity_mulVec_injective h
  exact ⟨_, mk_word_eq_of_eq (matrix_action_one S) _ h ▸ h₁⟩

theorem pair_valuation_existence.zero_2 : pair_valuation_existence (0 : structure_sigma_decomposition_and_lattice A) 0 0 := by
  have h₁ := pair_valuation_existence.step_indicator_diff_orthogonal_pair_lattice_steps (A := A) (ι := Empty) (κ := Empty) (S := ⊥) bot_vanishing
  simp only [quotient_of_empty_index_is_zero, add_zero] at h₁
  exact h₁.mono (by simpa using matrix_index_nonneg _ bot_vanishing)

theorem pair_valuation_existence.approx_nsmul {a b : structure_sigma_decomposition_and_lattice A} {v : ℝ} (h : pair_valuation_existence a b v) (n : ℕ) : pair_valuation_existence (n • a) (n • b) (n * v) := by
  induction n with
  | zero => simpa using pair_valuation_existence.zero_2
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add h

end entropy_decomposition_determinant.matrix_word_quotient_entropy
