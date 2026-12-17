module

public import Proofs.matroid_realization_struct

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.tau_r_rank_valuation
variable {T : Type} [Preorder T] (τ : rank_function_structure_entropy_decomposition_determinant_2 T) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem tau_r_zero_matrix_nonpos_tau_r_rank_valuation_2 (φ : ℝ) (l : κ → T) : τ.r φ (0 : Matrix ρ κ ℤ) l ≤ 0 := by
  have h := τ.rank_matrix_product_inequality φ (0 : Matrix ρ Empty ℤ) Empty.elim (0 : Matrix Empty κ ℤ) l fun i => i.elim
  rwa [τ.empty_index_sum_is_zero (κ := Empty), Matrix.zero_mul] at h

theorem tau_nonnegativity (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l := by
  have h := τ.rank_matrix_product_inequality φ v l (0 : Matrix κ Empty ℤ) Empty.elim fun _ i => i.elim
  rwa [τ.empty_index_sum_is_zero] at h

theorem tau_r_submatrix_monotone_tau_r_rank_valuation_2 (φ : ℝ) (v : Matrix ρ κ ℤ) {l : κ → T} {l' : κ' → T} (f : κ' → κ) (h : ∀ i, l' i ≤ l (f i)) :
    τ.r φ (v.submatrix id f) l' ≤ τ.r φ v l := by
  classical
  have e : v * (Matrix.of fun i i' => if i = f i' then (1 : ℤ) else 0) = v.submatrix id f := by
    ext j i'
    simp [Matrix.mul_apply]
  rw [← e]
  refine τ.rank_matrix_product_inequality φ v l _ l' fun i i' hq => ?_
  obtain rfl : i = f i' := by simpa using hq
  exact h i'

theorem tau_r_surjective_submatrix_eq (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) {f : κ' → κ} (hf : Function.Surjective f) :
    τ.r φ (v.submatrix id f) (l ∘ f) = τ.r φ v l := by
  refine le_antisymm (tau_r_submatrix_monotone_tau_r_rank_valuation_2 τ φ v f fun _ => le_rfl) ?_
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  have h := tau_r_submatrix_monotone_tau_r_rank_valuation_2 τ φ (v.submatrix id f) (l := l ∘ f) (l' := l) g fun i => (congrArg l (hg i)).ge
  rwa [Matrix.submatrix_submatrix, hg.comp_eq_id, Function.id_comp, Matrix.submatrix_id_id] at h

def equiv_structure (𝓛 : Finset T) (s : WithTop T) : Prop := ∃ m : 𝓛, s ≤ (m.1 : WithTop T)

open Classical in
def clamp_to_finset (𝓛 : Finset T) (s : WithTop T) (m : 𝓛) : T := if equiv_structure 𝓛 s then s.untopD m.1 else m.1

variable {𝓛 : Finset T}

theorem clamp_to_finset_bounded_eq_self {l : T} (h : equiv_structure 𝓛 l) (m : 𝓛) : clamp_to_finset 𝓛 l m = l := by
  rw [clamp_to_finset, ite_eq_left h, WithTop.untopD_coe]

theorem clamp_to_finset_unbounded_eq_default {s : WithTop T} (h : ¬ equiv_structure 𝓛 s) (m : 𝓛) : clamp_to_finset 𝓛 s m = m.1 := ite_eq_right h

theorem equiv_structure.bounded_by_finset_implies_coe {s : WithTop T} (h : equiv_structure 𝓛 s) : ∃ l : T, s = l := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨l, rfl, -⟩ := WithTop.le_coe_iff.1 hm
  exact ⟨l, rfl⟩

theorem clamp_monotone_in_second_arg {s s' : WithTop T} (h : s ≤ s') (m : 𝓛) : ∃ m', clamp_to_finset 𝓛 s m ≤ clamp_to_finset 𝓛 s' m' := by
  by_cases h' : equiv_structure 𝓛 s'
  · have hs : equiv_structure 𝓛 s := h'.imp fun _ => h.trans
    obtain ⟨l, rfl⟩ := hs.bounded_by_finset_implies_coe
    obtain ⟨l', rfl⟩ := h'.bounded_by_finset_implies_coe
    exact ⟨m, by rw [clamp_to_finset_bounded_eq_self hs, clamp_to_finset_bounded_eq_self h']; exact WithTop.coe_le_coe.1 h⟩
  by_cases hs : equiv_structure 𝓛 s
  · obtain ⟨l, rfl⟩ := hs.bounded_by_finset_implies_coe
    obtain ⟨m', hm'⟩ := id hs
    exact ⟨m', by rw [clamp_to_finset_bounded_eq_self hs, clamp_to_finset_unbounded_eq_default h']; exact WithTop.coe_le_coe.1 hm'⟩
  · exact ⟨m, by rw [clamp_to_finset_unbounded_eq_default hs, clamp_to_finset_unbounded_eq_default h']⟩

def objective_function (𝓛 : Finset T) (φ : ℝ) (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : ℝ :=
  τ.r φ (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) fun p => clamp_to_finset 𝓛 (a p.1) p.2

variable (𝓛) (φ : ℝ)

theorem tau_r_product_nonneg (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : 0 ≤ objective_function τ 𝓛 φ a t := tau_nonnegativity τ φ _ _

theorem rank_zero_matrix_is_zero (a : κ → WithTop T) : objective_function τ 𝓛 φ a (0 : Matrix ρ κ ℤ) = 0 :=
  le_antisymm (tau_r_zero_matrix_nonpos_tau_r_rank_valuation_2 τ φ _) (tau_r_product_nonneg τ 𝓛 φ a 0)

theorem rank_product_le_right {μ : Type} [Fintype μ] (a : κ → WithTop T) (s : Matrix μ ρ ℤ) (t : Matrix ρ κ ℤ) :
    objective_function τ 𝓛 φ a (s * t) ≤ objective_function τ 𝓛 φ a t :=
  τ.left_multiply_sum_leq_original φ s (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) _

theorem rank_product_le_valued_bound (b : κ → WithTop T) (a : κ' → WithTop T) (s : Matrix ρ κ ℤ) (t : Matrix κ κ' ℤ)
    (h : ∀ k i, t k i ≠ 0 → a i ≤ b k) : objective_function τ 𝓛 φ a (s * t) ≤ objective_function τ 𝓛 φ b s := by
  classical
  have dom : ∀ k i (m : 𝓛), ∃ m', t k i ≠ 0 → clamp_to_finset 𝓛 (a i) m ≤ clamp_to_finset 𝓛 (b k) m' := fun k i m => by
    by_cases ht : t k i = 0
    · exact ⟨m, fun h' => absurd ht h'⟩
    · exact (clamp_monotone_in_second_arg (h k i ht) m).imp fun _ h' _ => h'
  choose σ hσ using dom
  let q : Matrix (κ × 𝓛) (κ' × 𝓛) ℤ := Matrix.of fun p p' => if p.2 = σ p.1 p'.1 p'.2 then t p.1 p'.1 else 0
  have e : s.submatrix id (Prod.fst : κ × 𝓛 → κ) * q = (s * t).submatrix id Prod.fst := by
    ext j p'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [q, Matrix.mul_apply]
  rw [objective_function, ← e]
  refine τ.rank_matrix_product_inequality φ _ _ q _ fun p p' hq => ?_
  obtain ⟨h₁, h₂⟩ : p.2 = σ p.1 p'.1 p'.2 ∧ t p.1 p'.1 ≠ 0 := by simpa [q] using hq
  rw [h₁]
  exact hσ _ _ _ h₂

theorem rank_block_matrix_decomposition {ρ' : Type} [Fintype ρ'] (a : κ → WithTop T) (a' : κ' → WithTop T) (t : Matrix ρ κ ℤ)
    (w : Matrix ρ κ' ℤ) (t' : Matrix ρ' κ' ℤ) :
    objective_function τ 𝓛 φ (Sum.elim a a') (Matrix.fromBlocks t w 0 t') =
      τ.r φ (Matrix.fromBlocks (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) (w.submatrix id (Prod.fst : κ' × 𝓛 → κ')) 0
        (t'.submatrix id Prod.fst))
        (Sum.elim (fun p => clamp_to_finset 𝓛 (a p.1) p.2) fun p => clamp_to_finset 𝓛 (a' p.1) p.2) := by
  rw [objective_function, ← tau_r_surjective_submatrix_eq τ φ _ _ (Equiv.sumProdDistrib κ κ' 𝓛).symm.surjective]
  congr 1
  · ext (j | j) (p | p) <;> rfl
  · ext (p | p) <;> rfl

def rank_instance_construction : rank_function_structure_entropy_decomposition_determinant_3 ℤ (WithTop T) where
  rk _ a t := ⟨objective_function τ 𝓛 φ a t, tau_r_product_nonneg τ 𝓛 φ a t⟩
  matroid_rank_zero_iff_all_algebraic _ a := NNReal.eq (rank_zero_matrix_is_zero τ 𝓛 φ a)
  degree_identity_under_map _ b a s t _ h := ⟨rank_product_le_valued_bound τ 𝓛 φ b a s t h, rank_product_le_right τ 𝓛 φ a s t⟩
  rank_function _ _ a a' t t' w _ _ _ :=
    ⟨NNReal.eq ((rank_block_matrix_decomposition τ 𝓛 φ a a' t 0 t').trans (τ.block_diagonal_sum_additive φ _ _ _ _)),
      (τ.block_matrix_sum_geq_blocks φ _ _ _ _ _).trans (rank_block_matrix_decomposition τ 𝓛 φ a a' t w t').ge⟩

theorem rank_finite_valued_equals_r (size_param : 𝓛.Nonempty) {l : κ → T} (hl : ∀ i, equiv_structure 𝓛 (l i)) (v : Matrix ρ κ ℤ) :
    objective_function τ 𝓛 φ (fun i => l i) v = τ.r φ v l := by
  have : Nonempty 𝓛 := size_param.coe_sort
  rw [objective_function, ← tau_r_surjective_submatrix_eq τ φ v l (Prod.fst_surjective (β := 𝓛))]
  exact congrArg _ (funext fun p => clamp_to_finset_bounded_eq_self (hl p.1) p.2)

end entropy_decomposition_determinant.tau_r_rank_valuation
