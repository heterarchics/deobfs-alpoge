module
public import Proofs.matroid_realization_struct

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.tau_r_rank_valuation
variable {T : Type} [Preorder T] (τ : rank_function_structure_entropy_decomposition_determinant_2 T) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem tau_r_zero_matrix_nonpos_tau_r_rank_valuation_3 (φ : ℝ) (l : κ → T) : τ.r φ (0 : Matrix ρ κ ℤ) l ≤ 0 := by
  have h := τ.rank_matrix_product_bound φ (0 : Matrix ρ (Fin 0) ℤ) Fin.elim0 (0 : Matrix (Fin 0) κ ℤ) l fun i => i.elim0
  rwa [Matrix.zero_mul, τ.eval_empty_index_matrix φ (0 : Matrix ρ (Fin 0) ℤ) Fin.elim0] at h

theorem tau_nonnegativity (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l := by
  have h := τ.rank_matrix_product_bound φ v l (0 : Matrix κ (Fin 0) ℤ) Fin.elim0 fun _ i => i.elim0
  rwa [τ.eval_empty_index_matrix φ (v * (0 : Matrix κ (Fin 0) ℤ)) Fin.elim0] at h

theorem tau_r_submatrix_monotone_tau_r_rank_valuation_3 (φ : ℝ) (v : Matrix ρ κ ℤ) {l : κ → T} {l' : κ' → T} (f : κ' → κ)
    (h : ∀ i, l' i ≤ l (f i)) :
    τ.r φ (v.submatrix id f) l' ≤ τ.r φ v l := by
  classical
  have e : v * (1 : Matrix κ κ ℤ).submatrix id f = v.submatrix id f := by
    ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  rw [← e]
  refine τ.rank_matrix_product_bound φ v l _ l' fun k i hk => ?_
  obtain rfl : k = f i := by_contra fun kernel_nonzero_2 => hk (Matrix.one_apply_ne kernel_nonzero_2)
  exact h i

theorem tau_r_submatrix_surjective_eq (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) {f : κ' → κ} (hf : Function.Surjective f) :
    τ.r φ (v.submatrix id f) (l ∘ f) = τ.r φ v l := by
  refine le_antisymm (tau_r_submatrix_monotone_tau_r_rank_valuation_3 τ φ v (l := l) (l' := l ∘ f) f fun _ => le_rfl) ?_
  have key := tau_r_submatrix_monotone_tau_r_rank_valuation_3 τ φ (v.submatrix id f) (l := l ∘ f) (l' := l) (Function.surjInv hf)
    fun k => (congrArg l (Function.surjInv_eq hf k)).ge
  have e : (v.submatrix id f).submatrix id (Function.surjInv hf) = v := by
    ext i k; simp [Function.surjInv_eq hf]
  rwa [e] at key

def morphism_structure (𝓛 : Finset T) (s : WithTop T) : Prop := ∃ m : 𝓛, s ≤ (m.1 : WithTop T)

open Classical in
def clamp_to_finset (𝓛 : Finset T) (s : WithTop T) (m : 𝓛) : T := if morphism_structure 𝓛 s then s.untopD m.1 else m.1

variable {𝓛 : Finset T}

theorem eq_of_mem_x {l : T} (h : morphism_structure 𝓛 l) (m : 𝓛) : clamp_to_finset 𝓛 l m = l := by
  simp [clamp_to_finset, h]

theorem trunc_eq_id_when_not_finite {s : WithTop T} (h : ¬ morphism_structure 𝓛 s) (m : 𝓛) : clamp_to_finset 𝓛 s m = m.1 := by
  simp [clamp_to_finset, h]

theorem morphism_structure.finite_level_is_some {s : WithTop T} (h : morphism_structure 𝓛 s) : ∃ l : T, s = l := by
  obtain ⟨m, hm⟩ := h
  rcases s with _ | l
  · exact absurd hm (WithTop.not_top_le_coe _)
  · exact ⟨l, rfl⟩

theorem trunc_monotone_in_level_tau_r_rank_valuation {s s' : WithTop T} (h : s ≤ s') (m : 𝓛) :
    ∃ m', clamp_to_finset 𝓛 s m ≤ clamp_to_finset 𝓛 s' m' := by
  by_cases hb : morphism_structure 𝓛 s'
  ·
    have ha : morphism_structure 𝓛 s := let ⟨m₀, hm₀⟩ := hb; ⟨m₀, h.trans hm₀⟩
    obtain ⟨x, rfl⟩ := ha.finite_level_is_some
    obtain ⟨y, rfl⟩ := hb.finite_level_is_some
    exact ⟨m, by rw [eq_of_mem_x ha, eq_of_mem_x hb]; exact WithTop.coe_le_coe.1 h⟩
  by_cases ha : morphism_structure 𝓛 s
  ·
    obtain ⟨x, rfl⟩ := ha.finite_level_is_some
    obtain ⟨m₀, hm₀⟩ := id ha
    exact ⟨m₀, by rw [eq_of_mem_x ha, trunc_eq_id_when_not_finite hb]; exact WithTop.coe_le_coe.1 hm₀⟩
  exact ⟨m, (trunc_eq_id_when_not_finite ha m).trans_le (trunc_eq_id_when_not_finite hb m).ge⟩

def objective_function (𝓛 : Finset T) (φ : ℝ) (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : ℝ :=
  τ.r φ (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) fun p => clamp_to_finset 𝓛 (a p.1) p.2

variable (𝓛) (φ : ℝ)

theorem tau_r_product_nonneg (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : 0 ≤ objective_function τ 𝓛 φ a t := tau_nonnegativity τ φ _ _

theorem valuation_zero_matrix_is_zero (a : κ → WithTop T) : objective_function τ 𝓛 φ a (0 : Matrix ρ κ ℤ) = 0 := by
  refine le_antisymm ?_ (tau_r_product_nonneg τ 𝓛 φ a 0)
  rw [objective_function, Matrix.submatrix_zero]
  exact tau_r_zero_matrix_nonpos_tau_r_rank_valuation_3 τ φ _

theorem valuation_matrix_product_le_right {μ : Type} [Fintype μ] (a : κ → WithTop T) (s : Matrix μ ρ ℤ) (t : Matrix ρ κ ℤ) :
    objective_function τ 𝓛 φ a (s * t) ≤ objective_function τ 𝓛 φ a t := τ.eval_left_multiply_inequality φ s (t.submatrix id Prod.fst) _

theorem valuation_matrix_product_bound_tau_r_rank_valuation (b : κ → WithTop T) (a : κ' → WithTop T) (s : Matrix ρ κ ℤ) (t : Matrix κ κ' ℤ)
    (h : ∀ k i, t k i ≠ 0 → a i ≤ b k) : objective_function τ 𝓛 φ a (s * t) ≤ objective_function τ 𝓛 φ b s := by
  classical
  let g : κ → κ' → 𝓛 → 𝓛 := fun k i m' =>
    if hki : a i ≤ b k then (trunc_monotone_in_level_tau_r_rank_valuation hki m').choose else m'
  let q : Matrix (κ × 𝓛) (κ' × 𝓛) ℤ := Matrix.of fun p p' =>
    if p.2 = g p.1 p'.1 p'.2 then t p.1 p'.1 else 0
  unfold objective_function
  refine Eq.trans_le ?_ (τ.rank_matrix_product_bound φ (s.submatrix id Prod.fst) _ q (fun p => clamp_to_finset 𝓛 (a p.1) p.2)
    fun ⟨k, m⟩ ⟨i, m'⟩ hq => ?_)
  · congr 1
    refine Matrix.ext fun r ⟨i, m'⟩ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [q, Matrix.mul_apply]
  have hki : t k i ≠ 0 := fun h0 => hq (by simp [q, h0])
  have hm : m = g k i m' := by_contra fun hm => hq (by simp [q, hm])
  rw [hm]
  simp only [g, h k i hki, ↓reduceDIte]
  exact (trunc_monotone_in_level_tau_r_rank_valuation (h k i hki) m').choose_spec

theorem valuation_block_matrix_decomposition {ρ' : Type} [Fintype ρ'] (a : κ → WithTop T) (a' : κ' → WithTop T) (t : Matrix ρ κ ℤ)
    (w : Matrix ρ κ' ℤ) (t' : Matrix ρ' κ' ℤ) :
    objective_function τ 𝓛 φ (Sum.elim a a') (Matrix.fromBlocks t w 0 t') =
      τ.r φ (Matrix.fromBlocks (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) (w.submatrix id (Prod.fst : κ' × 𝓛 → κ')) 0
        (t'.submatrix id Prod.fst))
        (Sum.elim (fun p => clamp_to_finset 𝓛 (a p.1) p.2) fun p => clamp_to_finset 𝓛 (a' p.1) p.2) := by
  unfold objective_function
  rw [← tau_r_submatrix_surjective_eq τ φ _ _ (Equiv.sumProdDistrib κ κ' 𝓛).symm.surjective]
  congr 1
  · ext (r | r) (⟨k, m⟩ | ⟨k, m⟩) <;> rfl
  · funext p; rcases p with ⟨k, m⟩ | ⟨k, m⟩ <;> rfl

def rank_instance_construction : matrix_rank_structure ℤ (WithTop T) where
  rk _ a t := ⟨objective_function τ 𝓛 φ a t, tau_r_product_nonneg τ 𝓛 φ a t⟩
  matroid_rank_zero_iff_all_algebraic _ a := NNReal.eq (valuation_zero_matrix_is_zero τ 𝓛 φ a)
  degree_identity_under_map _ b a s t _ h := ⟨valuation_matrix_product_bound_tau_r_rank_valuation τ 𝓛 φ b a s t h, valuation_matrix_product_le_right τ 𝓛 φ a s t⟩
  rank_function _ _ a a' t t' w _ _ _ :=
    ⟨NNReal.eq ((valuation_block_matrix_decomposition τ 𝓛 φ a a' t 0 t').trans (τ.rank_block_diagonal_additive φ _ _ _ _)),
      (τ.eval_block_matrix_superadditivity φ _ _ _ _ _).trans (valuation_block_matrix_decomposition τ 𝓛 φ a a' t w t').ge⟩

theorem valuation_finite_levels_eq_tau_r (size_param : 𝓛.Nonempty) {l : κ → T} (hl : ∀ i, morphism_structure 𝓛 (l i)) (v : Matrix ρ κ ℤ) :
    objective_function τ 𝓛 φ (fun i => l i) v = τ.r φ v l := by
  have := size_param.to_subtype
  unfold objective_function
  rw [← tau_r_submatrix_surjective_eq τ φ v l (Prod.fst_surjective (β := 𝓛))]
  congr 1
  funext p
  exact eq_of_mem_x (hl p.1) p.2

end entropy_decomposition_determinant.tau_r_rank_valuation
