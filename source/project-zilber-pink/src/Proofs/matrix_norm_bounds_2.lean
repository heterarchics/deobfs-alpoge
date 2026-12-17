module

public import Proofs.indexed_norm_entropy_tag

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
variable {C R : Type} [Preorder C] [Preorder R] (r : matrix_norm_structure_indexed_norm_entropy_fiber C R)
  {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

private theorem matrix_mul_span_mem {b : κ → R} {b' : κ' → R} {a : ι → C} {a' : ι' → C} (m : Matrix κ ι ℚ)
    (p : Matrix κ' κ ℚ) (q : Matrix ι ι' ℚ) (hp : ∀ k' k, p k' k ≠ 0 → b k ≤ b' k')
    (hq : ∀ i i', q i i' ≠ 0 → a' i' ≤ a i) : r.N b' a' (p * (m * q)) ≤ r.N b a m :=
  (r.row _ _ _ _ p hp).trans (r.col _ _ _ m q hq)

private theorem submatrix_norm_le (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    r.N (b ∘ f) (a ∘ e) (m.submatrix f e) ≤ r.N b a m := by
  classical
  have : m.submatrix f e =
      (f.toPEquiv.toMatrix : Matrix κ' κ ℚ) * (m * (e.symm.toPEquiv.toMatrix : Matrix ι ι' ℚ)) := by
    rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]; rfl
  rw [this]
  exact matrix_mul_span_mem r m _ _ (fun _ _ h => by simp [PEquiv.toMatrix_apply] at h; simp [← h])
    (fun _ _ h => by simp [PEquiv.toMatrix_apply] at h; simp [← h])

theorem indep_family_reindex (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    r.N (b ∘ f) (a ∘ e) (m.submatrix f e) = r.N b a m := by
  refine le_antisymm (submatrix_norm_le r b a m e f) ?_
  simpa [Function.comp_assoc] using submatrix_norm_le r (b ∘ f) (a ∘ e) (m.submatrix f e) e.symm f.symm

theorem l_function_monotone_under_subsets (b : κ → R) (a : ι → C) (m m' : Matrix κ ι ℚ) :
    r.N b a (m + m') ≤ r.N b a m + r.N b a m' := by
  classical
  have := matrix_mul_span_mem r (b := Sum.elim b b) (a := Sum.elim a a) (b' := b) (a' := a)
    (Matrix.fromBlocks m 0 0 m') (Matrix.fromCols 1 1) (Matrix.fromRows 1 1) ?_ ?_
  · rw [(r.block b b a a m m' 0).1] at this
    simpa [Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows] using this
  all_goals intro u v h; (try cases u) <;> (try cases v) <;> simp_all [Matrix.one_apply]

theorem sum_beta_bound {J : Type} (s : Finset J) (b : κ → R) (a : ι → C) (m : J → Matrix κ ι ℚ) :
    r.N b a (∑ j ∈ s, m j) ≤ ∑ j ∈ s, r.N b a (m j) :=
  Finset.le_sum_of_subadditive (r.N b a ·) (r.zero b a).le (l_function_monotone_under_subsets r b a) s m

theorem single_entry_norm_bound [DecidableEq ι] [DecidableEq κ] (b : κ → R) (a : ι → C) (k : κ) (i : ι)
    (x : ℚ) : (r.N b a (Matrix.single k i x) : ℝ) ≤ r.one_2 (b k) (a i) := by
  have := matrix_mul_span_mem r (b := fun _ : Unit => b k) (a := fun _ : Unit => a i) (b' := b) (a' := a)
    (1 : Matrix Unit Unit ℚ) (Matrix.single k () x) (Matrix.single () i 1) ?_ ?_
  · simp only [Matrix.one_mul, Matrix.single_mul_single_same, mul_one] at this
    exact NNReal.coe_le_coe.2 this
  all_goals intro u v h; simp_all [Matrix.single_apply]

theorem norm_total_sum_bound (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
    (r.N b a m : ℝ) ≤ ∑ k, ∑ i, r.one_2 (b k) (a i) := by
  classical
  calc (r.N b a m : ℝ) ≤ ∑ k, ∑ i, (r.N b a (Matrix.single k i (m k i)) : ℝ) := by
        conv_lhs => rw [Matrix.matrix_eq_sum_single m]
        exact_mod_cast (sum_beta_bound r _ b a _).trans (sum_le_sum fun k _ => sum_beta_bound r _ b a _)
    _ ≤ _ := sum_le_sum fun k _ => sum_le_sum fun i _ => single_entry_norm_bound r b a k i _

section ultrafilter_limit_ennreal
variable {S : Type} (𝒰 : Ultrafilter S) (r : S → matrix_norm_structure_indexed_norm_entropy_fiber C R)
  (h : ∀ b a, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (r σ).one_2 b a ≤ B)
include h

theorem embedding_change_tendsto (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
    ∃ x, Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 x) := by
  choose B hB using fun k i => h (b k) (a i)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ σ in (𝒰 : Filter S),
      (r σ).N b a m ∈ Set.Icc 0 (∑ k, ∑ i, B k i).toNNReal := by
    filter_upwards [eventually_all.2 fun k => eventually_all.2 (hB k)] with σ hσ
    refine ⟨by simp, ?_⟩
    rw [← Real.toNNReal_coe (r := (r σ).N b a m)]
    exact Real.toNNReal_le_toNNReal ((norm_total_sum_bound _ b a m).trans
      (sum_le_sum fun k _ => sum_le_sum fun i _ => hσ k i))
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map _) (le_principal_iff.2 homogeneous_form_eval_diophantine_approximation_main_2)
  exact ⟨x, hx⟩

theorem ultrafilter_limit_of_bounded_family : ∃ r' : matrix_norm_structure_indexed_norm_entropy_fiber C R, ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
    Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 (r'.N b a m)) := by
  let N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → R) → (ι → C) → Matrix κ ι ℚ → ℝ≥0 :=
    fun b a m => (embedding_change_tendsto 𝒰 r h b a m).choose
  have hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 (N b a m)) :=
    fun b a m => (embedding_change_tendsto 𝒰 r h b a m).choose_spec
  refine ⟨{ N := N
            zero := fun b a => tendsto_nhds_unique (hN b a 0)
              (tendsto_const_nhds.congr fun σ => ((r σ).zero b a).symm)
            col := fun b a a' t q hq => le_of_tendsto_of_tendsto' (hN _ _ _) (hN _ _ _)
              fun σ => (r σ).col b a a' t q hq
            row := fun b b' a t p hp => le_of_tendsto_of_tendsto' (hN _ _ _) (hN _ _ _)
              fun σ => (r σ).row b b' a t p hp
            block := fun b b' a a' t t' w =>
              ⟨tendsto_nhds_unique ((hN _ _ _).congr fun σ => ((r σ).block b b' a a' t t' w).1)
                ((hN b a t).add (hN b' a' t')),
              le_of_tendsto_of_tendsto' ((hN b a t).add (hN b' a' t')) (hN _ _ _)
                fun σ => ((r σ).block b b' a a' t t' w).2⟩ }, hN⟩
end ultrafilter_limit_ennreal

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
