import Mathlib

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M.matrix_group_action_vanishing
open Matrix Submodule MvPolynomial Pointwise

theorem error_bound_for_injective_evaluation {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (w : G → V)
    (h : ∀ g, ∃ ρ : V →ₗ[ℂ] V, ∀ a, w (g * a) = ρ (w a)) {S : Set G} (o : 1 ∈ S) (i : ∀ g ∈ S, g⁻¹ ∈ S) :
    ∀ g ∈ Subgroup.closure S, w g ∈ span ℂ (w '' (S ^ (Module.finrank ℂ V + 1))) := by
  let W := fun j => span ℂ (w '' (S ^ j))
  have st : ∀ j, ∀ g ∈ S, ∀ a, w a ∈ W j → w (g * a) ∈ W (j + 1) := fun j g u a k => by
    obtain ⟨ρ, e⟩ := h g
    rw [e]
    refine (span_le (p := (W (j + 1)).comap ρ)).2 ?_ k
    rintro _ ⟨b, v, rfl⟩
    exact subset_span ⟨g * b, pow_succ' S j ▸ Set.mul_mem_mul u v, e b⟩
  have iterate_99 : ∀ j, W (j + 1) ≤ W j → W (j + 1 + 1) ≤ W (j + 1) := fun j k => span_le.2 (by
    rw [pow_succ' S (j + 1)]
    rintro _ ⟨_, ⟨g, u, a, v, rfl⟩, rfl⟩
    exact st j g u a (k (subset_span ⟨a, v, rfl⟩)))
  have q : ∀ j, j ≤ Module.finrank ℂ (W j) ∨ W (j + 1) ≤ W j := fun j => by
    induction j with
    | zero => exact .inl zero_le
    | succ j ih =>
      by_cases k : W (j + 1) ≤ W j
      · exact .inr (iterate_99 j k)
      · exact .inl ((ih.resolve_right k).trans_lt (finrank_lt_finrank_of_lt (lt_of_le_not_ge
          (span_mono (Set.image_mono (Set.pow_subset_pow_right o j.le_succ))) k)))
  have z := (q _).resolve_left (Nat.lt_succ_of_le (finrank_le _)).not_ge
  intro g k
  induction k using Subgroup.closure_induction_left with
  | one => exact subset_span ⟨1, Set.one_mem_pow o, rfl⟩
  | mul_left g u a _ k => exact z (st _ g u a k)
  | inv_mul_cancel g u a _ k => exact z (st _ _ (i g u) a k)
variable {ι : Type} [Fintype ι] {k d : ℕ}
def ν (k : ℕ) (y : ι → ℂ) (f : Fin k → Option ι) : ℂ := ∏ i, (f i).elim 1 y
theorem matrix_action_linear_on_products (A : Matrix ι ι ℂ) : ∃ ρ : _ →ₗ[ℂ] _, ∀ y, ν k (A *ᵥ y) = ρ (ν k y) := by
  classical
  let B : Option ι → Option ι → ℂ := fun a b => a.elim (b.elim 1 0) fun i => b.elim 0 (A i)
  have e : ∀ y (a : Option ι), a.elim 1 (A *ᵥ y) = ∑ b, B a b * b.elim 1 y := fun y a => by
    cases a <;> simp [B, mulVec, dotProduct]
  refine ⟨(of fun f f' => ∏ i, B (f i) (f' i)).mulVecLin, fun y => funext fun f => ?_⟩
  simp only [ν, e, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib]
  rfl
variable (ι) in
def inverse_sq_list : Submodule ℂ (MvPolynomial ι ℂ) := span ℂ (Set.range fun o : Option ι => o.elim 1 X)
omit [Fintype ι]
theorem eval_linear_in_kth_power {Q : MvPolynomial ι ℂ} (h : Q ∈ inverse_sq_list ι ^ k) {J : Type} [Fintype J] {t : J → ℂ} {a : J → ι → ℂ} {y : ι → ℂ}
    (e : ∀ f, ν k y f = ∑ j, ν k (a j) f * t j) : eval y Q = ∑ j, eval (a j) Q * t j := by
  rw [inverse_sq_list, span_pow] at h
  induction h using span_induction with
  | mem Q h =>
    obtain ⟨f, rfl⟩ := Set.mem_pow.1 h
    choose o r using fun i => (f i).2
    have : ∀ y (o : Option ι), eval y (o.elim 1 X : MvPolynomial ι ℂ) = o.elim 1 y := fun y o => by cases o <;> simp
    simpa only [List.prod_ofFn, ← r, map_prod, this, ν] using e o
  | zero => simp
  | add P Q _ _ a b => simp only [map_add, a, b, add_mul, Finset.sum_add_distrib]
  | smul c P _ a => simp only [smul_eval, a, Finset.mul_sum, mul_assoc]
theorem norm_le_total_norm {Q : MvPolynomial ι ℂ} (h : Q ∈ inverse_sq_list ι ^ k) : Q.totalDegree ≤ k := by
  suffices inverse_sq_list ι ^ k ≤ restrictTotalDegree ι ℂ k from (mem_restrictTotalDegree _ _ _).1 (this h)
  clear h
  induction k with
  | zero => rw [pow_zero, Submodule.one_le, mem_restrictTotalDegree, totalDegree_one]
  | succ k ih =>
    rw [pow_succ]
    refine mul_le.2 fun P a Q b => (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul P Q).trans (add_le_add
      ((mem_restrictTotalDegree _ _ _).1 (ih a)) ((mem_restrictTotalDegree _ _ _).1 (span_le.2 ?_ b))))
    rintro _ ⟨_ | i, rfl⟩ <;> simp [mem_restrictTotalDegree]
variable {l m n : Type}
def compatible_embedding_structure (k : ℕ) (M : Matrix l m (MvPolynomial ι ℂ)) : Prop := ∀ i j, M i j ∈ inverse_sq_list ι ^ k
variable {M M' : Matrix l m (MvPolynomial ι ℂ)}
theorem compatible_embedding_structure.up (h : compatible_embedding_structure k M) (e : k ≤ d := by omega) : compatible_embedding_structure d M := fun i j =>
  (pow_le_pow_right' (Submodule.one_le.2 (subset_span (Set.mem_range_self none))) e : inverse_sq_list ι ^ k ≤ inverse_sq_list ι ^ d) (h i j)
theorem compatible_embedding_structure.c (A : Matrix l m ℂ) : compatible_embedding_structure (ι := ι) k (A.map C) := compatible_embedding_structure.up (k := 0) fun i j => by
  rw [pow_zero]; exact algebraMap_mem (A i j)
theorem compatible_embedding_structure.add (h : compatible_embedding_structure k M) (h' : compatible_embedding_structure k M') : compatible_embedding_structure k (M + M') := fun i j => add_mem (h i j) (h' i j)
theorem compatible_embedding_structure.sub_2 (h : compatible_embedding_structure k M) (h' : compatible_embedding_structure k M') : compatible_embedding_structure k (M - M') := fun i j => sub_mem (h i j) (h' i j)
theorem compatible_embedding_structure.submatrix_2 (h : compatible_embedding_structure k M) (t : ℂ) : compatible_embedding_structure k ((C t : MvPolynomial ι ℂ) • M) := fun i j =>
  show C t * M i j ∈ _ by rw [C_mul']; exact smul_mem _ t (h i j)
theorem compatible_embedding_structure.mul [Fintype m] {N : Matrix m n (MvPolynomial ι ℂ)} (h : compatible_embedding_structure k M) (h' : compatible_embedding_structure d N) : compatible_embedding_structure (k + d) (M * N) := fun i j =>
  sum_mem fun a _ => pow_add (inverse_sq_list ι) k d ▸ mul_mem_mul (h i a) (h' a j)
theorem compatible_embedding_structure.one_2 [DecidableEq m] : compatible_embedding_structure k (1 : Matrix m m (MvPolynomial ι ℂ)) := by
  simpa only [Matrix.map_one _ C_0 C_1] using compatible_embedding_structure.c (ι := ι) (k := k) (1 : Matrix m m ℂ)
theorem compatible_embedding_structure.det [Fintype m] [DecidableEq m] {M : Matrix m m (MvPolynomial ι ℂ)} (h : compatible_embedding_structure k M) : M.det ∈ inverse_sq_list ι ^ (k * Fintype.card m) := by
  have : ∀ (s : Finset m) (f : m → MvPolynomial ι ℂ), (∀ i, f i ∈ inverse_sq_list ι ^ k) → ∏ i ∈ s, f i ∈ inverse_sq_list ι ^ (k * s.card) := fun s f h => by
    induction s using Finset.cons_induction with
    | empty => exact Submodule.one_le.1 (pow_zero _).ge
    | cons a s n ih => rw [Finset.prod_cons, Finset.card_cons, mul_add, mul_one, add_comm, pow_add]; exact mul_mem_mul (h a) ih
  rw [det_apply]
  exact sum_mem fun σ _ => smul_of_tower_mem _ _ (this _ _ fun i => h _ i)
theorem col_elem_in_span (i : ι) : X i ∈ inverse_sq_list ι ^ 1 := (pow_one (inverse_sq_list ι)).symm ▸ subset_span ⟨some i, rfl⟩

end fast_growing_bounds_algebraic.M.matrix_group_action_vanishing
