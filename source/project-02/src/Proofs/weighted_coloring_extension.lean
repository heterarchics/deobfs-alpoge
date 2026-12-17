module

public import Proofs.coloring_extension_bound
public import Proofs.bounded_moment_products

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.truncated_pattern_sum_bounds
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ)

def extend_index_map (z : (V → Fin m) → A) (x : ∀ s : independent_pair_structure V m, Ξ s.1.2) (t : V → Fin (m + 1)) (v : V) : Ξ v :=
  if h : ∃ q : V → Fin m, extend_coloring_at_vertex q v = t then r h.choose (z h.choose) v else x ⟨(t, v), h⟩

def weighted_sum_over_extensions (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (x : ∀ s : independent_pair_structure V m, Ξ s.1.2) : ℚ :=
  ∑ z : (V → Fin m) → A, (∏ q, θ q (z q)) * ∏ t, G t (extend_index_map r z x t)

theorem extend_index_consistency (z : (V → Fin m) → A) (x : ∀ s : independent_pair_structure V m, Ξ s.1.2) (q : V → Fin m) (v : V) :
    extend_index_map r z x (extend_coloring_at_vertex q v) v = r q (z q) v := by
  have h : ∃ q' : V → Fin m, extend_coloring_at_vertex q' v = extend_coloring_at_vertex q v := ⟨q, rfl⟩
  rw [extend_index_map, dite_eq_left h, extend_coloring_injective v h.choose_spec]

theorem retraction_recovers_x (z : (V → Fin m) → A) (x : ∀ s : independent_pair_structure V m, Ξ s.1.2) (s : independent_pair_structure V m) :
    extend_index_map r z x s.1.1 s.1.2 = x s :=
  dite_eq_right s.2

theorem retraction_update_invariance (z : (V → Fin m) → A) (x : ∀ s : independent_pair_structure V m, Ξ s.1.2) {q : V → Fin m} (a : A)
    {t : V → Fin (m + 1)} {v : V} (h : extend_coloring_at_vertex q v ≠ t) :
    extend_index_map r (Function.update z q a) x t v = extend_index_map r z x t v := by
  by_cases ht : ∃ q' : V → Fin m, extend_coloring_at_vertex q' v = t
  · obtain ⟨q', rfl⟩ := ht
    rw [extend_index_consistency, extend_index_consistency, Function.update_of_ne fun e => h (by rw [e])]
  · rw [extend_index_map, extend_index_map, dite_eq_right ht, dite_eq_right ht]

theorem sum_decomposition_of {ι : Type} [Fintype ι] (G : ι → (∀ v, Ξ v) → ℚ) :
    weighted_sum_over_extensions r θ (fun _ => ∑ k, G k) = ∑ c : (V → Fin (m + 1)) → ι, weighted_sum_over_extensions r θ fun t => G (c t) := by
  funext x
  simp only [weighted_sum_over_extensions, Finset.sum_apply, Fintype.prod_sum, mul_sum]
  exact sum_comm

theorem nonvanishing_implies_nonvanishing_G {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} (h : weighted_sum_over_extensions r θ G ≠ 0) (t : V → Fin (m + 1)) :
    G t ≠ 0 := fun e => h <| funext fun x => sum_eq_zero fun z _ => by
  rw [prod_eq_zero (mem_univ t) (congrFun e _), mul_zero]

variable {θ}

theorem triangle_inequality_truncated_pattern_sum_bounds (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (x : ∀ s : independent_pair_structure V m, Ξ s.1.2) :
    |(weighted_sum_over_extensions r θ G x : ℝ)| ≤ ∑ z : (V → Fin m) → A, ∏ t, |(G t (extend_index_map r z x t) : ℝ)| := by
  rw [weighted_sum_over_extensions, Rat.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z _ => ?_)
  rw [Rat.cast_mul, abs_mul, Rat.cast_prod, Rat.cast_prod, abs_prod, abs_prod]
  refine mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _)
    (prod_le_one₀ (fun _ _ => abs_nonneg _) fun q _ => ?_)
  rcases hθ q (z q) with e | e <;> simp [e]

theorem divisibility_truncated_pattern_sum_bounds (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} {N : ℕ}
    {e : (V → Fin (m + 1)) → ℕ} (hG : ∀ t w, ∃ n : ℤ, G t w = N ^ e t * n) (x : ∀ s : independent_pair_structure V m, Ξ s.1.2) :
    ∃ n : ℤ, weighted_sum_over_extensions r θ G x = N ^ (∑ t, e t) * n := by
  choose n hn using hG
  have h_theta_2 (q a) : ∃ k : ℤ, θ q a = k := by
    rcases hθ q a with e | e
    exacts [⟨0, by simp [e]⟩, ⟨1, by simp [e]⟩]
  choose k hk using h_theta_2
  refine ⟨∑ z : (V → Fin m) → A, (∏ q, k q (z q)) * ∏ t, n t (extend_index_map r z x t), ?_⟩
  simp only [weighted_sum_over_extensions, hn, hk, prod_mul_distrib, prod_pow_eq_pow_sum, Int.cast_sum, Int.cast_mul, Int.cast_prod, mul_sum,
    mul_left_comm]

variable {is_integer_matrix_integer_matrix_properties Wo : V → Type} [∀ v, Fintype (is_integer_matrix_integer_matrix_properties v)] [∀ v, Fintype (Wo v)] {R ν : ℕ} (T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ)
  (u : (V → Fin m) → (Fin ν → (∀ v, is_integer_matrix_integer_matrix_properties v) × Fin R) → Fin ν → ∀ v, Wo v)
  (θ : (V → Fin m) → (Fin ν → (∀ v, is_integer_matrix_integer_matrix_properties v) × Fin R) → ℚ)

theorem unfold_truncated_pattern_sum_bounds : ((product_decomposition_multilinear_map T m R).power_2 ν).weighted_sum_eval_weighted_sum_operations u θ =
    weighted_sum_over_extensions (Ξ := fun v => Fin ν → is_integer_matrix_integer_matrix_properties v × Wo v) (fun q a v i => ((a i).1 v, u q a i v)) θ fun _ => power_2 ν T := by
  funext x
  refine sum_congr rfl fun z _ => congrArg _ (prod_comm.trans (prod_congr rfl fun t _ => prod_congr rfl fun i _ => ?_))
  refine congrArg T (funext fun v => ?_)
  unfold extend_index_map
  split_ifs <;> rfl

theorem eval_truncated_pattern_sum_bounds (x) : ((product_decomposition_multilinear_map T m R).power_2 ν).weighted_sum_eval_weighted_sum_operations u θ x =
    weighted_sum_over_extensions (Ξ := fun v => (Fin ν → is_integer_matrix_integer_matrix_properties v) × (Fin ν → Wo v)) (fun q a v => (fun i => (a i).1 v, fun i => u q a i v)) θ
      (fun _ => n_fold_product_function ν T) fun s => (fun i => (x s i).1, fun i => (x s i).2) := by
  refine sum_congr rfl fun z _ => congrArg _ (prod_comm.trans (prod_congr rfl fun t _ => prod_congr rfl fun i _ => ?_))
  refine congrArg T (funext fun v => ?_)
  unfold extend_index_map
  split_ifs <;> rfl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.truncated_pattern_sum_bounds
