module

public import Proofs.coloring_cardinality_bound
public import Proofs.bounded_moment_products

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.truncated_pattern_sum_bounds
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ)

def recursive_evaluation (z : (V → Fin m) → A) (x : ∀ s : independent_pair_structure V m, Ξ s.1.2) (t : V → Fin (m + 1))
    (v : V) : Ξ v :=
  if h : ∃ q : V → Fin m, extend_coloring_at_vertex q v = t then r h.choose (z h.choose) v else x ⟨(t, v), h⟩

def extended_siegel_domain (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (x : ∀ s : independent_pair_structure V m, Ξ s.1.2) : ℚ :=
  ∑ z : (V → Fin m) → A, (∏ q, θ q (z q)) * ∏ t, G t (recursive_evaluation r z x t)

theorem recursive_eval_base_case (z : (V → Fin m) → A) (x : ∀ s : independent_pair_structure V m, Ξ s.1.2) (q : V → Fin m)
    (v : V) :
    recursive_evaluation r z x (extend_coloring_at_vertex q v) v = r q (z q) v := by
  have h : ∃ q' : V → Fin m, extend_coloring_at_vertex q' v = extend_coloring_at_vertex q v := ⟨q, rfl⟩
  rw [recursive_evaluation, dif_pos h, coloring_evaluation_injective v h.choose_spec]

theorem recursive_eval_consistent (z : (V → Fin m) → A) (x : ∀ s : independent_pair_structure V m, Ξ s.1.2) (s : independent_pair_structure V m) :
    recursive_evaluation r z x s.1.1 s.1.2 = x s :=
  dif_neg s.2

theorem recursive_eval_update_irrelevant (z : (V → Fin m) → A) (x : ∀ s : independent_pair_structure V m, Ξ s.1.2) {q : V → Fin m}
    (a : A) {t : V → Fin (m + 1)} {v : V} (h : extend_coloring_at_vertex q v ≠ t) :
    recursive_evaluation r (Function.update z q a) x t v = recursive_evaluation r z x t v := by
  unfold recursive_evaluation
  split_ifs with h'
  · rw [Function.update_of_ne (by rintro rfl; exact h h'.choose_spec)]
  · rfl

theorem multilinear_expansion_truncated_pattern_sum_bounds {ι : Type} [Fintype ι] (G : ι → (∀ v, Ξ v) → ℚ) :
    extended_siegel_domain r θ (fun _ => ∑ k, G k) = ∑ c : (V → Fin (m + 1)) → ι, extended_siegel_domain r θ fun t => G (c t) := by
  funext x
  simp only [extended_siegel_domain, Finset.sum_apply, Fintype.prod_sum, mul_sum]
  exact Finset.sum_comm

theorem nonvanishing_component_truncated_pattern_sum_bounds {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} (h : extended_siegel_domain r θ G ≠ 0)
    (t : V → Fin (m + 1)) :
    G t ≠ 0 := fun hG => h <| funext fun x => sum_eq_zero fun z _ => by
  rw [prod_eq_zero (mem_univ t) (congrFun hG _), mul_zero]

variable {θ}

theorem multilinear_bound (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (x : ∀ s : independent_pair_structure V m, Ξ s.1.2) :
    |(extended_siegel_domain r θ G x : ℝ)| ≤ ∑ z : (V → Fin m) → A, ∏ t, |(G t (recursive_evaluation r z x t) : ℝ)| := by
  rw [extended_siegel_domain, Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  simp only [Rat.cast_mul, Rat.cast_prod, abs_mul, Finset.abs_prod]
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun q _ => ?_)
  rcases hθ q (z q) with h | h <;> simp [h]

theorem sum_factorization_with_power_n (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ}
    {N : ℕ} {e : (V → Fin (m + 1)) → ℕ} (hG : ∀ t w, ∃ n : ℤ, G t w = N ^ e t * n)
    (x : ∀ s : independent_pair_structure V m, Ξ s.1.2) :
    ∃ n : ℤ, extended_siegel_domain r θ G x = N ^ (∑ t, e t) * n := by
  choose n hn using hG
  have hk : ∀ q a, ∃ k : ℤ, θ q a = k := fun q a =>
    (hθ q a).elim (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩
  choose k hk using hk
  refine ⟨∑ z, (∏ q, k q (z q)) * ∏ t, n t (recursive_evaluation r z x t), ?_⟩
  simp only [extended_siegel_domain, hk, hn, prod_mul_distrib, prod_pow_eq_pow_sum, Int.cast_sum,
    Int.cast_mul, Int.cast_prod, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable {is_integer_matrix_integer_matrix_properties Wo : V → Type} [∀ v, Fintype (is_integer_matrix_integer_matrix_properties v)] [∀ v, Fintype (Wo v)] {R ν : ℕ}
  (T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ)
  (u : (V → Fin m) → (Fin ν → (∀ v, is_integer_matrix_integer_matrix_properties v) × Fin R) → Fin ν → ∀ v, Wo v)
  (θ : (V → Fin m) → (Fin ν → (∀ v, is_integer_matrix_integer_matrix_properties v) × Fin R) → ℚ)

theorem rewrites_as : ((product_lift_construction T m R).nat_poly_bound_growth_bound_predicates ν).loc_product_form_transfer u θ =
    extended_siegel_domain (Ξ := fun v => Fin ν → is_integer_matrix_integer_matrix_properties v × Wo v) (fun q a v i => ((a i).1 v, u q a i v)) θ
      fun _ => nat_poly_bound_growth_bound_predicates ν T := by
  funext x
  simp only [compatible_family_truncated_gauge_approximation.loc_product_form_transfer, compatible_family_truncated_gauge_approximation.nat_poly_bound_growth_bound_predicates, product_lift_construction, extended_siegel_domain, entropy_decomposition_determinant.nat_poly_bound_growth_bound_predicates]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.prod_comm]
  refine congrArg _ (prod_congr rfl fun t _ => prod_congr rfl fun i _ =>
    congrArg T (funext fun v => ?_))
  unfold recursive_evaluation
  split_ifs <;> rfl

theorem eval_rewrites_as (x) : ((product_lift_construction T m R).nat_poly_bound_growth_bound_predicates ν).loc_product_form_transfer u θ x =
    extended_siegel_domain (Ξ := fun v => (Fin ν → is_integer_matrix_integer_matrix_properties v) × (Fin ν → Wo v))
      (fun q a v => (fun i => (a i).1 v, fun i => u q a i v)) θ
      (fun _ => n_fold_product_function ν T) fun s => (fun i => (x s i).1, fun i => (x s i).2) := by
  simp only [compatible_family_truncated_gauge_approximation.loc_product_form_transfer, compatible_family_truncated_gauge_approximation.nat_poly_bound_growth_bound_predicates, product_lift_construction, extended_siegel_domain, n_fold_product_function]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.prod_comm]
  refine congrArg _ (prod_congr rfl fun t _ => prod_congr rfl fun i _ =>
    congrArg T (funext fun v => ?_))
  unfold recursive_evaluation
  split_ifs <;> rfl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.truncated_pattern_sum_bounds
