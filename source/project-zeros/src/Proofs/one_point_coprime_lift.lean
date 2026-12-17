module
public import Proofs.coprime_pair_weighted_sum
public import Proofs.gl2_polynomial_action

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.scaled_weighted_decomposition
variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k') {ι : Type}
theorem one_point_map_commutes (l : OnePoint k) (x y : k[X]) :
    linear_combination_at_point (l.map φ) (x.map φ) (y.map φ) = (linear_combination_at_point l x y).map φ := by
  cases l <;> simp [linear_combination_at_point, Polynomial.map_sub]
theorem one_point_invariant_under_map (b : OnePoint k) (D : ℕ) (q : k[X]) :
    boundary_weight_probabilistic_independence_bounds (b.map φ) D (q.map φ) = boundary_weight_probabilistic_independence_bounds b D q := by
  cases b <;> simp [boundary_weight_probabilistic_independence_bounds, ← eq_rootMultiplicity_map φ.injective]
theorem one_point_relation_preserved_under_map {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D : ℕ} {x y : k[X]}
    (h : admissible_pair_condition n N b l D x y) :
    admissible_pair_condition n N (fun v => (b v).map φ) (fun v => (l v).map φ) D (x.map φ) (y.map φ) := by
  refine ⟨by simpa using h.1, by simpa using h.2.1, fun v boolean_component_weight => ?_⟩
  rw [one_point_map_commutes, one_point_invariant_under_map, Polynomial.map_eq_zero]
  exact h.2.2 v boolean_component_weight
theorem one_point_product_map_commutes (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    arithmetic_polynomial n N (fun v => (b v).map φ) = (arithmetic_polynomial n N b).map φ := by
  rw [arithmetic_polynomial, arithmetic_polynomial, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun v _ => by cases b v <;> simp
theorem coprime_lift_bound_scaled_weighted_decomposition_3 {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : optimal_coprime_pair (fun v => 2 * n v) N f g) {f' g' : k'[X]} (h' : IsCoprime f' g') :
    approx_error (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤
      global_weighted_sum (fun v => 2 * n v) N f g := by
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ :=
    exists_polynomial_pair_with_determinant n N (id : OnePoint k → OnePoint k) id (Set.injOn_id _)
  obtain ⟨f₀, g₀, h₀, h₀'⟩ := exists_coprime_pair_nonneg (fun v => 2 * n v) (fun v => even_two_mul _) N
  have hle := h.2 f₀ g₀ h₀.1
  have hk := coprime_pair_bound (Set.injOn_id _) hG hs hs' hd h.1
  have e1 : f * y = g * x → global_weighted_sum (fun v => 2 * n v) N f g = 2 * G := hk.1
  have e2 : f * y ≠ g * x → global_weighted_sum (fun v => 2 * n v) N f g ≤ -(2 * G) := hk.2
  have hinj : Set.InjOn (fun v : OnePoint k => v.map φ) N :=
    fun u _ v _ e => Option.map_injective φ.injective e
  have hd' : x.map φ * y'.map φ - y.map φ * x'.map φ = arithmetic_polynomial n N (fun v => (id v).map φ) := by
    rw [one_point_product_map_commutes, ← hd, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul]
  have hk' := coprime_pair_bound hinj hG (one_point_relation_preserved_under_map φ hs) (one_point_relation_preserved_under_map φ hs') hd' h'
  have eval_rename_sum_inr_eq_aeval_map : f' * y.map φ = g' * x.map φ →
      approx_error (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' = 2 * G := hk'.1
  have bounded_rational_projection_from_linear_map : f' * y.map φ ≠ g' * x.map φ →
      approx_error (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ -(2 * G) := hk'.2
  by_cases e : f * y = g * x <;> by_cases e' : f' * y.map φ = g' * x.map φ
  all_goals first | have := e1 e | have := e2 e
  all_goals first | have := eval_rename_sum_inr_eq_aeval_map e' | have := bounded_rational_projection_from_linear_map e'
  all_goals omega
theorem one_point_sum_reindexing (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    approx_error (fun v => a (N.equivFin.symm v)) Finset.univ (fun v => b (N.equivFin.symm v))
      (fun v => l (N.equivFin.symm v)) f g = approx_error a N b l f g := by
  rw [approx_error, approx_error, Equiv.sum_comp N.equivFin.symm fun v : N => local_contribution (a v) (b v) (l v) f g,
    Finset.sum_coe_sort N fun v => local_contribution (a v) (b v) (l v) f g]
variable [DecidableEq k']
theorem gl_action_realizes_map [Finite k] [Infinite k'] : ∃ (γ : GL (Fin 2) k') (b : OnePoint k → k'),
    ∀ v, γ • (b v : OnePoint k') = v.map φ := by
  obtain ⟨c, hc⟩ : ∃ c : k', ∀ a, φ a - c ≠ 0 := by
    by_contra! h
    have : Finite k' := Finite.of_surjective φ fun c => (h c).imp fun a e => (sub_eq_zero.1 e)
    exact not_finite k'
  refine ⟨GeneralLinearGroup.mkOfDetNeZero !![c, 1; 1, 0] (by simp),
    fun v => v.elim 0 fun a => (φ a - c)⁻¹, fun v => ?_⟩
  cases v with
  | infty => simp [OnePoint.smul_some_eq_ite]
  | coe a =>
    simp [OnePoint.smul_some_eq_ite, hc a]
    linear_combination c * mul_inv_cancel₀ (hc a)
theorem ultraproduct_twisted_action_limit {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : optimal_coprime_pair (fun v => 2 * n v) N f g) (γ : GL (Fin 2) k') (b : OnePoint k → OnePoint k')
    (hb : ∀ v, γ • b v = v.map φ) : ∃ F G : k'[X], IsCoprime F G ∧
      approx_error (fun v => 2 * n v) N b (fun v => v.map φ) F G = global_weighted_sum (fun v => 2 * n v) N f g ∧
      (∀ s, reduce_modulo_place F G (b s) = (reduce_modulo_place f g s).map φ) ∧
      ∀ F' G', IsCoprime F' G' →
        approx_error (fun v => 2 * n v) N b (fun v => v.map φ) F' G' ≤
          global_weighted_sum (fun v => 2 * n v) N f g := by
  obtain ⟨is_unit_preserved_under_ring_map, complex_sign_to_zmod2⟩ := field_hom_preserves_invariants φ (fun v => 2 * n v) N id id f g
  have hc : IsCoprime (f.map φ) (g.map φ) := by simpa using h.1.map (mapRingHom φ)
  obtain ⟨hcop, sieve_nonzero_cond, hlv⟩ :=
    gl_action_preserves_coprimality_and_invariants γ (fun v => 2 * n v) N b (fun v : OnePoint k => v.map φ) hc
  refine ⟨_, _, hcop, ?_, fun s => by rw [hlv, hb]; exact complex_sign_to_zmod2 s, fun F' G' hFG => ?_⟩
  · rw [sieve_nonzero_cond, show (fun v => γ • b v) = fun v : OnePoint k => v.map φ from funext hb]
    exact is_unit_preserved_under_ring_map
  obtain ⟨h_is_coprime, h_min_gap, -⟩ := gl_action_preserves_coprimality_and_invariants γ⁻¹ (fun v => 2 * n v) N
    (fun v : OnePoint k => v.map φ) (fun v => v.map φ) hFG
  rw [show (fun v : OnePoint k => γ⁻¹ • v.map φ) = b from
    funext fun v => by rw [← hb, inv_smul_smul]] at h_min_gap
  rw [← h_min_gap]
  exact coprime_lift_bound_scaled_weighted_decomposition_3 φ h h_is_coprime

end entropy_decomposition_determinant.probabilistic_independence_bounds.scaled_weighted_decomposition
