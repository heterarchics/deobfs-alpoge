module

public import Proofs.coprime_polynomial_invariants
public import Proofs.gl2_poly_transform

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.scaled_weighted_decomposition
variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k') {ι : Type}

theorem one_point_resultant_map (l : OnePoint k) (x y : k[X]) : linear_combination_at_point (l.map φ) (x.map φ) (y.map φ) = (linear_combination_at_point l x y).map φ := by
  cases l <;> simp [linear_combination_at_point]

theorem evaluation_map_commutes (b : OnePoint k) (D : ℕ) (q : k[X]) : valuation_log_at (b.map φ) D (q.map φ) = valuation_log_at b D q := by
  cases b
  · simp [valuation_log_at]
  · exact (eq_rootMultiplicity_map φ.injective _).symm

theorem interpolation_condition_preserved_under_map {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D : ℕ} {x y : k[X]} (h : bounded_with_local_conditions n N b l D x y) :
    bounded_with_local_conditions n N (fun v => (b v).map φ) (fun v => (l v).map φ) D (x.map φ) (y.map φ) := by
  refine ⟨natDegree_map_le.trans h.1, natDegree_map_le.trans h.2.1, fun v boolean_component_weight => ?_⟩
  simpa only [one_point_resultant_map, evaluation_map_commutes, Polynomial.map_eq_zero] using h.2.2 v boolean_component_weight

theorem product_map_commutes_scaled_weighted_decomposition (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    product_of_local_factors_probabilistic_independence_bounds n N (fun v => (b v).map φ) = (product_of_local_factors_probabilistic_independence_bounds n N b).map φ := by
  rw [product_of_local_factors_probabilistic_independence_bounds, product_of_local_factors_probabilistic_independence_bounds, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases b v <;> simp

theorem coprime_lift_bound_scaled_weighted_decomposition_2 {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : optimal_coprime_pair (fun v => 2 * n v) N f g) {f' g' : k'[X]} (h' : IsCoprime f' g') :
    approx_error (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ global_weighted_sum (fun v => 2 * n v) N f g := by
  obtain ⟨G, x, y, x', y', hG, s, s', hd⟩ := existence_bounded_polynomial_pair n N id id (Set.injOn_id _)
  have up : approx_error (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ 2 * G := by
    have distance_p1X_2L := coprime_pair_invariant_bound (Option.map_injective φ.injective).injOn hG (interpolation_condition_preserved_under_map φ s) (interpolation_condition_preserved_under_map φ s')
      ((by simp [← hd] : _ = (product_of_local_factors_probabilistic_independence_bounds n N id).map φ).trans (product_map_commutes_scaled_weighted_decomposition φ n N id).symm) h'
    by_cases embed_extended_into_augmented : f' * y.map φ = g' * x.map φ
    · exact (distance_p1X_2L.1 embed_extended_into_augmented).le
    · exact (distance_p1X_2L.2 embed_extended_into_augmented).trans (by omega)
  obtain ⟨f₀, g₀, uniform_valuation_bound_valuation_bound_construction, nonneg⟩ := nonneg_invariant_for_even_multiplicity (fun v => 2 * n v) (fun v => even_two_mul _) N
  have := h.2 f₀ g₀ uniform_valuation_bound_valuation_bound_construction.1
  have distance_p1X_2L := coprime_pair_invariant_bound (Set.injOn_id _) hG s s' hd h.1
  rw [← global_weighted_sum] at distance_p1X_2L
  by_cases embed_extended_into_augmented : f * y = g * x
  · exact up.trans (distance_p1X_2L.1 embed_extended_into_augmented).ge
  · have := distance_p1X_2L.2 embed_extended_into_augmented
    omega

theorem equiv_fin_reindex (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    approx_error (fun v => a (N.equivFin.symm v)) Finset.univ (fun v => b (N.equivFin.symm v))
      (fun v => l (N.equivFin.symm v)) f g = approx_error a N b l f g := by
  rw [approx_error, approx_error, ← Finset.sum_coe_sort N, ← N.equivFin.symm.sum_comp]

variable [DecidableEq k']
theorem exists_gl_action_extending_phi [Finite k] [Infinite k'] : ∃ (γ : GL (Fin 2) k') (b : OnePoint k → k'),
    ∀ v, γ • (b v : OnePoint k') = v.map φ := by
  obtain ⟨c, hc⟩ := (Set.finite_range φ).exists_notMem
  let γ : GL (Fin 2) k' := GeneralLinearGroup.mkOfDetNeZero !![c, 1; 1, 0] (by simp [det_fin_two])
  have infty : γ • (OnePoint.infty : OnePoint k') = c := by simp [γ, OnePoint.smul_infty_eq_ite]
  have fin : ∀ v : OnePoint k, ∃ b : k', γ • (b : OnePoint k') = v.map φ := fun v => by
    refine (OnePoint.ne_infty_iff_exists (x := γ⁻¹ • v.map φ)).1 (fun h => ?_) |>.imp fun b hb => ?_
    · rw [inv_smul_eq_iff, infty] at h
      cases v
      · simp at h
      · exact hc ⟨_, by simpa using h⟩
    · rw [hb, smul_inv_smul]
  choose b hb using fin
  exact ⟨γ, b, hb⟩

theorem optimal_coprime_lift_exists {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : optimal_coprime_pair (fun v => 2 * n v) N f g) (γ : GL (Fin 2) k') (b : OnePoint k → OnePoint k')
    (hb : ∀ v, γ • b v = v.map φ) : ∃ F G : k'[X], IsCoprime F G ∧
      approx_error (fun v => 2 * n v) N b (fun v => v.map φ) F G = global_weighted_sum (fun v => 2 * n v) N f g ∧
      (∀ s, reduce_modulo_place F G (b s) = (reduce_modulo_place f g s).map φ) ∧
      ∀ F' G', IsCoprime F' G' →
        approx_error (fun v => 2 * n v) N b (fun v => v.map φ) F' G' ≤ global_weighted_sum (fun v => 2 * n v) N f g := by
  obtain ⟨co, distance_p1X_2L, val⟩ := gl2_transform_preserves_coprimality_and_invariants γ (fun v => 2 * n v) N b (fun v => v.map φ) ((isCoprime_map φ).2 h.1)
  obtain ⟨inv_preserved, val'⟩ := ring_homomorphism_preserves_invariants φ (fun v => 2 * n v) N id id f g
  refine ⟨_, _, co, ?_, fun s => by rw [val, hb, val'], fun F' G' h' => ?_⟩
  · simp only [distance_p1X_2L, hb]
    exact inv_preserved
  · obtain ⟨weighted_homog_coeff_homogeneous, back, -⟩ := gl2_transform_preserves_coprimality_and_invariants γ⁻¹ (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) h'
    have move : (fun v : OnePoint k => γ⁻¹ • v.map φ) = b := funext fun v => by rw [← hb, inv_smul_smul]
    rw [← move, ← back]
    exact coprime_lift_bound_scaled_weighted_decomposition_2 φ h weighted_homog_coeff_homogeneous

end entropy_decomposition_determinant.probabilistic_independence_bounds.scaled_weighted_decomposition
