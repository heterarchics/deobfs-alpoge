import Proofs.bilinear_form_invariance

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.global_zeta_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations normed_smul_metric_space entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_4.Sub entropy_decomposition_determinant.ring_like_structure_on_relation

theorem eigenvalue_invariance_implies_subspace_containment_group_action_invariance_3 : eigenvalue_invariance_implies_subspace_containment_group_action_invariance_2 := by
  intro c2 A k E ℓ s u j G hk hs hus h₀ hs'
  have := Fact.mk ℓ.2
  set T := (A.pl ℓ).T
  set V : Fin (j + 1) → A.M.Sub Unit := fun i => (E.box_sum_over_finite_set ((s : ℚ), 1)).step ((E.is_real_vector : ℝ) - j - (i : ℕ) * k)
  set Z := T.holds_for_small_eta ((G : ℝ) * padicValInt ℓ u) (A.conjugate_tau ℓ ((E.box_sum_over_finite_set ((s : ℚ), 1)).step ((E.is_real_vector : ℝ) - j - G * k)))
  have e0 : g_S_bound (padic_matrix_height_bounds.ev 0 (j + 1)) (E.atom_collection (j + 1)) = (E.box_sum_over_finite_set (0, 1)).step ((E.is_real_vector : ℝ) - j) := by
    have q : imag_det_def ((0 : ℤ), (1 : ℤ)) = ((0 : ℚ), 1) := by simp [imag_det_def]
    have := euclidean_step_telescoping_bounds.step_equals E (p := ((0 : ℤ), (1 : ℤ))) (q ▸ h₀) j
    rw [q] at this
    simpa using this
  have h_padic_val_le : (padicValInt ℓ u : ℝ) ≤ padicValInt ℓ s := by
    have h := (padicValInt_dvd_iff (p := ℓ) (padicValInt ℓ u) s).1 ((padicValInt_dvd u).trans hus)
    exact_mod_cast h.resolve_left hs
  have term : ∀ i : Fin (j + 1), T.nat_poly_bound_growth_bound_predicates ((i : ℕ) * padicValInt ℓ s) (A.conjugate_tau ℓ (V i)) ≤ Z := by
    intro i
    have hC := (A.approx_dual_basis ℓ (V i)).1
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · refine le_trans ?_ le_sup_left
      have h1 : T.nat_poly_bound_growth_bound_predicates ((i : ℕ) * padicValInt ℓ s) (A.conjugate_tau ℓ (V i)) ≤ A.conjugate_tau ℓ (V i) := by
        have := antitone_in_time (T := T) (mul_nonneg (Nat.cast_nonneg (i : ℕ)) (Nat.cast_nonneg (padicValInt ℓ s))) hC.1
        rwa [shift_zero_eq_id_shift_lift_convexity hC.1] at this
      refine h1.trans ((A.conjugate_tau ℓ).mono (step_function_structure_entropy_decomposition_determinant.anti _ ?_))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · refine le_trans ?_ le_sup_right
      refine ((strict_mono_iff _ hC.1 pow_in_class).2 hC.2.1).trans (antitone_in_time ?_ pow_in_class)
      have : (G : ℝ) ≤ (i : ℕ) := by exact_mod_cast hi
      have h0 : (0 : ℝ) ≤ padicValInt ℓ u := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      nlinarith
  have key : (A.conjugate_tau ℓ (E.atom_collection (j + 1))).map (padic_matrix_height_bounds.ev 0 (j + 1)) ≤ Z := by
    have split := euclidean_step_telescoping_bounds.adjugate_matrix_product_is_identity (g := !![1, -s; 0, 1]) (by simp [Matrix.det_fin_two]) (j + 1)
    refine (sub_map_mono _ ((A.conjugate_tau ℓ).mono (c2 A k E s j hk hs'))).trans ?_
    rw [map_of_inverse ℓ split, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, padic_matrix_height_bounds.ev, matrix_map_vec_mul]
    have ev : (((!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * 0 + (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * 1,
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * 0 + (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * 1)) =
        (-s, 1) := by simp
    rw [ev, ← padic_matrix_height_bounds.ev, eq_inf_indicator]
    refine padic_matrix_height_bounds.inf_map_le_of_pointwise _ _ fun i => ?_
    rw [padic_matrix_height_bounds.ev_eq_pow, A.cross_rel ℓ _ (A.approx_dual_basis ℓ _).1.1 _ (pow_ne_zero _ (neg_ne_zero.2 hs)),
      padic_matrix_height_bounds.padic_val_of_power ℓ, show padicValInt ℓ (-s) = padicValInt ℓ s by simp [padicValInt]]
    exact term i
  calc T.rel (A.conjugate_tau ℓ ((E.box_sum_over_finite_set (0, 1)).step ((E.is_real_vector : ℝ) - j))) Z
      ≤ T.rel (A.conjugate_tau ℓ (g_S_bound (padic_matrix_height_bounds.ev 0 (j + 1)) (E.atom_collection (j + 1))))
          ((A.conjugate_tau ℓ (E.atom_collection (j + 1))).map (padic_matrix_height_bounds.ev 0 (j + 1))) +
        T.rel ((A.conjugate_tau ℓ (E.atom_collection (j + 1))).map (padic_matrix_height_bounds.ev 0 (j + 1))) Z := by
        rw [e0]
        exact distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _
    _ = A.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (j + 1)) (E.atom_collection (j + 1)) := by
        rw [T.rel_zero_of_le key, add_zero]
        rfl

end bounded_height_framework.E.global_zeta_properties
