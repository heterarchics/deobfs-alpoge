import Proofs.bilinear_energy_pairing
import Proofs.padic_matrix_height_bounds
import Proofs.coprime_matrix_submodule

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.bilinear_lipschitz_energy
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure entropy_decomposition_determinant.matrix_step_filtration_foundations normed_smul_metric_space entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2.Sub entropy_decomposition_determinant.ring_like_structure_on_relation

theorem elliptic_curve_height_step_bound {A : adelic_structure} {k : ℕ} (E : bounded_matrix_family A k) (s : ℤ) (j : ℕ) (hk : 2 ≤ k)
    (hs : E.twisted_all_steps_in_complement ((s : ℚ), 1)) :
    E.step_infimum_submodule (j + 1) ≤ mapped_sub (matrix_step_filtration_foundations.matrix_to_companion_matrix !![1, -s; 0, 1] (j + 1))
      (matrix_step_filtration_foundations.singletons_iInf fun i : Fin (j + 1) => (E.support_pair ((s : ℚ),
        1)).step ((E.total_rank_sum : ℝ) - j - (i : ℕ) * k)) := by
  set g : Matrix (Fin 2) (Fin 2) ℚ := matrix_map_int_to_ring ℚ !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, matrix_map_int_to_ring, Matrix.det_fin_two]
  have pt : matrix_to_pair g = ((s : ℚ), 1) := by simp [hg, matrix_map_int_to_ring, matrix_to_pair]
  have idx : E.top_index ((E.total_rank_sum : ℝ) - j) = j + 1 := by
    rw [matrix_step_function_data_structure.top_index, show ((E.total_rank_sum : ℝ) - j : ℝ) = ((E.total_rank_sum - j : ℤ) : ℝ) by push_cast; rfl,
      Int.ceil_intCast]
    omega
  have truncation_submodule := pair_valuation_existence.step_height_bound_general E.tomatrix_step_function_data_structure hk det (pt ▸ hs) ((E.total_rank_sum : ℝ) - j) (j + 1)
  rw [pt, E.step_identity_on_valid_points hs,
    show E.mk_step_function_data.step ((E.total_rank_sum : ℝ) - j) = E.make_bound_element (j + 1) from congrArg E.make_bound_element idx] at truncation_submodule
  have one : trunc ℚ (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.step_infimum_submodule (j + 1)).reindex_T (matrix_to_companion_matrix g (j + 1)) ≤ (E.make_bound_element (j + 1)).truncation_submodule g (j + 1) :=
    le_iSup_of_le (j + 1)
      (by rw [one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]; exact sub_comap_mono _ (E.single_lower_le_upper_bound le_rfl))
  have unit := (charpoly_det_nonzero det (j + 1)).isUnit
  rw [mapped_sub, euclidean_step_telescoping_bounds.map_gl_matrix_embedding, ← hg]
  have back : E.step_infimum_submodule (j + 1) =
      ((E.step_infimum_submodule (j + 1)).reindex_T (matrix_to_companion_matrix g (j + 1))).map (matrix_to_companion_matrix g (j + 1)) := by
    rw [sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit),
      sub_comap_comap, Matrix.mul_nonsing_inv _ unit, sub_comap_one]
  refine back.le.trans (sub_map_mono _ ((low.trans truncation_submodule).trans (pi_submodule_mono fun i => step_function_structure_entropy_decomposition_determinant.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem padic_height_relation {A : adelic_structure} {k : ℕ} (E : bounded_matrix_family A k) (ℓ : Nat.Primes) (s u : ℤ)
    (j G : ℕ) (hk : 2 ≤ k) (hs : s ≠ 0) (hu : u ∣ s) (h₀ : E.twisted_all_steps_in_complement (0, 1))
      (hs' : E.twisted_all_steps_in_complement ((s : ℚ), 1)) :
    (A.pl ℓ).T.rel (A.map_stab ℓ ((E.support_pair (0, 1)).step ((E.total_rank_sum : ℝ) - j)))
        ((A.pl ℓ).T.shift_join ((G : ℝ) * padicValInt ℓ u)
          (A.map_stab ℓ ((E.support_pair ((s : ℚ), 1)).step ((E.total_rank_sum : ℝ) - j - G * k)))) ≤
      A.prime_local_relation_measure ℓ (padic_matrix_height_bounds.ev 0 (j + 1)) (E.step_infimum_submodule (j + 1)) := by
  have := Fact.mk ℓ.2
  set T := (A.pl ℓ).T
  set V : Fin (j + 1) → A.M.Sub Unit :=
    fun i => (E.support_pair ((s : ℚ), 1)).step ((E.total_rank_sum : ℝ) - j - (i : ℕ) * k)
  set Z := T.shift_join ((G : ℝ) * padicValInt ℓ u)
    (A.map_stab ℓ ((E.support_pair ((s : ℚ), 1)).step ((E.total_rank_sum : ℝ) - j - G * k)))
  have e0 : mapped_sub (padic_matrix_height_bounds.ev 0 (j + 1)) (E.step_infimum_submodule (j + 1)) = (E.support_pair (0, 1)).step ((E.total_rank_sum : ℝ) - j) := by
    have q : int_pair_to_rat_pair ((0 : ℤ), (1 : ℤ)) = ((0 : ℚ), 1) := by simp [int_pair_to_rat_pair]
    have := euclidean_step_telescoping_bounds.euclidean_step_equals_sequence_step E (p := ((0 : ℤ), (1 : ℤ))) (q ▸ h₀) j
    rw [q] at this
    simpa using this
  have h_padic_val_le : (padicValInt ℓ u : ℝ) ≤ padicValInt ℓ s := by
    have h := (padicValInt_dvd_iff (p := ℓ) (padicValInt ℓ u) s).1 ((padicValInt_dvd u).trans hu)
    exact_mod_cast h.resolve_left hs
  have term : ∀ i : Fin (j + 1), T.power_2 ((i : ℕ) * padicValInt ℓ s) (A.map_stab ℓ (V i)) ≤ Z := by
    intro i
    have hC := (A.approx_dual_basis ℓ (V i)).1
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · refine le_trans ?_ le_sup_left
      have h1 : T.power_2 ((i : ℕ) * padicValInt ℓ s) (A.map_stab ℓ (V i)) ≤ A.map_stab ℓ (V i) := by
        have := shift_antitone_in_t (T := T) (mul_nonneg (Nat.cast_nonneg (i : ℕ))
          (Nat.cast_nonneg (padicValInt ℓ s))) hC.1
        rwa [shift_zero_eq_id_shift_lift_convexity hC.1] at this
      refine h1.trans ((A.map_stab ℓ).mono (step_function_structure_entropy_decomposition_determinant.anti _ ?_))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · refine le_trans ?_ le_sup_right
      refine ((shift_le_iff _ hC.1 pow_in_class).2 hC.2.1).trans (shift_antitone_in_t ?_ pow_in_class)
      have : (G : ℝ) ≤ (i : ℕ) := by exact_mod_cast hi
      have h0 : (0 : ℝ) ≤ padicValInt ℓ u := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      nlinarith
  have key : (A.map_stab ℓ (E.step_infimum_submodule (j + 1))).map (padic_matrix_height_bounds.ev 0 (j + 1)) ≤ Z := by
    have split := euclidean_step_telescoping_bounds.adjugate_matrix_product_is_identity (g := !![1, -s; 0, 1])
      (by simp [Matrix.det_fin_two]) (j + 1)
    refine (sub_map_mono _ ((A.map_stab ℓ).mono (elliptic_curve_height_step_bound E s j hk hs'))).trans ?_
    rw [lattice_map_of_inverse ℓ split, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, padic_matrix_height_bounds.ev, matrix_map_vec_mul]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add]
    rw [← padic_matrix_height_bounds.ev, lattice_map_diag]
    refine padic_matrix_height_bounds.submodule_inf_map_le _ _ fun i => ?_
    rw [padic_matrix_height_bounds.ev_entry_is_power, A.cross_rel ℓ _ (A.approx_dual_basis ℓ _).1.1 _ (pow_ne_zero _ (neg_ne_zero.2 hs)),
      padic_matrix_height_bounds.padic_val_int_pow_padic_matrix_height_bounds_2 ℓ, show padicValInt ℓ (-s) = padicValInt ℓ s by simp [padicValInt]]
    exact term i
  calc T.rel (A.map_stab ℓ ((E.support_pair (0, 1)).step ((E.total_rank_sum : ℝ) - j))) Z
      ≤ T.rel (A.map_stab ℓ (mapped_sub (padic_matrix_height_bounds.ev 0 (j + 1)) (E.step_infimum_submodule (j + 1))))
          ((A.map_stab ℓ (E.step_infimum_submodule (j + 1))).map (padic_matrix_height_bounds.ev 0 (j + 1))) +
        T.rel ((A.map_stab ℓ (E.step_infimum_submodule (j + 1))).map (padic_matrix_height_bounds.ev 0 (j + 1))) Z := by
        rw [e0]
        exact distance_structure_entropy_decomposition_determinant.rel_triangle_inequality_modular_lattice_metric_3 _ _ _ _
    _ = A.prime_local_relation_measure ℓ (padic_matrix_height_bounds.ev 0 (j + 1)) (E.step_infimum_submodule (j + 1)) := by
        rw [T.rel_eq_zero_of_le_modular_lattice_metric key, add_zero]
        rfl

end multivariate_polynomial_homogeneous.bilinear_lipschitz_energy
