module
public import Proofs.matrix_map_submodule_elimination
public import Proofs.padic_relative_measure

@[expose] public section

open scoped ENNReal
open Polynomial
noncomputable section
namespace entropy_decomposition_determinant.padic_matrix_height_bounds
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub ring_like_structure_on_relation matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_3

abbrev ev (u : ℤ) (e : ℕ) : Matrix Unit (Fin e) ℤ := row_vector_from_pair (u, 1) e
abbrev shift (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := poly_coeff_matrix_matrix_step_filtration_foundations X n n

theorem ev_eq_pow (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : ev u e k i = u ^ (i : ℕ) := by
  simp [row_vector_from_pair]
theorem X_eq_kronecker_delta {R : Type} [CommRing R] {n : ℕ} (r i : Fin n) :
    poly_coeff_matrix_matrix_step_filtration_foundations (X : R[X]) n n r i = if (r : ℕ) = i + 1 then 1 else 0 := by
  simp [poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_succ', coeff_X_pow]
theorem ev_eq (u : ℤ) (e : ℕ) : matrix_map_int_to_ring ℚ (ev u e) = row_vector_from_pair ((u : ℚ), 1) e := by
  ext k i
  simp [matrix_map_int_to_ring, row_vector_from_pair]
theorem shift_eq_X (n : ℕ) : matrix_map_int_to_ring ℚ (shift n) = poly_coeff_matrix_matrix_step_filtration_foundations X n n := by
  ext r i
  simp [matrix_map_int_to_ring, X_eq_kronecker_delta, apply_ite]
theorem trunc_int_eq_trunc_rat (n e : ℕ) : matrix_map_int_to_ring ℚ (trunc ℤ n e) = trunc ℚ n e := by
  ext r i
  simp [matrix_map_int_to_ring, trunc, apply_ite]
private theorem pow_dvd_pow_minus_sum (u : ℤ) (n m : ℕ) :
    u ^ n ∣ u ^ m - ∑ r : Fin n, if (r : ℕ) = m then u ^ (r : ℕ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if r = m then u ^ r else 0), Finset.sum_ite_eq']
  by_cases h : m < n
  · simp [h]
  · simpa [h] using pow_dvd_pow u (not_lt.1 h)
theorem u_dvd_ev_diff (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : u ∣ ev u e k i - ev 0 e k i := by
  simpa [row_vector_from_pair] using sub_dvd_pow_sub_pow u 0 (i : ℕ)
theorem pow_n_dvd_ev_minus_trunc (u : ℤ) {e : ℕ} (n : ℕ) (k : Unit) (i : Fin e) :
    u ^ n ∣ ev u e k i - (ev u n * trunc ℤ n e) k i := by
  convert pow_dvd_pow_minus_sum u n i using 2
  · simp [row_vector_from_pair]
  · simp [row_vector_from_pair, Matrix.mul_apply, trunc]
theorem pow_n_dvd_matrix_identity_minus_shift (u : ℤ) {n : ℕ} (k : Unit) (i : Fin n) :
    u ^ n ∣ (ev u n * (u • (1 : Matrix (Fin n) (Fin n) ℤ) - shift n)) k i -
      (0 : Matrix Unit (Fin n) ℤ) k i := by
  convert pow_dvd_pow_minus_sum u n (i + 1) using 1
  simp [row_vector_from_pair, Matrix.mul_apply, X_eq_kronecker_delta, mul_sub, pow_succ, Matrix.intCast_apply]
theorem inf_map_le_of_pointwise {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {ι : Type} [Fintype ι]
    (V : ι → M.Sub Unit) (c : Matrix Unit ι R) {Z : M.Sub Unit}
    (h : ∀ j, (V j).map (c () j • (1 : Matrix Unit Unit R)) ≤ Z) :
    (Finset.univ.inf fun j => (V j).preimage_2 (indicator_matrix_entropy_decomposition_determinant_3 R fun _ : Unit => j)).map c ≤ Z := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  have hsum : base_tag_true M.W c x = ∑ j, base_tag_true M.W (c () j • (1 : Matrix Unit Unit R)) (fun _ => x j) := by
    funext k
    simp [mulVec_apply_x, Finset.sum_apply]
  exact hsum ▸ Submodule.sum_mem _ fun j _ => matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (h j) (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2
    ⟨_, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_pi_iff.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_mem_iff_submodule_lattice_operations_4.1 hx j (Finset.mem_univ j)), rfl⟩)
theorem shifted_sum_submodule_inequality {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (U : ℕ → M.Sub Unit) (n i : ℕ) :
    (singletons_iInf fun j : Fin n => U (j + (i + 1))).map (poly_coeff_matrix_matrix_step_filtration_foundations X n n) ≤
      singletons_iInf fun j : Fin n => U (j + i) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem]
  rintro _ ⟨x, hx, rfl⟩
  refine (matrix_step_filtration_foundations.pi_mem_iff_forall _ _).2 fun j => ?_
  simp only [mulVec_apply_x, X_eq_kronecker_delta, ite_smul, one_smul, zero_smul]
  rcases j with ⟨_ | r, hr⟩
  · simp
    exact zero_mem _
  · rw [Finset.sum_eq_single ⟨r, by omega⟩ (fun b _ hb => ite_eq_right fun h => hb (Fin.ext (by
      simp at h ⊢; omega))) (by simp)]
    simpa [show r + 1 + i = r + (i + 1) by omega] using (matrix_step_filtration_foundations.pi_mem_iff_forall _ x).1 hx ⟨r, by omega⟩

variable {A : matroid_structure_entropy_decomposition_determinant_3} (ℓ : Nat.Primes) {u : ℤ} (hu : u ≠ 0) {e n : ℕ}

theorem padic_val_int_pow_padic_matrix_height_bounds_3 (u : ℤ) (i : ℕ) : (padicValInt ℓ (u ^ i) : ℝ) = i * padicValInt ℓ u := by
  simp [padicValInt, Int.natAbs_pow, @padicValNat.pow _ ⟨ℓ.2⟩]

include hu
theorem mapped_relation_bound (Γ : A.M.Sub (Fin e))
    (hlg : finite_strict_complete_distance.is_pow_of_succ (g_S_bound (ev u e) Γ) = finite_strict_complete_distance.is_pow_of_succ (g_S_bound (ev 0 e) Γ)) (n : ℕ) :
    (A.pl ℓ).T.rel (A.stab_preserved_under ℓ (g_S_bound (ev u e) Γ)) ((A.stab_preserved_under ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.power_2 (n * padicValInt ℓ u) (A.stab_preserved_under ℓ (g_S_bound (ev u e) Γ))) ≤
      n * A.prime_local_relation_measure ℓ (ev 0 e) Γ := by
  have hΓ := (A.approx_dual_basis ℓ Γ).1
  have hI := A.approx_dual_basis ℓ (g_S_bound (ev u e) Γ)
  have h0 := A.approx_dual_basis ℓ (g_S_bound (ev 0 e) Γ)
  refine (rel_scaled_subadditivity hI.1.1 ((A.pl ℓ).T.map_preserves _ _ hΓ.1) (Nat.cast_nonneg _) n).trans ?_
  rw [rel_join_invariance_padic_matrix_height_bounds hI.1 h0.1 (by rw [hI.2, h0.2, hlg]) (A.homomorphism_commutes_with_map ℓ _ _) (A.homomorphism_commutes_with_map ℓ _ _)
    (Nat.cast_nonneg _) (le_antisymm
      (sup_le (sub_module_map_congruence_bound_padic_matrix_height_bounds_3 (A.val_is_valuation ℓ) hu (u_dvd_ev_diff u) hΓ.2.1) le_sup_right)
      (sup_le (sub_module_map_congruence_bound_padic_matrix_height_bounds_3 (A.val_is_valuation ℓ) hu (fun k i => dvd_sub_comm.1 (u_dvd_ev_diff u k i))
        hΓ.2.1) le_sup_right))]
  gcongr
  exact distance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties _ _ le_sup_left
theorem truncation_map_bound {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (left_kernel_of_one_minus_eps : g_S_bound (trunc ℤ n e) Γ ≤ H) :
    (A.stab_preserved_under ℓ Γ).map (ev u e) ≤ (A.stab_preserved_under ℓ H).map (ev u n) ⊔
      (A.pl ℓ).T.power_2 (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) := by
  have h := sub_module_map_congruence_bound_padic_matrix_height_bounds_3 (A.val_is_valuation ℓ) (pow_ne_zero n hu) (pow_n_dvd_ev_minus_trunc u n)
    (A.approx_dual_basis ℓ Γ).1.2.1
  rw [padic_val_int_pow_padic_matrix_height_bounds_3, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp] at h
  exact h.trans (sup_le_sup_right (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _
    ((A.homomorphism_commutes_with_map ℓ _ _).trans ((A.stab_preserved_under ℓ).monotone left_kernel_of_one_minus_eps))) _)

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.pl ℓ).T.Sub Unit}
  (eval_le : ∀ i : ℕ, (A.pl ℓ).T.power_2 (i * padicValInt ℓ u) (A.stab_preserved_under ℓ (U i)) ≤ 𝔫)
include mono top eval_le
theorem shift_invariant_height_bound {H : A.M.Sub (Fin n)} (hN : g_S_bound (shift n) H ≤ H) :
    (A.pl ℓ).T.rel ((A.stab_preserved_under ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * finite_strict_complete_distance.is_pow_of_succ (M := A.M) (H ⊓ singletons_iInf fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * finite_strict_complete_distance.is_pow_of_succ H) := by
  let F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ singletons_iInf fun j : Fin n => U (j + i)
  have hFn : F n = H := by
    have (j : Fin n) : U (j + n) = ⊤ := top_unique (top ▸ mono (by omega))
    simp [F, this, matrix_step_filtration_foundations.pi_map_top]
  have h₀ : A.stab_preserved_under ℓ (F 0) ≤ 𝔫.preimage_2 (ev u n) := by
    rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff]
    refine (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ ((A.stab_preserved_under ℓ).monotone inf_le_right)).trans ?_
    rw [eq_inf_indicator]
    refine inf_map_le_of_pointwise _ _ fun j => ?_
    rw [ev_eq_pow, A.cross_rel ℓ _ (A.approx_dual_basis ℓ _).1.1 _ (pow_ne_zero _ hu), padic_val_int_pow_padic_matrix_height_bounds_3]
    exact eval_le j
  have reduce_polynomial_identity_to_S (i : ℕ) : (A.pl ℓ).T.power_2 (padicValInt ℓ u) (A.stab_preserved_under ℓ (F (i + 1))) ≤
      A.stab_preserved_under ℓ (F i) ⊔ 𝔫.preimage_2 (ev u n) := by
    rw [← A.cross_rel ℓ _ (A.approx_dual_basis ℓ _).1.1 _ hu,
      show u • (1 : Matrix (Fin n) (Fin n) ℤ) = shift n + (u • 1 - shift n) by abel]
    refine (map_add_le_sup_cocycle_rotation_degree_bounds _ _ _).trans (sup_le_sup ?_ ?_)
    ·
      refine (A.homomorphism_commutes_with_map ℓ _ _).trans ((A.stab_preserved_under ℓ).monotone ?_)
      rw [shift_eq_X]
      refine (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_le _ _ _).trans (inf_le_inf ?_ (shifted_sum_submodule_inequality U n i))
      simpa only [g_S_bound, shift_eq_X] using hN
    ·
      rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
      refine (sub_module_map_congruence_bound_padic_matrix_height_bounds_3 (A.val_is_valuation ℓ) (pow_ne_zero n hu) (t' := 0)
        (pow_n_dvd_matrix_identity_minus_shift u) (A.approx_dual_basis ℓ _).1.2.1).trans ?_
      rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_zero_eq_bot, bot_sup_eq, padic_val_int_pow_padic_matrix_height_bounds_3]
      simpa only [top, matroid_structure_entropy_decomposition_determinant_3.top_equals_T_o] using eval_le n
  have key := rel_chain_lower_bound (H := fun i => A.stab_preserved_under ℓ (F i)) (fun i => (A.approx_dual_basis ℓ _).1)
    (fun i => (A.stab_preserved_under ℓ).monotone (inf_le_inf_left H (matrix_step_filtration_foundations.pi_map_mono fun j => mono (by omega))))
    h₀ (Nat.cast_nonneg _) reduce_polynomial_identity_to_S n
  simp only [hFn, (A.approx_dual_basis ℓ _).2] at key
  rwa [distance_structure_entropy_decomposition_determinant.rel_map_commutation]
theorem combined_truncation_shift_bound {Γ : A.M.Sub (Fin e)}
    (hlg : finite_strict_complete_distance.is_pow_of_succ (g_S_bound (ev u e) Γ) = finite_strict_complete_distance.is_pow_of_succ (g_S_bound (ev 0 e) Γ))
    {H : A.M.Sub (Fin n)} (left_kernel_of_one_minus_eps : g_S_bound (trunc ℤ n e) Γ ≤ H) (hN : g_S_bound (shift n) H ≤ H) :
    (A.pl ℓ).T.rel (A.stab_preserved_under ℓ (g_S_bound (ev u e) Γ)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * finite_strict_complete_distance.is_pow_of_succ (M := A.M) (H ⊓ singletons_iInf fun j : Fin n => U j)) ≤
      n * A.prime_local_relation_measure ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * finite_strict_complete_distance.is_pow_of_succ H) := by
  have hI := A.approx_dual_basis ℓ (g_S_bound (ev u e) Γ)
  have hrel : (A.pl ℓ).T.rel ((A.stab_preserved_under ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.power_2 (n * padicValInt ℓ u) (A.stab_preserved_under ℓ (g_S_bound (ev u e) Γ))) 𝔫 ≤
      (A.pl ℓ).T.rel ((A.stab_preserved_under ℓ H).map (ev u n)) 𝔫 := by
    refine (distance_structure_entropy_decomposition_determinant.rel_monotone_left _ (sup_le ((truncation_map_bound ℓ hu left_kernel_of_one_minus_eps).trans (sup_le_sup_left le_rfl _))
      (le_sup_of_le_right ((ring_like_structure_on_relation.strict_mono_iff _ hI.1.1 ring_like_structure_on_relation.pow_in_class).2 hI.1.2.1))) _).trans_eq ?_
    rw [sup_comm, distance_structure_entropy_decomposition_determinant.rel_sup_of_le_right _ (by simpa only [top, matroid_structure_entropy_decomposition_determinant_3.top_equals_T_o] using eval_le n)]
  refine le_trans ?_ (add_le_add (mapped_relation_bound ℓ hu Γ hlg n) (shift_invariant_height_bound ℓ hu mono top eval_le hN))
  rw [← add_assoc]
  gcongr
  exact (distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _).trans (add_le_add le_rfl hrel)

end entropy_decomposition_determinant.padic_matrix_height_bounds
