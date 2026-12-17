module

public import Proofs.matrix_map_lattice_preservation
public import Proofs.padic_submodule_rel

@[expose] public section

open scoped ENNReal
open Polynomial
noncomputable section
namespace entropy_decomposition_determinant.padic_matrix_height_bounds
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub ring_like_structure_on_relation matrix_step_filtration_foundations adelic_structure

abbrev ev (u : ℤ) (e : ℕ) : Matrix Unit (Fin e) ℤ := pair_to_monomial_matrix (u, 1) e
abbrev shift (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := poly_shift_matrix X n n

theorem ev_proj_commutes (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : ev u e k i = u ^ (i : ℕ) := by simp [pair_to_monomial_matrix]
theorem shift_matrix_entry_padic_matrix_height_bounds {R : Type} [CommRing R] {n : ℕ} (r i : Fin n) :
    poly_shift_matrix (X : R[X]) n n r i = if (r : ℕ) = i + 1 then 1 else 0 := by
  rw [poly_shift_matrix, ← pow_succ', coeff_X_pow]
theorem ev_map_to_rat (u : ℤ) (e : ℕ) : matrix_map_int_to_ring ℚ (ev u e) = pair_to_monomial_matrix ((u : ℚ), 1) e := by
  ext k i
  simp [pair_to_monomial_matrix]
theorem shift_map_to_rat (n : ℕ) : matrix_map_int_to_ring ℚ (shift n) = poly_shift_matrix X n n := by
  ext r i
  simp [shift_matrix_entry_padic_matrix_height_bounds]
theorem trunc_map_to_rat (n e : ℕ) : matrix_map_int_to_ring ℚ (trunc ℤ n e) = trunc ℚ n e := by
  ext r i
  simp [trunc]

theorem ev_diff_divisible_by_u (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : u ∣ ev u e k i - ev 0 e k i := by
  simpa only [ev_proj_commutes, sub_zero] using sub_dvd_pow_sub_pow u 0 i
private theorem power_divisibility_sum (u : ℤ) (n m : ℕ) :
    u ^ n ∣ u ^ m - ∑ r : Fin n, u ^ (r : ℕ) * if (r : ℕ) = m then 1 else 0 := by
  rcases lt_or_ge m n with h | h
  · rw [Finset.sum_eq_single ⟨m, h⟩ (fun r _ hr => by rw [ite_eq_right fun e => hr (Fin.ext e), mul_zero]) (by simp)]
    simp
  · rw [Finset.sum_eq_zero fun r _ => by rw [ite_eq_right (r.2.trans_le h).ne, mul_zero], sub_zero]
    exact pow_dvd_pow u h
theorem ev_minus_trunc_product_divisible (u : ℤ) {e : ℕ} (n : ℕ) (k : Unit) (i : Fin e) :
    u ^ n ∣ ev u e k i - (ev u n * trunc ℤ n e) k i := by
  simpa only [Matrix.mul_apply, ev_proj_commutes, trunc] using power_divisibility_sum u n i
theorem shift_identity_divisibility (u : ℤ) {n : ℕ} (k : Unit) (i : Fin n) :
    u ^ n ∣ (ev u n * (u • (1 : Matrix (Fin n) (Fin n) ℤ) - shift n)) k i - (0 : Matrix Unit (Fin n) ℤ) k i := by
  have := power_divisibility_sum u n (i + 1)
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, ev_proj_commutes, shift_matrix_entry_padic_matrix_height_bounds, Matrix.zero_apply,
    sub_zero, smul_eq_mul, pow_succ'] using this

theorem submodule_inf_map_le {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{0} R} {ι : Type} [Fintype ι] (V : ι → M.Sub Unit)
    (c : Matrix Unit ι R) {Z : M.Sub Unit} (h : ∀ j, (V j).map (c () j • (1 : Matrix Unit Unit R)) ≤ Z) :
    (Finset.univ.inf fun j => (V j).reindex_T (indicator_matrix_entropy_decomposition_determinant_2 R fun _ : Unit => j)).map c ≤ Z := by
  rintro _ ⟨x, hx, rfl⟩
  have e : base_tag_true M.W c x = ∑ j, base_tag_true M.W (c () j • (1 : Matrix Unit Unit R)) fun _ => x j := by
    funext k
    simp [mulVec_apply_x]
  rw [e]
  exact Z.1.sum_mem fun j hj => h j ⟨_, sub_comap_pi_mem_iff.1 (submodule_inf_mem_iff_submodule_lattice_operations_3.1 hx j hj), rfl⟩

theorem shift_submodule_shift_inequality {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (U : ℕ → M.Sub Unit) (n i : ℕ) :
    (singletons_iInf fun j : Fin n => U (j + (i + 1))).map (poly_shift_matrix X n n) ≤ singletons_iInf fun j : Fin n => U (j + i) := by
  rintro _ ⟨x, hx, rfl⟩
  refine (pi_sub_mem_iff _ _).2 fun r => ?_
  have e : (fun _ : Unit => base_tag_true M.W (poly_shift_matrix (X : K[X]) n n) x r) =
      ∑ j, poly_shift_matrix (X : K[X]) n n r j • fun _ : Unit => x j := by
    funext
    simp [mulVec_apply_x]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [shift_matrix_entry_padic_matrix_height_bounds]
  split_ifs with h
  · rw [one_smul, h, add_right_comm]
    exact (pi_sub_mem_iff _ _).1 hx j
  · rw [zero_smul]
    exact Submodule.zero_mem _

variable {A : adelic_structure} (ℓ : Nat.Primes) {u : ℤ} (hu : u ≠ 0) {e n : ℕ}

theorem padic_val_int_pow_padic_matrix_height_bounds_2 (u : ℤ) (i : ℕ) : (padicValInt ℓ (u ^ i) : ℝ) = i * padicValInt ℓ u := by
  have := Fact.mk ℓ.2
  rw [padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul, padicValInt]

include hu

theorem relation_bound_via_scalar_map (Γ : A.M.Sub (Fin e)) (hlg : finite_strict_complete_distance.log_cubed_bound (mapped_sub (ev u e) Γ) = finite_strict_complete_distance.log_cubed_bound (mapped_sub (ev 0 e) Γ)) (n : ℕ) :
    (A.pl ℓ).T.rel (A.map_stab ℓ (mapped_sub (ev u e) Γ)) ((A.map_stab ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.power_2 (n * padicValInt ℓ u) (A.map_stab ℓ (mapped_sub (ev u e) Γ))) ≤ n * A.prime_local_relation_measure ℓ (ev 0 e) Γ := by
  have hΓ := (A.approx_dual_basis ℓ Γ).1
  refine (rel_scaled_n_le_n_times (A.approx_dual_basis ℓ _).1.1 ((A.pl ℓ).T.map_preserves _ _ hΓ.1) (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [rel_independent_of_ambient (A.approx_dual_basis ℓ _).1 (A.approx_dual_basis ℓ (mapped_sub (ev 0 e) Γ)).1
    (by rw [(A.approx_dual_basis ℓ _).2, (A.approx_dual_basis ℓ _).2, hlg]) (A.base_change_map_commute ℓ _ Γ) (A.base_change_map_commute ℓ _ Γ) (Nat.cast_nonneg _)
    (le_antisymm (sup_le (sub_module_map_congruence_bound_padic_matrix_height_bounds_2 (A.action_is_finite ℓ) hu (ev_diff_divisible_by_u u) hΓ.2.1) le_sup_right)
      (sup_le (sub_module_map_congruence_bound_padic_matrix_height_bounds_2 (A.action_is_finite ℓ) hu (fun k i => dvd_sub_comm.1 (ev_diff_divisible_by_u u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.pl ℓ).T.rel_antimono_right _ le_sup_left

theorem evaluation_lattice_inclusion {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (left_kernel_of_one_minus_eps : mapped_sub (trunc ℤ n e) Γ ≤ H) :
    (A.map_stab ℓ Γ).map (ev u e) ≤ (A.map_stab ℓ H).map (ev u n) ⊔
      (A.pl ℓ).T.power_2 (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) := by
  rw [← padic_val_int_pow_padic_matrix_height_bounds_2]
  refine (sub_module_map_congruence_bound_padic_matrix_height_bounds_2 (A.action_is_finite ℓ) (pow_ne_zero n hu) (ev_minus_trunc_product_divisible u n) (A.approx_dual_basis ℓ Γ).1.2.1).trans
    (sup_le_sup_right ?_ _)
  rw [← Sub.sub_map_map]
  exact sub_map_mono _ ((A.base_change_map_commute ℓ _ Γ).trans ((A.map_stab ℓ).mono left_kernel_of_one_minus_eps))

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.pl ℓ).T.Sub Unit}
  (eval_le_2 : ∀ i : ℕ, (A.pl ℓ).T.power_2 (i * padicValInt ℓ u) (A.map_stab ℓ (U i)) ≤ 𝔫)
include mono top eval_le_2

theorem valuation_shift_inequality {H : A.M.Sub (Fin n)} (hN : mapped_sub (shift n) H ≤ H) :
    (A.pl ℓ).T.rel ((A.map_stab ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * finite_strict_complete_distance.log_cubed_bound (M := A.M) (H ⊓ singletons_iInf fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * finite_strict_complete_distance.log_cubed_bound H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ singletons_iInf fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ := funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, pi_submodule_top_eq_top, inf_top_eq]
  have low : (A.pl ℓ).T.power_2 (padicValInt ℓ (u ^ n)) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [padic_val_int_pow_padic_matrix_height_bounds_2, ← map_top_is_identity, ← top]
    exact eval_le_2 n
  have h := rel_chain_telescoping_bound (H := fun i => A.map_stab ℓ (F i)) (Z := 𝔫.reindex_T (ev u n)) (q := padicValInt ℓ u)
    (fun i => (A.approx_dual_basis ℓ _).1)
    (fun i => (A.map_stab ℓ).mono (inf_le_inf_left H (pi_submodule_mono fun j => mono (by omega)))) ?_ (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.approx_dual_basis ℓ _).2, (A.approx_dual_basis ℓ _).2, last, ← distance_structure_entropy_decomposition_determinant.rel_map_adjunction] at h
  ·
    refine ((A.map_stab ℓ).mono inf_le_right).trans (sub_map_le_iff_le_comap.1 ?_)
    rw [lattice_map_diag]
    refine submodule_inf_map_le _ _ fun j => ?_
    rw [ev_proj_commutes, A.cross_rel ℓ _ (A.approx_dual_basis ℓ _).1.1 _ (pow_ne_zero _ hu), padic_val_int_pow_padic_matrix_height_bounds_2]
    exact eval_le_2 j
  ·
    have pure := (A.approx_dual_basis ℓ (F (i + 1))).1
    rw [← A.cross_rel ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (map_add_le_sup_cocycle_rotation_degree_bounds _ _ _).trans (sup_le_sup ((A.base_change_map_commute ℓ _ _).trans ((A.map_stab ℓ).mono ?_)) (sub_map_le_iff_le_comap.1 ?_))
    · refine (sub_map_inf_le _ _ _).trans (inf_le_inf hN ?_)
      rw [shift_map_to_rat]
      exact shift_submodule_shift_inequality U n i
    · rw [Sub.sub_map_map]
      refine (sub_module_map_congruence_bound_padic_matrix_height_bounds_2 (A.action_is_finite ℓ) (pow_ne_zero n hu) (shift_identity_divisibility u) pure.2.1).trans ?_
      rwa [sub_map_zero, bot_sup_eq]

theorem combined_inequality_truncation_shift {Γ : A.M.Sub (Fin e)} (hlg : finite_strict_complete_distance.log_cubed_bound (mapped_sub (ev u e) Γ) = finite_strict_complete_distance.log_cubed_bound (mapped_sub (ev 0 e) Γ))
    {H : A.M.Sub (Fin n)} (left_kernel_of_one_minus_eps : mapped_sub (trunc ℤ n e) Γ ≤ H) (hN : mapped_sub (shift n) H ≤ H) :
    (A.pl ℓ).T.rel (A.map_stab ℓ (mapped_sub (ev u e) Γ)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * finite_strict_complete_distance.log_cubed_bound (M := A.M) (H ⊓ singletons_iInf fun j : Fin n => U j)) ≤
      n * A.prime_local_relation_measure ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * finite_strict_complete_distance.log_cubed_bound H) := by
  have low : (A.pl ℓ).T.power_2 (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← map_top_is_identity, ← top]
    exact eval_le_2 n
  have pure := (A.approx_dual_basis ℓ (mapped_sub (ev u e) Γ)).1
  have mid : (A.map_stab ℓ Γ).map (ev u e) ⊔ (A.pl ℓ).T.power_2 (n * padicValInt ℓ u) (A.map_stab ℓ (mapped_sub (ev u e) Γ)) ≤
      (A.pl ℓ).T.power_2 (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ⊔ (A.map_stab ℓ H).map (ev u n) :=
    sup_le ((evaluation_lattice_inclusion ℓ hu left_kernel_of_one_minus_eps).trans_eq (sup_comm _ _))
      (((shift_le_iff _ pure.1 pow_in_class).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.pl ℓ).T.rel_mono_left_modular_lattice_metric_2 mid 𝔫
  rw [distance_structure_entropy_decomposition_determinant.rel_sup_left_simplify _ low] at h₂
  refine (add_le_add (((A.pl ℓ).T.rel_triangle_inequality_modular_lattice_metric_3 _ _ 𝔫).trans (add_le_add (relation_bound_via_scalar_map ℓ hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (valuation_shift_inequality ℓ hu mono top eval_le_2 hN)

end entropy_decomposition_determinant.padic_matrix_height_bounds
