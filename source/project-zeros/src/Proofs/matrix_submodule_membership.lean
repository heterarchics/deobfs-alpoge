module
public import Proofs.mordell_weil_lattice_step

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace concentration_distance_and_product_bounds
universe u
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

section group_action_on_matroid
variable {R : Type} [CommRing R]

theorem mulVec_apply_x {W : Type u} [AddCommGroup W] [Module R W] {κ : Type} (t : Matrix κ ι R) (x : ι → W) (k : κ) :
    base_tag_true W t x k = ∑ i, t k i • x i := rfl

theorem tensor_action_mul {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} (s : Matrix μ κ R) (t : Matrix κ ι R)
    (x : ι → W) : base_tag_true W (s * t) x = base_tag_true W s (base_tag_true W t x) := entropy_decomposition_determinant.tensor_action_mul s t x

theorem matrix_vec_mul_one {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι] (x : ι → W) :
    base_tag_true W (1 : Matrix ι ι R) x = x := entropy_decomposition_determinant.matrix_vec_mul_one x

variable {M : matroid_structure_entropy_decomposition_determinant_4.{u} R}

theorem mem_map_iff_exists {t : Matrix κ ι R} {S : M.Sub ι} {y : κ → M.W} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, base_tag_true M.W t x = y := Iff.rfl

theorem mem_preimage_iff_x {t : Matrix κ ι R} {S : M.Sub κ} {x : ι → M.W} :
    x ∈ (S.preimage_2 t).1 ↔ base_tag_true M.W t x ∈ S.1 := Iff.rfl

theorem submodule_inf_membership {S S' : M.Sub ι} {x : ι → M.W} : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

theorem mem_bot_iff_x {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R

theorem mem_sub_sup {S : M.Sub ι} {S' : M.Sub κ} {x : ι ⊕ κ → M.W} :
    x ∈ (S.sum_submodule S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

omit [Fintype ι] in
theorem submodule_extensionality {S S' : M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := matroid_structure_entropy_decomposition_determinant_4.Sub.ext h

theorem sub_map_map_comp (s : Matrix μ κ R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).map s = S.map (s * t) := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp s t S

theorem map_one_eq_self [DecidableEq ι] (S : M.Sub ι) : S.map (1 : Matrix ι ι R) = S := matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self S

theorem inf_comap_eq_bot [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : M.Sub ι) : S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥ = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot R).2 ?_
  have h0 : base_tag_true M.W t x = 0 := (Submodule.mem_bot R).1 hx.2
  calc x = base_tag_true M.W (s * t) x := by rw [h, entropy_decomposition_determinant.matrix_vec_mul_one]
    _ = 0 := by rw [entropy_decomposition_determinant.tensor_action_mul, h0, map_zero]

theorem submodule_eq_bot_of_isEmpty_matrix_rank_submodule_3 [IsEmpty ι] (S : M.Sub ι) : S = ⊥ :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by rw [Subsingleton.elim x 0]; exact iff_of_true (zero_mem _) (zero_mem _)

theorem rel_map_le_rel (N : distance_structure_entropy_decomposition_determinant.{u} R) [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (X Y : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : N.rel X Y ≤ N.rel (X.map t) (Y.map t) := by
  classical
  have hk : (⊥ : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ).preimage_2 t = ⊥ := by
    simpa using inf_comap_eq_bot (M := N.tomatroid_structure_entropy_decomposition_determinant_4) h (⊤ : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι)
  have hY : (Y.map t).preimage_2 t = Y := by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_map_eq, hk, sup_bot_eq]
  have h1 := N.rel_map t X (Y.map t)
  have h2 := N.rel_map (1 : Matrix κ κ R) (X.map t) (Y.map t)
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection] at h2
  rw [← h2, h1, hY]

theorem rank_nonneg_matrix_rank_submodule {N : finite_strict_complete_distance.{u} R} (S : N.Sub ι) : 0 ≤ finite_strict_complete_distance.is_pow_of_succ S := ENNReal.toReal_nonneg

theorem rank_map_leq {N : finite_strict_complete_distance.{u} R} (t : Matrix κ ι R) (S : N.Sub ι) : finite_strict_complete_distance.is_pow_of_succ (M := N) (S.map t) ≤ finite_strict_complete_distance.is_pow_of_succ S := finite_strict_complete_distance.rank_map_leq t S

theorem rank_map_eq_of_split {N : finite_strict_complete_distance.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : N.Sub ι) : finite_strict_complete_distance.is_pow_of_succ (M := N) (S.map t) = finite_strict_complete_distance.is_pow_of_succ S := by
  have e := finite_strict_complete_distance.rank_map_decomposition t S
  rw [inf_comap_eq_bot (M := N.tomatroid_structure_entropy_decomposition_determinant_4) h S, finite_strict_complete_distance.rank_bot_zero, add_zero] at e
  exact e.symm

end group_action_on_matroid

omit [Fintype ι] [Fintype μ] in
theorem rank_mul_eq_mul_rank (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrix_map_int_to_ring ℚ (s * t) = matrix_map_int_to_ring ℚ s * matrix_map_int_to_ring ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

omit [Fintype ι] in
theorem rank_one_eq_one [DecidableEq ι] : matrix_map_int_to_ring ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem exists_rational_left_inverse [DecidableEq ι] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ s : Matrix ι κ ℚ, s * matrix_map_int_to_ring ℚ g = 1 := by
  classical
  have one_point_weighted_sum_probabilistic_independence_bounds : LinearIndependent ℤ (matrix_map_int_to_ring ℚ g).col := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h0 : g.mulVec c = g.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext k
      have hk := congrFun hc k
      simp only [Finset.sum_apply, matrix_map_int_to_ring, zsmul_eq_mul, Pi.zero_apply] at hk
      exact_mod_cast
        (by simpa [Matrix.mulVec, dotProduct, mul_comm] using hk : ((g.mulVec c k : ℤ) : ℚ) = 0)
    exact fun i => congrFun (hg h0) i
  have hQ : Function.Injective (matrix_map_int_to_ring ℚ g).mulVec :=
    Matrix.mulVec_injective_iff.2 ((LinearIndependent.iff_fractionRing ℤ ℚ).1 one_point_weighted_sum_probabilistic_independence_bounds)
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' (matrix_map_int_to_ring ℚ g))
    (LinearMap.ker_eq_bot.2 fun x y hxy => hQ (by simpa [Matrix.toLin'_apply] using hxy))
  refine ⟨LinearMap.toMatrix' f, ?_⟩
  rw [← LinearMap.toMatrix'_toLin' (matrix_map_int_to_ring ℚ g), ← LinearMap.toMatrix'_comp, hf, LinearMap.toMatrix'_id]

variable {A : matroid_structure_entropy_decomposition_determinant_3}
open matroid_structure_entropy_decomposition_determinant_3

theorem integer_map_map_comp (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : g_S_bound s (g_S_bound t S) = g_S_bound (s * t) S := by
  simp only [matroid_structure_entropy_decomposition_determinant_3.g_S_bound, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, rank_mul_eq_mul_rank]

theorem integer_rank_map_eq_of_injective {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    finite_strict_complete_distance.is_pow_of_succ (g_S_bound g S) = finite_strict_complete_distance.is_pow_of_succ S := by
  classical exact (exists_rational_left_inverse hg).elim fun _ hs => rank_map_eq_of_split hs S

theorem integer_comap_eq_zero_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.total_log_prime_weighted_measure t S = 0 := by simp [matroid_structure_entropy_decomposition_determinant_3.total_log_prime_weighted_measure, matroid_structure_entropy_decomposition_determinant_3.measure_right_inverse_eq_zero _ h S]

theorem sum_log_weighted_ineq {f₁ f₂ g₁ g₂ : Nat.Primes → ℝ≥0∞} (h : ∀ ℓ, f₁ ℓ + f₂ ℓ ≤ g₁ ℓ + g₂ ℓ) :
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₂ ℓ ≤
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₂ ℓ := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h ℓ) zero_le

theorem matrix_product_measure_subadditivity_bound (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.total_log_prime_weighted_measure (s * t) S ≤ A.total_log_prime_weighted_measure s (g_S_bound t S) + A.total_log_prime_weighted_measure t S := by
  unfold matroid_structure_entropy_decomposition_determinant_3.total_log_prime_weighted_measure
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (matroid_structure_entropy_decomposition_determinant_3.measure_mul_le_add ℓ s t S) zero_le

private theorem equiv_index_product_is_one (R : Type) [CommRing R] {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : κ ≃ ι) :
    equivalence_permutation_matrix R e * equivalence_permutation_matrix R e.symm = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i')]
  · simp [equivalence_permutation_matrix, Matrix.one_apply, eq_comm]
  · intro k _ hk; simp [equivalence_permutation_matrix, Ne.symm hk]
  · simp

theorem transfer_vanishing_under_equiv (e : κ ≃ ι) {t : Matrix κ ι ℤ} (ht : t = equivalence_permutation_matrix ℤ e.symm) {S : A.M.Sub ι}
    {a : κ → ℝ} {c : κ → ℕ} {X y} (h : A.mordell_weil_lattice_step κ (g_S_bound t S) a c X y) :
    A.total_log_prime_weighted_measure t S = 0 ∧ A.mordell_weil_lattice_step ι S (fun i => a (e.symm i)) (fun i => c (e.symm i)) X y := by
  classical
  subst ht
  refine ⟨integer_comap_eq_zero_of_left_inverse (equiv_index_product_is_one ℤ e) S, ?_⟩
  have hc : matrix_map_int_to_ring ℚ (equivalence_permutation_matrix ℤ e.symm) = equivalence_permutation_matrix ℚ e.symm := by
    ext k i; simp only [matrix_map_int_to_ring, equivalence_permutation_matrix, Matrix.map_apply]; split_ifs <;> simp
  have hS : matroid_structure_entropy_decomposition_determinant_3.equiv_index e (g_S_bound (equivalence_permutation_matrix ℤ e.symm) S) = S := by
    show matroid_structure_entropy_decomposition_determinant_4.Sub.map (equivalence_permutation_matrix ℚ e) (matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ (equivalence_permutation_matrix ℤ e.symm)) S) = S
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, hc, equiv_index_product_is_one, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
  exact hS ▸ h.equiv_index e

end concentration_distance_and_product_bounds
end entropy_decomposition_determinant
