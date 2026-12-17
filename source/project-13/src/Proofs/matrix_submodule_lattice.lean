module

public import Proofs.matroid_subspace_elimination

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

theorem mulVec_mul_assoc {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} (s : Matrix μ κ R) (t : Matrix κ ι R)
    (x : ι → W) : base_tag_true W (s * t) x = base_tag_true W s (base_tag_true W t x) := by
  funext m
  simp only [mulVec_apply_x, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem mulVec_one_x {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι] (x : ι → W) :
    base_tag_true W (1 : Matrix ι ι R) x = x := by
  funext i
  simp [mulVec_apply_x, Matrix.one_apply]

variable {M : matroid_structure_entropy_decomposition_determinant_2.{u} R}

theorem mem_sub_map {t : Matrix κ ι R} {S : M.Sub ι} {y : κ → M.W} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, base_tag_true M.W t x = y := Submodule.mem_map

theorem mem_sub_comap {t : Matrix κ ι R} {S : M.Sub κ} {x : ι → M.W} :
    x ∈ (S.reindex_T t).1 ↔ base_tag_true M.W t x ∈ S.1 := Submodule.mem_comap

theorem mem_submodule_inf_iff {S S' : M.Sub ι} {x : ι → M.W} : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Submodule.mem_inf

theorem mem_submodule_bot_iff {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R

theorem mem_sub_sup {S : M.Sub ι} {S' : M.Sub κ} {x : ι ⊕ κ → M.W} :
    x ∈ (S.Sub_sum S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

omit [Fintype ι] in
theorem sub_ext_of_mem_iff {S S' : M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := Subtype.ext (Submodule.ext h)

theorem sub_map_map (s : Matrix μ κ R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).map s = S.map (s * t) := by
  refine sub_ext_of_mem_iff fun z => ?_
  simp only [mem_sub_map, mulVec_mul_assoc]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩, fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩⟩

theorem sub_map_one [DecidableEq ι] (S : M.Sub ι) : S.map (1 : Matrix ι ι R) = S := by
  refine sub_ext_of_mem_iff fun z => ?_
  simp only [mem_sub_map, mulVec_one_x]
  exact ⟨fun ⟨_, hx, e⟩ => e ▸ hx, fun h => ⟨z, h, rfl⟩⟩

theorem submodule_inf_comap_bot_eq_bot [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : M.Sub ι) : S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥ = ⊥ := by
  refine sub_ext_of_mem_iff fun x => ?_
  rw [mem_submodule_inf_iff, mem_sub_comap, mem_submodule_bot_iff, mem_submodule_bot_iff]
  refine ⟨fun ⟨_, hx⟩ => ?_, fun hx => ?_⟩
  · rw [← mulVec_one_x (R := R) x, ← h, mulVec_mul_assoc, hx, map_zero]
  · rw [hx, map_zero]
    exact ⟨S.1.zero_mem, rfl⟩

theorem submodule_eq_bot_of_isEmpty_matrix_rank_submodule_2 [IsEmpty ι] (S : M.Sub ι) : S = ⊥ :=
  sub_ext_of_mem_iff fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => mem_submodule_bot_iff.2 rfl, fun _ => S.1.zero_mem⟩

theorem rel_map_le_map_of_splitting (N : distance_structure_entropy_decomposition_determinant.{u} R) [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (X Y : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : N.rel X Y ≤ N.rel (X.map t) (Y.map t) := by
  have := N.rel_le_of_monotone_val_preserving s (X.map t) (Y.map t)
  rwa [sub_map_map, sub_map_map, h, sub_map_one, sub_map_one] at this

theorem rank_nonneg_matrix_rank_submodule {N : finite_strict_complete_distance.{u} R} (S : N.Sub ι) : 0 ≤ finite_strict_complete_distance.log_cubed_bound S := ENNReal.toReal_nonneg

theorem rank_le_of_map {N : finite_strict_complete_distance.{u} R} (t : Matrix κ ι R) (S : N.Sub ι) : finite_strict_complete_distance.log_cubed_bound (M := N) (S.map t) ≤ finite_strict_complete_distance.log_cubed_bound S := by
  rw [finite_strict_complete_distance.entropy_map_add_comap t S]
  exact le_add_of_nonneg_right (rank_nonneg_matrix_rank_submodule _)

theorem rank_eq_of_map_split {N : finite_strict_complete_distance.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : N.Sub ι) : finite_strict_complete_distance.log_cubed_bound (M := N) (S.map t) = finite_strict_complete_distance.log_cubed_bound S := by
  rw [finite_strict_complete_distance.entropy_map_add_comap t S, submodule_inf_comap_bot_eq_bot h, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, add_zero]

end group_action_on_matroid

omit [Fintype ι] [Fintype μ] in
theorem map_mul_multiplicative_matrix_product_submodule_identities (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrix_map_int_to_ring ℚ (s * t) = matrix_map_int_to_ring ℚ s * matrix_map_int_to_ring ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

omit [Fintype ι] in
theorem rank_one_eq_one [DecidableEq ι] : matrix_map_int_to_ring ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem injective_mulVec_has_left_inverse [DecidableEq ι] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ s : Matrix ι κ ℚ, s * matrix_map_int_to_ring ℚ g = 1 := by
  have det_bound_divisibility : (g.transpose * g).det ≠ 0 := by
    intro h0
    obtain ⟨v, boolean_component_weight, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hsq : g.mulVec v ⬝ᵥ g.mulVec v = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h, zero_dotProduct]
    exact boolean_component_weight (hg (by rw [dotProduct_self_eq_zero.1 hsq, Matrix.mulVec_zero]))
  have hunit : IsUnit (matrix_map_int_to_ring ℚ (g.transpose * g)).det := by
    rw [isUnit_iff_ne_zero, ← Int.cast_det]
    exact_mod_cast det_bound_divisibility
  refine ⟨(matrix_map_int_to_ring ℚ (g.transpose * g))⁻¹ * matrix_map_int_to_ring ℚ g.transpose, ?_⟩
  rw [Matrix.mul_assoc, ← map_mul_multiplicative_matrix_product_submodule_identities, Matrix.nonsing_inv_mul _ hunit]

variable {A : adelic_structure}
open adelic_structure

theorem pullback_compose (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : mapped_sub s (mapped_sub t S) = mapped_sub (s * t) S := by
  rw [mapped_sub, mapped_sub, mapped_sub, sub_map_map, map_mul_multiplicative_matrix_product_submodule_identities]

theorem rank_pullback_injective {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    finite_strict_complete_distance.log_cubed_bound (mapped_sub g S) = finite_strict_complete_distance.log_cubed_bound S := by
  classical
  obtain ⟨s, hs⟩ := injective_mulVec_has_left_inverse hg
  exact rank_eq_of_map_split hs S

theorem defect_zero_of_split [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.log_weighted_sum_ennreal t S = 0 := by
  simp [log_weighted_sum_ennreal, valuation_of_inverse_zero _ h]

theorem log_weighted_sum_ineq {f₁ f₂ g₁ g₂ : Nat.Primes → ℝ≥0∞} (h : ∀ ℓ, f₁ ℓ + f₂ ℓ ≤ g₁ ℓ + g₂ ℓ) :
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₂ ℓ ≤
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₂ ℓ := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_right (h ℓ) _

theorem defect_subadditive_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.log_weighted_sum_ennreal (s * t) S ≤ A.log_weighted_sum_ennreal s (mapped_sub t S) + A.log_weighted_sum_ennreal t S := by
  rw [log_weighted_sum_ennreal, log_weighted_sum_ennreal, log_weighted_sum_ennreal, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add]
  exact mul_le_mul_right (smith_normal_form_subadditive_mul ℓ s t S) _

theorem equiv_reindex_defect_zero (e : κ ≃ ι) {t : Matrix κ ι ℤ} (ht : t = equivalence_permutation_matrix ℤ e.symm) {S : A.M.Sub ι}
    {a : κ → ℝ} {c : κ → ℕ} {X y} (h : A.sub_elimination_relation κ (mapped_sub t S) a c X y) :
    A.log_weighted_sum_ennreal t S = 0 ∧ A.sub_elimination_relation ι S (fun i => a (e.symm i)) (fun i => c (e.symm i)) X y := by
  classical
  have hinv : equivalence_permutation_matrix ℤ e * t = 1 := by
    ext i j
    simp [ht, equivalence_permutation_matrix, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hcast : equivalence_permutation_matrix ℚ e = matrix_map_int_to_ring ℚ (equivalence_permutation_matrix ℤ e) := by
    ext i j
    simp [equivalence_permutation_matrix]
  have hS : bounded_equiv e (mapped_sub t S) = S := by
    rw [bounded_equiv, hcast, ← mapped_sub, pullback_compose, hinv, mapped_sub, rank_one_eq_one, sub_map_one]
  refine ⟨defect_zero_of_split hinv S, ?_⟩
  have := h.bounded_equiv e
  rwa [hS] at this

end concentration_distance_and_product_bounds
end entropy_decomposition_determinant
