import Proofs.theta_galois_modular_compatibility
import Proofs.field_height_product

namespace matrix_quadratic_forms_2

open Height Module

variable {B B' : ℝ} {z w : ℂ}

open diophantine_approximation_height_bounds bounded_height_framework_2.well_behaved_after_move in
private theorem logHeight_one_le_iff_height_le {K : Type} [Field K] [NumberField K] {x : K} :
    logHeight₁ x ≤ B * finrank ℚ K ↔ ht x ≤ B :=
  (div_le_iff₀ (by exact_mod_cast finrank_pos)).symm

private theorem exists_compositum_of_embeddings {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (i : K →+* ℂ)
    (j : L →+* ℂ) : ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (φ : K →+* M) (ψ : L →+* M),
      (∀ x, k (φ x) = i x) ∧ ∀ y, k (ψ y) = j y := by
  have := i.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  have := j.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  let M : IntermediateField ℚ ℂ := i.toRatAlgHom.fieldRange ⊔ j.toRatAlgHom.fieldRange
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  exact ⟨M, inferInstance, {}, algebraMap M ℂ,
    i.codRestrict M fun x => (le_sup_left : _ ≤ M) ⟨x, rfl⟩, j.codRestrict M fun y => (le_sup_right : _ ≤ M) ⟨y, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem bounded_height_and_action_data.geodesic_point_bound (h : bounded_height_and_action_data B z) (h' : bounded_height_and_action_data B' w) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (x y : M), k x = z ∧ k y = w ∧
      logHeight₁ x ≤ B * finrank ℚ M ∧ logHeight₁ y ≤ B' * finrank ℚ M := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  obtain ⟨L, _, _, j, y, rfl, hy⟩ := h'
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := exists_compositum_of_embeddings i j
  rw [logHeight_one_le_iff_height_le] at hx hy
  exact ⟨M, _, ‹_›, k, φ x, ψ y, hφ x, hψ y, logHeight_one_le_iff_height_le.2 ((bounded_height_framework_2.well_behaved_after_move.height_map_algebra_equiv φ x).trans_le hx),
    logHeight_one_le_iff_height_le.2 ((bounded_height_framework_2.well_behaved_after_move.height_map_algebra_equiv ψ y).trans_le hy)⟩

theorem bounded_height_and_action_data.mono (h : bounded_height_and_action_data B z) (hB : B ≤ B') : bounded_height_and_action_data B' z := by
  obtain ⟨K, _, _, i, x, e, hx⟩ := h
  exact ⟨K, _, ‹_›, i, x, e, hx.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))⟩

theorem bounded_height_and_action_data.map (h : bounded_height_and_action_data B z) (σ : RingAut ℂ) : bounded_height_and_action_data B (σ z) := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  exact ⟨K, _, ‹_›, (σ : ℂ →+* ℂ).comp i, x, rfl, hx⟩

theorem bounded_height_and_action_data.extension_is_algebraic (h : bounded_height_and_action_data B z) : IsAlgebraic ℚ z := by
  obtain ⟨K, _, _, i, x, rfl, -⟩ := h
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom i.toRatAlgHom

theorem bounded_height_and_action_data.log_height_solution_bound {K : Type} [Field K] [NumberField K] {i : K →+* ℂ} {x : K} (h : bounded_height_and_action_data B (i x)) :
    logHeight₁ x ≤ B * finrank ℚ K := by
  obtain ⟨L, _, _, j, y, e, hy⟩ := h
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := exists_compositum_of_embeddings i j
  have hxy : φ x = ψ y := k.injective (by rw [hφ, hψ, e])
  rw [logHeight_one_le_iff_height_le] at hy ⊢
  rwa [← bounded_height_framework_2.well_behaved_after_move.height_map_algebra_equiv φ, hxy, bounded_height_framework_2.well_behaved_after_move.height_map_algebra_equiv]

theorem bounded_height_and_action_data.mul (h : bounded_height_and_action_data B z) (h' : bounded_height_and_action_data B' w) : bounded_height_and_action_data (B + B') (z * w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.geodesic_point_bound h'
  exact ⟨M, _, ‹_›, k, x * y, map_mul k x y, by linarith [logHeight₁_mul_le x y]⟩

theorem bounded_height_and_action_data.add (h : bounded_height_and_action_data B z) (h' : bounded_height_and_action_data B' w) : bounded_height_and_action_data (B + B' + 1) (z + w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.geodesic_point_bound h'
  refine ⟨M, _, ‹_›, k, x + y, map_add k x y, ?_⟩
  have e := logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at e
  have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]

theorem nat_self_bounded_height (t : ℕ) : bounded_height_and_action_data t t := by
  exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, t, map_natCast _ t, logHeight_one_le_iff_height_le.2 (bounded_height_framework_2.well_behaved_after_move.height_nat_le_mul_log2 t)⟩

theorem bounded_height_and_action_data.prod_2 {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, bounded_height_and_action_data B (z j)) : bounded_height_and_action_data (d * B) (∏ j, z j) := by
  induction d with
  | zero => exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, 1, by simp, by simp⟩
  | succ d k =>
    rw [Fin.prod_univ_succ]
    exact ((h 0).mul (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

private theorem bounded_height_and_action_data.G_sum {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, bounded_height_and_action_data B (z j)) : bounded_height_and_action_data (d * (B + 1)) (∑ j, z j) := by
  induction d with
  | zero => simpa using nat_self_bounded_height 0
  | succ d k =>
    rw [Fin.sum_univ_succ]
    exact ((h 0).add (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

theorem bounded_height_and_action_data.trace {B B' r i : ℕ} {ω z : Fin r → ℂ} (hr : r ≤ B) (hi : i ≤ B) (h : ∀ j, bounded_height_and_action_data B (ω j))
    (h' : ∀ j, bounded_height_and_action_data B' (z j)) : bounded_height_and_action_data (height_bound_formula_matrix_quadratic_forms_4 B B') (∑ j, ω j ^ i * z j) := by
  have pos {C : ℕ} : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have term (j : Fin r) : bounded_height_and_action_data (B * B + B') (ω j ^ i * z j) := by
    have p := bounded_height_and_action_data.prod_2 (d := i) fun _ => h j
    rw [Fin.prod_const] at p
    exact (p.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) pos)).mul (h' j)
  refine (bounded_height_and_action_data.G_sum term).mono ?_
  rw [height_bound_formula_matrix_quadratic_forms_4]
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)

theorem logHeight_bound_of_bounded_height {K ι : Type} [Field K] [NumberField K] [Fintype ι] {i : K →+* ℂ} {x : ι → K}
    (h : ∀ l, bounded_height_and_action_data B (i (x l))) : logHeight x ≤ Fintype.card ι * (B * finrank ℚ K) := by
  have join := homogeneous_vanishing_height.log_height_flattened_product_bound (fun l => ![x l, 1]) fun _ => ⟨1, rfl⟩
  refine ((logHeight_comp_le (fun l : ι => (l, (0 : Fin 2))) _).trans join).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun l _ => (logHeight₁_eq_logHeight _).symm.trans_le (h l).log_height_solution_bound

end matrix_quadratic_forms_2
