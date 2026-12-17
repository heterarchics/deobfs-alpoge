module
public import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence.power_series_vanishing_and_divisibility
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {ι T F : Type} [Field F] {w : ι → MvPowerSeries T F} {J : MvPolynomial ι ℤ}

variable (w J) in
def field_extension_data (N b : ℕ) (f : MvPowerSeries T F) : Prop :=
  ∃ A : MvPolynomial ι ℤ, bounded_height_number_field_structure b A ∧ f * aeval w J ^ N = aeval w A

theorem field_extension_data.mono {N b b' : ℕ} {f : MvPowerSeries T F} (h : field_extension_data w J N b f) (hb : b ≤ b') :
    field_extension_data w J N b' f := by
  obtain ⟨A, hA, he⟩ := h
  exact ⟨A, bounded_height_number_field_structure.mono hb hA, he⟩

theorem of_polynomial {b : ℕ} {P : MvPolynomial ι ℤ} (hP : bounded_height_number_field_structure b P) :
    field_extension_data w J 0 b (aeval w P) :=
  ⟨P, hP, by simp⟩

theorem field_extension_data.sub_2 {N b : ℕ} {f f' : MvPowerSeries T F} (h : field_extension_data w J N b f)
    (h' : field_extension_data w J N b f') : field_extension_data w J N (b + 1) (f - f') := by
  obtain ⟨A, hA, he⟩ := h
  obtain ⟨A', hA', coroot_commutes_with_other_e⟩ := h'
  exact ⟨A - A', bounded_height_number_field_structure.sub_2 hA hA', by rw [sub_mul, he, coroot_commutes_with_other_e, map_sub]⟩

theorem field_extension_data.mul {N N' b b' : ℕ} {f f' : MvPowerSeries T F} (h : field_extension_data w J N b f)
    (h' : field_extension_data w J N' b' f') : field_extension_data w J (N + N') (b + b') (f * f') := by
  obtain ⟨A, hA, he⟩ := h
  obtain ⟨A', hA', coroot_commutes_with_other_e⟩ := h'
  refine ⟨A * A', bounded_height_number_field_structure.mul hA hA', ?_⟩
  rw [map_mul, ← he, ← coroot_commutes_with_other_e, pow_add]
  ring

theorem field_extension_data.growth_bound_finset_sum {κ : Type} {N b : ℕ} (s : Finset κ) {f : κ → MvPowerSeries T F}
    (h : ∀ i ∈ s, field_extension_data w J N b (f i)) : field_extension_data w J N (b + s.card) (∑ i ∈ s, f i) := by
  classical
  choose A hA using h
  let B : κ → MvPolynomial ι ℤ := fun i ↦ if hi : i ∈ s then A i hi else 0
  have hB : ∀ i (hi : i ∈ s), B i = A i hi := fun i hi ↦ by simp [B, hi]
  refine ⟨∑ i ∈ s, B i, bounded_height_number_field_structure.growth_bound_finset_sum s B fun i hi ↦ ?_, ?_⟩
  · rw [hB i hi]
    exact (hA i hi).1
  · rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hB i hi]
    exact (hA i hi).2

theorem field_extension_data.det {κ : Type} [Fintype κ] [DecidableEq κ] {N b : ℕ}
    {M : Matrix κ κ (MvPowerSeries T F)} (h : ∀ i j, field_extension_data w J N b (M i j)) :
    field_extension_data w J (Fintype.card κ * N) (Fintype.card κ * (b + Fintype.card κ)) M.det := by
  choose A hA using h
  refine ⟨(Matrix.of A).det, bounded_height_number_field_structure.det (Matrix.of A) fun i j ↦ (hA i j).1, ?_⟩
  have hM : aeval w J ^ N • M =
      (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] MvPowerSeries T F).mapMatrix (Matrix.of A) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, AlgHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, mul_comm]
    exact (hA i j).2
  rw [AlgHom.map_det, ← hM, Matrix.det_smul]
  ring

end valuation_height_bounds_3.derivations_and_power_series_independence.power_series_vanishing_and_divisibility
