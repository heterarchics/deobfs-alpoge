module
public import Mathlib

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3.derivations_and_power_series_independence

private theorem det_update_row_cofactor {K : Type} [Field K] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (j : Fin (n + 1)) (v : Fin (n + 1) → K) :
    (M.updateRow j v).det =
      (Equiv.Perm.sign j.cycleRange : ℤ) *
        (Matrix.of (Fin.cons v fun k => M (j.succAbove k) :
          Fin (n + 1) → Fin (n + 1) → K)).det := by
  rw [← Matrix.det_permute]
  congr 1
  ext i l
  rcases eq_or_ne i j with rfl | hij
  · simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
    simp

private theorem vector_as_linear_combination_of_rows {K : Type} [Field K] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) K) (hM : M.det ≠ 0) (v : Fin m → K) :
    v = ∑ j, ((M.updateRow j v).det / M.det) • M j := by
  funext i
  have hi := congrFun (Matrix.mulVec_cramer M.transpose v) i
  simp only [Matrix.det_transpose, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.cramer_transpose_apply, Pi.smul_apply, smul_eq_mul] at hi
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc v i = (∑ j, M j i * (M.updateRow j v).det) / M.det := by rw [hi]; field_simp
    _ = ∑ j, (M.updateRow j v).det / M.det * M j i := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring

theorem derivation_quotient_integrality_derivations_and_power_series_independence {K : Type} [Field K] [CharZero K] {n g : ℕ}
    (D : Module.Basis (Fin (n + 1)) K (Derivation ℚ K K)) (A : Subalgebra ℚ K)
    (w : Fin g → Fin (n + 1) → K) (s f : K)
    (hw : ∀ a, w a ∈ Submodule.span A {y | ∃ u ∈ A, y = fun i => D i u})
    (bilinear_sum_eq : ∀ J : Fin n → Fin g,
      (Matrix.of (Fin.cons (fun i => D i s / s) fun i => w (J i) :
        Fin (n + 1) → Fin (n + 1) → K)).det / f ∈ A)
    (O : ValuationSubring K) (a_in_o : ∀ a ∈ A, a ∈ O) (δ : Derivation ℚ K K)
    (hδ : ∀ a ∈ A, δ a ∈ O) (I : Fin (n + 1) → Fin g)
    (hI : (Matrix.of fun i => w (I i)).det / f ≠ 0)
    (h_image_subset : ((Matrix.of fun i => w (I i)).det / f)⁻¹ ∈ O) : δ s / s ∈ O := by
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i => w (I i)
  have det_bound_divisibility : M.det ≠ 0 := fun h => hI (by rw [h, zero_div])
  have hf : f ≠ 0 := fun h => hI (by rw [h, div_zero])
  set σ : Fin (n + 1) → K := fun i => D i s / s
  have hc : ∀ j, (M.updateRow j σ).det / M.det ∈ O := by
    intro j
    have left_kernel_of_one_minus_eps := a_in_o _ (bilinear_sum_eq fun k => I (j.succAbove k))
    rw [det_update_row_cofactor]
    have key : ((Equiv.Perm.sign j.cycleRange : ℤ) : K) *
        (Matrix.of (Fin.cons σ fun k => M (j.succAbove k) :
          Fin (n + 1) → Fin (n + 1) → K)).det / M.det =
        ((Equiv.Perm.sign j.cycleRange : ℤ) : K) *
          ((Matrix.of (Fin.cons σ fun k => w (I (j.succAbove k)) :
            Fin (n + 1) → Fin (n + 1) → K)).det / f) *
          (M.det / f)⁻¹ := by
      field_simp
      rfl
    rw [key]
    exact mul_mem (mul_mem (intCast_mem O _) left_kernel_of_one_minus_eps) h_image_subset
  set r := D.repr δ
  have h_degree_bound_36 : ∀ u, δ u = ∑ i, r i * D i u := by
    intro u
    have h := congrFun (congrArg Derivation.coeFnAddMonoidHom (D.sum_repr δ)) u
    rw [map_sum, Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] at h
    rw [← h]
    simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul, r]
  let φ : (Fin (n + 1) → K) →ₗ[K] K := ∑ i, r i • LinearMap.proj i
  have hφ : ∀ z, φ z = ∑ i, r i * z i := by intro z; simp [φ]
  have hφw : ∀ z ∈ Submodule.span A {y | ∃ u ∈ A, y = fun i => D i u}, φ z ∈ O := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      rw [hφ, ← h_degree_bound_36]
      exact hδ u hu
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [show a • x = (a : K) • x from rfl, map_smul, smul_eq_mul]
      exact mul_mem (a_in_o _ a.2) hx
  have hs : δ s / s = φ σ := by
    rw [hφ, h_degree_bound_36, Finset.sum_div]
    simp [σ, mul_div_assoc]
  rw [hs, vector_as_linear_combination_of_rows M det_bound_divisibility σ, map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  exact mul_mem (hc j) (hφw _ (hw (I j)))

end valuation_height_bounds_3.derivations_and_power_series_independence
