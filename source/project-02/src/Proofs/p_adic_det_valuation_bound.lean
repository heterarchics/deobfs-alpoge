module
public import Proofs.smallness_dual_lattice

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open Matrix bounded_height_framework.V.adelic_transcendence_setup
open Fintype (card)

namespace p_adic_determinant_valuation_bounds

def def_p_adic_determinant_valuation_bounds (n : ℕ) (w : Option Nat.Primes) : ℝ := w.elim (n.factorial : ℝ) fun _ => 1

theorem pos_p_adic_determinant_valuation_bounds (n : ℕ) (w : Option Nat.Primes) : 0 < def_p_adic_determinant_valuation_bounds n w := by
  cases w <;> simp [def_p_adic_determinant_valuation_bounds, Nat.factorial_pos]

theorem log_some_zero (n : ℕ) (q : Nat.Primes) : Real.log (def_p_adic_determinant_valuation_bounds n (some q)) = 0 := by
  simp [def_p_adic_determinant_valuation_bounds]

theorem nonarchimedean_det_bound_p_adic_determinant_valuation_bounds {β : Type} [Fintype β] [DecidableEq β] {A : AbsoluteValue ℚ ℝ}
    (hA : IsNonarchimedean A) {M : Matrix β β ℚ} {X : ℝ} (hX : ∀ i j, A (M i j) ≤ X) :
    A M.det ≤ X ^ card β := by
  rw [Matrix.det_apply]
  obtain ⟨σ, -, hσ⟩ := hA.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm β => Equiv.Perm.sign σ • ∏ i, M (σ i) i) Finset.univ_nonempty
  refine hσ.trans ?_
  rw [A.map_units_int_smul, A.map_prod]
  calc ∏ i, A (M (σ i) i) ≤ ∏ _i : β, X := by
        gcongr with i
        exact hX _ _
    _ = X ^ card β := by simp

theorem p_adic_det_bound (hP : modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem) {β : Type} [Fintype β] [DecidableEq β] (w : Option Nat.Primes)
    {M : Matrix β β ℚ} {X : ℝ} (hX : ∀ i j, weighted_norm_adelic_transcendence_setup w (M i j) ≤ X) :
    weighted_norm_adelic_transcendence_setup w M.det ≤ def_p_adic_determinant_valuation_bounds (card β) w * X ^ card β := by
  have hX' : ∀ i j, modular_forms_eisenstein_galois.var_selector w (M i j) ≤ X := fun i j => by rw [hP.1]; exact hX i j
  rw [← hP.1]
  cases w with
  | none => simpa [def_p_adic_determinant_valuation_bounds, nsmul_eq_mul] using Matrix.det_le hX'
  | some q => simpa [def_p_adic_determinant_valuation_bounds] using nonarchimedean_det_bound_p_adic_determinant_valuation_bounds (hP.2.1 q) hX'

theorem matrix_row_decomposition {ι κ β : Type} [Fintype κ] [Fintype β] (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ)
    (C' : Matrix β κ ℚ) (C : Matrix β β ℚ) (a : β) : (C' * V + C * U) a = C' a ᵥ* V + C a ᵥ* U := by
  ext l; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem matrixCBC_entry_formula {β : Type} [Fintype β] (C B : Matrix β β ℚ) (a a' : β) :
    (C * B * Cᵀ) a a' = C a ⬝ᵥ B *ᵥ C a' := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem det_valuation_exp_bound (hP : modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem) {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {B : Matrix β β ℚ} {w : Option Nat.Primes} {s : ℝ}
    (hs : ∀ c c' y y', witt_coefficient_filter_condition w 1 x (c ᵥ* V + y ᵥ* U) → witt_coefficient_filter_condition w 1 x (c' ᵥ* V + y' ᵥ* U) →
      weighted_norm_adelic_transcendence_setup w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp s)
    {C' : Matrix β κ ℚ} {C : Matrix β β ℚ} (hC : ∀ a, witt_coefficient_filter_condition w 1 x ((C' * V + C * U) a)) :
    weighted_norm_adelic_transcendence_setup w C.det ^ 2 * weighted_norm_adelic_transcendence_setup w B.det ≤ def_p_adic_determinant_valuation_bounds (card β) w * Real.exp (card β * s) := by
  have hM : ∀ a a', weighted_norm_adelic_transcendence_setup w ((C * B * Cᵀ) a a') ≤ Real.exp s := fun a a' => by
    rw [matrixCBC_entry_formula]
    exact hs _ _ _ _ (matrix_row_decomposition V U C' C a ▸ hC a) (matrix_row_decomposition V U C' C a' ▸ hC a')
  have h := p_adic_det_bound hP w hM
  rw [det_mul, det_mul, det_transpose, ← Real.exp_nat_mul] at h
  simpa [← hP.1, map_mul, sq, mul_comm, mul_left_comm, mul_assoc] using h

end p_adic_determinant_valuation_bounds

open p_adic_determinant_valuation_bounds in
theorem main_hypothesis_implies_bilinear_bound_trivial : p_adic_determinant_valuation_bounds := by
  intro hP ι κ β _ _ _ x V U B b hB hb hbound
  set n := card β
  obtain ⟨hL, l_pos, -⟩ := hP.2.2 _ hB
  set L : Option Nat.Primes → ℝ := fun w => Real.log (weighted_norm_adelic_transcendence_setup w B.det)
  set K : Option Nat.Primes → ℝ := fun w => Real.log (def_p_adic_determinant_valuation_bounds n w)
  have hK : (Function.support K).Finite := (Set.finite_singleton none).subset fun w hw => by
    cases w with
    | none => rfl
    | some q => exact absurd (log_some_zero n q) hw
  have h_sum_log_factorial : ∑ᶠ w, K w = Real.log n.factorial := by
    rw [finsum_eq_single K none fun w hw => by
      cases w with
      | none => exact absurd rfl hw
      | some q => exact log_some_zero n q]
    simp [K, def_p_adic_determinant_valuation_bounds]
  have h_log_factorial_bound : Real.log n.factorial ≤ 2 * n ^ 2 := by
    calc Real.log n.factorial ≤ Real.log ((n : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast n.factorial_pos) (by exact_mod_cast n.factorial_le_pow)
      _ = n * Real.log n := Real.log_pow _ _
      _ ≤ n * n := mul_le_mul_of_nonneg_left (Real.log_le_self n.cast_nonneg) n.cast_nonneg
      _ ≤ 2 * n ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
  refine ⟨fun w => -1 / 2 * (n * b w - L w + K w), ?_, ?_, ?_⟩
  · refine ((hb.union hL).union hK).subset fun w hw => ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hw (by simp [L, h.1.1, h.1.2, h.2])
  · have hnb : (Function.support fun w => (n : ℝ) * b w).Finite :=
      hb.subset fun w hw => by
        simp only [Function.mem_support] at hw ⊢
        exact right_ne_zero_of_mul hw
    have support_finite_15 : (Function.support fun w => (n : ℝ) * b w - L w).Finite :=
      (hnb.union hL).subset (Function.support_sub _ _)
    rw [← mul_finsum, finsum_add_distrib support_finite_15 hK, finsum_sub_distrib hnb hL, ← mul_finsum, l_pos, h_sum_log_factorial]
    nlinarith
  · intro w C' C hC
    show weighted_norm_adelic_transcendence_setup w C.det ≤ Real.exp (-(-1 / 2 * (n * b w - Real.log (weighted_norm_adelic_transcendence_setup w B.det) + Real.log (def_p_adic_determinant_valuation_bounds n w))))
    by_cases valuation_compat_4 : C.det = 0
    · rw [valuation_compat_4, ← hP.1, map_zero]
      exact (Real.exp_pos _).le
    have hD : 0 < weighted_norm_adelic_transcendence_setup w C.det := by rw [← hP.1]; exact (modular_forms_eisenstein_galois.var_selector w).pos valuation_compat_4
    have hE : 0 < weighted_norm_adelic_transcendence_setup w B.det := by rw [← hP.1]; exact (modular_forms_eisenstein_galois.var_selector w).pos hB
    have hk := pos_p_adic_determinant_valuation_bounds n w
    have nonvanishing_log_representation := Real.log_le_log (by positivity) (det_valuation_exp_bound hP (hbound w) hC)
    rw [Real.log_mul (by positivity) hE.ne', Real.log_pow, Real.log_mul hk.ne' (Real.exp_pos _).ne',
      Real.log_exp] at nonvanishing_log_representation
    have hn : ((card β : ℕ) : ℝ) = n := rfl
    rw [hn] at nonvanishing_log_representation
    calc weighted_norm_adelic_transcendence_setup w C.det = Real.exp (Real.log (weighted_norm_adelic_transcendence_setup w C.det)) := (Real.exp_log hD).symm
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast at nonvanishing_log_representation ⊢; linarith)

end bounded_height_framework.V.height_bound_roth_theorem
