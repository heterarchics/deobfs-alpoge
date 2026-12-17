import Proofs.empty_module_5

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val

namespace supr_finite_index

theorem le_supr_finite_index {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]
    (f : ∀ i, κ i → ℝ) (i : ι) (j : κ i) : f i j ≤ ⨆ (i : ι) (j : κ i), f i j :=
  (le_ciSup (Set.finite_range (f i)).bddAbove j).trans
    (le_ciSup (Set.finite_range fun i => ⨆ j, f i j).bddAbove i)

theorem supr_le_iff_finite_index {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]
    (f : ∀ i, κ i → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (⨆ (i : ι) (j : κ i), f i j) ≤ a ↔ ∀ i j, f i j ≤ a := by
  constructor
  · intro h i j
    exact (le_supr_finite_index f i j).trans h
  · intro h
    exact Real.iSup_le (fun i => Real.iSup_le (h i) ha) ha

end supr_finite_index

open supr_finite_index in
theorem main_result_39 : val_condition_i := by
  intro k _ v s r b u n frame_derivative_formula h1
  set S := ⨆ (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)),
    v (Matrix.of fun i j => conditional_on_K_parameters b (u (σ.1 i)) (σ.2 j)).det with h_s_def_3
  have degree_bound_eq_2 : sup_det_log_bound v b u n = Real.log S := rfl
  have hS1 : 1 ≤ S := by
    have h0 : ∀ σ : (Fin ((0 : Fin (n + 1)) : ℕ) → Fin r) × (Fin ((0 : Fin (n + 1)) : ℕ) → Fin s × Fin s),
        v (Matrix.of fun i j => conditional_on_K_parameters b (u (σ.1 i)) (σ.2 j)).det = 1 := by
      intro σ
      have : IsEmpty (Fin ((0 : Fin (n + 1)) : ℕ)) := by simp only [Fin.val_zero]; infer_instance
      rw [Matrix.det_isEmpty, h1]
    have kernel_nonzero : Nonempty ((Fin ((0 : Fin (n + 1)) : ℕ) → Fin r) × (Fin ((0 : Fin (n + 1)) : ℕ) → Fin s × Fin s)) := by
      have : IsEmpty (Fin ((0 : Fin (n + 1)) : ℕ)) := by simp only [Fin.val_zero]; infer_instance
      infer_instance
    obtain ⟨h_prime_order⟩ := kernel_nonzero
    rw [← h0 h_prime_order]
    exact le_supr_finite_index (fun (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)) =>
      v (Matrix.of fun i j => conditional_on_K_parameters b (u (σ.1 i)) (σ.2 j)).det) 0 h_prime_order
  have hS0 : 0 < S := lt_of_lt_of_le one_pos hS1
  refine ⟨degree_bound_eq_2 ▸ Real.log_nonneg hS1, fun y => ?_⟩
  rw [degree_bound_eq_2, Real.log_le_iff_le_exp hS0, h_s_def_3, supr_le_iff_finite_index _ (Real.exp_pos y).le]
  constructor
  · intro h q hq σ τ
    exact h ⟨q, Nat.lt_succ_of_le hq⟩ (σ, τ)
  · intro h q σ
    exact h q.1 (Nat.lt_succ_iff.mp q.2) σ.1 σ.2

end bounded_height_framework.scheme_height_bounds.Val
