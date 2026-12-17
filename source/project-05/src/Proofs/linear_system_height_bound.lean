module
public import Proofs.algebraic_height_bounds_4

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField Module Matrix diophantine_approximation_height_bounds

variable {F : Type} [Field F] [NumberField F]

private theorem height_sum_bound_computable_height_bounds_2_3 {α : Type} (s : Finset α) (x : α → F) :
    ht (∑ a ∈ s, x a) ≤ Real.log s.card + ∑ a ∈ s, ht (x a) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sum_le s x
  rw [NumberField.totalWeight_eq_finrank] at h
  simp only [ht, ← Finset.sum_div]
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

private theorem height_dot_product_bound {κ : Type} [Fintype κ] (a y : κ → F) (b B : ℝ)
    (ha : ∀ k, ht (a k) ≤ b) (hy : ∀ k, ht (y k) ≤ B) :
    ht (a ⬝ᵥ y) ≤ Real.log (Fintype.card κ) + Fintype.card κ * (b + B) := by
  refine (height_sum_bound_computable_height_bounds_2_3 _ _).trans ?_
  rw [Finset.card_univ]
  gcongr
  calc ∑ k, ht (a k * y k) ≤ ∑ _k : κ, (b + B) :=
        Finset.sum_le_sum fun k _ ↦ (height_mul_le_add_height_bound_algebraic_independence _ _).trans (add_le_add (ha k) (hy k))
    _ = Fintype.card κ * (b + B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem height_linear_system_solution_bound {κ : Type} [Fintype κ] (m : ℕ) :
    ∀ (A : Fin m → κ → F) (c : Fin m → F) (b : ℝ), 0 ≤ b → (∀ i k, ht (A i k) ≤ b) →
      (∀ i, ht (c i) ≤ b) → (∃ x, ∀ i, A i ⬝ᵥ x = c i) → ∃ x, (∀ i, A i ⬝ᵥ x = c i) ∧
        ∀ k, ht (x k) ≤ (8 * ((Fintype.card κ : ℝ) + 1)) ^ m * (b + 1) := by
  classical
  set n : ℝ := (Fintype.card κ : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hN : 1 ≤ 8 * (n + 1) := by linarith
  have h_log_two_nonneg : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  induction m with
  | zero =>
    intro A c b hb _ _ _
    exact ⟨0, fun i ↦ i.elim0, fun k ↦ by simp [height_zero_height_bound_algebraic_independence]; linarith⟩
  | succ m ih =>
    intro A c b hb hA hc ⟨x₀, hx₀⟩
    have hT : 1 ≤ (8 * (n + 1)) ^ m := one_le_pow₀ hN
    by_cases ha : A 0 = 0
    · have hc0 : c 0 = 0 := by rw [← hx₀ 0, ha, zero_dotProduct]
      obtain ⟨x, hx, hxb⟩ := ih (fun i ↦ A i.succ) (fun i ↦ c i.succ) b hb (fun i ↦ hA i.succ)
        (fun i ↦ hc i.succ) ⟨x₀, fun i ↦ hx₀ i.succ⟩
      refine ⟨x, Fin.cases (by rw [ha, zero_dotProduct, hc0]) hx, fun k ↦ (hxb k).trans ?_⟩
      rw [pow_succ]
      have : 0 ≤ (8 * (n + 1)) ^ m * (b + 1) := by positivity
      nlinarith
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
    replace hj : A 0 j ≠ 0 := hj
    set a := A 0
    set t : Fin m → F := fun i ↦ A i.succ j / a j
    set A' : Fin m → κ → F := fun i ↦ A i.succ - t i • a
    set c' : Fin m → F := fun i ↦ c i.succ - t i * c 0
    have hA' (i : Fin m) (y : κ → F) : A' i ⬝ᵥ y = A i.succ ⬝ᵥ y - t i * (a ⬝ᵥ y) := by
      simp only [A', sub_dotProduct, smul_dotProduct, smul_eq_mul]
    have h_height_bound_29 (i : Fin m) : ht (t i) ≤ 2 * b := by
      have := (ht_div_le (A i.succ j) (a j)).trans (add_le_add (hA i.succ j) (hA 0 j))
      linarith
    have hbound (u v w : F) (hu : ht u ≤ b) (boolean_component_weight : ht v ≤ 2 * b) (hw : ht w ≤ b) :
        ht (u - v * w) ≤ 4 * b + 1 := by
      have := (ht_sub_le u (v * w)).trans (add_le_add (add_le_add hu
        ((height_mul_le_add_height_bound_algebraic_independence v w).trans (add_le_add boolean_component_weight hw))) le_rfl)
      linarith
    obtain ⟨x', hx', h_x_exists_3⟩ := ih A' c' (4 * b + 1) (by linarith)
      (fun i k ↦ hbound _ _ _ (hA i.succ k) (h_height_bound_29 i) (hA 0 k))
      (fun i ↦ hbound _ _ _ (hc i.succ) (h_height_bound_29 i) (hc 0))
      ⟨x₀, fun i ↦ by rw [hA', hx₀, hx₀]⟩
    set δ := (c 0 - a ⬝ᵥ x') / a j
    have h0 : a ⬝ᵥ (x' + Pi.single j δ) = c 0 := by
      rw [dotProduct_add, dotProduct_single, mul_div_cancel₀ _ hj]
      ring
    have height_bound_bilinear (i : Fin m) : A i.succ ⬝ᵥ (x' + Pi.single j δ) = c i.succ := by
      have house_zero_eq_zero_house_function_and_theta_polynomials : A' i j = 0 := by
        simp only [A', t, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hj,
          sub_self]
      have h := hA' i (x' + Pi.single j δ)
      rw [dotProduct_add, dotProduct_single, house_zero_eq_zero_house_function_and_theta_polynomials, zero_mul, add_zero, hx' i, h0] at h
      simp only [c'] at h
      linear_combination -h
    refine ⟨x' + Pi.single j δ, Fin.cases h0 height_bound_bilinear, fun k ↦ ?_⟩
    · set T := (8 * (n + 1)) ^ m
      have psi_single_dot_v_eq_psi_v := height_dot_product_bound a x' b (T * (4 * b + 1 + 1)) (hA 0) h_x_exists_3
      have log_le_log_height : Real.log n ≤ n := Real.log_le_self hn
      have hδ : ht δ ≤ b + (Real.log n + n * (b + T * (4 * b + 1 + 1))) + Real.log 2 + b :=
        (ht_div_le _ _).trans (add_le_add ((ht_sub_le _ _).trans
          (add_le_add (add_le_add (hc 0) psi_single_dot_v_eq_psi_v) le_rfl)) (hA 0 j))
      have sieve_exists : ht ((Pi.single j δ : κ → F) k) ≤ ht δ := by
        rcases eq_or_ne k j with rfl | hk
        · rw [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hk, height_zero_height_bound_algebraic_independence]
          exact height_elem_nonneg δ
      have hx := (height_add_le_log2_add_height_bound_algebraic_independence (x' k) ((Pi.single j δ : κ → F) k)).trans
        (add_le_add (add_le_add (h_x_exists_3 k) sieve_exists) le_rfl)
      rw [Pi.add_apply, pow_succ]
      refine hx.trans ?_
      have key : 0 ≤ (T - 1) * (n + 1) * (4 * b + 6) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      nlinarith

theorem main_result_84 : height_bound_linear_system_solution := by
  intro F _ _ ι κ _ _ M c b hb hM hc ⟨x₀, hx₀⟩
  have e := Fintype.equivFin ι
  obtain ⟨x, hx, hxb⟩ := height_linear_system_solution_bound (Fintype.card ι) (fun i ↦ M (e.symm i))
    (fun i ↦ c (e.symm i)) b hb (fun i k ↦ hM _ k) (fun i ↦ hc _)
    ⟨x₀, fun i ↦ congrFun hx₀ (e.symm i)⟩
  refine ⟨x, funext fun i ↦ ?_, hxb⟩
  have h : M i ⬝ᵥ x = c i := by simpa using hx (e i)
  exact h

end valuation_height_bounds_4.algebraic_height_bounds
