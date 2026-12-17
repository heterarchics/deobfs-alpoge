module
public import Proofs.wronskian_bracket_expansion
import Proofs.valuation_height_properties

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler
open NumberField Module diophantine_approximation_height_bounds Matrix

private theorem height_sum_finite_bound {F ι : Type} [Field F] [NumberField F] (s : Finset ι)
    (g : ι → F) : ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [ht_add_le_valuation_height_bounds_5 (g a) (∑ i ∈ s, g i)]

private theorem height_product_bound_heights_valuations_kahler {F ι : Type} [Field F] [NumberField F] (s : Finset ι)
    (g : ι → F) : ht (∏ i ∈ s, g i) ≤ ∑ i ∈ s, ht (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [ht_mul_le_valuation_height_bounds_5 (g a) (∏ i ∈ s, g i)]

private theorem ht_matrix_det_bound {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι F) {H : ℝ} (hM : ∀ i j, ht (M i j) ≤ H) :
    ht M.det ≤ (Fintype.card ι).factorial * (Fintype.card ι * H + Real.log 2) := by
  rw [Matrix.det_apply]
  refine (height_sum_finite_bound _ _).trans ?_
  have log_height_bound_2 : ∀ π : Equiv.Perm ι, ht (Equiv.Perm.sign π • ∏ i, M (π i) i) ≤
      Fintype.card ι * H := by
    intro π
    have h1 : ht (Equiv.Perm.sign π • ∏ i, M (π i) i) = ht (∏ i, M (π i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h, Units.smul_def, ht_neg_valuation_height_bounds_5]
    rw [h1]
    refine (height_product_bound_heights_valuations_kahler _ _).trans ?_
    calc ∑ i, ht (M (π i) i) ≤ ∑ _i : ι, H := Finset.sum_le_sum fun i _ => hM _ _
      _ = Fintype.card ι * H := by simp
  calc ∑ π, (ht (Equiv.Perm.sign π • ∏ i, M (π i) i) + Real.log 2)
      ≤ ∑ h_perm : Equiv.Perm ι, (Fintype.card ι * H + Real.log 2) :=
        Finset.sum_le_sum fun π _ => by linarith [log_height_bound_2 π]
    _ = (Fintype.card ι).factorial * (Fintype.card ι * H + Real.log 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem cramer_solutions_over_number_field {F : Type} [Field F] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) F) (b : Fin p → F) (hb : ∃ x, A *ᵥ x = b) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (C : Matrix κ κ F) (d : κ → F)
      (x : Fin q → F), Fintype.card κ ≤ q ∧ (∀ k l, ∃ i j, C k l = A i j) ∧
      (∀ k, ∃ i, d k = b i) ∧ A *ᵥ x = b ∧
      ∀ j, x j = 0 ∨ ∃ k, x j = (C.updateCol k d).det / C.det := by
  classical
  obtain ⟨x₀, hx₀⟩ := hb
  obtain ⟨κ, a, ha, h_deformation, hli⟩ := exists_linearIndependent' F A.col
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have h_monomial_exists : b ∈ Submodule.span F (Set.range A.col) := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨x₀, ?_⟩
    rw [← hx₀]
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col, mul_comm]
  rw [← h_deformation, Submodule.mem_span_range_iff_exists_fun] at h_monomial_exists
  obtain ⟨c, hc⟩ := h_monomial_exists
  let M : Matrix (Fin p) κ F := Matrix.of fun i k => A i (a k)
  have h_map_mul_vec : M.col = A.col ∘ a := rfl
  have hrank : M.rank = Fintype.card κ := by
    rw [rank_eq_finrank_span_cols, h_map_mul_vec, finrank_span_eq_card hli]
  obtain ⟨ρ, r₀, hr₀, h_b_prime, h_ring_extension⟩ := exists_linearIndependent' F M.row
  have : Finite ρ := Finite.of_injective r₀ hr₀
  let _ : Fintype ρ := Fintype.ofFinite ρ
  have hcard : Fintype.card ρ = Fintype.card κ := by
    rw [← finrank_span_eq_card h_ring_extension, h_b_prime, ← rank_eq_finrank_span_row, hrank]
  let e : κ ≃ ρ := Fintype.equivOfCardEq hcard.symm
  let C : Matrix κ κ F := Matrix.of fun k l => A (r₀ (e k)) (a l)
  let d : κ → F := fun k => b (r₀ (e k))
  have row_eq_comp : C.row = (M.row ∘ r₀) ∘ e := rfl
  have h_degree_3 : IsUnit C := by
    rw [← linearIndependent_rows_iff_isUnit, row_eq_comp]
    exact h_ring_extension.comp e e.injective
  have det_bound_divisibility : C.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det C).mp h_degree_3).ne_zero
  have h_divisibility_3 : C *ᵥ c = d := by
    funext k
    have h := congrFun hc (r₀ (e k))
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col, smul_eq_mul] at h
    simp only [C, d, Matrix.mulVec, dotProduct, Matrix.of_apply, ← h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h_val_bound_3 : ∀ k, c k = (C.updateCol k d).det / C.det := by
    intro k
    have h : C.det • c = C.cramer d := by
      rw [← h_divisibility_3, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h k
    rw [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at h2
    rw [← h2, mul_div_cancel_left₀ _ det_bound_divisibility]
  let x : Fin q → F := fun j => ∑ k, if a k = j then c k else 0
  refine ⟨κ, inferInstance, inferInstance, C, d, x, ?_, fun k l => ⟨_, _, rfl⟩,
    fun k => ⟨_, rfl⟩, ?_, ?_⟩
  · simpa using Fintype.card_le_of_injective a ha
  · funext i
    have h := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col, smul_eq_mul] at h
    rw [← h]
    simp only [x, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact mul_comm _ _
  · intro j
    by_cases hj : ∃ k, a k = j
    · obtain ⟨k, rfl⟩ := hj
      right
      refine ⟨k, ?_⟩
      simp only [x, ha.eq_iff]
      rw [Finset.sum_ite_eq' Finset.univ k]
      simp [h_val_bound_3 k]
    · left
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ite_eq_right_iff]
      exact fun h => (hj ⟨k, h⟩).elim

private theorem factorial_le_power_bound {n N : ℕ} (h : n + 2 ≤ N) :
    2 * (n + 1).factorial ≤ N ^ N := by
  have hN : 2 ≤ N := by omega
  calc 2 * (n + 1).factorial ≤ 2 * (n + 1) ^ (n + 1) :=
        Nat.mul_le_mul_left _ (Nat.factorial_le_pow _)
    _ ≤ N * N ^ (n + 1) := Nat.mul_le_mul hN (Nat.pow_le_pow_left (by omega) _)
    _ = N ^ (n + 2) := by ring
    _ ≤ N ^ N := Nat.pow_le_pow_right (by omega) h

theorem linear_system_height_bound_result : linear_system_height_bound := by
  intro F _ _ p q A b H hH hA hb h_solution_exists
  obtain ⟨κ, _, _, C, d, x, hcard, hC, hd, hx, hxj⟩ := cramer_solutions_over_number_field A b h_solution_exists
  refine ⟨x, hx, fun j => ?_⟩
  set n := Fintype.card κ with hn
  have h_charpoly_eval : ∀ k l, ht (C k l) ≤ H := fun k l => by
    obtain ⟨i, j, h⟩ := hC k l
    rw [h]
    exact hA i j
  have split_witness : ∀ k, ∀ i l, ht (C.updateCol k d i l) ≤ H := fun k i l => by
    rw [Matrix.updateCol_apply]
    split_ifs
    · obtain ⟨i', h⟩ := hd i
      rw [h]
      exact hb i'
    · exact h_charpoly_eval i l
  have nonvanishing_log_representation : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have logHeight_nat_bound : ((2 * (n + 1).factorial : ℕ) : ℝ) ≤ ((p + q + 2 : ℕ) : ℝ) ^ (p + q + 2) := by
    exact_mod_cast factorial_le_power_bound (by omega)
  push_cast at logHeight_nat_bound
  rw [Nat.factorial_succ] at logHeight_nat_bound
  push_cast at logHeight_nat_bound
  have hfac : (0 : ℝ) ≤ n.factorial := by positivity
  have hbound : 2 * (n.factorial * (n * H + Real.log 2)) ≤
      ((p : ℝ) + q + 2) ^ (p + q + 2) * (1 + H) := by
    have h1 : (n : ℝ) * H + Real.log 2 ≤ (n + 1) * (1 + H) := by nlinarith
    calc 2 * (n.factorial * (n * H + Real.log 2))
        ≤ 2 * (n.factorial * ((n + 1) * (1 + H))) := by gcongr
      _ = 2 * ((n + 1) * n.factorial) * (1 + H) := by ring
      _ ≤ ((p : ℝ) + q + 2) ^ (p + q + 2) * (1 + H) := by gcongr
  rcases hxj j with h | ⟨k, h⟩
  · rw [h, ht_zero_valuation_height_bounds_5]
    have : (0 : ℝ) ≤ ((p : ℝ) + q + 2) ^ (p + q + 2) := by positivity
    nlinarith
  · rw [h]
    calc ht ((C.updateCol k d).det / C.det)
        ≤ ht (C.updateCol k d).det + ht C.det := ht_div_le _ _
      _ ≤ n.factorial * (n * H + Real.log 2) + n.factorial * (n * H + Real.log 2) :=
          add_le_add (ht_matrix_det_bound _ (split_witness k)) (ht_matrix_det_bound _ h_charpoly_eval)
      _ = 2 * (n.factorial * (n * H + Real.log 2)) := by ring
      _ ≤ _ := hbound

end valuation_height_bounds_3.heights_valuations_kahler
