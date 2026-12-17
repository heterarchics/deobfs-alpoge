module
public import Proofs.sextic_lift_chain
public import Proofs.bilinear_eval_polynomial
public import Proofs.valuation_height_properties

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Polynomial bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_log_height_conjectures

variable {F : Type} [Field F]

private def interp_poly_from_coeffs {k : ℕ} (x : Fin (k + 1) → F) : F[X] := ∑ j, C (x j) * X ^ (j : ℕ)

private theorem coeffs_to_poly_natDegree_le {k : ℕ} (x : Fin (k + 1) → F) :
    (interp_poly_from_coeffs x).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)

private theorem coeffs_to_poly_coeff_algebraic_height_bounds_2 {k : ℕ} (x : Fin (k + 1) → F) (j : Fin (k + 1)) :
    (interp_poly_from_coeffs x).coeff j = x j := by
  simp [interp_poly_from_coeffs, finsetSum_coeff, Fin.val_inj]

private theorem coeffs_to_poly_coeff_cases {k : ℕ} (x : Fin (k + 1) → F) (n : ℕ) :
    (interp_poly_from_coeffs x).coeff n = 0 ∨ ∃ j, (interp_poly_from_coeffs x).coeff n = x j := by
  by_cases h : n < k + 1
  · exact Or.inr ⟨⟨n, h⟩, coeffs_to_poly_coeff_algebraic_height_bounds_2 x ⟨n, h⟩⟩
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by have := coeffs_to_poly_natDegree_le x; omega))

private theorem interp_poly_roundtrip {k : ℕ} {p : F[X]} (hp : p.natDegree ≤ k) :
    interp_poly_from_coeffs (fun j : Fin (k + 1) ↦ p.coeff j) = p := by
  rw [interp_poly_from_coeffs, Fin.sum_univ_eq_sum_range (fun j ↦ C (p.coeff j) * X ^ j) (k + 1)]
  exact (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

private def evaluation_matrix_algebraic_height_bounds_2 (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11) :
    Matrix (Option (Fin 20)) (Fin 11 ⊕ Fin 11) F :=
  fun r ↦ Option.elim r (Pi.single j 1)
    fun i ↦ Sum.elim (fun k ↦ x i * y i ^ (k : ℕ)) fun k ↦ y i ^ (k : ℕ)

private def none_row_selector : Option (Fin 20) → F := fun r ↦ Option.elim r 1 fun _ ↦ 0

private theorem eval_matrix_none_row (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11)
    (v : Fin 11 ⊕ Fin 11 → F) : (evaluation_matrix_algebraic_height_bounds_2 x y j).mulVec v none = v j := by
  simp [evaluation_matrix_algebraic_height_bounds_2, Matrix.mulVec]

private theorem eval_matrix_some_row (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11)
    (v : Fin 11 ⊕ Fin 11 → F) (i : Fin 20) :
    (evaluation_matrix_algebraic_height_bounds_2 x y j).mulVec v (some i) =
      bilinear_eval_form (interp_poly_from_coeffs (v ∘ Sum.inl)) (interp_poly_from_coeffs (v ∘ Sum.inr)) (x i) (y i) := by
  simp only [evaluation_matrix_algebraic_height_bounds_2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Option.elim,
    Sum.elim_inl, Sum.elim_inr, bilinear_eval_form, interp_poly_from_coeffs, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, Function.comp_apply, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by ring

section NumberField

variable [NumberField F]

private theorem height_bound_from_coefficients {k b : ℕ} (x : Fin (k + 1) → F) (hk : k ≤ b)
    (hx : ∀ j, ht (x j) ≤ b) : poly_height_bounded_by b (interp_poly_from_coeffs x) := by
  refine ⟨(coeffs_to_poly_natDegree_le x).trans hk, fun n ↦ ?_⟩
  rcases coeffs_to_poly_coeff_cases x n with h | ⟨j, h⟩ <;> rw [h]
  · simp
  · exact hx j

private theorem eval_matrix_entry_height_bound {g : ℕ} {x y : Fin 20 → F} (hx : ∀ i, ht (x i) ≤ g)
    (hy : ∀ i, ht (y i) ≤ g) (j : Fin 11 ⊕ Fin 11) (r : Option (Fin 20))
    (k : Fin 11 ⊕ Fin 11) : ht (evaluation_matrix_algebraic_height_bounds_2 x y j r k) ≤ 11 * g := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have house_pow_le_pow_house (i : Fin 20) (k : Fin 11) : ht (y i ^ (k : ℕ)) ≤ 10 * g := by
    rw [ht_pow]
    exact mul_le_mul (by exact_mod_cast Nat.lt_succ_iff.1 k.2) (hy i) (height_elem_nonneg _)
      (by norm_num)
  rcases r with _ | i
  · by_cases hk : k = j <;> simp [evaluation_matrix_algebraic_height_bounds_2, hk, hg]
  · rcases k with k | k
    · exact (height_mul_le_add_height_bound_algebraic_independence _ _).trans (by linarith [hx i, house_pow_le_pow_house i k])
    · exact (house_pow_le_pow_house i k).trans (by linarith)

private theorem iterated_iterate_lower_bound {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) :
    184 ^ 21 * (11 * g + 1) ≤ G^[5] g := by
  have h₃ : g + 1000 ≤ G^[3] g := h.c_plus_8_le_C (h.le_iterate_self 2 g) (h.thousand_le_double_iterate g)
  have h₄ : 184 ^ 21 ≤ G^[4] g := h.two_pow_q_le_C (le_trans (by omega) h₃) (le_trans (by omega) h₃)
  have witness_4 : 11 * g + 1 ≤ G^[4] g := le_trans (by nlinarith) (h.entropy_subadditive h₃ h₃)
  exact h.entropy_subadditive h₄ witness_4

theorem lift_implies_vanishing_polynomials_main : lift_implies_vanishing_polynomials := by
  intro G G' hG h_result_7 g F _ _ x y hx hy
  obtain ⟨A₀, B₀, hAB₀, hA₀, hB₀, h₀⟩ :=
    valuation_log_height_conjectures.existence_of_nontrivial_polynomial_solution_valuation_log_height_conjectures_2 F 20 10 (fun i ↦ (x i, y i)) (by norm_num)
  set v₀ : Fin 11 ⊕ Fin 11 → F := Sum.elim (fun k ↦ A₀.coeff k) fun k ↦ B₀.coeff k
  obtain ⟨j, hj⟩ : ∃ j, v₀ j ≠ 0 := by
    by_contra! boolean_component_weight
    refine hAB₀.elim (fun h ↦ h ?_) fun h ↦ h ?_
    · rw [← interp_poly_roundtrip hA₀]
      simp [interp_poly_from_coeffs, show ∀ k : Fin 11, A₀.coeff k = 0 from fun k ↦ boolean_component_weight (Sum.inl k)]
    · rw [← interp_poly_roundtrip hB₀]
      simp [interp_poly_from_coeffs, show ∀ k : Fin 11, B₀.coeff k = 0 from fun k ↦ boolean_component_weight (Sum.inr k)]
  obtain ⟨v, boolean_component_weight, hvb⟩ := h_result_7 F _ _ (evaluation_matrix_algebraic_height_bounds_2 x y j) none_row_selector
    (11 * g) (by positivity) (eval_matrix_entry_height_bound hx hy j) (fun r ↦ by
      rcases r with _ | i <;> simp [none_row_selector])
    ⟨(v₀ j)⁻¹ • v₀, funext fun r ↦ by
      rcases r with _ | i
      · simp [eval_matrix_none_row, hj, none_row_selector]
      · rw [Matrix.mulVec_smul, Pi.smul_apply, eval_matrix_some_row]
        simp only [v₀, Sum.elim_comp_inl, Sum.elim_comp_inr, interp_poly_roundtrip hA₀,
          interp_poly_roundtrip hB₀]
        simp [h₀ i, none_row_selector]⟩
  have hN := hG.le (iterated_iterate_lower_bound hG.1 g) (by norm_num)
  have h_pow_le : 10 ≤ G' g := hG.le (le_trans (by norm_num) (hG.1.thousand_le_double_iterate g)) (by norm_num)
  have hbound (k) : ht (v k) ≤ G' g := by
    refine (hvb k).trans ?_
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    calc (8 * (((11 + 11 : ℕ) : ℝ) + 1)) ^ (20 + 1) * (11 * (g : ℝ) + 1)
        = ((184 ^ 21 * (11 * g + 1) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast hN
  have h_j_bound_3 : v j = 1 := by
    simpa [eval_matrix_none_row, none_row_selector] using congrFun boolean_component_weight none
  refine ⟨interp_poly_from_coeffs (v ∘ Sum.inl), interp_poly_from_coeffs (v ∘ Sum.inr), ?_, coeffs_to_poly_natDegree_le _,
    coeffs_to_poly_natDegree_le _, height_bound_from_coefficients _ h_pow_le fun k ↦ hbound _,
    height_bound_from_coefficients _ h_pow_le fun k ↦ hbound _, fun i ↦ ?_⟩
  · rcases j with k | k
    · refine Or.inl fun h ↦ ?_
      simpa [h, h_j_bound_3] using coeffs_to_poly_coeff_algebraic_height_bounds_2 (v ∘ Sum.inl) k
    · refine Or.inr fun h ↦ ?_
      simpa [h, h_j_bound_3] using coeffs_to_poly_coeff_algebraic_height_bounds_2 (v ∘ Sum.inr) k
  · rw [← eval_matrix_some_row x y j, boolean_component_weight]
    rfl

end NumberField

end valuation_height_bounds_4.algebraic_height_bounds
