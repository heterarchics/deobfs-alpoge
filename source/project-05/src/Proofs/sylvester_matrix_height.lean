module
public import Proofs.algebraic_height_bounds_4

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Polynomial bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

variable {F : Type} [Field F]

private def interp_poly_from_coeffs {k : ℕ} (x : Fin (k + 1) → F) : F[X] := ∑ j, C (x j) * X ^ (j : ℕ)

private theorem coeffs_to_poly_natDegree_le {k : ℕ} (x : Fin (k + 1) → F) :
    (interp_poly_from_coeffs x).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)

private theorem coeffs_to_poly_coeff_cases {k : ℕ} (x : Fin (k + 1) → F) (n : ℕ) :
    (interp_poly_from_coeffs x).coeff n = 0 ∨ ∃ j, (interp_poly_from_coeffs x).coeff n = x j := by
  simp only [interp_poly_from_coeffs, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases h : n < k + 1
  · refine Or.inr ⟨⟨n, h⟩, ?_⟩
    rw [Finset.sum_eq_single ⟨n, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp
    · simp only [ite_eq_right_iff]
      exact fun e => absurd (Fin.ext e.symm) hj
  · refine Or.inl (Finset.sum_eq_zero fun j _ => ?_)
    simp only [ite_eq_right_iff]
    intro e
    have := j.2
    omega

private theorem interp_poly_roundtrip {k : ℕ} {p : F[X]} (hp : p.natDegree ≤ k) :
    interp_poly_from_coeffs (fun j : Fin (k + 1) => p.coeff j) = p := by
  rw [interp_poly_from_coeffs, Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * X ^ j) (k + 1)]
  exact (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

private theorem interp_poly_mul_coeff {k : ℕ} (x : Fin (k + 1) → F) (A : F[X]) (i : ℕ) :
    (interp_poly_from_coeffs x * A).coeff i =
      ∑ j : Fin (k + 1), (if (j : ℕ) ≤ i then A.coeff (i - j) else 0) * x j := by
  simp only [interp_poly_from_coeffs, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul']
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private def sylvester_matrix_algebraic_height_bounds_2 (g k : ℕ) (A B : F[X]) :
    Matrix (Fin (2 * g + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) F :=
  fun i => Sum.elim (fun j => if (j : ℕ) ≤ i then A.coeff (i - j) else 0)
    (fun j => if (j : ℕ) ≤ i then B.coeff (i - j) else 0)

private theorem sylvester_matrix_mulvec (g k : ℕ) (A B : F[X])
    (x : Fin (k + 1) ⊕ Fin (k + 1) → F) (i : Fin (2 * g + 1)) :
    (sylvester_matrix_algebraic_height_bounds_2 g k A B).mulVec x i =
      (interp_poly_from_coeffs (x ∘ Sum.inl) * A + interp_poly_from_coeffs (x ∘ Sum.inr) * B).coeff i := by
  simp [Matrix.mulVec, dotProduct, sylvester_matrix_algebraic_height_bounds_2, Fintype.sum_sum_type, interp_poly_mul_coeff]

section NumberField

variable [NumberField F]

private theorem height_bound_from_coefficients {k b : ℕ} (x : Fin (k + 1) → F) (hk : k ≤ b)
    (hx : ∀ j, ht (x j) ≤ b) : poly_height_bounded_by b (interp_poly_from_coeffs x) := by
  refine ⟨(coeffs_to_poly_natDegree_le x).trans hk, fun n => ?_⟩
  rcases coeffs_to_poly_coeff_cases x n with h | ⟨j, h⟩ <;> rw [h]
  · simp
  · exact hx j

private theorem sylvester_matrix_entry_height_bound {g k : ℕ} {A B : F[X]} (hA : poly_height_bounded_by g A)
    (hB : poly_height_bounded_by g B) (i : Fin (2 * g + 1)) (j : Fin (k + 1) ⊕ Fin (k + 1)) :
    ht (sylvester_matrix_algebraic_height_bounds_2 g k A B i j) ≤ g := by
  rcases j with j | j <;> simp only [sylvester_matrix_algebraic_height_bounds_2, Sum.elim_inl, Sum.elim_inr] <;>
    split_ifs <;> simp [hA.2, hB.2]

private theorem iterated_iterate_lower_bound {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) :
    (8 * (2 * g + 3)) ^ (2 * g + 1) * (g + 1) ≤ G^[6] g := by
  have h₃ : g + 1000 ≤ G^[3] g := h.c_plus_8_le_C (h.le_iterate_self 2 g) (h.thousand_le_double_iterate g)
  have h₄ : 8 * (2 * g + 3) ≤ G^[4] g := le_trans (by nlinarith) (h.entropy_subadditive h₃ h₃)
  have witness_4 : 2 * g + 1 ≤ G^[4] g := le_trans (by nlinarith) (h.entropy_subadditive h₃ h₃)
  have h₅ : g + 1 ≤ G^[5] g := h.up (le_trans (by omega) h₃) (by norm_num)
  exact h.entropy_subadditive (h.two_pow_q_le_C h₄ witness_4) h₅

theorem main_3 : lift_implies_height_bounded_bezout := by
  intro G G' hG h_result_7 g k F _ _ A B D hk hA hB hD ⟨u₀, v₀, h_u0_le_u, hv₀, h₀⟩
  obtain ⟨x, hx, hxb⟩ := h_result_7 F _ _ (sylvester_matrix_algebraic_height_bounds_2 g k A B) (fun i => D.coeff i) g
    (Nat.cast_nonneg g) (sylvester_matrix_entry_height_bound hA hB) (fun i => hD.2 i)
    ⟨Sum.elim (fun j => u₀.coeff j) (fun j => v₀.coeff j), funext fun i => by
      rw [sylvester_matrix_mulvec, Sum.elim_comp_inl, Sum.elim_comp_inr, interp_poly_roundtrip h_u0_le_u,
        interp_poly_roundtrip hv₀, h₀]⟩
  have hN := hG.le (iterated_iterate_lower_bound hG.1 g) (by norm_num)
  have h_alg_map_mem : k ≤ G' g := hk.trans (hG.le (hG.1.le_iterate_self 0 g) (by norm_num))
  have hbound (j) : ht (x j) ≤ G' g := by
    refine (hxb j).trans ?_
    have h_k_le_d : (k : ℝ) ≤ g := by exact_mod_cast hk
    simp only [Fintype.card_sum, Fintype.card_fin]
    calc (8 * (((k + 1 + (k + 1) : ℕ) : ℝ) + 1)) ^ (2 * g + 1) * ((g : ℝ) + 1)
        ≤ (8 * (2 * g + 3)) ^ (2 * g + 1) * ((g : ℝ) + 1) := by
          gcongr (8 * ?_) ^ _ * _
          push_cast
          linarith
      _ ≤ G' g := by exact_mod_cast hN
  refine ⟨interp_poly_from_coeffs (x ∘ Sum.inl), interp_poly_from_coeffs (x ∘ Sum.inr), coeffs_to_poly_natDegree_le _,
    coeffs_to_poly_natDegree_le _, height_bound_from_coefficients _ h_alg_map_mem fun j => hbound _,
    height_bound_from_coefficients _ h_alg_map_mem fun j => hbound _, ?_⟩
  ext n
  by_cases hn : n < 2 * g + 1
  · have := congrFun hx ⟨n, hn⟩
    rwa [sylvester_matrix_mulvec] at this
  · have total_coeff_degree : (interp_poly_from_coeffs (x ∘ Sum.inl) * A + interp_poly_from_coeffs (x ∘ Sum.inr) * B).natDegree < n := by
      refine lt_of_le_of_lt (natDegree_add_le_of_degree_le ?_ ?_) (by omega : 2 * g < n) <;>
        refine natDegree_mul_le.trans ?_
      · have := coeffs_to_poly_natDegree_le (x ∘ Sum.inl); have := hA.1; omega
      · have := coeffs_to_poly_natDegree_le (x ∘ Sum.inr); have := hB.1; omega
    rw [coeff_eq_zero_of_natDegree_lt total_coeff_degree, coeff_eq_zero_of_natDegree_lt (by have := hD.1; omega)]

end NumberField

end valuation_height_bounds_4.algebraic_height_bounds
