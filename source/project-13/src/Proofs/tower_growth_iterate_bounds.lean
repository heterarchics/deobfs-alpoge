import Proofs.witt_vector_filtration_6
import Proofs.chamber_height_bounds
import Proofs.finite_place_log_norm

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.field_jacobian_criterion_main
open diophantine_approximation_height_bounds (ht)

namespace tower_growth_bounds_2

theorem iterated_map_zero_monotone : Monotone (tower_growth_function_number_field_approximation_and_witt_vectors 0) := fun a b h => by
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  exact Nat.pow_le_pow_left (by omega) _

theorem iterated_map_zero_lower_bound (b : ℕ) : b ≤ tower_growth_function_number_field_approximation_and_witt_vectors 0 b := by
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  exact le_trans (by omega) (Nat.le_self_pow (by norm_num) (0 + b + 2))

theorem iterated_map_zero_monotone_iterate {i j : ℕ} (b : ℕ) (h : i ≤ j) : (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[i] b ≤ (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[j] b :=
  Monotone.monotone_iterate_of_le_map iterated_map_zero_monotone (iterated_map_zero_lower_bound b) h

theorem iterated_map_zero_cubic_bound (g : ℕ) : (g + 1) ^ 3 ≤ tower_growth_function_number_field_approximation_and_witt_vectors 0 g := by
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  calc (g + 1) ^ 3 ≤ (0 + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (0 + g + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem iterated_map_ten_fold_bound (g : ℕ) : step_three 0 1 ((g + 1) ^ 3) ≤ (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[10] g := by
  unfold step_three
  rw [show (9 : ℕ) ^ 1 = 9 by norm_num, Function.iterate_succ_apply]
  exact iterated_map_zero_monotone.iterate 9 (iterated_map_zero_cubic_bound g)

theorem iterated_map_zero_polynomial_bound (X : ℕ) : X * (X * (X * (X + 1) + 1) + 2) ≤ tower_growth_function_number_field_approximation_and_witt_vectors 0 X := by
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  calc X * (X * (X * (X + 1) + 1) + 2) ≤ (0 + X + 2) ^ 4 := by ring_nf; nlinarith [Nat.zero_le X]
    _ ≤ (0 + X + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem iterated_map_two_level_bound {k N g : ℕ} (hk : k ≤ g) (hN : N ≤ g) :
    k * (N * (step_three 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2) ≤ step_three 0 2 g := by
  set X := (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[10] g with hX
  have h_g_le_x : g ≤ X := iterated_map_zero_monotone_iterate (i := 0) g (Nat.zero_le 10)
  have h₁ : step_three 0 1 ((g + 1) ^ 3) ≤ X := iterated_map_ten_fold_bound g
  calc k * (N * (step_three 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2)
      ≤ X * (X * (X * (X + 1) + 1) + 2) := by gcongr <;> omega
    _ ≤ tower_growth_function_number_field_approximation_and_witt_vectors 0 X := iterated_map_zero_polynomial_bound X
    _ = (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[11] g := (Function.iterate_succ_apply' _ _ _).symm
    _ ≤ step_three 0 2 g := iterated_map_zero_monotone_iterate g (by norm_num)

theorem finite_place_le_one_on_ring_of_integers_tower_growth_bounds_3 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (t : 𝓞 F) :
    w (t : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) t

theorem infinite_place_bound_on_ring_of_integers {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (t : 𝓞 F) : w (t : F) ≤ Real.exp (height_bound_monomial_system.log_house t) := by
  unfold height_bound_monomial_system.log_house
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← InfinitePlace.norm_embedding_eq]
  exact le_trans (norm_embedding_le_house _ _) (le_max_right _ _)

theorem ht_div_le {F : Type} [Field F] [NumberField F] (a b : F) : ht (a / b) ≤ ht a + ht b := by
  unfold diophantine_approximation_height_bounds.ht
  rw [← add_div, div_eq_mul_inv a b]
  gcongr
  exact le_trans (Height.logHeight₁_mul_le _ _) (by rw [Height.logHeight₁_inv])

theorem field_quantity_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ height_offset F := by
  unfold height_offset
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hR : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
    unfold normalized_log_discriminant_algebraic_number_theory_minkowski
    exact div_nonneg (Real.log_nonneg hD) (by positivity)
  linarith [Real.log_nonneg hd]

theorem ht_nonneg_height_degree_bounds_3 {F : Type} [Field F] [NumberField F] (a : F) : 0 ≤ ht a := by
  unfold diophantine_approximation_height_bounds.ht
  exact div_nonneg (Height.zero_le_logHeight₁ a) (Nat.cast_nonneg _)

end tower_growth_bounds_2

open tower_growth_bounds_2 in
theorem bounded_height_existence_holds : tower_growth_bounds_2 := by
  intro _ h_intro h_extra_param F _ _ k s r g 𝓛 c x V A J hk hs h_k_le_g hsr _ hV left_kernel_of_one_minus_eps h_j_bound_2
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  apply h_j_bound_2
  have build_W_prime_M_F_from_E : (k : ℝ) * (((s + r : ℕ) : ℝ) * ((step_three 0 1 ((g + 1) ^ 3) : ℕ) * ((s + r : ℕ) + 1) + 1)
      + 2) ≤ (step_three 0 2 g : ℕ) := by exact_mod_cast iterated_map_two_level_bound h_k_le_g hsr
  have norm_pos_x : 0 < ((step_three 0 2 g : ℕ) : ℝ) := by
    have h₁ : 0 < tower_growth_function_number_field_approximation_and_witt_vectors 0 g := by unfold tower_growth_function_number_field_approximation_and_witt_vectors; positivity
    exact_mod_cast lt_of_lt_of_le h₁ (iterated_map_zero_monotone_iterate (i := 1) g (by norm_num : 1 ≤ 9 ^ 2))
  set G : ℝ := ((step_three 0 2 g : ℕ) : ℝ) with h_zero
  set G₁ : ℝ := ((step_three 0 1 ((g + 1) ^ 3) : ℕ) : ℝ) with g_one_def
  set N : ℝ := ((s + r : ℕ) : ℝ) with card_def_2
  have hG₁ : 0 ≤ G₁ := Nat.cast_nonneg _
  have hN : 0 ≤ N := Nat.cast_nonneg _
  clear_value G G₁ N
  have hfe := field_quantity_nonneg F
  have term_rsxenr : 1 ≤ conductor_sum c := by
    unfold conductor_sum
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ht_nonneg_height_degree_bounds_3 (c k)]
  rw [mul_add] at left_kernel_of_one_minus_eps
  have h_height_sum_le : G * conductor_sum c ≤ J := by nlinarith
  have g_times_const_le_j : G * height_offset F ≤ J := by nlinarith
  have j_squared_eq_neg_one : 0 ≤ J := by nlinarith
  have hS : G * ∑ l, ht (x l) ≤ N * J := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (x l) ≤ ∑ _l : Fin s ⊕ Fin r, J := Finset.sum_le_sum fun l _ => (hcon l).le
      _ = N * J := by simp [card_def_2]
  let i₀ : Fin s := ⟨0, hs⟩
  have hVl : ∀ l, ht (V i₀ l) ≤ G₁ * (conductor_sum c + ∑ l, ht (x l)) := by
    intro l
    have h := h_extra_param ((g + 1) ^ 3) F (𝓛.γ ⊕ (Fin s ⊕ Fin r)) (Sum.elim c x) (V i₀ l) (hV i₀ l)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    rw [← g_one_def] at h
    calc ht (V i₀ l) ≤ _ := h
      _ = G₁ * (conductor_sum c + ∑ l, ht (x l)) := by unfold conductor_sum; ring
  have opaque_theorem_in_namespace_Y : ∀ l, G * ht (V i₀ l / x l) ≤ (G₁ * (N + 1) + 1) * J := by
    intro l
    have h₁ := ht_div_le (V i₀ l) (x l)
    have h₂ := hVl l
    have h₃ := (hcon l).le
    calc G * ht (V i₀ l / x l) ≤ G * (G₁ * (conductor_sum c + ∑ l, ht (x l)) + ht (x l)) := by
          gcongr; linarith
      _ = G₁ * (G * conductor_sum c + G * ∑ l, ht (x l)) + G * ht (x l) := by ring
      _ ≤ G₁ * (J + N * J) + J := by gcongr
      _ = (G₁ * (N + 1) + 1) * J := by ring
  have hsum : G * ∑ l, ht (V i₀ l / x l) ≤ N * ((G₁ * (N + 1) + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (V i₀ l / x l) ≤ ∑ _l : Fin s ⊕ Fin r, (G₁ * (N + 1) + 1) * J :=
          Finset.sum_le_sum fun l _ => opaque_theorem_in_namespace_Y l
      _ = N * ((G₁ * (N + 1) + 1) * J) := by simp [card_def_2]
  have hB : (k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * height_offset F) ≤ J := by
    have h_extra_4 : G * (∑ l, ht (V i₀ l / x l) + 2 * height_offset F) ≤
        (N * (G₁ * (N + 1) + 1) + 2) * J := by
      calc G * (∑ l, ht (V i₀ l / x l) + 2 * height_offset F)
          = G * ∑ l, ht (V i₀ l / x l) + 2 * (G * height_offset F) := by ring
        _ ≤ N * ((G₁ * (N + 1) + 1) * J) + 2 * J := by gcongr
        _ = (N * (G₁ * (N + 1) + 1) + 2) * J := by ring
    have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    refine le_of_mul_le_mul_left ?_ norm_pos_x
    calc G * ((k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * height_offset F))
        = k * (G * (∑ l, ht (V i₀ l / x l) + 2 * height_offset F)) := by ring
      _ ≤ k * ((N * (G₁ * (N + 1) + 1) + 2) * J) := by gcongr
      _ = (k * (N * (G₁ * (N + 1) + 1) + 2)) * J := by ring
      _ ≤ G * J := by gcongr
  have hb_cast_k : ∑ l, ht (V i₀ l / x l) + 2 * height_offset F ≤ J / k := by
    rw [le_div_iff₀ (by exact_mod_cast hk), mul_comm]
    exact hB
  obtain ⟨m, y, hm0, -, hy⟩ := h_intro F (Fin s ⊕ Fin r) Finset.univ fun l => V i₀ l / x l
  have hypothesis_name : ∀ l, Matrix.vecMul (Pi.single i₀ (m : F)) V l / x l = (y l : F) := by
    intro l
    rw [Matrix.single_vecMul, (hy l (Finset.mem_univ _)).1]
    simp [Matrix.row, mul_div_assoc]
  refine ⟨Pi.single i₀ (m : F), ?_, ?_, ?_⟩
  · intro h
    apply hm0
    have h' := congr_fun h i₀
    simpa using h'
  · intro w
    refine ⟨0, by simp, fun l => ?_⟩
    rw [hypothesis_name, zero_mul, sub_zero]
    exact finite_place_le_one_on_ring_of_integers_tower_growth_bounds_3 w _
  · intro w l
    rw [hypothesis_name]
    exact le_trans (infinite_place_bound_on_ring_of_integers w _)
      (Real.exp_le_exp.mpr (le_trans (hy l (Finset.mem_univ _)).2 hb_cast_k))

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework.V.four_distinct_indices bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.field_jacobian_criterion_main
open diophantine_approximation_height_bounds (ht)

private theorem ht_nonneg_height_degree_bounds_3 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem vector_height_nonneg {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ conductor_sum c := by
  unfold conductor_sum
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg_height_degree_bounds_3 (c j)]

private theorem house_degree_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski K := by
  unfold normalized_log_discriminant_algebraic_number_theory_minkowski
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

private theorem field_quantity_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ height_offset K := by
  unfold height_offset
  linarith [Real.log_natCast_nonneg (finrank ℚ K), house_degree_nonneg K]

private theorem n_le_n_plus_one_pow_n (n : ℕ) : n ≤ (n + 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.le_succ n).trans (Nat.le_self_pow hn.ne' (n + 1))

private theorem k_le_explicit_bound (k K s y : ℕ) :
    k ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
  have hX : 0 < 20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
    have := (s + 2).factorial_pos
    positivity
  calc k = k * 1 := (mul_one k).symm
    _ ≤ k * (20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1)))) :=
        Nat.mul_le_mul_left k hX
    _ = 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by ring

theorem parameter_bounds_under_arithmetic_hypotheses : weight_and_valuation_bounds := by
  intro F _ _ K k s r W T y g γ _ c J _ _ hK h_kernel_bound_2 hKW hT h_first left_kernel_of_one_minus_eps
  refine ⟨(k_le_explicit_bound k K s y).trans (hT.trans (h_kernel_bound_2.trans h_first)),
    hK.trans ((n_le_n_plus_one_pow_n K).trans (hKW.trans h_first)), ?_⟩
  exact (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (vector_height_nonneg c) (field_quantity_nonneg F))).trans left_kernel_of_one_minus_eps

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open Matrix

namespace nonsingular_submatrix_existence
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem det_nonzero_from_nonsingular_block (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    (hx : ∀ l, d.x l ≠ 0) (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0)
    {C : Matrix (Fin s) (Fin s) F} (hC : C.det ≠ 0) (hν : d.ν = scaled_matrix_by_vector d.x V * C) :
    ((d.param_matrix finSumFinEquiv.symm s).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
  have h_claim : ((d.param_matrix finSumFinEquiv.symm s).submatrix finSumFinEquiv.symm id).submatrix
      finSumFinEquiv finSumFinEquiv = fromBlocks (diagonal (fun i => (d.x (.inl i))⁻¹) * C) 0
        (d.ν.submatrix Sum.inr id) 1 := by
    ext (a | m) (k | m')
    · simp [data_bundle_witt_vector_valuation_filtration_3.param_matrix, hν, scaled_matrix_by_vector, Matrix.mul_apply, hV, diagonal_apply, div_eq_inv_mul]
    · simp [data_bundle_witt_vector_valuation_filtration_3.param_matrix]
    · simp [data_bundle_witt_vector_valuation_filtration_3.param_matrix]
    · simp [data_bundle_witt_vector_valuation_filtration_3.param_matrix, one_apply]
  rw [← det_submatrix_equiv_self finSumFinEquiv, h_claim, det_fromBlocks_zero₁₂, det_one, mul_one,
    det_mul, det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hx _)) hC

theorem det_nonzero_step_down_index (d : data_bundle_witt_vector_valuation_filtration_3 F s r) {j : ℕ} (hj : j < s)
    {π : Fin (s + r) → Fin s ⊕ Fin r}
    (hπ : ((d.param_matrix π (j + 1)).submatrix finSumFinEquiv.symm id).det ≠ 0) :
    ∃ π' : Fin (s + r) → Fin s ⊕ Fin r,
      ((d.param_matrix π' j).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
  set A := (d.param_matrix π (j + 1)).submatrix finSumFinEquiv.symm id with hA
  set k : Fin (s + r) := ⟨j, by omega⟩ with hk
  obtain ⟨i, hi⟩ : ∃ i, A.adjugate k i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have h0 : A.adjugate.det = 0 := det_eq_zero_of_row_eq_zero k h
    rw [det_adjugate] at h0
    exact hπ (pow_eq_zero_iff'.mp h0).1
  refine ⟨Function.update π k (finSumFinEquiv.symm i), ?_⟩
  have hcol : (d.param_matrix (Function.update π k (finSumFinEquiv.symm i)) j).submatrix
      finSumFinEquiv.symm id = A.updateCol k (Pi.single i 1) := by
    ext a c
    by_cases hc : c = k
    · subst hc
      simp [hk, data_bundle_witt_vector_valuation_filtration_3.param_matrix, Pi.single_apply]
    · have hiff : ((c : ℕ) < j ∧ (c : ℕ) < s) ↔ ((c : ℕ) < j + 1 ∧ (c : ℕ) < s) := by
        have : (c : ℕ) ≠ j := fun h => hc (Fin.ext h)
        omega
      simp only [hA, submatrix_apply, data_bundle_witt_vector_valuation_filtration_3.param_matrix, updateCol_ne hc,
        Function.update_of_ne hc, id, hiff]
  rw [hcol, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_single_one]
  simpa using hi

end nonsingular_submatrix_existence

open nonsingular_submatrix_existence in
theorem nonsingular_submatrix_existence_main : nonsingular_submatrix_existence := by
  intro F _ _ s r d V hx hV ⟨C, hC, hν⟩
  have key : ∀ t ≤ s, ∃ π : Fin (s + r) → Fin s ⊕ Fin r,
      ((d.param_matrix π (s - t)).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨_, by simpa using det_nonzero_from_nonsingular_block d V hx hV hC hν⟩
    | succ t ih =>
      intro ht
      obtain ⟨π, hπ⟩ := ih (by omega)
      rw [show s - t = s - (t + 1) + 1 by omega] at hπ
      exact det_nonzero_step_down_index d (by omega) hπ
  choose π hπ using key
  refine ⟨fun j => if h : j ≤ s then π (s - j) (Nat.sub_le s j) else finSumFinEquiv.symm,
    fun j => ?_⟩
  have hj : (j : ℕ) ≤ s := Nat.lt_succ_iff.mp j.isLt
  simp only [hj, ↓reduceDIte]
  have h := hπ (s - j) (Nat.sub_le s j)
  rwa [Nat.sub_sub_self hj] at h

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField bounded_height_framework.field_jacobian_criterion_main bounded_height_framework.field_jacobian_criterion_main.finite_place_product_formula

namespace column_update_matrix_identities
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

def column_update_matrix (i₀ : ι) (e : ι → ℤ) (u : F) : Matrix ι ι F :=
  Matrix.updateCol 1 i₀ fun l => if l = i₀ then u / e i₀ else -(e l : F) / e i₀

theorem identity_update_col_mulVec (i₀ : ι) (a t : ι → F) (l : ι) :
    (Matrix.updateCol (1 : Matrix ι ι F) i₀ a).mulVec t l =
        (if l = i₀ then 0 else t l) + a l * t i₀ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.updateCol_apply, Matrix.one_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    Finset.sum_congr rfl (g := fun k => if l = k then t k else 0) fun k hk => by
      simp [Finset.ne_of_mem_erase hk], Finset.sum_ite_eq]
  by_cases h : l = i₀ <;> simp [h, add_comm]

theorem column_update_matrix_inverse {i₀ : ι} {e : ι → ℤ} {u : F} (he : (e i₀ : F) ≠ 0) (hu : u ≠ 0) :
    Matrix.updateCol (1 : Matrix ι ι F) i₀ (fun l => (e l : F) / u) * column_update_matrix i₀ e u = 1 := by
  ext i j
  change (Matrix.updateCol (1 : Matrix ι ι F) i₀ _).mulVec (fun k => column_update_matrix i₀ e u k j) i = _
  rw [identity_update_col_mulVec]
  by_cases hj : j = i₀
  · subst hj
    by_cases hi : i = j
    · subst hi
      simp [column_update_matrix]
      field_simp
    · simp [column_update_matrix, hi]
      field_simp
      ring
  · have hj' : i₀ ≠ j := Ne.symm hj
    by_cases hi : i = i₀ <;> simp [column_update_matrix, hi, hj, hj', Matrix.one_apply]

variable [NumberField F]

theorem order_determination_from_bounds {w : FinitePlace F} {y u : F} {k : ℤ} (hy : y ≠ 0) (hu : u ≠ 0)
    (height_bounded_of_strict : order w u = 1) (h₁ : w (y * u ^ (-k)) ≤ 1) (h₂ : w (u ^ k / y) ≤ 1) : order w y = k := by
  have hL := finite_place_log_norm_positive_finite_place_product_formula w
  have one_point_to_pair_snd : 0 < w y := FinitePlace.pos_iff.2 hy
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  rw [map_mul, map_zpow₀] at h₁
  rw [map_div₀, map_zpow₀] at h₂
  have a₁ := Real.log_nonpos (by positivity) h₁
  have a₂ := Real.log_nonpos (by positivity) h₂
  rw [Real.log_mul one_point_to_pair_snd.ne' (by positivity), Real.log_zpow, finite_place_log_eq_order w hy, finite_place_log_eq_order w hu, height_bounded_of_strict] at a₁
  rw [Real.log_div (by positivity) one_point_to_pair_snd.ne', Real.log_zpow, finite_place_log_eq_order w hy, finite_place_log_eq_order w hu, height_bounded_of_strict] at a₂
  push_cast at a₁ a₂
  have b₁ : (k : ℝ) ≤ order w y := le_of_mul_le_mul_right (by linarith) hL
  have b₂ : (order w y : ℝ) ≤ k := le_of_mul_le_mul_right (by linarith) hL
  exact_mod_cast le_antisymm b₂ b₁

theorem unit_valuation_equals_inverse_norm {w : FinitePlace F} {u : F} (hu : u ≠ 0) (height_bounded_of_strict : order w u = 1) :
    w u = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)⁻¹ := by
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  have transform_neg_I_smul_composition : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) :=
    Nat.cast_pos.2 (lt_trans one_pos (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))
  have h := finite_place_log_eq_order w hu
  rw [height_bounded_of_strict, Int.cast_one, one_mul, finite_place_log_norm_finite_place_product_formula, ← Real.log_inv] at h
  exact Real.log_injOn_pos pu (inv_pos.2 transform_neg_I_smul_composition) h

end column_update_matrix_identities
open column_update_matrix_identities

theorem identity_update_col_mulVec_alias : column_update_matrix_identities := by
  intro F ι _ _ _ _ K D W x J u infinite_place_coefficient_data κ₁ S hx hK w
  obtain ⟨hu, -, h₁, -⟩ := hK
  obtain ⟨⟨-, -, h_witness_3⟩, -, hS, huw, exp_nilpotent_intertiner, house_one_le_one_house_function_and_theta_polynomials⟩ := h₁ w
  have h_u0_le_u := (hu false).1
  by_cases hk : (κ₁ w).kind = 1
  · have he : ((κ₁ w).e (κ₁ w).i₀ : F) ≠ 0 := Int.cast_ne_zero.2 (h_witness_3 hk)
    obtain ⟨height_bounded_of_strict, hwe⟩ := house_one_le_one_house_function_and_theta_polynomials hk
    have hM := column_update_matrix_inverse he h_u0_le_u
    show (place_transition_matrix (κ₁ w) (u false)).det ≠ 0 ∧ _
    simp only [place_transition_matrix, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM]
    refine ⟨?_, fun i l => ?_, fun hw => absurd (hS hw) (by simp [hk]), fun v boolean_component_weight => ?_⟩
    · exact right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hM, Matrix.det_one])
    · simp only [column_update_matrix, Matrix.updateCol_apply]
      split_ifs with hl hi
      · rw [map_div₀, hwe, div_one]
        exact huw
      · rw [show -((κ₁ w).e i : F) = ((-(κ₁ w).e i : ℤ) :
            F) by push_cast; rfl, map_div₀, hwe, div_one]
        exact finite_place_rational_bounded w _
      · rw [Matrix.one_apply]
        split_ifs <;> simp
    · set y : ι → F := fun l => v l / x l
      set t := (column_update_matrix (κ₁ w).i₀ (κ₁ w).e (u false)).mulVec y
      have hy : ∀ l, y l = (if l = (κ₁ w).i₀ then 0 else t l) + (κ₁ w).e l / u false * t
          (κ₁ w).i₀ := by
        intro l
        rw [← identity_update_col_mulVec (κ₁ w).i₀ (fun l => ((κ₁ w).e l : F) / u false) t l]
        simp only [t, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
      refine ⟨t (κ₁ w).i₀ / u false, ?_, fun l => ?_⟩
      · rw [map_div₀, unit_valuation_equals_inverse_norm h_u0_le_u height_bounded_of_strict, div_inv_eq_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (boolean_component_weight _) (Nat.cast_nonneg _)) (one_mul _).le
      · have ho : order w (x l) = (κ₁ w).e l :=
          order_determination_from_bounds (hx l) h_u0_le_u height_bounded_of_strict (exp_nilpotent_intertiner l).1 (by simpa [hk] using (exp_nilpotent_intertiner l).2)
        rw [ho]
        change w (y l - _) ≤ 1
        rw [hy l, show ∀ a b c d : F, a + b / c * d - d / c * b = a by intros; ring]
        split_ifs
        · simp
        · exact boolean_component_weight l
  · have h1 : place_transition_matrix (κ₁ w) (u false) = 1 := by simp [place_transition_matrix, hk]
    simp only [h1]
    refine ⟨by simp, fun i l => ?_, fun _ => trivial, fun v boolean_component_weight =>
        ⟨0, by simp, fun l => by simpa using boolean_component_weight l⟩⟩
    rw [Matrix.one_apply]
    split_ifs <;> simp

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework.field_jacobian_criterion_main
open diophantine_approximation_height_bounds (ht)

theorem degree_bound_from_hypothesis_instance : degree_bound_from_hypothesis := by
  intro multi_index_state_construction F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_extra_6, -, -, -, -, hK, -, -, ht₀⟩ := hP
  have h_degree_cond : ∀ κ, κ.bounded_error_term d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ :=
    fun κ hκ τ => (hC.2.1 κ hκ τ).1
  have hsum := multi_index_state_construction F (Fin s ⊕ Fin r) φ d.K d.D d.W d.x d.J d.u d.infinite_place_coefficient_data d.κ₁ S ch.shape
    (d.classify_infinite_place ch) (d.classify_finite_place ch) ch.l₁ e d.t h_extra_6.ne_zero hK
    (fun w => h_degree_cond _ (hK.2.1 w).1 _) (fun w => h_degree_cond _ (hK.2.2.1 w).1 _)
  have left_kernel_of_one_minus_eps : d.J ≤ (d.t : ℝ) * ht (d.x ch.l₁) := by
    rw [ht₀]; exact hC.2.2.2
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  calc finrank ℚ F * d.J ≤ finrank ℚ F * ((d.t : ℝ) * ht (d.x ch.l₁)) :=
        mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps hd
    _ = finrank ℚ F * d.t * ht (d.x ch.l₁) := by ring
    _ ≤ _ := hsum

end bounded_height_framework.witt_vector_valuation_filtration

end
