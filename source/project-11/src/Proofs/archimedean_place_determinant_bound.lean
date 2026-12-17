import Proofs.diophantine_approximation_2
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem successive_minima_condition.admissible_lambda_is_monotone {A : zeta_function_structure K n} {a : FinitePlace K → Fin n → ℕ}
    {b : InfinitePlace K → Fin n → ℝ} {x : Fin n → Fin n → K} {lam : Fin n → ℝ}
    (h : successive_minima_condition A a b x lam) : Monotone lam := by
  intro i j hij
  obtain ⟨hli, hx⟩ := h
  rw [(hx j).2.1]
  refine (hx i).2.2 (x j) (hx j).1 fun hmem => ?_
  have hj : j ∉ {l : Fin n | l.val < i.val} := fun hl =>
    absurd hl (not_lt.mpr (Fin.le_iff_val_le_val.mp hij))
  exact hli.notMem_span_image hj hmem

theorem exp_weight_times_place_value_bound (A : zeta_function_structure K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (w : InfinitePlace K) (i : Fin n) : Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ archimedean_height A b z := by
  unfold archimedean_height
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove w)
  exact le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
    (Set.finite_range _).bddAbove i

omit [NumberField K] in
theorem det_is_integral_of_entries {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (h : ∀ i j, IsIntegral ℤ
    (M i j)) :
    IsIntegral ℤ M.det := by
  let M' : Matrix (Fin m) (Fin m) (𝓞 K) := fun i j => ⟨M i j, h i j⟩
  have hM : M = (algebraMap (𝓞 K) K).mapMatrix M' := by
    ext i j
    rfl
  rw [hM, ← RingHom.map_det]
  exact RingOfIntegers.isIntegral_coe _

theorem house_det_bound_polynomial_system_degree_bounds {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (E : ℝ) (hE : ∀ i j,
    house (M i j) ≤ E) :
    house M.det ≤ m.factorial * E ^ m := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  have h := Matrix.det_le (abv := NumberField.place φ) (x := E) (A := M) fun i j => by
    rw [NumberField.place_apply]
    exact (norm_embedding_le_house _ φ).trans (hE i j)
  rw [NumberField.place_apply] at h
  simpa [Fintype.card_fin, nsmul_eq_mul] using h

theorem lower_bound_infinite_place_integral_element {δ : K} (hδ : IsIntegral ℤ δ) (h_delta_nonneg : δ ≠ 0) {H : ℝ} (one_le_h : 1 ≤ H)
    (hH : house δ ≤ H) (w : InfinitePlace K) : (H ^ Module.finrank ℚ K)⁻¹ ≤ w δ := by
  classical
  let α : 𝓞 K := ⟨δ, hδ⟩
  have hα : α ≠ 0 := fun h => h_delta_nonneg (congrArg (fun y : 𝓞 K => (y : K)) h)
  have hN : (1 : ℝ) ≤ ∏ w' : InfinitePlace K, w' δ ^ w'.mult := by
    have h1 : (1 : ℝ) ≤ |Algebra.norm ℚ ((α : 𝓞 K) : K)| := by
      rw [← Algebra.coe_norm_int, ← Int.cast_one, ← Int.cast_abs, Rat.cast_intCast, Int.cast_le]
      exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hα)
    rw [InfinitePlace.prod_eq_abs_norm]
    exact_mod_cast h1
  have hle : ∀ w' : InfinitePlace K, w' δ ≤ H := fun w' => by
    rw [← InfinitePlace.norm_embedding_eq]
    exact (norm_embedding_le_house δ _).trans hH
  have h_prod_bound_2 : ∏ w' ∈ Finset.univ.erase w, w' δ ^ w'.mult ≤ H ^ Module.finrank ℚ K := by
    calc ∏ w' ∈ Finset.univ.erase w, w' δ ^ w'.mult
        ≤ ∏ w' ∈ Finset.univ.erase w, H ^ w'.mult :=
          Finset.prod_le_prod₀ (fun w' _ => pow_nonneg (apply_nonneg _ _) _)
            fun w' _ => pow_le_pow_left₀ (apply_nonneg _ _) (hle w') _
      _ = H ^ ∑ w' ∈ Finset.univ.erase w, w'.mult := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ H ^ Module.finrank ℚ K := by
          refine pow_le_pow_right₀ one_le_h ?_
          rw [← InfinitePlace.sum_mult_eq]
          exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)] at hN
  have h_diff_on_ball : 0 < H ^ Module.finrank ℚ K := pow_pos (by linarith) _
  have house_pow_le_pow_house : (H ^ Module.finrank ℚ K)⁻¹ ≤ w δ ^ w.mult := by
    rw [inv_le_iff_one_le_mul₀ h_diff_on_ball]
    calc (1 : ℝ) ≤ _ := hN
      _ ≤ w δ ^ w.mult * H ^ Module.finrank ℚ K :=
          mul_le_mul_of_nonneg_left h_prod_bound_2 (pow_nonneg (apply_nonneg _ _) _)
  rcases le_or_gt 1 (w δ) with h1 | h1
  · exact le_trans (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_h)) h1
  · exact house_pow_le_pow_house.trans (pow_le_of_le_one (apply_nonneg _ _) h1.le (InfinitePlace.mult_ne_zero))

omit [NumberField K] in
theorem transformed_matrix_det_nonzero_polynomial_system_degree_bounds (hCB : determinant_multiplicative_property) (s : ℕ) (M : Matrix (Fin n) (Fin n) K)
    (hM : M.det ≠ 0) : (compound_matrix s M).det ≠ 0 := by
  have h := (hCB K n s M M⁻¹).1
  rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM), (hCB K n s M M⁻¹).2.1] at h
  exact det_ne_zero_of_right_inverse h.symm

omit [NumberField K] in
theorem linear_independent_rows_nonsingular_det {M : Matrix (Fin n) (Fin n) K} (h : LinearIndependent K fun i => M i) :
    M.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero

theorem lower_bound_on_opaque_function_polynomial_system_degree_bounds (h_mult_jacobian : determinant_valuation_bound_polynomial_system_degree_bounds_2) {R : ℕ} {L : Fin R → Fin n → K} {h₁ : ℝ}
    (hL : bounded_integral_vectors L h₁) (hh₁ : 0 ≤ h₁) (T : Finset (FinitePlace K)) (h_infinite_place : InfinitePlace K → Fin n
        → Fin R)
    (main_upper_bound_expression : FinitePlace K → Fin n → Fin R) (h_extra_hypothesis_2 : ∀ w, LinearIndependent K fun i => L (h_infinite_place w i))
    (b : InfinitePlace K → Fin n → ℝ) (β : ℝ) (hb : ∀ w i, b w i ≤ β) (z : Fin n → K)
    (hz : ∀ j, IsIntegral ℤ (z j)) (norm_nonneg_z : z ≠ 0) :
    Real.exp (-β) * (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (Module.finrank ℚ K + 1))⁻¹ ≤
      archimedean_height (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) b z := by
  classical
  set A := zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression
  set m := archimedean_height A b z
  set H : ℝ := (n.factorial : ℝ) * Real.exp (n * h₁)
  have norm_le_one_2 : 1 ≤ Real.exp h₁ := Real.one_le_exp hh₁
  have one_le_h : 1 ≤ H := by
    have : 1 ≤ Real.exp (n * h₁) := Real.one_le_exp (by positivity)
    have hf : (1 : ℝ) ≤ n.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact one_le_mul_of_one_le_of_one_le hf this
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact norm_nonneg_z (funext hc)
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm (K := K) (α := ⟨z j, hz j⟩)
    (fun h => hj (congrArg (fun y : 𝓞 K => (y : K)) h))
  set w := InfinitePlace.mk σ
  have hwz : 1 ≤ w (z j) := by
    rw [InfinitePlace.apply]
    exact hσ
  set M := A.inf w
  have map_row_eq_g : LinearIndependent K fun i => M i := h_extra_hypothesis_2 w
  have det_bound_divisibility : M.det ≠ 0 := linear_independent_rows_nonsingular_det map_row_eq_g
  have h_det_integral : ∀ r c, IsIntegral ℤ (M r c) := fun r c => (hL _ _).1
  have h_bound_30 : ∀ y : K, w y ≤ house y := fun y => by
    rw [← InfinitePlace.norm_embedding_eq]
    exact norm_embedding_le_house y _
  have house_bound_3 : ∀ r c, house (M r c) ≤ Real.exp h₁ := fun r c => (hL _ _).2
  have h_ring_iso : house M.det ≤ H := by
    calc house M.det ≤ _ := house_det_bound_polynomial_system_degree_bounds M _ house_bound_3
      _ = H := by simp only [H, Real.exp_nat_mul]
  have pair_component := lower_bound_infinite_place_integral_element (det_is_integral_of_entries M h_det_integral) det_bound_divisibility one_le_h h_ring_iso w
  have hm0 : 0 ≤ m :=
    le_trans (mul_nonneg (Real.exp_pos _).le (apply_nonneg _ _)) (exp_weight_times_place_value_bound A b z w j)
  have height_bound_bilinear : ∀ r, w ((M *ᵥ z) r) ≤ Real.exp β * m := fun r => by
    have h1 := exp_weight_times_place_value_bound A b z w r
    have h2 : w ((M *ᵥ z) r) ≤ Real.exp (b w r) * m := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
      exact h1
    exact h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hb w r)) hm0)
  have h_basis_ext : M.det * z j = (M.updateCol j (M *ᵥ z)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
      one_mulVec, Pi.smul_apply, smul_eq_mul]
  set C := max (Real.exp h₁) (Real.exp β * m)
  set span_2 : Fin n → ℝ := fun c => if c = j then Real.exp β * m else Real.exp h₁
  have h_quarter_nonneg : ∀ c, 0 ≤ span_2 c := fun c => by
    simp only [span_2]
    split_ifs <;> positivity
  have h_quarter_min_le_c : ∀ c, span_2 c ≤ C := fun c => by
    simp only [span_2]
    split_ifs
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hD := h_mult_jacobian K w.1 n (M.updateCol j (M *ᵥ z)) (fun _ => 1) (fun _ => C) span_2 1 zero_le_one
    (fun _ => zero_le_one) (fun _ => le_trans (h_quarter_nonneg j) (h_quarter_min_le_c j)) h_quarter_nonneg (fun r c => by
      rw [one_mul, one_mul, min_eq_right (h_quarter_min_le_c c), updateCol_apply]
      simp only [span_2]
      split_ifs with hc
      · exact height_bound_bilinear r
      · exact (h_bound_30 _).trans (house_bound_3 r c))
  have H_product_rule : ∏ c, span_2 c ≤ Real.exp β * m * Real.exp h₁ ^ n := by
    rw [Fintype.prod_eq_mul_prod_compl j span_2]
    have : ∏ c ∈ ({j}ᶜ : Finset (Fin n)), span_2 c ≤ Real.exp h₁ ^ n := by
      calc ∏ c ∈ ({j}ᶜ : Finset (Fin n)), span_2 c
          = ∏ c ∈ ({j}ᶜ : Finset (Fin n)), Real.exp h₁ := Finset.prod_congr rfl fun c hc => by
            simp only [span_2, if_neg (Finset.mem_compl.mp hc ∘ Finset.mem_singleton.mpr)]
        _ = Real.exp h₁ ^ ({j}ᶜ : Finset (Fin n)).card := Finset.prod_const _
        _ ≤ Real.exp h₁ ^ n := by
          refine pow_le_pow_right₀ norm_le_one_2 ?_
          simpa using Finset.card_le_univ ({j}ᶜ : Finset (Fin n))
    simp only [span_2, if_pos rfl]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have key : (H ^ Module.finrank ℚ K)⁻¹ ≤ H * Real.exp β * m := by
    calc (H ^ Module.finrank ℚ K)⁻¹ ≤ w M.det := pair_component
      _ ≤ w M.det * w (z j) := le_mul_of_one_le_right (apply_nonneg _ _) hwz
      _ = w.1 (M.updateCol j (M *ᵥ z)).det := by rw [← h_basis_ext, map_mul]; rfl
      _ ≤ (n.factorial : ℝ) * 1 ^ n * (∏ _i : Fin n, (1 : ℝ)) *
            min (∏ _i : Fin n, C) (∏ c, span_2 c) := hD
      _ ≤ (n.factorial : ℝ) * (Real.exp β * m * Real.exp h₁ ^ n) := by
          simp only [one_pow, mul_one, Finset.prod_const_one]
          exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans H_product_rule) (by positivity)
      _ = H * Real.exp β * m := by
          simp only [H, Real.exp_nat_mul]
          ring
  have h_h_pos : 0 < H := by linarith
  calc Real.exp (-β) * (H ^ (Module.finrank ℚ K + 1))⁻¹
      = (H ^ Module.finrank ℚ K)⁻¹ * (Real.exp (-β) * H⁻¹) := by
        rw [pow_succ, mul_inv]
        ring
    _ ≤ (H * Real.exp β * m) * (Real.exp (-β) * H⁻¹) :=
        mul_le_mul_of_nonneg_right key (by positivity)
    _ = m := by
        rw [Real.exp_neg]
        field_simp

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
