import Proofs.bilinear_form_shift_operator

set_option autoImplicit false
noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev int_matrix_to_rat_matrix_bilinear_form_shift_operator : Matrix ι ι ℤ →+* Matrix ι ι ℚ := (Int.castRingHom ℚ).mapMatrix
abbrev rat_matrix_to_real_matrix : Matrix ι ι ℚ →+* Matrix ι ι ℝ := (Rat.castHom ℝ).mapMatrix
theorem int_to_rat_matrix_mul (x y : Matrix ι ι ℤ) : int_matrix_to_rat_bilinear_form_shift_operator (x * y) = int_matrix_to_rat_bilinear_form_shift_operator x * int_matrix_to_rat_bilinear_form_shift_operator y := int_matrix_to_rat_matrix_bilinear_form_shift_operator.map_mul x y
theorem int_to_rat_matrix_add (x y : Matrix ι ι ℤ) : int_matrix_to_rat_bilinear_form_shift_operator (x + y) = int_matrix_to_rat_bilinear_form_shift_operator x + int_matrix_to_rat_bilinear_form_shift_operator y := int_matrix_to_rat_matrix_bilinear_form_shift_operator.map_add x y
theorem int_to_rat_matrix_neg (x : Matrix ι ι ℤ) : int_matrix_to_rat_bilinear_form_shift_operator (-x) = -int_matrix_to_rat_bilinear_form_shift_operator x := int_matrix_to_rat_matrix_bilinear_form_shift_operator.map_neg x
theorem int_to_rat_matrix_one : int_matrix_to_rat_bilinear_form_shift_operator (1 : Matrix ι ι ℤ) = 1 := int_matrix_to_rat_matrix_bilinear_form_shift_operator.map_one
theorem coe_matrix_mul (x y : Matrix ι ι ℚ) : rational_to_real_matrix (x * y) = rational_to_real_matrix x * rational_to_real_matrix y := rat_matrix_to_real_matrix.map_mul x y
omit [Fintype ι] [DecidableEq ι] in
theorem int_to_rat_matrix_smul (n : ℤ) (x : Matrix ι ι ℤ) : int_matrix_to_rat_bilinear_form_shift_operator (n • x) = (n : ℚ) • int_matrix_to_rat_bilinear_form_shift_operator x := by
  ext i j
  simp [int_matrix_to_rat_bilinear_form_shift_operator]
omit [Fintype ι] [DecidableEq ι] in
theorem int_to_rat_matrix_injective {x y : Matrix ι ι ℤ} (h : int_matrix_to_rat_bilinear_form_shift_operator x = int_matrix_to_rat_bilinear_form_shift_operator y) : x = y := map_injective Int.cast_injective h
omit [Fintype ι] [DecidableEq ι] in
theorem rat_to_real_matrix_injective_bilinear_form_shift_operator {x y : Matrix ι ι ℚ} (h : rational_to_real_matrix x = rational_to_real_matrix y) : x = y := map_injective Rat.cast_injective h
omit [DecidableEq ι] in
theorem int_to_rat_matrix_trace (x : Matrix ι ι ℤ) : (int_matrix_to_rat_bilinear_form_shift_operator x).trace = (x.trace : ℤ) := by simp [int_matrix_to_rat_bilinear_form_shift_operator, Matrix.trace]
omit [DecidableEq ι] in
theorem trace_of_rationalization_eq_trace (x : Matrix ι ι ℚ) : (rational_to_real_matrix x).trace = (x.trace : ℚ) := by simp [rational_to_real_matrix, Matrix.trace]
theorem rationalization_mul_compat {R : Type} [CommRing R] (x y : Matrix ι ι R) : mollified_bound x *ᵥ element_family_pullback_morphism y = element_family_pullback_morphism (x * y) := by
  ext ⟨i, j⟩
  simp [mollified_bound, element_family_pullback_morphism, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type, mul_apply]
omit [Fintype ι] [DecidableEq ι] in
theorem conj_rationalization_int_matrix (a : Matrix ι ι ℤ) : evaluate_over_D (element_family_pullback_morphism a) = element_family_pullback_morphism (rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator a)) := by
  ext p
  simp [evaluate_over_D, element_family_pullback_morphism, rational_to_real_matrix, int_matrix_to_rat_bilinear_form_shift_operator]
theorem bilinear_form_trace_identity_bilinear_form_shift_operator (complex_sum_le : symmetric_maps_and_von_mangoldt_structure) (E : Matrix ι ι ℤ) (x y : Matrix ι ι ℚ) :
    sigma_ratio (mollified_bound E) (element_family_pullback_morphism (rational_to_real_matrix x)) (element_family_pullback_morphism (rational_to_real_matrix y)) = ((xᵀ * int_matrix_to_rat_bilinear_form_shift_operator E * y).trace : ℚ) := by
  rw [((complex_sum_le ι E 0 0).1 _ _).1, ← trace_of_rationalization_eq_trace, coe_matrix_mul, coe_matrix_mul]
  rfl
theorem nat_le_pow_of_two_le_bilinear_form_shift_operator {p : ℝ} (hp : 2 ≤ p) (n : ℕ) : n ≤ p ^ n :=
  le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hp n)

theorem matrix_norm_bound_bilinear_form_shift_operator (complex_sum_le : symmetric_maps_and_von_mangoldt_structure) {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {X : ℝ} (hE : Std E) (left_kernel_of_one_minus_eps : ∀ i j, |J i j| ≤ X) :
    squared_norm_vector (mollified_bound E) (mollified_bound J) (evaluate_over_D (element_family_pullback_morphism (2 • (1 : Matrix ι ι ℤ)))) ≤ 4 * Fintype.card ι ^ 2 * X := by
  have e : rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator (2 • (1 : Matrix ι ι ℤ))) = 2 • 1 := by
    change rat_matrix_to_real_matrix (int_matrix_to_rat_matrix_bilinear_form_shift_operator _) = _
    rw [map_nsmul, map_nsmul, map_one, map_one]
  rw [squared_norm_vector, conj_rationalization_int_matrix, rationalization_mul_compat, ((complex_sum_le ι E 0 0).1 _ _).1, e]
  have : (Jᵀ * rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator E)).trace ≤ Fintype.card ι ^ 2 * X := by
    simp only [Matrix.trace, diag_apply, mul_apply, transpose_apply]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ X fun j _ =>
      (le_abs_self _).trans ?_).trans_eq (by simp only [Finset.card_univ, nsmul_eq_mul]; ring)
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (left_kernel_of_one_minus_eps _ _)
    simp only [rational_to_real_matrix, int_matrix_to_rat_bilinear_form_shift_operator, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 j i
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, transpose_smul, trace_smul]
  simp only [nsmul_eq_mul]
  push_cast
  linarith

theorem phi_preserves_sum_condition (P : bounded_integrality_of_pairing) (complex_sum_le : symmetric_maps_and_von_mangoldt_structure) : lie_adjugation_intertwining := by
  intro ι _ _
  obtain ⟨c, P⟩ := P (ι × ι)
  refine ⟨(4 * Fintype.card ι ^ 2 + Fintype.card ι + 1 + 1) * c, ?_⟩
  intro E J θ k _ η X C 𝒪 N' T D hE zero_not_in_domain_I left_kernel_of_one_minus_eps env theta_nonvanishing_bound hN h1 G
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have eta_pos := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, Nat.cast_one.trans_le (one_le_pow₀ (by linarith)), fun _ _ _ _ _ _ => ⟨0, by simp [Matrix.trace]⟩⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨W, hW, h_finset_exists⟩ := env.least
    let φ : Matrix ι ι ℤ →+ (ι × ι → ℤ) := AddMonoidHom.mk' (fun a => element_family_pullback_morphism (2 • a)) fun a b => by
      rw [smul_add]
      rfl
    have T' := (complex_sum_le ι E J θ).2.2.2.1 T
    have ne : element_family_pullback_morphism (2 • (1 : Matrix ι ι ℤ)) ≠ 0 := fun h => by
      have : 2 • (1 : Matrix ι ι ℤ) i i = 0 := congrFun h (i, i)
      simp at this
    obtain ⟨δ, δ0, hδ, H⟩ := P _ _ _ k _ (𝒪.map φ) (2 * N') (element_family_pullback_morphism (2 • 1)) W T' ((complex_sum_le ι E J θ).2.2.2.2.1 k η D) (by omega)
      (fun a => ⟨_, hN (of fun i j => a (i, j)), by rw [mul_smul]; rfl⟩) (by rintro _ ⟨a, -, rfl⟩; exact ⟨element_family_pullback_morphism a, rfl⟩)
      ⟨1, h1, rfl⟩ ne (fun σ hσ N theta_nonvanishing_bound => by
        obtain ⟨u, curry_pair, hu⟩ := G σ hσ N theta_nonvanishing_bound
        refine ⟨_, (complex_sum_le ι E J θ).2.2.2.2.2 N σ u curry_pair, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨_, hu a ha, ((rationalization_mul_compat u (2 • a)).trans (by rw [Matrix.mul_smul]; rfl)).symm⟩) hW
    have du : ∀ w : Matrix ι ι ℚ, (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * int_matrix_to_rat_bilinear_form_shift_operator E * int_matrix_to_rat_bilinear_form_shift_operator a).trace = z) →
        Dual (mollified_bound E) (𝒪.map φ) (element_family_pullback_morphism (rational_to_real_matrix w)) := by
      rintro w h _ ⟨a, ha, rfl⟩
      obtain ⟨z, hz⟩ := h _ (nsmul_mem ha 2)
      exact ⟨z, by rw [show φ a = element_family_pullback_morphism (2 • a) from rfl, conj_rationalization_int_matrix, bilinear_form_trace_identity_bilinear_form_shift_operator complex_sum_le, hz, Rat.cast_intCast]⟩
    refine ⟨δ, δ0, hδ.trans ?_, fun w hw w' hw' h h' => ?_⟩
    · have n0 := (T'.map_aeval_2.pos (evaluate_over_D (element_family_pullback_morphism (2 • (1 : Matrix ι ι ℤ)))) fun h => ne (funext fun p => by
        exact_mod_cast (show ((element_family_pullback_morphism (2 • (1 : Matrix ι ι ℤ)) p : ℤ) : ℝ) = 0 from congrFun h p))).le
      have n1 := matrix_norm_bound_bilinear_form_shift_operator complex_sum_le hE left_kernel_of_one_minus_eps
      have real_combined_power_bound := nat_le_pow_of_two_le_bilinear_form_shift_operator p2 (4 * Fintype.card ι ^ 2 + Fintype.card ι + 1)
      have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      clear P H hδ
      generalize squared_norm_vector (mollified_bound E) (mollified_bound J) _ = s at n0 n1 ⊢
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ c
      rw [pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right real_combined_power_bound (by linarith))
      push_cast
      nlinarith [mul_nonneg c0 d0, mul_nonneg c0 zero_not_in_domain_I, mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) d0,
        mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) eta_pos, sq_nonneg (Fintype.card ι : ℝ)]
    · obtain ⟨z, hz⟩ := H _ ((h_finset_exists _).2 (Submodule.subset_span ⟨w, hw, rfl⟩)) _
        ((h_finset_exists _).2 (Submodule.subset_span ⟨w', hw', rfl⟩)) (du w h) (du w' h')
      rw [bilinear_form_trace_identity_bilinear_form_shift_operator complex_sum_le] at hz
      exact ⟨z, by exact_mod_cast hz⟩

end bilinear_form_shift_operator
