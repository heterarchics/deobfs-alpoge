import Proofs.bilinear_form_shift_operator

set_option autoImplicit false
noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev int_matrix_to_rat_matrix_bilinear_form_shift_operator : Matrix ι ι ℤ →+* Matrix ι ι ℚ := (Int.castRingHom ℚ).mapMatrix
abbrev rat_matrix_to_real_matrix : Matrix ι ι ℚ →+* Matrix ι ι ℝ := (Rat.castHom ℝ).mapMatrix
theorem mul_integral_extension_automorphism_2 (x y : Matrix ι ι ℤ) : map_int_to_rat (x * y) = map_int_to_rat x * map_int_to_rat y := int_matrix_to_rat_matrix_bilinear_form_shift_operator.map_mul x y
theorem map_add_compat (x y : Matrix ι ι ℤ) : map_int_to_rat (x + y) = map_int_to_rat x + map_int_to_rat y := int_matrix_to_rat_matrix_bilinear_form_shift_operator.map_add x y
theorem int_to_rat_matrix_neg (x : Matrix ι ι ℤ) : map_int_to_rat (-x) = -map_int_to_rat x := int_matrix_to_rat_matrix_bilinear_form_shift_operator.map_neg x
theorem norm_one_integral_extension_automorphism : map_int_to_rat (1 : Matrix ι ι ℤ) = 1 := int_matrix_to_rat_matrix_bilinear_form_shift_operator.map_one
theorem rat_det_mul (x y : Matrix ι ι ℚ) : map_to_real_x (x * y) = map_to_real_x x * map_to_real_x y := rat_matrix_to_real_matrix.map_mul x y
omit [Fintype ι] [DecidableEq ι] in
theorem coe_int_smul_compat (n : ℤ) (x : Matrix ι ι ℤ) : map_int_to_rat (n • x) = (n : ℚ) • map_int_to_rat x := by
  ext i j
  simp [map_int_to_rat]
omit [Fintype ι] [DecidableEq ι] in
theorem norm_injective {x y : Matrix ι ι ℤ} (h : map_int_to_rat x = map_int_to_rat y) : x = y := map_injective Int.cast_injective h
omit [Fintype ι] [DecidableEq ι] in
theorem division_uniqueness_mod_q {x y : Matrix ι ι ℚ} (h : map_to_real_x x = map_to_real_x y) : x = y := map_injective Rat.cast_injective h
omit [DecidableEq ι] in
theorem eval_eq_scalar_mul (x : Matrix ι ι ℤ) : (map_int_to_rat x).trace = (x.trace : ℤ) := by simp [map_int_to_rat, Matrix.trace]
omit [DecidableEq ι] in
theorem trace_commutes_with_rational_map (x : Matrix ι ι ℚ) : (map_to_real_x x).trace = (x.trace : ℚ) := by simp [map_to_real_x, Matrix.trace]
theorem kronecker_mul_compat {R : Type} [CommRing R] (x y : Matrix ι ι R) : extract_witness_from_existential_bounded_field_degree_framework x *ᵥ orbit_embedding y = orbit_embedding (x * y) := by
  ext ⟨i, j⟩
  simp [extract_witness_from_existential_bounded_field_degree_framework, orbit_embedding, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type, mul_apply]
omit [Fintype ι] [DecidableEq ι] in
theorem conj_rationalization_int_matrix (a : Matrix ι ι ℤ) : evaluate_over_D (orbit_embedding a) = orbit_embedding (map_to_real_x (map_int_to_rat a)) := by
  ext p
  simp [evaluate_over_D, orbit_embedding, map_to_real_x, map_int_to_rat]
theorem bilinear_form_trace_identity_bilinear_form_shift_operator (complex_sum_bounded_by : symmetric_maps_and_von_mangoldt_structure) (E : Matrix ι ι ℤ) (x y : Matrix ι ι ℚ) :
    alternating_bilinear_form_siegel_parabolic_covering (extract_witness_from_existential_bounded_field_degree_framework E) (orbit_embedding (map_to_real_x x)) (orbit_embedding (map_to_real_x y)) = ((xᵀ * map_int_to_rat E * y).trace : ℚ) := by
  rw [((complex_sum_bounded_by ι E 0 0).1 _ _).1, ← trace_commutes_with_rational_map, rat_det_mul, rat_det_mul]
  rfl
theorem nat_le_pow_of_two_le_bilinear_form_shift_operator {p : ℝ} (hp : 2 ≤ p) (n : ℕ) : n ≤ p ^ n :=
  le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hp n)

theorem matrix_norm_bound_bilinear_form_shift_operator (complex_sum_bounded_by : symmetric_maps_and_von_mangoldt_structure) {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {X : ℝ} (hE : Std E) (left_kernel_of_one_minus_eps : ∀ i j, |J i j| ≤ X) :
    norm_sq_of_bounded_degree (extract_witness_from_existential_bounded_field_degree_framework E) (extract_witness_from_existential_bounded_field_degree_framework J) (evaluate_over_D (orbit_embedding (2 • (1 : Matrix ι ι ℤ)))) ≤ 4 * Fintype.card ι ^ 2 * X := by
  have e : map_to_real_x (map_int_to_rat (2 • (1 : Matrix ι ι ℤ))) = 2 • 1 := by
    change rat_matrix_to_real_matrix (int_matrix_to_rat_matrix_bilinear_form_shift_operator _) = _
    rw [map_nsmul, map_nsmul, map_one, map_one]
  rw [norm_sq_of_bounded_degree, conj_rationalization_int_matrix, kronecker_mul_compat, ((complex_sum_bounded_by ι E 0 0).1 _ _).1, e]
  have : (Jᵀ * map_to_real_x (map_int_to_rat E)).trace ≤ Fintype.card ι ^ 2 * X := by
    simp only [Matrix.trace, diag_apply, mul_apply, transpose_apply]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ X fun j _ =>
      (le_abs_self _).trans ?_).trans_eq (by simp only [Finset.card_univ, nsmul_eq_mul]; ring)
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (left_kernel_of_one_minus_eps _ _)
    simp only [map_to_real_x, map_int_to_rat, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 j i
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, transpose_smul, trace_smul]
  simp only [nsmul_eq_mul]
  push_cast
  linarith

theorem g_inverse_lipschitz (P : bounded_integrality_of_pairing) (complex_sum_bounded_by : symmetric_maps_and_von_mangoldt_structure) : lie_adjugation_intertwining := by
  intro ι _ _
  obtain ⟨c, P⟩ := P (ι × ι)
  refine ⟨(4 * Fintype.card ι ^ 2 + Fintype.card ι + 1 + 1) * c, ?_⟩
  intro E J θ k _ η X C 𝒪 N' T D hE schwarz_form_and_metric_smoothness left_kernel_of_one_minus_eps env triangular_action_conditions hN h1 G
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have eta_pos := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, Nat.cast_one.trans_le (one_le_pow₀ (by linarith)), fun _ _ _ _ _ _ => ⟨0, by simp [Matrix.trace]⟩⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨W, hW, h_finset_exists⟩ := env.least
    let φ : Matrix ι ι ℤ →+ (ι × ι → ℤ) := AddMonoidHom.mk' (fun a => orbit_embedding (2 • a)) fun a b => by
      rw [smul_add]
      rfl
    have T' := (complex_sum_bounded_by ι E J θ).2.2.2.1 T
    have ne : orbit_embedding (2 • (1 : Matrix ι ι ℤ)) ≠ 0 := fun h => by
      have : 2 • (1 : Matrix ι ι ℤ) i i = 0 := congrFun h (i, i)
      simp at this
    obtain ⟨δ, δ0, hδ, H⟩ := P _ _ _ k _ (𝒪.map φ) (2 * N') (orbit_embedding (2 • 1)) W T' ((complex_sum_bounded_by ι E J θ).2.2.2.2.1 k η D) (by omega)
      (fun a => ⟨_, hN (of fun i j => a (i, j)), by rw [mul_smul]; rfl⟩) (by rintro _ ⟨a, -, rfl⟩; exact ⟨orbit_embedding a, rfl⟩)
      ⟨1, h1, rfl⟩ ne (fun σ hσ N triangular_action_conditions => by
        obtain ⟨u, wronskian_growth_bound, hu⟩ := G σ hσ N triangular_action_conditions
        refine ⟨_, (complex_sum_bounded_by ι E J θ).2.2.2.2.2 N σ u wronskian_growth_bound, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨_, hu a ha, ((kronecker_mul_compat u (2 • a)).trans (by rw [Matrix.mul_smul]; rfl)).symm⟩) hW
    have du : ∀ w : Matrix ι ι ℚ, (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * map_int_to_rat E * map_int_to_rat a).trace = z) →
        Dual (extract_witness_from_existential_bounded_field_degree_framework E) (𝒪.map φ) (orbit_embedding (map_to_real_x w)) := by
      rintro w h _ ⟨a, ha, rfl⟩
      obtain ⟨z, hz⟩ := h _ (nsmul_mem ha 2)
      exact ⟨z, by rw [show φ a = orbit_embedding (2 • a) from rfl, conj_rationalization_int_matrix, bilinear_form_trace_identity_bilinear_form_shift_operator complex_sum_bounded_by, hz, Rat.cast_intCast]⟩
    refine ⟨δ, δ0, hδ.trans ?_, fun w hw w' hw' h h' => ?_⟩
    · have n0 := (T'.to_mvpolynomial.pos (evaluate_over_D (orbit_embedding (2 • (1 : Matrix ι ι ℤ)))) fun h => ne (funext fun p => by
        exact_mod_cast (show ((orbit_embedding (2 • (1 : Matrix ι ι ℤ)) p : ℤ) : ℝ) = 0 from congrFun h p))).le
      have n1 := matrix_norm_bound_bilinear_form_shift_operator complex_sum_bounded_by hE left_kernel_of_one_minus_eps
      have shift_two := nat_le_pow_of_two_le_bilinear_form_shift_operator p2 (4 * Fintype.card ι ^ 2 + Fintype.card ι + 1)
      have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      clear P H hδ
      generalize norm_sq_of_bounded_degree (extract_witness_from_existential_bounded_field_degree_framework E) (extract_witness_from_existential_bounded_field_degree_framework J) _ = s at n0 n1 ⊢
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ c
      rw [pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right shift_two (by linarith))
      push_cast
      nlinarith [mul_nonneg c0 d0, mul_nonneg c0 schwarz_form_and_metric_smoothness, mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) d0,
        mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) eta_pos, sq_nonneg (Fintype.card ι : ℝ)]
    · obtain ⟨z, hz⟩ := H _ ((h_finset_exists _).2 (Submodule.subset_span ⟨w, hw, rfl⟩)) _
        ((h_finset_exists _).2 (Submodule.subset_span ⟨w', hw', rfl⟩)) (du w h) (du w' h')
      rw [bilinear_form_trace_identity_bilinear_form_shift_operator complex_sum_bounded_by] at hz
      exact ⟨z, by exact_mod_cast hz⟩

end bilinear_form_shift_operator
