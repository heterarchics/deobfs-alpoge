import Proofs.vandermonde_matrix_algebra
import Proofs.bounded_integer_lifts
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds
open theta_series_lie_algebra.lie_algebra_height_and_submodule (extract_witness_from_existential_bounded_field_degree_framework Ext)
open theta_series_lie_algebra.pade_approximation_main (bounded_rational_matrix_lie_algebra_height_and_submodule conditional_vector_map matrix_linear_equiv_pi bound_composed int_to_complex_vec bezout_coprime_data derivation_frame_existence)
variable {g r : ℕ}

section submatrix_2
variable {k m n : Type} {X Y : ℕ} {α β : Matrix m n ℚ}
theorem iff_exists_scaled : theta_function_properties_trace_identities_and_valuation_bounds X α ↔ ∃ D : ℕ, 0 < D ∧ D ≤ X ∧ bounded_rational_matrix_lie_algebra_height_and_submodule X ((D : ℚ) • α) :=
  ⟨fun ⟨D, A, a, b, c, d⟩ => ⟨D, a, b, A, c, d⟩, fun ⟨D, a, b, A, c, d⟩ => ⟨D, A, a, b, c, d⟩⟩
theorem theta_function_properties_trace_identities_and_valuation_bounds.mono (h : theta_function_properties_trace_identities_and_valuation_bounds X α) (hX : X ≤ Y) : theta_function_properties_trace_identities_and_valuation_bounds Y α :=
  let ⟨D, a, b, c⟩ := iff_exists_scaled.1 h; iff_exists_scaled.2 ⟨D, a, b.trans hX, c.mono hX⟩
theorem theta_function_properties_trace_identities_and_valuation_bounds.to_nat_primrec (h : theta_function_properties_trace_identities_and_valuation_bounds X α) : 0 < X := let ⟨_, a, b, _⟩ := iff_exists_scaled.1 h; a.trans_le b
theorem implies_structure_compatibility_and_submodule_decomposition (h : bounded_rational_matrix_lie_algebra_height_and_submodule X α) (hX : 0 < X) : theta_function_properties_trace_identities_and_valuation_bounds X α := iff_exists_scaled.2 ⟨1, one_pos, hX, by simpa using h⟩
def F (c X : ℕ) : ℕ := (c + 2) * (X * X)
theorem poly_compose_f (c : ℕ) {f : ℕ → ℕ} (h : pade_approximation_main.Poly f) : pade_approximation_main.Poly fun N => F c (f N) := (pade_approximation_main.Poly.const _).mul (h.mul h)
theorem eval_le_constant_bound (c X : ℕ) : X ≤ F c X := (Nat.le_mul_self X).trans (Nat.le_mul_of_pos_left _ (by omega))
theorem theta_function_properties_trace_identities_and_valuation_bounds.up (c : ℕ) (h : theta_function_properties_trace_identities_and_valuation_bounds X α) : theta_function_properties_trace_identities_and_valuation_bounds (F c X) α := h.mono (eval_le_constant_bound c X)
theorem theta_function_properties_trace_identities_and_valuation_bounds.mul [Fintype m] {c : ℕ} (hc : Fintype.card m ≤ c + 2) {α : Matrix k m ℚ} (h : theta_function_properties_trace_identities_and_valuation_bounds X α) (h' : theta_function_properties_trace_identities_and_valuation_bounds X β) :
    theta_function_properties_trace_identities_and_valuation_bounds (F c X) (α * β) := by
  obtain ⟨D, a, b, e⟩ := iff_exists_scaled.1 h
  obtain ⟨D', a', b', e'⟩ := iff_exists_scaled.1 h'
  refine iff_exists_scaled.2 ⟨D * D', Nat.mul_pos a a', (Nat.mul_le_mul b b').trans (Nat.le_mul_of_pos_left _ (by omega)), ?_⟩
  have := (e.mul e').mono (Nat.mul_le_mul_right _ hc)
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Nat.cast_mul] at this
theorem theta_function_properties_trace_identities_and_valuation_bounds.neg_2 (h : theta_function_properties_trace_identities_and_valuation_bounds X α) : theta_function_properties_trace_identities_and_valuation_bounds X (-α) := let ⟨D, a, b, c⟩ := iff_exists_scaled.1 h; iff_exists_scaled.2 ⟨D, a, b, smul_neg (D : ℚ) α ▸ c.neg_2⟩
theorem theta_function_properties_trace_identities_and_valuation_bounds.transpose_2 (h : theta_function_properties_trace_identities_and_valuation_bounds X α) : theta_function_properties_trace_identities_and_valuation_bounds X αᵀ := let ⟨D, a, b, c⟩ := iff_exists_scaled.1 h; iff_exists_scaled.2 ⟨D, a, b, c.transpose_2⟩
theorem theta_function_properties_trace_identities_and_valuation_bounds.add (c : ℕ) (h : theta_function_properties_trace_identities_and_valuation_bounds X α) (h' : theta_function_properties_trace_identities_and_valuation_bounds X β) : theta_function_properties_trace_identities_and_valuation_bounds (F c X) (α + β) := by
  obtain ⟨D, a, b, e⟩ := iff_exists_scaled.1 h
  obtain ⟨D', a', b', e'⟩ := iff_exists_scaled.1 h'
  refine iff_exists_scaled.2 ⟨D * D', Nat.mul_pos a a', (Nat.mul_le_mul b b').trans (Nat.le_mul_of_pos_left _ (by omega)), ?_⟩
  have := ((e.smul D').add (e'.smul D)).mono (Y := F c X) ((Nat.add_le_add (Nat.mul_le_mul_right _ b')
    (Nat.mul_le_mul_right _ b)).trans (by rw [← two_mul]; exact Nat.mul_le_mul_right _ (by omega)))
  rwa [smul_smul, smul_smul, mul_comm (D' : ℚ), ← smul_add, ← Nat.cast_mul] at this
theorem theta_function_properties_trace_identities_and_valuation_bounds.sub_2 (c : ℕ) (h : theta_function_properties_trace_identities_and_valuation_bounds X α) (h' : theta_function_properties_trace_identities_and_valuation_bounds X β) : theta_function_properties_trace_identities_and_valuation_bounds (F c X) (α - β) := sub_eq_add_neg α β ▸ h.add c h'.neg_2
end submatrix_2

theorem embedding_isometry {g₀ : ℕ} (f : Fin g₀ → Fin g) : bounded_rational_matrix_lie_algebra_height_and_submodule 1 (core_morphism_map ℚ f) := pade_approximation_main.bounded_integer_lift_one.sub' _ _
def double_poly_map (a b c d : ℚ) : matrix_over 1 ℚ := fromBlocks (of fun _ _ => a) (of fun _ _ => b) (of fun _ _ => c) (of fun _ _ => d)
theorem J_one_eq_block : J (Fin 1) ℚ = double_poly_map 0 (-1) 1 0 := by ext (x | x) (y | y) <;> simp [double_poly_map, J, Subsingleton.elim x y]
theorem one_eq_block : (1 : matrix_over 1 ℚ) = double_poly_map 1 0 0 1 := by
  ext (x | x) (y | y) <;> obtain rfl := Subsingleton.elim x y <;> simp [double_poly_map]
theorem block_matrix_mul_structure_compatibility_and_submodule_decomposition (a b c d a' b' c' d' : ℚ) : double_poly_map a b c d * double_poly_map a' b' c' d' =
    double_poly_map (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext (x | x) (y | y) <;> simp [double_poly_map, Matrix.mul_apply]
theorem block_matrix_transpose_structure_compatibility_and_submodule_decomposition (a b c d : ℚ) : (double_poly_map a b c d)ᵀ = double_poly_map a c b d := by ext (x | x) (y | y) <;> rfl
theorem block_matrix_smul (t a b c d : ℚ) : t • double_poly_map a b c d = double_poly_map (t * a) (t * b) (t * c) (t * d) := by ext (x | x) (y | y) <;> rfl
theorem block_matrix_sub (a b c d a' b' c' d' : ℚ) : double_poly_map a b c d - double_poly_map a' b' c' d' = double_poly_map (a - a') (b - b') (c - c') (d - d') := by
  ext (x | x) (y | y) <;> rfl
theorem bounded_rational_linear_combination {X D : ℕ} (h : 0 < D) (h' : D ≤ X) {a b c d : ℚ}
    (H : ∀ x ∈ [a, b, c, d], ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = D * x) : theta_function_properties_trace_identities_and_valuation_bounds X (double_poly_map a b c d) :=
  iff_exists_scaled.2 ⟨D, h, h', pade_approximation_main.bounded_integer_lift_iff_entrywise.2 (by rintro (i | i) (j | j) <;> exact H _ (by simp [double_poly_map]))⟩

theorem idempotent_matrix_factorization_structure_compatibility_and_submodule_decomposition {η : matrix_over g ℚ} (h1 : η * η = η) (h2 : ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η) (i : Fin g)
    (ha : η (.inl i) (.inl i) ≠ 0) {X : ℕ} (hX : theta_function_properties_trace_identities_and_valuation_bounds X η) : ∃ β β' : matrix_over g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
      β' * β = 1 ∧ theta_function_properties_trace_identities_and_valuation_bounds ((F (g + g))^[6] X) β ∧ theta_function_properties_trace_identities_and_valuation_bounds ((F (g + g))^[6] X) β' ∧
      β * η * β' * core_morphism_map ℚ (fun _ : Fin 1 => i) = core_morphism_map ℚ (fun _ : Fin 1 => i) ∧
      ∀ (j : Fin g) (t : ℚ), j ≠ i → η * core_morphism_map ℚ (fun _ : Fin 1 => j) = t • core_morphism_map ℚ (fun _ : Fin 1 => j) →
        β' * core_morphism_map ℚ (fun _ : Fin 1 => j) = core_morphism_map ℚ fun _ : Fin 1 => j := by
  have i_two_ge_one := vandermonde_transpose_mul_self_eq_one (R := ℚ) (f := fun _ : Fin 1 => i) (Function.injective_of_subsingleton _)
  have inv_gamma_mul_eq_one := vandermonde_commutes_with_J (R := ℚ) (fun _ : Fin 1 => i)
  have iterate_three_eq_compose := vandermonde_transpose_commutes_with_J (R := ℚ) (fun _ : Fin 1 => i)
  have iterate_four_eq_compose := fun (j : Fin g) (h : j ≠ i) => vandermonde_transpose_mul_disjoint_eq_zero (R := ℚ) (f := fun _ : Fin 1 => i) (h := fun _ : Fin 1 => j)
    fun _ _ => h.symm
  have choice_cubic_bound : (core_morphism_map ℚ fun _ : Fin 1 => i)ᵀ * (η * core_morphism_map ℚ fun _ : Fin 1 => i) = η (.inl i) (.inl i) • 1 := by
    rw [vandermonde_mul_submatrix, transpose_vandermonde_submatrix]
    have a1 := congrFun₂ h2 (.inl i) (.inl i)
    have a2 := congrFun₂ h2 (.inr i) (.inr i)
    have a3 := congrFun₂ h2 (.inl i) (.inr i)
    simp [Matrix.mul_apply, J, Matrix.one_apply] at a1 a2 a3
    ext (x | x) (y | y) <;> simp [Subsingleton.elim x y] <;> linarith
  have s0 := implies_structure_compatibility_and_submodule_decomposition ((embedding_isometry fun _ : Fin 1 => i).mono hX.to_nat_primrec) hX.to_nat_primrec
  have s1 := implies_structure_compatibility_and_submodule_decomposition ((pade_approximation_main.bounded_integer_lift_one (n := fin_g_coproduct g)).mono hX.to_nat_primrec) hX.to_nat_primrec
  obtain ⟨D, d1, d2, d3⟩ := iff_exists_scaled.1 hX
  obtain ⟨z, integer_matrix_one, total_scale⟩ := pade_approximation_main.bounded_integer_lift_iff_entrywise.1 d3 (.inl i) (.inl i)
  rw [Matrix.smul_apply, smul_eq_mul] at total_scale
  generalize η (.inl i) (.inl i) = a at ha choice_cubic_bound total_scale
  generalize (core_morphism_map ℚ fun _ : Fin 1 => i) = ι at *
  have z0 : z ≠ 0 := fun e => mul_ne_zero (Nat.cast_ne_zero.2 d1.ne') ha (by rw [← total_scale, e, Int.cast_zero])
  have power_p_minus_one_in_closure : ((z.sign * D : ℤ) : ℚ) = z.natAbs * a⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ ha, Int.cast_mul, Int.cast_natCast, mul_assoc, ← total_scale, Nat.cast_natAbs]
    exact_mod_cast Int.sign_mul_self_eq_abs z
  have four_vector_interleave : |z.sign * D| ≤ X := by rw [abs_mul, Int.abs_sign_of_ne_zero z0]; simpa using d2
  have hm : ∀ x ∈ [0, 1, -1, a⁻¹, -a⁻¹], ∃ y : ℤ, |y| ≤ X ∧ (y : ℚ) = z.natAbs * x := by
    simp only [List.forall_mem_cons]
    exact ⟨⟨0, by simp, by simp⟩, ⟨|z|, by simpa using integer_matrix_one, by simp⟩, ⟨-|z|, by simpa using integer_matrix_one, by simp⟩, ⟨_, four_vector_interleave, power_p_minus_one_in_closure⟩,
      ⟨-_, (abs_neg _).trans_le four_vector_interleave, by rw [Int.cast_neg, power_p_minus_one_in_closure, mul_neg]⟩, by simp⟩
  have hn : ∀ x ∈ [0, 1, -1, a, -a], ∃ y : ℤ, |y| ≤ X ∧ (y : ℚ) = D * x := by
    simp only [List.forall_mem_cons]
    exact ⟨⟨0, by simp, by simp⟩, ⟨D, by simpa using d2, by simp⟩, ⟨-D, by simpa using d2, by simp⟩, ⟨_, integer_matrix_one, total_scale⟩,
      ⟨-_, (abs_neg _).trans_le integer_matrix_one, by rw [Int.cast_neg, total_scale, mul_neg]⟩, by simp⟩
  have convexity_bound : z.natAbs ≤ X := by rw [Int.abs_eq_natAbs] at integer_matrix_one; exact_mod_cast integer_matrix_one
  obtain ⟨m, m', n, n', submatrix_2, subspace_rank_closure, snoc_extend, h_cost_structure_2, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2⟩ : ∃ m m' n n' : matrix_over 1 ℚ, theta_function_properties_trace_identities_and_valuation_bounds X m ∧ theta_function_properties_trace_identities_and_valuation_bounds X m' ∧ theta_function_properties_trace_identities_and_valuation_bounds X n ∧ theta_function_properties_trace_identities_and_valuation_bounds X n' ∧
      mᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * m' ∧ m'ᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * m ∧ a • m = n ∧ a • m' = n' ∧ m' * n = 1 ∧
      (1 - n') * (1 - n) = 1 := by
    refine ⟨double_poly_map 0 (-a⁻¹) 1 1, double_poly_map 1 a⁻¹ (-1) 0, double_poly_map 0 (-1) a a, double_poly_map a 1 (-a) 0,
      bounded_rational_linear_combination (Int.natAbs_pos.2 z0) convexity_bound fun x hx => hm x (by grind), bounded_rational_linear_combination (Int.natAbs_pos.2 z0) convexity_bound fun x hx => hm x (by grind),
      bounded_rational_linear_combination d1 d2 fun x hx => hn x (by grind), bounded_rational_linear_combination d1 d2 fun x hx => hn x (by grind), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [J_one_eq_block, one_eq_block, block_matrix_mul_structure_compatibility_and_submodule_decomposition, block_matrix_transpose_structure_compatibility_and_submodule_decomposition, block_matrix_smul, block_matrix_sub] <;> congr 1 <;> simp [ha]
  have s2 := implies_structure_compatibility_and_submodule_decomposition ((pade_approximation_main.bounded_integer_lift_one (n := fin_g_coproduct 1)).mono hX.to_nat_primrec) hX.to_nat_primrec
  have c1 : Fintype.card (fin_g_coproduct g) ≤ g + g + 2 := by simp
  have c2 : Fintype.card (fin_g_coproduct 1) ≤ g + g + 2 := by simp
  have h3 : ∀ M : Matrix (fin_g_coproduct g) (fin_g_coproduct 1) ℚ, η * (η * M) = η * M := fun M => by rw [← Matrix.mul_assoc, h1]
  obtain ⟨w, hw⟩ : ∃ w, w = η * ι * m - ι := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = m' * (ιᵀ * η) - ιᵀ := ⟨_, rfl⟩
  have swap_flag : theta_function_properties_trace_identities_and_valuation_bounds _ w := hw ▸ ((hX.mul c1 s0).mul c2 (submatrix_2.up _)).sub_2 (g + g) ((s0.up _).up _)
  have h_log_house_bound_2 : theta_function_properties_trace_identities_and_valuation_bounds _ w' := hw' ▸ ((subspace_rank_closure.up _).mul c2 (s0.transpose_2.mul c1 hX)).sub_2 (g + g) ((s0.transpose_2.up _).up _)
  have block_extract_lower_right : ∀ n : matrix_over 1 ℚ, theta_function_properties_trace_identities_and_valuation_bounds X n → theta_function_properties_trace_identities_and_valuation_bounds ((F (g + g))^[6] X) (1 - w * ((1 - n) * w')) := fun n h =>
    (((((s1.up _).up _).up _).up _).up _).sub_2 _ ((swap_flag.up _).mul c2 ((((s2.sub_2 _ h).up _).up _).mul c2 h_log_house_bound_2))
  have a1 : wᵀ * J (Fin g) ℚ = J (Fin 1) ℚ * w' := by
    rw [hw, hw', transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, h2,
      ← Matrix.mul_assoc ιᵀ, iterate_three_eq_compose, Matrix.mul_assoc, ← Matrix.mul_assoc mᵀ, e1, Matrix.mul_sub, Matrix.mul_assoc]
  have a2 : w'ᵀ * J (Fin 1) ℚ = J (Fin g) ℚ * w := by
    rw [hw, hw', transpose_sub, transpose_mul, transpose_mul, transpose_transpose, Matrix.sub_mul, Matrix.mul_assoc, e2,
      Matrix.mul_assoc, ← Matrix.mul_assoc ι, ← inv_gamma_mul_eq_one, Matrix.mul_assoc, ← Matrix.mul_assoc ηᵀ, h2, Matrix.mul_sub,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have a3 : (1 - n')ᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * (1 - n) := by
    rw [← g_inverse_lipschitz, ← eventually_property_c_at_top, transpose_sub, transpose_smul, sub_mul, smul_mul_assoc, e2, mul_sub, mul_smul_comm]; simp
  have a_le_t_minus_invR_times_J_with_Q : w' * (η * ι * m) = 1 - n := by
    rw [hw', ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc m', Matrix.mul_assoc ιᵀ, h3, choice_cubic_bound, sub_mul, mul_assoc,
      smul_one_mul, g_inverse_lipschitz, bounded_height_and_index_main_implication]
  have ackermann_bound_by_A : w' * ι = n' - 1 := by
    rw [hw', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, choice_cubic_bound, i_two_ge_one, mul_smul_comm, mul_one, eventually_property_c_at_top]
  have iterate_ack_four_le_ack_six : w' * w = (1 - n) + (1 - n') := by rw [hw, Matrix.mul_sub, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A]; abel
  have h_weight_2 := mul_eq_one_comm.1 nonzero_weight_existence_main_implication_chains_2
  have uniform_quadratic_bound := block_extract_lower_right _ h_cost_structure_2
  have h_quadratic_bound_2 := block_extract_lower_right _ snoc_extend
  generalize 1 - n = c' at *
  generalize 1 - n' = c at *
  have bound_iterated : (1 - w * (c' * w')) * (1 - w * (c * w')) = 1 := by
    have : w * (c' * w') * (w * (c * w')) = w * ((c' * ((w' * w) * c)) * w') := by simp only [Matrix.mul_assoc]
    rw [sub_mul, mul_sub, mul_sub, this, iterate_ack_four_le_ack_six, add_mul, h_weight_2, mul_add, ← mul_assoc, h_weight_2, Matrix.add_mul, Matrix.mul_add]
    simp
  have k_leq_R_bound : (1 - w * (c * w')) * (η * ι * m) = ι := by
    rw [Matrix.sub_mul, Matrix.mul_assoc w, Matrix.mul_assoc c, a_le_t_minus_invR_times_J_with_Q, nonzero_weight_existence_main_implication_chains_2, hw]; simp
  refine ⟨1 - w * (c * w'), 1 - w * (c' * w'), ?_, bound_iterated, ?_, ?_, ?_, fun j t hj h => ?_⟩
  · rw [transpose_sub, transpose_mul, transpose_mul, sub_mul, Matrix.mul_assoc, a1, Matrix.mul_assoc, ← Matrix.mul_assoc cᵀ, a3,
      Matrix.mul_assoc, ← Matrix.mul_assoc w'ᵀ, a2, mul_sub, Matrix.mul_assoc]
    simp
  · exact uniform_quadratic_bound
  · exact h_quadratic_bound_2
  · have : (1 - w * (c' * w')) * ι = η * ι * m := by
      conv_lhs => rw [← k_leq_R_bound, ← Matrix.mul_assoc, bound_iterated, Matrix.one_mul]
    rw [Matrix.mul_assoc, this, Matrix.mul_assoc, Matrix.mul_assoc η ι, h3, ← Matrix.mul_assoc η ι, k_leq_R_bound]
  · rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hw', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, h,
      Matrix.mul_smul, iterate_four_eq_compose j hj]
    simp

theorem holds_structure_compatibility_and_submodule_decomposition : step_2_commutator_property := fun g => by
  have c1 : Fintype.card (fin_g_coproduct g) ≤ g + g + 2 := by simp
  have H : ∀ S : Finset (Fin g), ∃ f, pade_approximation_main.Poly f ∧ ∀ (X : ℕ) (ε : matrix_over g ℚ), theta_function_properties_trace_identities_and_valuation_bounds X ε → ε * ε = ε →
      εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → ∃ α ∈ symplecticGroup (Fin g) ℚ, ∃ η, theta_function_properties_trace_identities_and_valuation_bounds (f X) α ∧ theta_function_properties_trace_identities_and_valuation_bounds (f X) η ∧ η * η = η ∧
        ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η ∧ α * ε = η * α ∧ ∀ j ∈ S, ∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          η * core_morphism_map ℚ (fun _ : Fin 1 => j) = t • core_morphism_map ℚ fun _ : Fin 1 => j := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨_, pade_approximation_main.Poly.identity_is_polynomial_growth, fun X ε a b c => ⟨1, one_mem _, ε, implies_structure_compatibility_and_submodule_decomposition (pade_approximation_main.bounded_integer_lift_one.mono a.to_nat_primrec) a.to_nat_primrec, a, b, c, by simp,
        by simp⟩⟩
    | insert i S hi ih =>
      obtain ⟨f, hf, ih⟩ := ih
      refine ⟨fun X => (F (g + g))^[9] (f X), by iterate 9 refine poly_compose_f _ ?_
                                                 exact hf, fun X ε a b c => ?_⟩
      obtain ⟨α, h1, η, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := ih X ε a b c
      obtain ⟨β, β', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, ⟨t, kappa_injective, K_difference_in_span⟩, bounded_isotropic_set_cardinality⟩ : ∃ β β' : matrix_over g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
          β' * β = 1 ∧ theta_function_properties_trace_identities_and_valuation_bounds ((F (g + g))^[7] (f X)) β ∧ theta_function_properties_trace_identities_and_valuation_bounds ((F (g + g))^[7] (f X)) β' ∧ (∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          β * η * β' * core_morphism_map ℚ (fun _ : Fin 1 => i) = t • core_morphism_map ℚ (fun _ : Fin 1 => i)) ∧ ∀ j ∈ S,
            β' * core_morphism_map ℚ (fun _ : Fin 1 => j) = core_morphism_map ℚ fun _ : Fin 1 => j := by
        by_cases h0 : η (.inl i) (.inl i) = 0
        · obtain ⟨β, β', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span, bounded_isotropic_set_cardinality⟩ := idempotent_matrix_factorization_structure_compatibility_and_submodule_decomposition (η := 1 - η) (by rw [sub_mul, mul_sub, mul_sub, h4]; simp)
            (by rw [transpose_sub, sub_mul, mul_sub, h5]; simp) i (by simp [h0])
            ((implies_structure_compatibility_and_submodule_decomposition (pade_approximation_main.bounded_integer_lift_one.mono h3.to_nat_primrec) h3.to_nat_primrec).sub_2 (g + g) h3)
          refine ⟨β, β', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, ⟨0, .inl rfl, ?_⟩, fun j hj => ?_⟩
          · rw [mul_sub, sub_mul, mul_one, mul_eq_one_comm.1 matrix_left_inverse, Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at K_difference_in_span
            rw [K_difference_in_span, zero_smul]
          · obtain ⟨t, -, ht⟩ := h7 j hj
            exact bounded_isotropic_set_cardinality j (1 - t) (fun e => hi (e ▸ hj)) (by rw [Matrix.sub_mul, ht, sub_smul]; simp)
        · obtain ⟨β, β', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span, bounded_isotropic_set_cardinality⟩ := idempotent_matrix_factorization_structure_compatibility_and_submodule_decomposition h4 h5 i h0 (h3.up (g + g))
          exact ⟨β, β', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, ⟨1, .inr rfl, by rw [K_difference_in_span, one_smul]⟩, fun j hj =>
            let ⟨t, _, ht⟩ := h7 j hj; bounded_isotropic_set_cardinality j t (fun e => hi (e ▸ hj)) ht⟩
      have cost_preserved : ∀ A : matrix_over g ℚ, theta_function_properties_trace_identities_and_valuation_bounds (f X) A → theta_function_properties_trace_identities_and_valuation_bounds ((F (g + g))^[7] (f X)) A := fun A h =>
        ((((((h.up _).up _).up _).up _).up _).up _).up _
      have ackermann_7_realization : β'ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β := by
        have := congrArg transpose matrix_right_inverse
        rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_inj] at this
        exact this.symm
      have ackermann_8_realization : ∀ M : matrix_over g ℚ, β' * (β * M) = M := fun M => by rw [← mul_assoc, matrix_left_inverse, one_mul]
      refine ⟨β * α, mul_mem (SymplecticGroup.mem_iff'.2 (by rw [matrix_right_inverse, mul_assoc, matrix_left_inverse, mul_one])) h1, β * η * β',
        (unit_shift_lemma.mul c1 (cost_preserved _ h2)).up _, (unit_shift_lemma.mul c1 (cost_preserved _ h3)).mul c1 (pair_four_eq_neg_2.up _), ?_, ?_, ?_, fun j hj => ?_⟩
      · simp only [mul_assoc, ackermann_8_realization]; rw [← mul_assoc η η, h4]
      · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, matrix_right_inverse, ← mul_assoc ηᵀ, h5, mul_assoc, ← mul_assoc β'ᵀ, ackermann_7_realization]
        simp only [mul_assoc]
      · simp only [mul_assoc, ackermann_8_realization, reduction_coordinate_height_dichotomy]
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact ⟨t, kappa_injective, K_difference_in_span⟩
        · obtain ⟨t, a, ht⟩ := h7 j hj
          refine ⟨t, a, ?_⟩
          rw [Matrix.mul_assoc, bounded_isotropic_set_cardinality j hj, Matrix.mul_assoc, ht, Matrix.mul_smul]
          conv_lhs => rw [← bounded_isotropic_set_cardinality j hj, ← Matrix.mul_assoc, mul_eq_one_comm.1 matrix_left_inverse, Matrix.one_mul]
  obtain ⟨f, hf, H⟩ := H Finset.univ
  obtain ⟨c, hc⟩ := poly_compose_f (g + g) hf
  refine ⟨c, fun X ε a b d => ?_⟩
  obtain ⟨α, h1, η, h2, -, -, -, reduction_coordinate_height_dichotomy, h7⟩ := H X ε a b d
  choose t t1 t2 using fun j => h7 j (Finset.mem_univ j)
  have e : η = diagonal fun x => t (Sum.elim id id x) := by
    ext x (y | y)
    · have := congrFun₂ ((vandermonde_mul_submatrix _ η).symm.trans (t2 y)) x (.inl 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [core_morphism_map, Matrix.one_apply, h] using this
    · have := congrFun₂ ((vandermonde_mul_submatrix _ η).symm.trans (t2 y)) x (.inr 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [core_morphism_map, Matrix.one_apply, h] using this
  refine ⟨_, (Finset.card_filter_le Finset.univ fun i => (t ∘ Tuple.sort t) i ≤ 0).trans (by simp),
    (core_morphism_map ℚ (Tuple.sort t))ᵀ * α, mul_mem (SymplecticGroup.mem_iff.2 ?_) h1,
    ((implies_structure_compatibility_and_submodule_decomposition ((embedding_isometry _).mono h2.to_nat_primrec) h2.to_nat_primrec).transpose_2.mul c1 h2).mono (hc X), ?_⟩
  · rw [vandermonde_transpose_commutes_with_J, transpose_transpose, mul_assoc, vandermonde_transpose_mul_self_eq_one (Tuple.sort t).injective, mul_one]
  · have := congrArg transpose (vandermonde_commutes_with_diagonal (fun x => t (Sum.elim id id x)) (Tuple.sort t))
    rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose] at this
    rw [mul_assoc, reduction_coordinate_height_dichotomy, e, ← mul_assoc, this, mul_assoc]
    congr 2
    have k : ∀ i : Fin g, t (Tuple.sort t i) =
        if (Finset.univ.filter fun i => (t ∘ Tuple.sort t) i ≤ 0).card ≤ (i : ℕ) then 1 else 0 := fun i => by
      have q := Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := 0) (Tuple.monotone_sort t)
      split_ifs with h
      · exact (t1 _).resolve_left fun e => h.not_gt (q.2 e.le)
      · exact (t1 _).resolve_right fun e => absurd (e.symm.trans_le (q.1 (not_le.1 h))) (by norm_num)
    funext x
    rcases x with x | x <;> exact k x

end theta_series_lie_algebra.derivation_eval_structure
