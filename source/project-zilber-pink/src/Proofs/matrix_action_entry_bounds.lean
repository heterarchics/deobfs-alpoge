import Proofs.lie_lattice_centralizer

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.gaussian_sum_period_domain.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

open Kronecker

section
variable {R : Type} [CommRing R]

theorem lin_map_mul_composition (a b : indexed_function g R) (Y : matrix_over g R) : primrec_fst_of_tuple (a * b) Y = primrec_fst_of_tuple a (primrec_fst_of_tuple b Y) := by
  ext i j
  simp only [primrec_fst_of_tuple, of_apply, mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem action_tensor_product (P Q Y : matrix_over g R) : primrec_fst_of_tuple (P ⊗ₖ Q) Y = P * Y * Qᵀ := by
  ext i j
  simp only [primrec_fst_of_tuple, of_apply, mul_apply, kroneckerMap_apply, transpose_apply, Finset.sum_mul,
    Fintype.sum_prod_type, mul_right_comm _ (Q _ _)]
  exact Finset.sum_comm

theorem linear_map_on_single_entry (v : indexed_function g R) (p q : fin_g_coproduct g × fin_g_coproduct g) : primrec_fst_of_tuple v (single q.1 q.2 1) p.1 p.2 = v p q := by
  simp only [primrec_fst_of_tuple, of_apply]
  rw [Finset.sum_eq_single q (fun r _ h => by
    rw [single_apply_of_ne _ _ _ _ _ fun e => h (Prod.ext e.1.symm e.2.symm), mul_zero]) (by simp),
    single_apply_same, mul_one]

theorem action_trace_characterizes_transpose {a b : indexed_function g R} (h : ∀ Y Z : matrix_over g R, (Yᵀ * primrec_fst_of_tuple a Z).trace = (Zᵀ * primrec_fst_of_tuple b Y).trace) :
    a = bᵀ := Matrix.ext fun p q => by
  have := h (single p.1 p.2 1) (single q.1 q.2 1)
  rwa [transpose_single, transpose_single, trace_single_mul, trace_single_mul, one_smul, one_smul,
    linear_map_on_single_entry, linear_map_on_single_entry] at this

end

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem determinant_mul_lie_lattice_entry_bounds (A B : Matrix κ κ ℤ) : int_matrix_to_real_matrix_quadratic_form_bounds (A * B) = int_matrix_to_real_matrix_quadratic_form_bounds A * int_matrix_to_real_matrix_quadratic_form_bounds B :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

theorem P_idempotent {P : Matrix κ κ ℝ} (h : P * P = P) : P.trace ≤ Fintype.card κ := by
  rw [← trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).2
    (show toLin' P ∘ₗ toLin' P = toLin' P by rw [← toLin'_mul, h])).trace]
  exact_mod_cast (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℝ).le

theorem entry_bound_from_intertwining (s1 : zero_block_matrix) (iterated_ack_right_bound : ring_hom_row_transfer) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q : Matrix κ κ ℝ) χ
    (A : Matrix κ κ ℤ) (ε ν : ℝ), p_adic_condition c Q χ → 0 < ν → (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * Q = ε • (Q * int_matrix_to_real_matrix_quadratic_form_bounds A) →
    ε * (int_matrix_to_real_matrix_quadratic_form_bounds A * int_matrix_to_real_matrix_quadratic_form_bounds A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, H⟩ := iterated_ack_right_bound κ c hc
  obtain ⟨_, -, H'⟩ := s1 κ c hc
  refine ⟨C, fun Q χ A ε ν w hν h1 h2 => ?_⟩
  have u := (isUnit_iff_isUnit_det _).1 (H' Q χ w).1.isUnit
  refine H Q χ ν {A} w hν (fun B hB => ?_) A rfl ?_
  · rwa [hB, h1, trace_mul_comm, smul_mul_assoc, mul_smul_comm, mul_assoc,
      nonsing_inv_mul_cancel_left _ _ u, trace_smul]
  · rw [mul_assoc, h1, mul_smul_comm, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl, rfl⟩)

theorem pair_height_add (s1 : zero_block_matrix) (cancellation_mod_three : sl2_triple_structure_matrix_determinant_diophantine_approximation) (iterated_ack_right_bound : ring_hom_row_transfer) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q Q' : Matrix κ κ ℝ) χ χ'
    (B B' : Matrix κ κ ℤ) (ν : ℝ), p_adic_condition c Q χ → p_adic_condition c Q' χ' → 0 < ν → Q * int_matrix_to_real_matrix_quadratic_form_bounds B' = (Q' * int_matrix_to_real_matrix_quadratic_form_bounds B)ᵀ →
    2 * (int_matrix_to_real_matrix_quadratic_form_bounds B' * int_matrix_to_real_matrix_quadratic_form_bounds B).trace ≤ ν → ∀ i j, |(B i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, H⟩ := entry_bound_from_intertwining (κ := κ ⊕ κ) s1 iterated_ack_right_bound hc
  refine ⟨C, fun Q Q' χ χ' B B' ν w w' hν h1 h2 i j => ?_⟩
  have e : int_matrix_to_real_matrix_quadratic_form_bounds (fromBlocks 0 B' B 0) = fromBlocks 0 (int_matrix_to_real_matrix_quadratic_form_bounds B') (int_matrix_to_real_matrix_quadratic_form_bounds B) 0 := by
    simp [int_matrix_to_real_matrix_quadratic_form_bounds, fromBlocks_map]
  have h3 := congrArg transpose h1
  rw [transpose_transpose, transpose_mul, w.1.eq] at h3
  rw [transpose_mul, w'.1.eq] at h1
  refine H _ _ (fromBlocks 0 B' B 0) 1 ν ((cancellation_mod_three κ κ c Q χ hc w).2 Q' χ' w').2 hν
    (by simp [e, fromBlocks_transpose, fromBlocks_multiply, h1, h3]) ?_ (.inr i) (.inl j)
  rw [e, fromBlocks_multiply, show ∀ a b c d : Matrix κ κ ℝ, (fromBlocks a b c d).trace =
    a.trace + d.trace from fun _ _ _ _ => Fintype.sum_sum_type _]
  simpa [trace_mul_comm (int_matrix_to_real_matrix_quadratic_form_bounds B), two_mul] using h2

end

theorem wt (s1 : zero_block_matrix) (cancellation_mod_three : sl2_triple_structure_matrix_determinant_diophantine_approximation) (existence_bound_nat_param : group_element_matrix_bound) {c : ℝ} (hc : 0 < c) : ∃ c' : ℝ, 0 < c' ∧ ∀ τ : triplet_structure g,
    hermite_reduction_conditions c τ → ∃ χ, p_adic_condition c' (neg_j_times_tau τ ⊗ₖ (neg_j_times_tau τ)⁻¹) χ := by
  obtain ⟨a, ha, H⟩ := existence_bound_nat_param g c hc
  obtain ⟨b, hb, H'⟩ := s1 (fin_g_coproduct g) a ha
  have := lt_min ha hb
  exact ⟨_, pow_pos this 2, fun τ h => ⟨_, ((cancellation_mod_three _ _ _ _ _ this ((cancellation_mod_three _ Unit _ _ _ ha (H τ h).1).1 _ this
    (min_le_left _ _))).2 _ _ ((cancellation_mod_three _ Unit _ _ _ hb (H' _ _ (H τ h).1).2).1 _ this (min_le_right _ _))).1⟩⟩

theorem inverse_representative_determinant_product (γ : multiplicative_submultiplicative g) : int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1 * int_matrix_to_real_matrix_quadratic_form_bounds γ.1 = 1 := by
  rw [← determinant_mul_lie_lattice_entry_bounds, approx_mul_inv]
  exact Matrix.map_one _ (by simp) (by simp)

theorem equivariance_of_embedding (h2 : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (h : τ ∈ symm_implies g) :
    cast_to_complex (multiplicative_action_instance γ.1 τ) = int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * cast_to_complex τ * int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1 := by
  rw [(h2 g).1, (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).2.1, toR_jacobian_eq, inv_eq_left_inv (inverse_representative_determinant_product γ)]

theorem conjugation_preserves_predicate (γ : multiplicative_submultiplicative g) {W : matrix_over g ℝ} (h : anti_commutes_with_J W) : anti_commutes_with_J (int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * W * int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1) := by
  have k : ∀ γ : multiplicative_submultiplicative g, (int_matrix_to_real_matrix_quadratic_form_bounds γ.1)ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1 := fun γ => by
    have : γ.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * γ⁻¹.1 := by
      rw [SymplecticGroup.coe_inv]
      simp [← mul_assoc, J_squared]
    have := congrArg int_matrix_to_real_matrix_quadratic_form_bounds this
    rwa [determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds, ← toR_jacobian_eq (J _ _), intEmbed_symplectic_form, toR_map_jordan_block] at this
  have matrix_right_inverse := k γ⁻¹
  rw [inv_inv] at matrix_right_inverse
  rw [anti_commutes_with_J] at h ⊢
  rw [transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) (int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1)ᵀ * (h * int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1 + Wᵀ * k γ) -
    matrix_right_inverse * (W * int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1)

theorem val_adjugate (h1 : inverse_sq_list) {τ : triplet_structure g} (h : τ ∈ symm_implies g) {W : matrix_over g ℝ} (hW : anti_commutes_with_J W) (Y : matrix_over g ℝ) :
    (Yᵀ * (neg_j_times_tau τ * W * (neg_j_times_tau τ)⁻¹ᵀ)).trace = (cast_to_complex τ * W * cast_to_complex τ * Y).trace := by
  obtain ⟨delta_x_expansion_sum, delta_eq_difference, -⟩ := (h1 g).1 τ h
  have w := J_squared (Fin g) ℝ
  have w' : ∀ x : matrix_over g ℝ, x * J (Fin g) ℝ * J (Fin g) ℝ = -x := fun x => by
    rw [mul_assoc, w, mul_neg_one]
  have k : ∀ A : matrix_over g ℝ, anti_commutes_with_J A → Aᵀ = J (Fin g) ℝ * A * J (Fin g) ℝ := fun A (h : _ = _) => by
    linear_combination (norm := noncomm_ring) Aᵀ * w - h * J (Fin g) ℝ
  rw [← trace_transpose (_ * Y), transpose_mul, inv_eq_right_inv (B := -(cast_to_complex τ * J (Fin g) ℝ)) (by
    rw [neg_j_times_tau]
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * delta_x_expansion_sum * J (Fin g) ℝ - w), neg_j_times_tau]
  simp only [transpose_mul, transpose_neg, J_transpose, k _ delta_eq_difference, k _ hW, ← mul_assoc, mul_neg, neg_mul,
    neg_neg, w, w', one_mul]

theorem main_result_lie_lattice_entry_bounds_2 (h1 : inverse_sq_list) (h2 : symplectic_action_axiom) (pade_approximation_hyp : pade_approximation_main) (h5 : gram_matrix_determinant) (s1 : zero_block_matrix) (cancellation_mod_three : sl2_triple_structure_matrix_determinant_diophantine_approximation) (existence_bound_nat_param : group_element_matrix_bound) (iterated_ack_right_bound : ring_hom_row_transfer)
    (transcendence_bound : valuation_subring_integrality_5) : countable_field_transcendence_bound := fun g c hc => by
  obtain ⟨c', hc', w⟩ := wt (g := g) s1 cancellation_mod_three existence_bound_nat_param hc
  obtain ⟨C, H⟩ := pair_height_add (κ := fin_g_coproduct g × fin_g_coproduct g) s1 cancellation_mod_three iterated_ack_right_bound hc'
  refine ⟨C * (2 * (Fintype.card (fin_g_coproduct g × fin_g_coproduct g) + 1)),
    fun 𝔫 𝔷 τ τ' γ D v r hn hz hc hw r' p a b i j => ?_⟩
  obtain ⟨χ, w_of_EE_identity⟩ := w τ r
  obtain ⟨χ', w_of_WEx_identity⟩ := w _ r'
  obtain ⟨q0, -, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity, -⟩ : (∀ Y, primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Y ∈ real_span_lie 𝔷) ∧ (∀ Y ∈ real_span_lie 𝔷, primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Y * Z).trace = (Y * primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Z).trace) ∧ _ := q D v p
  have zero_pos_def : (0 : ℝ) < D := Nat.cast_pos.2 p.1
  have proj_second_component : ∀ P Q : matrix_over g ℤ, int_matrix_to_real_matrix_quadratic_form_bounds (P ⊗ₖ Qᵀ) = int_matrix_to_real_matrix_quadratic_form_bounds P ⊗ₖ (int_matrix_to_real_matrix_quadratic_form_bounds Q)ᵀ := fun P Q =>
    Matrix.ext fun _ _ => Int.cast_mul _ _
  have i_two_ge_one := inverse_representative_determinant_product γ
  have := H _ _ χ χ' (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v) (v * γ⁻¹.1 ⊗ₖ γ.1ᵀ)
    (2 * (Fintype.card (fin_g_coproduct g × fin_g_coproduct g) + 1) * D ^ 2) w_of_EE_identity w_of_WEx_identity (by positivity) (action_trace_characterizes_transpose fun Y Z => ?_) ?_
    (i, j) (a, b)
  · rwa [← linear_map_on_single_entry (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v), lin_map_mul_composition, action_tensor_product, transpose_transpose, ← mul_assoc C] at this
  · simp only [determinant_mul_lie_lattice_entry_bounds, proj_second_component, lin_map_mul_composition, action_tensor_product, transpose_transpose]
    rw [val_adjugate h1 r.1 (h_element_is_nilpotent hz.2.1 (q_bracket_bound _)), val_adjugate h1 r'.1 (conjugation_preserves_predicate γ (h_element_is_nilpotent hz.2.1 (q_bracket_bound _))), equivariance_of_embedding h2 γ hw.1]
    have k : ∀ W ∈ real_span_lie 𝔷, (cast_to_complex τ' - cast_to_complex τ) * W = W * (cast_to_complex τ' - cast_to_complex τ) := fun W hW => commutes_with_span (fun B hB =>
      (commutes_with_span (fun A hA => by rw [← toR_preserves_matrix_mul, ← toR_preserves_matrix_mul, hc A hA B hB]) hw.2).symm) hW
    have matrix_right_inverse : ∀ W ∈ real_span_lie 𝔷, cast_to_complex τ' * W * cast_to_complex τ' = cast_to_complex τ * W * cast_to_complex τ := fun W hW => by
      have j := ((h1 g).1 τ r.1).1
      have j' := ((h1 g).1 τ' hw.1).1
      refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
      simp only [two_smul]
      linear_combination (norm := noncomm_ring) (j' - j) * W + W * (j' - j) - cast_to_complex τ' * k W hW +
        k W hW * cast_to_complex τ' - k _ (commutator_in_span_toR hz hW)
    have matrix_left_inverse : ∀ Y Z, D * (cast_to_complex τ * primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Y * cast_to_complex τ * Z).trace =
        (cast_to_complex τ * primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Y * (cast_to_complex τ * primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Z)).trace := fun Y Z => by
      rw [← mul_assoc, ← ev_negation_identity, pm_identity _ (q0 _ (q_bracket_bound Y)), smul_mul_assoc, trace_smul, smul_eq_mul]
    refine mul_left_cancel₀ zero_pos_def.ne' ?_
    rw [matrix_left_inverse, trace_mul_comm, ← matrix_left_inverse, ← matrix_right_inverse _ (q_bracket_bound Y), ← mul_assoc _ _ (int_matrix_to_real_matrix_quadratic_form_bounds γ.1), trace_mul_comm]
    simp only [← mul_assoc, show ∀ x, x * int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1 * int_matrix_to_real_matrix_quadratic_form_bounds γ.1 = x from fun x => by
      rw [mul_assoc, i_two_ge_one, mul_one]]
  · have e : int_matrix_to_real_matrix_quadratic_form_bounds v * int_matrix_to_real_matrix_quadratic_form_bounds v = (D : ℝ) • int_matrix_to_real_matrix_quadratic_form_bounds v := Matrix.ext fun p q => by
      rw [← linear_map_on_single_entry (int_matrix_to_real_matrix_quadratic_form_bounds v * int_matrix_to_real_matrix_quadratic_form_bounds v), lin_map_mul_composition, pm_identity _ (q_bracket_bound _), Matrix.smul_apply, linear_map_on_single_entry, Matrix.smul_apply]
    have := P_idempotent (P := (D : ℝ)⁻¹ • int_matrix_to_real_matrix_quadratic_form_bounds v) (by
      rw [smul_mul_assoc, mul_smul_comm, e, inv_smul_smul₀ zero_pos_def.ne'])
    rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ zero_pos_def] at this
    rw [determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds, proj_second_component, proj_second_component, mul_assoc (int_matrix_to_real_matrix_quadratic_form_bounds v), ← mul_assoc _ _ (int_matrix_to_real_matrix_quadratic_form_bounds v), ← mul_kronecker_mul,
      ← transpose_mul, i_two_ge_one, transpose_one, one_kronecker_one, one_mul, e, trace_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left this zero_pos_def.le]

end matrix_quadratic_form_bounds.gaussian_sum_period_domain.T
