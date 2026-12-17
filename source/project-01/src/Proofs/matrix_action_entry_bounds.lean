import Proofs.lie_lattice_centralizer

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.matrix_bound_from_data.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

open Kronecker

section
variable {R : Type} [CommRing R]

theorem lin_map_mul_composition (a b : indexed_function g R) (Y : real_matrix g R) : primrec_fst_of_tuple (a * b) Y = primrec_fst_of_tuple a (primrec_fst_of_tuple b Y) := by
  ext i j
  simp only [primrec_fst_of_tuple, of_apply, mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem action_tensor_product (P Q Y : real_matrix g R) : primrec_fst_of_tuple (P ⊗ₖ Q) Y = P * Y * Qᵀ := by
  ext i j
  simp only [primrec_fst_of_tuple, of_apply, mul_apply, kroneckerMap_apply, transpose_apply, Finset.sum_mul,
    Fintype.sum_prod_type, mul_right_comm _ (Q _ _)]
  exact Finset.sum_comm

theorem linear_map_on_single_entry (v : indexed_function g R) (p q : fin_g_coproduct g × fin_g_coproduct g) : primrec_fst_of_tuple v (single q.1 q.2 1) p.1 p.2 = v p q := by
  simp only [primrec_fst_of_tuple, of_apply]
  rw [Finset.sum_eq_single q (fun r _ h => by
    rw [single_apply_of_ne _ _ _ _ _ fun e => h (Prod.ext e.1.symm e.2.symm), mul_zero]) (by simp),
    single_apply_same, mul_one]

theorem action_trace_characterizes_transpose {a b : indexed_function g R} (h : ∀ Y Z : real_matrix g R, (Yᵀ * primrec_fst_of_tuple a Z).trace = (Zᵀ * primrec_fst_of_tuple b Y).trace) :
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

theorem h_is_idempotent {P : Matrix κ κ ℝ} (h : P * P = P) : P.trace ≤ Fintype.card κ := by
  rw [← trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).2
    (show toLin' P ∘ₗ toLin' P = toLin' P by rw [← toLin'_mul, h])).trace]
  exact_mod_cast (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℝ).le

theorem entry_bound_from_intertwining (s1 : valuation_matrix_bounds) (hypotheses_implication_chain : ring_hom_row_transfer) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q : Matrix κ κ ℝ) χ
    (A : Matrix κ κ ℤ) (ε ν : ℝ), weight_data c Q χ → 0 < ν → (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * Q = ε • (Q * int_matrix_to_real_matrix_quadratic_form_bounds A) →
    ε * (int_matrix_to_real_matrix_quadratic_form_bounds A * int_matrix_to_real_matrix_quadratic_form_bounds A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, H⟩ := hypotheses_implication_chain κ c hc
  obtain ⟨_, -, H'⟩ := s1 κ c hc
  refine ⟨C, fun Q χ A ε ν w hν h1 h2 => ?_⟩
  have u := (isUnit_iff_isUnit_det _).1 (H' Q χ w).1.isUnit
  refine H Q χ ν {A} w hν (fun B hB => ?_) A rfl ?_
  · rwa [hB, h1, trace_mul_comm, smul_mul_assoc, mul_smul_comm, mul_assoc,
      nonsing_inv_mul_cancel_left _ _ u, trace_smul]
  · rw [mul_assoc, h1, mul_smul_comm, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl, rfl⟩)

theorem computable_pair_computable_function_closure_5_2 (s1 : valuation_matrix_bounds) (main_theorem_chain_2_main_implication_chains : monotone_and_tensor) (hypotheses_implication_chain : ring_hom_row_transfer) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q Q' : Matrix κ κ ℝ) χ χ'
    (B B' : Matrix κ κ ℤ) (ν : ℝ), weight_data c Q χ → weight_data c Q' χ' → 0 < ν → Q * int_matrix_to_real_matrix_quadratic_form_bounds B' = (Q' * int_matrix_to_real_matrix_quadratic_form_bounds B)ᵀ →
    2 * (int_matrix_to_real_matrix_quadratic_form_bounds B' * int_matrix_to_real_matrix_quadratic_form_bounds B).trace ≤ ν → ∀ i j, |(B i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, H⟩ := entry_bound_from_intertwining (κ := κ ⊕ κ) s1 hypotheses_implication_chain hc
  refine ⟨C, fun Q Q' χ χ' B B' ν w w' hν h1 h2 i j => ?_⟩
  have e : int_matrix_to_real_matrix_quadratic_form_bounds (fromBlocks 0 B' B 0) = fromBlocks 0 (int_matrix_to_real_matrix_quadratic_form_bounds B') (int_matrix_to_real_matrix_quadratic_form_bounds B) 0 := by
    simp [int_matrix_to_real_matrix_quadratic_form_bounds, fromBlocks_map]
  have h3 := congrArg transpose h1
  rw [transpose_transpose, transpose_mul, w.1.eq] at h3
  rw [transpose_mul, w'.1.eq] at h1
  refine H _ _ (fromBlocks 0 B' B 0) 1 ν ((main_theorem_chain_2_main_implication_chains κ κ c Q χ hc w).2 Q' χ' w').2 hν
    (by simp [e, fromBlocks_transpose, fromBlocks_multiply, h1, h3]) ?_ (.inr i) (.inl j)
  rw [e, fromBlocks_multiply, show ∀ a b c d : Matrix κ κ ℝ, (fromBlocks a b c d).trace =
    a.trace + d.trace from fun _ _ _ _ => Fintype.sum_sum_type _]
  simpa [trace_mul_comm (int_matrix_to_real_matrix_quadratic_form_bounds B), two_mul] using h2

end

theorem wt (s1 : valuation_matrix_bounds) (main_theorem_chain_2_main_implication_chains : monotone_and_tensor) (main_theorem_chain_3_main_implication_chains : root_counting_bound) {c : ℝ} (hc : 0 < c) : ∃ c' : ℝ, 0 < c' ∧ ∀ τ : valuation_ring_structure g,
    hermite_reduction_conditions c τ → ∃ χ, weight_data c' (neg_j_times_tau τ ⊗ₖ (neg_j_times_tau τ)⁻¹) χ := by
  obtain ⟨a, ha, H⟩ := main_theorem_chain_3_main_implication_chains g c hc
  obtain ⟨b, hb, H'⟩ := s1 (fin_g_coproduct g) a ha
  have := lt_min ha hb
  exact ⟨_, pow_pos this 2, fun τ h => ⟨_, ((main_theorem_chain_2_main_implication_chains _ _ _ _ _ this ((main_theorem_chain_2_main_implication_chains _ Unit _ _ _ ha (H τ h).1).1 _ this
    (min_le_left _ _))).2 _ _ ((main_theorem_chain_2_main_implication_chains _ Unit _ _ _ hb (H' _ _ (H τ h).1).2).1 _ this (min_le_right _ _))).1⟩⟩

theorem inverse_representative_determinant_product (γ : multiplicative_submultiplicative g) : int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1 * int_matrix_to_real_matrix_quadratic_form_bounds γ.1 = 1 := by
  rw [← determinant_mul_lie_lattice_entry_bounds, approx_mul_inv]
  exact Matrix.map_one _ (by simp) (by simp)

theorem equivariance_of_embedding (h2 : inductive_hypothesis) (γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) :
    cast_to_complex (H_det_one γ.1 τ) = int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * cast_to_complex τ * int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1 := by
  rw [(h2 g).1, (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).2.1, toR_jacobian_eq, inv_eq_left_inv (inverse_representative_determinant_product γ)]

theorem conjugation_level_set_image (γ : multiplicative_submultiplicative g) {W : real_matrix g ℝ} (h : subring_second_projection_condition W) : subring_second_projection_condition (int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * W * int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1) := by
  have k : ∀ γ : multiplicative_submultiplicative g, (int_matrix_to_real_matrix_quadratic_form_bounds γ.1)ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1 := fun γ => by
    have : γ.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * γ⁻¹.1 := by
      rw [SymplecticGroup.coe_inv]
      simp [← mul_assoc, J_squared]
    have := congrArg int_matrix_to_real_matrix_quadratic_form_bounds this
    rwa [determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds, ← toR_jacobian_eq (J _ _), intEmbed_symplectic_form, toR_map_jordan_block] at this
  have nat_index_eq := k γ⁻¹
  rw [inv_inv] at nat_index_eq
  rw [subring_second_projection_condition] at h ⊢
  rw [transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) (int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1)ᵀ * (h * int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1 + Wᵀ * k γ) -
    nat_index_eq * (W * int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1)

theorem adjoin_element_reduction_mod_p (h1 : inverse_sq_list) {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) {W : real_matrix g ℝ} (hW : subring_second_projection_condition W) (Y : real_matrix g ℝ) :
    (Yᵀ * (neg_j_times_tau τ * W * (neg_j_times_tau τ)⁻¹ᵀ)).trace = (cast_to_complex τ * W * cast_to_complex τ * Y).trace := by
  obtain ⟨aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, -⟩ := (h1 g).1 τ h
  have w := J_squared (Fin g) ℝ
  have w' : ∀ x : real_matrix g ℝ, x * J (Fin g) ℝ * J (Fin g) ℝ = -x := fun x => by
    rw [mul_assoc, w, mul_neg_one]
  have k : ∀ A : real_matrix g ℝ, subring_second_projection_condition A → Aᵀ = J (Fin g) ℝ * A * J (Fin g) ℝ := fun A (h : _ = _) => by
    linear_combination (norm := noncomm_ring) Aᵀ * w - h * J (Fin g) ℝ
  rw [← trace_transpose (_ * Y), transpose_mul, inv_eq_right_inv (B := -(cast_to_complex τ * J (Fin g) ℝ)) (by
    rw [neg_j_times_tau]
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * aeval_ring_hom_transcendence_composite_result * J (Fin g) ℝ - w), neg_j_times_tau]
  simp only [transpose_mul, transpose_neg, J_transpose, k _ j_cusp_form_discriminant_decay, k _ hW, ← mul_assoc, mul_neg, neg_mul,
    neg_neg, w, w', one_mul]

theorem main_result_lie_lattice_entry_bounds_2 (h1 : inverse_sq_list) (h2 : inductive_hypothesis) (pade_approximation_hyp : pade_approximation_main) (h5 : gram_matrix_determinant) (s1 : valuation_matrix_bounds) (main_theorem_chain_2_main_implication_chains : monotone_and_tensor) (main_theorem_chain_3_main_implication_chains : root_counting_bound) (hypotheses_implication_chain : ring_hom_row_transfer)
    (transcendence_bound : valuation_subring_integrality_5) : countable_field_transcendence_bound := fun g c hc => by
  obtain ⟨c', hc', w⟩ := wt (g := g) s1 main_theorem_chain_2_main_implication_chains main_theorem_chain_3_main_implication_chains hc
  obtain ⟨C, H⟩ := computable_pair_computable_function_closure_5_2 (κ := fin_g_coproduct g × fin_g_coproduct g) s1 main_theorem_chain_2_main_implication_chains hypotheses_implication_chain hc'
  refine ⟨C * (2 * (Fintype.card (fin_g_coproduct g × fin_g_coproduct g) + 1)),
    fun 𝔫 𝔷 τ τ' γ D v r hn hz hc hw r' p a b i j => ?_⟩
  obtain ⟨χ, period_matrix_col0⟩ := w τ r
  obtain ⟨χ', period_matrix_col1⟩ := w _ r'
  obtain ⟨q0, -, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, -⟩ : (∀ Y, primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Y ∈ real_span_lie 𝔷) ∧ (∀ Y ∈ real_span_lie 𝔷, primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Y * Z).trace = (Y * primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Z).trace) ∧ _ := q D v p
  have norm_quotient_bound : (0 : ℝ) < D := Nat.cast_pos.2 p.1
  have kronecker_2 : ∀ P Q : real_matrix g ℤ, int_matrix_to_real_matrix_quadratic_form_bounds (P ⊗ₖ Qᵀ) = int_matrix_to_real_matrix_quadratic_form_bounds P ⊗ₖ (int_matrix_to_real_matrix_quadratic_form_bounds Q)ᵀ := fun P Q =>
    Matrix.ext fun _ _ => Int.cast_mul _ _
  have choice_I2_lower_bound := inverse_representative_determinant_product γ
  have := H _ _ χ χ' (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v) (v * γ⁻¹.1 ⊗ₖ γ.1ᵀ)
    (2 * (Fintype.card (fin_g_coproduct g × fin_g_coproduct g) + 1) * D ^ 2) period_matrix_col0 period_matrix_col1 (by positivity) (action_trace_characterizes_transpose fun Y Z => ?_) ?_
    (i, j) (a, b)
  · rwa [← linear_map_on_single_entry (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v), lin_map_mul_composition, action_tensor_product, transpose_transpose, ← mul_assoc C] at this
  · simp only [determinant_mul_lie_lattice_entry_bounds, kronecker_2, lin_map_mul_composition, action_tensor_product, transpose_transpose]
    rw [adjoin_element_reduction_mod_p h1 r.1 (property_implies_lie_lattice_entry_bounds hz.2.1 (field_extension_valuation_closure _)), adjoin_element_reduction_mod_p h1 r'.1 (conjugation_level_set_image γ (property_implies_lie_lattice_entry_bounds hz.2.1 (field_extension_valuation_closure _))), equivariance_of_embedding h2 γ hw.1]
    have k : ∀ W ∈ real_span_lie 𝔷, (cast_to_complex τ' - cast_to_complex τ) * W = W * (cast_to_complex τ' - cast_to_complex τ) := fun W hW => commutes_with_span (fun B hB =>
      (commutes_with_span (fun A hA => by rw [← toR_preserves_matrix_mul, ← toR_preserves_matrix_mul, hc A hA B hB]) hw.2).symm) hW
    have nat_index_eq : ∀ W ∈ real_span_lie 𝔷, cast_to_complex τ' * W * cast_to_complex τ' = cast_to_complex τ * W * cast_to_complex τ := fun W hW => by
      have j := ((h1 g).1 τ r.1).1
      have j' := ((h1 g).1 τ' hw.1).1
      refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
      simp only [two_smul]
      linear_combination (norm := noncomm_ring) (j' - j) * W + W * (j' - j) - cast_to_complex τ' * k W hW +
        k W hW * cast_to_complex τ' - k _ (commutator_in_span_toR hz hW)
    have pair_two_eq_add : ∀ Y Z, D * (cast_to_complex τ * primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Y * cast_to_complex τ * Z).trace =
        (cast_to_complex τ * primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Y * (cast_to_complex τ * primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Z)).trace := fun Y Z => by
      rw [← mul_assoc, ← ev_negation_identity, existence_of_t_and_pi _ (q0 _ (field_extension_valuation_closure Y)), smul_mul_assoc, trace_smul, smul_eq_mul]
    refine mul_left_cancel₀ norm_quotient_bound.ne' ?_
    rw [pair_two_eq_add, trace_mul_comm, ← pair_two_eq_add, ← nat_index_eq _ (field_extension_valuation_closure Y), ← mul_assoc _ _ (int_matrix_to_real_matrix_quadratic_form_bounds γ.1), trace_mul_comm]
    simp only [← mul_assoc, show ∀ x, x * int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1 * int_matrix_to_real_matrix_quadratic_form_bounds γ.1 = x from fun x => by
      rw [mul_assoc, choice_I2_lower_bound, mul_one]]
  · have e : int_matrix_to_real_matrix_quadratic_form_bounds v * int_matrix_to_real_matrix_quadratic_form_bounds v = (D : ℝ) • int_matrix_to_real_matrix_quadratic_form_bounds v := Matrix.ext fun p q => by
      rw [← linear_map_on_single_entry (int_matrix_to_real_matrix_quadratic_form_bounds v * int_matrix_to_real_matrix_quadratic_form_bounds v), lin_map_mul_composition, existence_of_t_and_pi _ (field_extension_valuation_closure _), Matrix.smul_apply, linear_map_on_single_entry, Matrix.smul_apply]
    have := h_is_idempotent (P := (D : ℝ)⁻¹ • int_matrix_to_real_matrix_quadratic_form_bounds v) (by
      rw [smul_mul_assoc, mul_smul_comm, e, inv_smul_smul₀ norm_quotient_bound.ne'])
    rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ norm_quotient_bound] at this
    rw [determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds, kronecker_2, kronecker_2, mul_assoc (int_matrix_to_real_matrix_quadratic_form_bounds v), ← mul_assoc _ _ (int_matrix_to_real_matrix_quadratic_form_bounds v), ← mul_kronecker_mul,
      ← transpose_mul, choice_I2_lower_bound, transpose_one, one_kronecker_one, one_mul, e, trace_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left this norm_quotient_bound.le]

end matrix_quadratic_form_bounds.matrix_bound_from_data.T
