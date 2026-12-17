import Proofs.lie_algebra_growth_bounds
import Proofs.diophantine_submodule_bounds
import Proofs.block_matrix_quadratic_form
import Proofs.kronecker_vec_trace_bound
import Proofs.lie_lattice_entry_bounds_2

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.gaussian_sum_period_domain.T
open Matrix Complex Filter Topology Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]


theorem matrix_entry_bound_single {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : approximation_growth_bounds.growth_param_conditions R₀) (hκ : Fintype.card κ ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ C : ℝ, C ≤ approximation_growth_bounds.E 5 R₀ ∧ ∀ (Q : Matrix κ κ ℝ) χ
    (A : Matrix κ κ ℤ) (ε ν : ℝ), p_adic_condition c Q χ → 0 < ν → (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * Q = ε • (Q * int_matrix_to_real_matrix_quadratic_form_bounds A) →
    ε * (int_matrix_to_real_matrix_quadratic_form_bounds A * int_matrix_to_real_matrix_quadratic_form_bounds A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, bound_iterated, H⟩ := matrix_entry_bound_instance_matrix_quadratic_form_bounds κ c hc R₀ hR hκ hcR
  obtain ⟨_, -, -, H'⟩ := posdef_inverse_bound_matrix_quadratic_form_bounds_2 κ c hc R₀ hR hκ hcR
  refine ⟨C, bound_iterated, fun Q χ A ε ν w hν h1 h2 => ?_⟩
  have u := (isUnit_iff_isUnit_det _).1 (H' Q χ w).1.isUnit
  refine H Q χ ν {A} w hν (fun B hB => ?_) A rfl ?_
  · rwa [hB, h1, trace_mul_comm, smul_mul_assoc, mul_smul_comm, mul_assoc,
      nonsing_inv_mul_cancel_left _ _ u, trace_smul]
  · rw [mul_assoc, h1, mul_smul_comm, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl, rfl⟩)

theorem matrix_entry_bound_pair (cancellation_mod_three : sl2_triple_structure_matrix_determinant_diophantine_approximation) {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : approximation_growth_bounds.growth_param_conditions R₀) (hκ : Fintype.card (κ ⊕ κ) ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ C : ℝ, C ≤ approximation_growth_bounds.E 5 R₀ ∧ ∀ (Q Q' : Matrix κ κ ℝ) χ χ'
    (B B' : Matrix κ κ ℤ) (ν : ℝ), p_adic_condition c Q χ → p_adic_condition c Q' χ' → 0 < ν → Q * int_matrix_to_real_matrix_quadratic_form_bounds B' = (Q' * int_matrix_to_real_matrix_quadratic_form_bounds B)ᵀ →
    2 * (int_matrix_to_real_matrix_quadratic_form_bounds B' * int_matrix_to_real_matrix_quadratic_form_bounds B).trace ≤ ν → ∀ i j, |(B i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, bound_iterated, H⟩ := matrix_entry_bound_single (κ := κ ⊕ κ) hc hR hκ hcR
  refine ⟨C, bound_iterated, fun Q Q' χ χ' B B' ν w w' hν h1 h2 i j => ?_⟩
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

theorem galois_character_existence (cancellation_mod_three : sl2_triple_structure_matrix_determinant_diophantine_approximation) {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : approximation_growth_bounds.growth_param_conditions R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ c' : ℝ, c'⁻¹ ≤ approximation_growth_bounds.E 4 R₀ ∧ 0 < c' ∧ ∀ τ : triplet_structure g,
    hermite_reduction_conditions c τ → ∃ χ, p_adic_condition c' (neg_j_times_tau τ ⊗ₖ (neg_j_times_tau τ)⁻¹) χ := by
  obtain ⟨a, bound_iterated, ha, H⟩ := transform_inverse_bound_unconditional g c hc R₀ hR hκ hcR
  obtain ⟨b, k_leq_R_bound, hb, H'⟩ := posdef_inverse_bound_matrix_quadratic_form_bounds_2 (fin_g_coproduct g) a ha _ (hR.E 2) (approximation_growth_bounds.up (approximation_growth_bounds.card_sigma_le_bound hR hκ)) bound_iterated
  rw [approximation_growth_bounds.E_add_cancel] at k_leq_R_bound
  have := lt_min ha hb
  exact ⟨_, approximation_growth_bounds.ninety_nine_le_E_succ (k := 3) hR (by have := approximation_growth_bounds.min_inv_leq_R (approximation_growth_bounds.le_E_up_real (k := 3) bound_iterated) (approximation_growth_bounds.le_E_up_real k_leq_R_bound); repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound),
    pow_pos this 2, fun τ h => ⟨_, ((cancellation_mod_three _ _ _ _ _ this ((cancellation_mod_three _ Unit _ _ _ ha (H τ h).1).1 _ this
    (min_le_left _ _))).2 _ _ ((cancellation_mod_three _ Unit _ _ _ hb (H' _ _ (H τ h).1).2).1 _ this (min_le_right _ _))).1⟩⟩

theorem conjugated_matrix_entry_bound_main (h1 : inverse_sq_list) (h2 : symplectic_action_axiom) (h5 : gram_matrix_determinant) (cancellation_mod_three : sl2_triple_structure_matrix_determinant_diophantine_approximation) : conjugated_matrix_entry_bound_property := fun g c hc R₀ hR hκ hcR => by
  obtain ⟨c', bound_iterated, hc', w⟩ := galois_character_existence (g := g) cancellation_mod_three hc hR hκ hcR
  obtain ⟨C, k_leq_R_bound, H⟩ := matrix_entry_bound_pair (κ := fin_g_coproduct g × fin_g_coproduct g) cancellation_mod_three hc' (hR.E 4) (approximation_growth_bounds.up (approximation_growth_bounds.card_sigma_sum_le_bound hR hκ)) bound_iterated
  rw [approximation_growth_bounds.E_add_cancel] at k_leq_R_bound
  refine ⟨C * (2 * (Fintype.card (fin_g_coproduct g × fin_g_coproduct g) + 1)), approximation_growth_bounds.approx_mul_leq_E_succ (k := 11) hR (approximation_growth_bounds.le_E_up_real k_leq_R_bound) (by positivity) (by have := approximation_growth_bounds.up (k := 11) (approximation_growth_bounds.card_sigma_product_le_bound hR hκ); repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound),
    fun 𝔫 𝔷 τ τ' γ D v r hn hz hc hw r' p a b i j => ?_⟩
  clear bound_iterated k_leq_R_bound hcR hκ hR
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

theorem lie_algebra_centralizer_polynomial_bound (h1 : inverse_sq_list) (h3 : pade_approximation_main) (h4 : analytic_coordinate_subalgebra) (d1 : standard_and_rational_evaluation) (total_scale : bilinear_form_shift_operator.submodule_operations_bound) (existence_bound_lie_auxiliary : lie_algebra_growth_bound_property) {c : ℝ} (hc : 0 < c)
    {R₀ : ℕ} (hR : approximation_growth_bounds.growth_param_conditions R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ a : ℕ, a ≤ approximation_growth_bounds.E 14 R₀ ∧ ∀ (𝔫 : Lie g) τ (X : ℕ) (x : ℝ), X + 2 ≤ x → hermite_reduction_conditions c τ → compatible_tau_lie 𝔫 τ → valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔫) X →
    ∃ (𝔷 : Lie g) (D : ℕ), compatible_tau_lie 𝔷 τ ∧ (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) ∧
      (∀ Y, anti_commutes_with_J Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ real_span_lie 𝔷) ∧ valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔷) D ∧ D ≤ x ^ a := by
  obtain ⟨κ, h_beta_le_iterate, H⟩ := existence_bound_lie_auxiliary g c hc R₀ hR hκ hcR
  obtain ⟨b, beta_plus_one_le_iter, Z⟩ := total_scale (fin_g_coproduct g) _ (hR.E 1) (approximation_growth_bounds.card_sigma_le_bound hR hκ)
  rw [approximation_growth_bounds.E_add_cancel] at beta_plus_one_le_iter
  obtain ⟨-, ⟨𝔰, s1, s2⟩, -, cancellation_mod_three, -⟩ := h4 g
  refine ⟨(((κ + 2) * b + 2) * b + 2) * κ, approximation_growth_bounds.approximate_function (k := 13) hR (by have := approximation_growth_bounds.up (k := 13) beta_plus_one_le_iter; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound),
    fun 𝔫 τ X x hx r n d => ?_⟩
  clear h_beta_le_iterate beta_plus_one_le_iter hcR hκ hR
  obtain ⟨𝔷, integer_matrix_one, power_p_minus_one_in_closure⟩ := cancellation_mod_three (approx_star 𝔫)
  have n' : compatible_tau_lie (𝔰 ⊓ 𝔷) τ := ⟨r.1, fun A hA => (s1 A).1 hA.1, fun A hA => (real_span_inf h4 _ _).ge
    ⟨((h3 g).2.2 𝔰).2.2.1 _ ((s2 _).2 ((h1 g).1 τ r.1).2.1) _ (toR_mem_span_toR hA.1), (power_p_minus_one_in_closure _).2 fun B hB => by
      have k := (power_p_minus_one_in_closure _).1 (toR_mem_span_toR hA.2)
      linear_combination (norm := noncomm_ring) cast_to_complex τ * k B hB - k B hB * cast_to_complex τ -
        commutes_with_span k (n.2.2 B hB)⟩⟩
  obtain ⟨-, a1, a2⟩ := Z ((X + 2) ^ κ) (by positivity)
  obtain ⟨D, bound_iterated, k_leq_R_bound⟩ := (H _ τ n').2 _ (by positivity) ((Z (((X + 2) ^ κ + 2) ^ b)
    (by positivity)).2.2 𝔰.toSubmodule 𝔷.toSubmodule (by
      convert a1 _ (d1 g).1 using 1
      refine Set.ext fun A => (s1 A).trans ?_
      change _ ↔ Aᵀ * omega_is_good _ + omega_is_good _ * A = 0
      rw [← zero_sub, int_to_rat_sub, intEmbed_symplectic_form, show omega_is_good (0 : matrix_over g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
        zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, anti_commutes_with_J]) (by
      convert (a2 𝔫.toSubmodule ⊥ ((H 𝔫 τ n).1 X r d) fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
      exact Set.ext fun A => (integer_matrix_one A).trans (forall₂_congr fun B _ => sub_eq_zero.symm))).2.1
  have c0_prime_bound : 2 ≤ x := le_trans (le_add_of_nonneg_left X.cast_nonneg) hx
  exact ⟨_, D, n', fun A hA B hB => ((integer_matrix_one B).1 hB.2 A hA).symm, fun Y one_le_y_x y2 => (real_span_inf h4 _ _).ge
    ⟨(s2 Y).2 one_le_y_x, (power_p_minus_one_in_closure Y).2 y2⟩, bound_iterated, k_leq_R_bound.trans (up c0_prime_bound (by positivity) (up c0_prime_bound (by positivity)
      (up c0_prime_bound (by positivity) (pow_le_pow_left₀ (by positivity) hx κ) b) b) κ)⟩

theorem finite_set_containing_special_elements_main (h1 : inverse_sq_list) (h2 : symplectic_action_axiom) (h3 : pade_approximation_main) (h4 : analytic_coordinate_subalgebra) (h5 : gram_matrix_determinant) (h_sub_ne_zero : galois_gl_finite_fiber) (eval_sum_result : field_descent_valuation) (h12 : axiom_equivariance)
    (monomial_inverse_map : approximation_growth_bounds.analytic_bound_hypothesis) (d1 : standard_and_rational_evaluation) (total_scale : bilinear_form_shift_operator.submodule_operations_bound) (existence_bound_lie_auxiliary : lie_algebra_growth_bound_property) (ta : conjugated_matrix_entry_bound_property) (tb : lie_element_determined_by_data) : finite_set_containing_special_elements_property :=
    fun g c hc R₀ hR hκ hcR => by
  obtain ⟨a, h_beta_3, Ha⟩ := lie_algebra_centralizer_polynomial_bound (g := g) h1 h3 h4 d1 total_scale existence_bound_lie_auxiliary hc hR hκ hcR
  obtain ⟨C1, h_beta_le_iterate, H1⟩ := ta g c hc R₀ hR hκ hcR
  obtain ⟨main_rank_bound, beta_plus_one_le_iter, H2⟩ : ∃ C : ℝ, C ≤ approximation_growth_bounds.E 12 R₀ ∧ approximation_growth_bounds.lie_lattice_approximation_property g c C := ⟨_, le_rfl, monomial_inverse_map g c R₀ hR hκ hc hcR⟩
  obtain ⟨c', eval_rename_sum_exists, hc', w⟩ := transform_inverse_bound_unconditional g c hc R₀ hR hκ hcR
  obtain ⟨ring_hom_commutes, h_a_le_t, ideal_generation_bounds⟩ := matrix_entry_bound_instance_matrix_quadratic_form_bounds (fin_g_coproduct g) c' hc' _ (hR.E 2) (approximation_growth_bounds.up (approximation_growth_bounds.card_sigma_le_bound hR hκ)) eval_rename_sum_exists
  rw [approximation_growth_bounds.E_add_cancel] at h_a_le_t
  obtain ⟨k, k_le_bound, hk⟩ : ∃ k : ℕ, k ≤ approximation_growth_bounds.E 12 R₀ ∧ max (max C1 main_rank_bound) (max ring_hom_commutes 1) < 2 ^ k := ⟨_, le_rfl,
    approximation_growth_bounds.nat_lt_two_pow_approximation_growth_bounds (max_le (max_le h_beta_le_iterate beta_plus_one_le_iter) (max_le (approximation_growth_bounds.le_E_up_real h_a_le_t) (inv_one.symm.trans_le (hR.E 12).one_inv_leq_R)))⟩
  simp only [max_lt_iff] at hk
  let ι := Option ((fin_g_coproduct g × fin_g_coproduct g) × fin_g_coproduct g × fin_g_coproduct g ⊕ (fin_g_coproduct g × fin_g_coproduct g) × fin_g_coproduct g × fin_g_coproduct g ⊕ fin_g_coproduct g × fin_g_coproduct g)
  refine ⟨(k + (a + 1) * 2 + 2) * Fintype.card ι, approximation_growth_bounds.approximate_function (k := 14) hR (by
    simp only [ι, Fintype.card_option, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; have := approximation_growth_bounds.up (k := 14) k_le_bound; have := approximation_growth_bounds.le_R_implies_le_E 14 hκ; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound), fun τ X Y r => ?_⟩
  clear h_beta_3 h_beta_le_iterate beta_plus_one_le_iter eval_rename_sum_exists h_a_le_t k_le_bound hcR hκ hR
  obtain ⟨S, S1, extended_structure_polynomial_ring_hom_triangulation⟩ := floor_log_theta_inverse_over_f ((X + Y + 2) ^ (k + (a + 1) * 2)) (fun (d : ι → ℤ) (p : triplet_structure g) =>
    ∃ 𝔩, compatible_tau_lie 𝔩 p ∧ projection_structure_step_filtration_projection 𝔩 X (of fun i j => d (some (.inr (.inl (i, j))))) ∧
      root_data_structure 𝔩 (of fun i j => d (some (.inr (.inr (i, j))))) p ∧ (d none : ℝ) ≠ 0 ∧
      (d none : ℝ) • cast_to_complex p - primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds (of fun i j => d (some (.inl (i, j))))) (cast_to_complex τ) ∈ real_span_lie 𝔩) (by
    rintro d p q ⟨𝔩, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ ⟨coset_elem, q_bracket_bound, pm_identity, ev_negation_identity, -, field_extension_rational_function_closure⟩
    obtain rfl := le_antisymm (projection_reduces_quadratic_form h3 h5 p1 q_bracket_bound p2 pm_identity) (projection_reduces_quadratic_form h3 h5 q_bracket_bound p1 pm_identity p2)
    refine tb g 𝔩 _ q p q_bracket_bound ⟨p1.1, ((real_span_lie 𝔩).smul_mem_iff pow_four_le_two_pow).1 ?_⟩ ev_negation_identity two_pow_le_ack_three
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem ad_H_is_diagonalizable field_extension_rational_function_closure)
  refine ⟨S, S1.trans ?_, fun 𝔫 t τ' γ h d hw p hY r' => ?_⟩
  · rw [pow_mul _ (_ + 2), pow_add _ _ 2]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.one_le_pow (k + (a + 1) * 2) (X + Y + 2) (by omega)
    have := Nat.mul_le_mul_left ((X + Y + 2) ^ (k + (a + 1) * 2))
      (Nat.pow_le_pow_left (Nat.le_add_left 2 (X + Y)) 2)
    omega
  have schwarz_form_and_metric_smoothness : (0 : ℝ) ≤ X := X.cast_nonneg
  have covering_property_fast_growing_bounds_algebraic : (0 : ℝ) ≤ Y := Y.cast_nonneg
  obtain ⟨𝔷, D, integer_matrix_one, power_p_minus_one_in_closure, four_vector_interleave, convexity_bound, value_preservation⟩ := Ha 𝔫 τ X (X + Y + 2) (by linarith) r h.1 d
  obtain ⟨v, predicate_from_base_condition⟩ := ((h5 g 𝔷 τ integer_matrix_one).2.2.2.1 D).1 convexity_bound
  obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨𝔩, matrix_conjugate⟩ := a1 𝔫
  obtain ⟨-, a3, a_le_t_minus_invR_times_J_with_Q⟩ := a2 _ _ matrix_conjugate
  have n' := (a_le_t_minus_invR_times_J_with_Q τ' hw.1).1 ((h_sub_ne_zero g 𝔫 τ h.1).2.1 τ' hw).1
  rw [← (h2 g).1] at n'
  obtain ⟨v', bound_iterated, k_leq_R_bound⟩ := H2 𝔩 _ X r' n' (a3 γ rfl X d)
  have p' := conjugation_preserves_property_lie_lattice_entry_bounds h2 matrix_conjugate hw.1 p
  refine extended_structure_polynomial_ring_hom_triangulation (fun o => o.elim D (Sum.elim (fun i => (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v) i.1 i.2)
    (Sum.elim (fun i => v' i.1 i.2) fun i => (γ.1 * t * γ⁻¹.1) i.1 i.2))) _ ?_
    ⟨𝔩, n', ⟨d.1, k_leq_R_bound⟩, p', by simpa using convexity_bound.1.ne', ?_⟩
  · have x1 : (1 : ℝ) ≤ X + Y + 2 := by linarith
    have e1 := le_self_pow₀ x1 a.succ_ne_zero
    have e2 := value_preservation.trans (pow_le_pow_right₀ x1 a.le_succ)
    have g_inverse_lipschitz := le_self_pow₀ (x1.trans e1) two_ne_zero
    have fin : ∀ {s C y : ℝ}, s ≤ C * y → C < 2 ^ k → 0 ≤ y → y ≤ ((X + Y + 2) ^ (a + 1)) ^ 2 →
        s ≤ ((X + Y + 2) ^ (k + (a + 1) * 2) : ℕ) := fun h0 h1 h2 h3 => h0.trans (by
      push_cast
      rw [pow_add _ k, pow_mul]
      exact mul_le_mul (h1.le.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) h3 h2
        (by positivity))
    rintro (_ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · exact fin (by simp) hk.2.2 D.cast_nonneg (e2.trans g_inverse_lipschitz)
    · refine fin ?_ hk.1.1 (sq_nonneg _) (pow_le_pow_left₀ D.cast_nonneg e2 2)
      have := H1 𝔫 𝔷 τ τ' γ D v r h.1 integer_matrix_one power_p_minus_one_in_closure hw r' predicate_from_base_condition j.1 j.2 i.1 i.2
      rwa [← transpose_transpose γ⁻¹.1, ← action_tensor_product, ← lin_map_mul_composition, linear_map_on_single_entry] at this
    · exact fin (bound_iterated i j) hk.1.2 (sq_nonneg _) (pow_le_pow_left₀ schwarz_form_and_metric_smoothness (le_trans (by linarith) e1) 2)
    · have u := (isUnit_iff_isUnit_det _).1 ((h1 g).1 _ r'.1).2.2.1.isUnit
      have s : _ = _ := h_element_is_nilpotent n'.2.1 (toR_mem_span_toR p'.1)
      have s' := p'.2 _ p'.1 rfl
      rw [toR_jacobian_eq] at s s'
      have e : (int_matrix_to_real_matrix_quadratic_form_bounds (γ.1 * t * γ⁻¹.1))ᵀ * neg_j_times_tau (multiplicative_action_instance γ.1 τ') =
          -(neg_j_times_tau (multiplicative_action_instance γ.1 τ') * int_matrix_to_real_matrix_quadratic_form_bounds (γ.1 * t * γ⁻¹.1)) := by
        rw [neg_j_times_tau]
        linear_combination (norm := noncomm_ring) -(s * cast_to_complex (multiplicative_action_instance γ.1 τ')) - J (Fin g) ℝ * s'
      refine fin (ideal_generation_bounds _ _ (Y + 1) {γ.1 * t * γ⁻¹.1} (w _ r').1 (by linarith) (fun B hB => ?_) _ rfl ?_ i j)
        hk.2.1 (by linarith) (le_trans (by linarith) (e1.trans g_inverse_lipschitz))
      · rw [hB, e, trace_mul_comm, neg_mul, mul_neg, mul_assoc (neg_j_times_tau _), nonsing_inv_mul_cancel_left _ _ u,
          ← determinant_mul_lie_lattice_entry_bounds, trace_neg, ← toR_jacobian_eq, toR_preserves_trace, int_to_rat_trace_commutes, ← mul_assoc, trace_mul_comm]
        simp only [← mul_assoc, approx_mul_inv, one_mul, show ∀ x, x * γ⁻¹.1 * γ.1 = x from fun x => by
          rw [mul_assoc, approx_mul_inv, mul_one]]
        exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl)
      · rw [mul_assoc _ _ (neg_j_times_tau _), e, mul_neg, nonsing_inv_mul_cancel_left _ _ u]
        exact neg_mem (Submodule.subset_span ⟨_, rfl, rfl⟩)
  · change ((D : ℤ) : ℝ) • _ - primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v)) _ ∈ _
    rw [determinant_mul_lie_lattice_entry_bounds, lin_map_mul_composition, show int_matrix_to_real_matrix_quadratic_form_bounds (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ) = kroneckerMap (· * ·) (int_matrix_to_real_matrix_quadratic_form_bounds γ.1)
      (int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1)ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _, action_tensor_product, transpose_transpose,
      equivariance_of_embedding h2 γ hw.1, ← smul_mul_assoc, ← mul_smul_comm, ← sub_mul, ← mul_sub, Int.cast_natCast]
    refine rational_to_real_lie_span_mapping matrix_conjugate ?_
    simpa only [smul_sub, sub_add_sub_cancel] using add_mem (Submodule.smul_mem _ (D : ℝ) hw.2)
      (identity_lift_in_equivalence_class h1 h5 eval_sum_result h integer_matrix_one power_p_minus_one_in_closure four_vector_interleave predicate_from_base_condition)

theorem lie_alg_bound_exponent_existence (h4 : analytic_coordinate_subalgebra) (h_sub_ne_zero : galois_gl_finite_fiber) (hd_one_one : axiom_dimension_formula) (total_scale : bilinear_form_shift_operator.submodule_operations_bound) (existence_bound_lie_auxiliary : lie_algebra_growth_bound_property) {c : ℝ} (hc : 0 < c)
    {R₀ : ℕ} (hR : approximation_growth_bounds.growth_param_conditions R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ κ : ℕ, κ ≤ approximation_growth_bounds.E 14 R₀ ∧ ∀ (𝔫 : Lie g) τ τ₁ X N₁, hermite_reduction_conditions c τ₁ → compatible_tau_lie 𝔫 τ → 𝔫 ≤ minimal_sub_object τ → τ₁ ∈ shifted_set 𝔫 τ → valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔫) X →
      bound_predicate τ₁ N₁ → ∃ N, bound_predicate τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, h_beta_le_iterate, H⟩ := existence_bound_lie_auxiliary g c hc R₀ hR hκ hcR
  obtain ⟨b, beta_plus_one_le_iter, Z⟩ := total_scale (fin_g_coproduct g) _ (hR.E 1) (approximation_growth_bounds.card_sigma_le_bound hR hκ)
  rw [approximation_growth_bounds.E_add_cancel] at beta_plus_one_le_iter
  refine ⟨(((κ + 2) * b + κ + 2) * b + κ + 2) * κ, approximation_growth_bounds.approximate_function (k := 13) hR (by have := approximation_growth_bounds.up (k := 13) beta_plus_one_le_iter; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound),
    fun 𝔫 τ τ₁ X N₁ r n hm hw d ⟨𝔨, ⟨a1, a2⟩, d'⟩ => ?_⟩
  clear h_beta_le_iterate beta_plus_one_le_iter hcR hκ hR
  have n1 := ((h_sub_ne_zero g 𝔫 τ n).2.1 τ₁ hw).1
  have key : ∀ x ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule,
      ∀ y ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule, ∃ a ∈ 𝔫, ∃ b ∈ 𝔨 ⊓ 𝔫.normalizer,
        ∃ b' ∈ 𝔨 ⊓ 𝔫.normalizer, x * y - y * x = a + (b * b' - b' * b) := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨_, sub_mem (add_mem (𝔫.lie_mem ha ha') ((𝔫.mem_normalizer_iff b).1 hb.2 a' ha'))
      ((𝔫.mem_normalizer_iff b').1 hb'.2 a ha), b, hb, b', hb', ?_⟩
    simp only [Ring.lie_def]
    noncomm_ring
  let 𝔥 : Lie g := { 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
      exact Submodule.mem_sup.2 ⟨a, ha, _, (𝔨 ⊓ 𝔫.normalizer).lie_mem hb hb', e.symm⟩ }
  have ad : good_sequence_properties 𝔥 τ := ⟨n.1, fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have s1 : _ = _ := n.2.1 a ha
    have s2 : _ = _ := a1.2.1 b hb.1
    rw [anti_commutes_with_J, transpose_add]
    linear_combination (norm := noncomm_ring) s1 + s2, sub_sub_cancel (cast_to_complex τ₁) (cast_to_complex τ) ▸ sub_mem
      (integral_form_monotone (coset_elem := 𝔥) (fun _ h => Submodule.mem_sup_right h) ((real_span_inf h4 _ _).ge
        ⟨a1.2.2, ((h4 g).2.2.1 𝔫 _).2 n1.2.2⟩))
      (integral_form_monotone (coset_elem := 𝔥) (fun _ h => Submodule.mem_sup_left h) hw.2)⟩
  have schwarz_form_and_metric_smoothness : (0 : ℝ) ≤ X := X.cast_nonneg
  have triangular_action_conditions : (0 : ℝ) ≤ N₁ := N₁.cast_nonneg
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X + N₁ + 2 := ⟨_, rfl⟩
  have c0_prime_bound : 2 ≤ x := by linarith
  have x1 := one_le_two.trans c0_prime_bound
  have single_element_monomial := fun a => pow_nonneg (zero_le_one.trans x1) a
  have monomial_to_poly : ∀ {U : Set (matrix_over g ℚ)} {y : ℝ} {e a a' : ℕ}, bilinear_form_shift_operator.choice_admissibility U ((y + 2) ^ e) → 0 ≤ y →
      (y + 2) ^ e ≤ x ^ a → a ≤ a' → bilinear_form_shift_operator.choice_admissibility U (x ^ a') := fun h h0 h1 h2 =>
    (Z _ (by positivity)).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  have s1 := fun a => monomial_to_poly (a' := a + κ) ((H 𝔫 τ₁ n1).1 X r d) schwarz_form_and_metric_smoothness
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ a)
  have s2 := monomial_to_poly ((H 𝔨 τ₁ ((hd_one_one g τ₁).2.1 𝔨 a1).1).1 N₁ r d') triangular_action_conditions
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ ((κ + 2) * b))
  have cancellation_mod_three := monomial_to_poly ((Z _ (single_element_monomial _)).2.2 𝔫.toSubmodule 𝔫.toSubmodule (s1 0) (s1 0)).2.2 (single_element_monomial _)
    (up c0_prime_bound (single_element_monomial _) (by rw [zero_add]) b) (Nat.le_add_right _ κ)
  have existence_bound_nat_param := monomial_to_poly ((Z _ (single_element_monomial _)).2.2 𝔨.toSubmodule 𝔫.normalizer.toSubmodule s2 (by
    convert cancellation_mod_three using 1
    exact Set.ext fun A => 𝔫.mem_normalizer_iff A)).2.1 (single_element_monomial _) (up c0_prime_bound (single_element_monomial _) le_rfl b)
      (Nat.le_add_right _ κ)
  obtain ⟨N, bound_iterated, k_leq_R_bound⟩ := (H 𝔥 τ ((hd_one_one g τ).2.1 𝔥 ad).1).2 _ (single_element_monomial _)
    ((Z _ (single_element_monomial _)).2.2 𝔫.toSubmodule (𝔨 ⊓ 𝔫.normalizer).toSubmodule (s1 _) existence_bound_nat_param).1
  refine ⟨N, ⟨𝔥, ⟨ad, fun x hx y hy => ?_⟩, bound_iterated⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
    exact e ▸ add_mem (hm ha) (((h4 g).2.2.2.2 τ₁ hw.1).2 _ (sub_add_cancel (cast_to_complex τ₁) (cast_to_complex τ) ▸ add_mem
      (integral_form_monotone hm hw.2) ((h4 g).2.2.2.2 τ n.1).1.2.2) (a2 b hb.1 b' hb'.1))
  · exact_mod_cast hx ▸ k_leq_R_bound.trans (up c0_prime_bound (single_element_monomial _) le_rfl κ)

theorem lie_alg_bound_with_roots (h2 : symplectic_action_axiom) (h4 : analytic_coordinate_subalgebra) (h_sub_ne_zero : galois_gl_finite_fiber) (hd_one_one : axiom_dimension_formula) (h12 : axiom_equivariance) (total_scale : bilinear_form_shift_operator.submodule_operations_bound) (analytic_zeta_polynomial_dependence_result : form_preservation_diophantine)
    (existence_bound_lie_auxiliary : lie_algebra_growth_bound_property) {c : ℝ} (hc : 0 < c) (R : ∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ))
    {R₀ : ℕ} (hR : approximation_growth_bounds.growth_param_conditions R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) : ∃ κ : ℕ, κ ≤ approximation_growth_bounds.E 14 R₀ ∧
    ∀ (𝔫 : Lie g) τ τ₁ X N₁, compatible_tau_lie 𝔫 τ → 𝔫 ≤ minimal_sub_object τ → τ₁ ∈ shifted_set 𝔫 τ → valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔫) X →
      bound_predicate τ₁ N₁ → ∃ N, bound_predicate τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, β, H⟩ := lie_alg_bound_exponent_existence (g := g) h4 h_sub_ne_zero hd_one_one total_scale existence_bound_lie_auxiliary hc hR hκ hcR
  refine ⟨κ, β, fun 𝔫 τ τ₁ X N₁ n hm hw d x => ?_⟩
  obtain ⟨γ, r⟩ := R τ₁ hw.1
  have s := ((h2 g).2.1 γ).1
  obtain ⟨a1, a0, a2⟩ := h12 g _ s
  obtain ⟨𝔩, matrix_conjugate⟩ := a1 𝔫
  obtain ⟨-, a3, a_le_t_minus_invR_times_J_with_Q⟩ := a2 _ _ matrix_conjugate
  obtain ⟨ackermann_bound_by_A, -, -, iterate_ack_four_le_ack_six, -⟩ := a_le_t_minus_invR_times_J_with_Q τ n.1
  have u : IsUnit (omega_is_good γ.1).det := SymplecticGroup.symplectic_det s
  obtain ⟨N, bound_iterated, k_leq_R_bound⟩ := H 𝔩 _ _ X N₁ r (ackermann_bound_by_A n) (fun A hA => by
    have e : omega_is_good γ.1 * ((omega_is_good γ.1)⁻¹ * (A * omega_is_good γ.1)) * (omega_is_good γ.1)⁻¹ = A := by
      rw [mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    exact e ▸ ((a0 τ n.1).1 _).1 (hm ((matrix_conjugate _).2 (e.symm ▸ hA)))) (iterate_ack_four_le_ack_six.subset ⟨τ₁, hw, ((h2 g).1 _ _).symm⟩)
    (a3 γ rfl X d) ((analytic_zeta_polynomial_dependence_result g γ τ₁).1 N₁ x)
  have := (analytic_zeta_polynomial_dependence_result g γ⁻¹ _).1 N bound_iterated
  rw [(h2 g).1, ← (((h2 g).2.2.2 _ s).2 τ n.1).2.2 _ ((h2 g).2.1 γ⁻¹).1, ← int_to_rat_mul, approx_mul_inv, ring_hom_one_matrix_quadratic_form_bounds_2,
    ((h2 g).2.2.1 τ).1] at this
  exact ⟨N, this, k_leq_R_bound⟩

theorem conclusion_lie_lattice_entry_bounds_2 (h4 : analytic_coordinate_subalgebra) (hd_one_one : axiom_dimension_formula) (d1 : standard_and_rational_evaluation) (total_scale : bilinear_form_shift_operator.submodule_operations_bound) (existence_bound_lie_auxiliary : lie_algebra_growth_bound_property) (main_hypotheses_implication_lie_lattice_entry_bounds : derivation_commutator_bounds) : dual_lattice_point_bound_property :=
    fun g c hc R₀ hR hκ hcR => by
  obtain ⟨κ, h_beta_le_iterate, H⟩ := existence_bound_lie_auxiliary g c hc R₀ hR hκ hcR
  obtain ⟨b, beta_plus_one_le_iter, Z⟩ := total_scale (fin_g_coproduct g) _ (hR.E 1) (approximation_growth_bounds.card_sigma_le_bound hR hκ)
  rw [approximation_growth_bounds.E_add_cancel] at beta_plus_one_le_iter
  obtain ⟨-, ⟨𝔰, s1, -⟩, -, cancellation_mod_three, existence_bound_nat_param⟩ := h4 g
  refine ⟨(((b + 1 + 2) * b + b + 2) * b + κ + 2) * κ, approximation_growth_bounds.approximate_function (k := 13) hR (by have := approximation_growth_bounds.up (k := 13) beta_plus_one_le_iter; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound),
    fun 𝔩 τ N X r h d hX submatrix_2 => ?_⟩
  clear h_beta_le_iterate beta_plus_one_le_iter hcR hκ hR
  obtain ⟨𝔢, e1, -⟩ := cancellation_mod_three (approx_star (minimal_sub_object τ))
  obtain ⟨𝔷, integer_matrix_one, -⟩ := cancellation_mod_three (approx_star 𝔢)
  obtain ⟨m1, -⟩ := existence_bound_nat_param τ r.1
  have e2 : ∀ A, A ∈ 𝔢 ↔ cast_to_complex τ * toR A = toR A * cast_to_complex τ := fun A => (e1 A).trans
    ⟨fun h => (commutes_with_span (fun B hB => by rw [← toR_preserves_matrix_mul, h B hB, toR_preserves_matrix_mul]) m1.2.2).symm,
      fun h B hB => (centralizer_commutation_lie_lattice_entry_bounds h4 r.1 h hB).symm⟩
  have key : ∀ x ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule,
      ∀ y ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule, x * y - y * x ∈ 𝔩 := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    rw [show (a + b) * (a' + b') - (a' + b') * (a + b) = a * a' - a' * a by
      linear_combination (norm := noncomm_ring) (e1 b).1 hb.2.1 a' (h.2.1 ha') -
        (e1 b').1 hb'.2.1 a (h.2.1 ha) + (integer_matrix_one b).1 hb.2.2 b' hb'.2.1]
    exact 𝔩.lie_mem ha ha'
  let 𝔥 : Lie g := { 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule with
    lie_mem' := fun {x y} hx hy => Submodule.mem_sup_left (key x hx y hy) }
  have ad : good_sequence_properties 𝔥 τ := ⟨r.1, fun x hx => (s1 x).1 (sup_le (a := 𝔩.toSubmodule)
    (b := (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule) (c := 𝔰.toSubmodule) (fun A hA => (s1 A).2 (h.1.1.2.1 A hA)) (fun A hA => hA.1) hx), integral_form_monotone (coset_elem := 𝔥) (fun A hA => by
      obtain ⟨B, bound_iterated, k_leq_R_bound⟩ := (main_hypotheses_implication_lie_lattice_entry_bounds g τ r.1).2.2.2.1 𝔩 h A hA
      have := sub_mem hA (h.2.1 bound_iterated)
      exact Submodule.mem_sup.2 ⟨B, bound_iterated, A - B, ⟨(s1 _).2 (m1.2.1 _ this), (e2 _).2 k_leq_R_bound, (integer_matrix_one _).2
        fun C hC => ((e1 C).1 hC _ this).symm⟩, add_sub_cancel _ _⟩) m1.2.2⟩
  have schwarz_form_and_metric_smoothness := N.cast_nonneg.trans hX
  have c0_prime_bound : 2 ≤ X + 2 := by linarith
  have x1 := one_le_two.trans c0_prime_bound
  have single_element_monomial := fun a => pow_nonneg (zero_le_one.trans x1) a
  have monomial_to_poly : ∀ {U : Set (matrix_over g ℚ)} {y : ℝ} {a a' : ℕ}, bilinear_form_shift_operator.choice_admissibility U y → 0 ≤ y →
      y ≤ (X + 2) ^ a → a ≤ a' → bilinear_form_shift_operator.choice_admissibility U ((X + 2) ^ a') := fun h h0 h1 h2 =>
    (Z _ h0).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  replace submatrix_2 : bilinear_form_shift_operator.choice_admissibility (approx_star 𝔢) X := by
    convert submatrix_2 using 1
    refine Set.ext fun A => (e2 A).trans ?_
    change _ ↔ -cast_to_complex τ * toR A = toR A * -cast_to_complex τ
    rw [neg_mul, mul_neg, neg_inj]
  have t1 : bilinear_form_shift_operator.choice_admissibility (approx_star 𝔷) ((X + 2) ^ b) := by
    convert ((Z X schwarz_form_and_metric_smoothness).2.2 𝔢.toSubmodule ⊥ submatrix_2 fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (integer_matrix_one A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have t2 : bilinear_form_shift_operator.choice_admissibility (approx_star 𝔰) ((X + 2) ^ b) := by
    convert (Z X schwarz_form_and_metric_smoothness).2.1 _ (d1 g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * omega_is_good _ + omega_is_good _ * A = 0
    rw [← zero_sub, int_to_rat_sub, intEmbed_symplectic_form, show omega_is_good (0 : matrix_over g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, anti_commutes_with_J]
  have sum_bounded_by_next_growth := monomial_to_poly ((Z _ (single_element_monomial _)).2.2 𝔢.toSubmodule 𝔷.toSubmodule (monomial_to_poly (a := 1) submatrix_2 schwarz_form_and_metric_smoothness (by linarith)
    (Nat.le_add_left 1 b)) (monomial_to_poly t1 (single_element_monomial _) le_rfl b.le_succ)).2.1 (by positivity) (up c0_prime_bound (single_element_monomial _) le_rfl b)
    (Nat.le_add_right _ b)
  have opaque_implication_3 := monomial_to_poly ((Z _ (single_element_monomial _)).2.2 𝔰.toSubmodule (𝔢 ⊓ 𝔷).toSubmodule (monomial_to_poly t2 (single_element_monomial _) le_rfl
    (Nat.le_add_left b _)) sum_bounded_by_next_growth).2.1 (by positivity) (up c0_prime_bound (single_element_monomial _) le_rfl b) (Nat.le_add_right _ κ)
  obtain ⟨N', bound_iterated, k_leq_R_bound⟩ := (H 𝔥 τ ((hd_one_one g τ).2.1 𝔥 ad).1).2 _ (single_element_monomial _) ((Z _ (single_element_monomial _)).2.2 𝔩.toSubmodule
    (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule (monomial_to_poly ((H 𝔩 τ h.1.1).1 N r d) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ _)) opaque_implication_3).1
  exact ⟨N', ⟨𝔥, ⟨ad, fun x hx y hy => h.2.1 (key x hx y hy)⟩, bound_iterated⟩, k_leq_R_bound.trans (up c0_prime_bound (single_element_monomial _) le_rfl κ)⟩

theorem conclusion_lie_lattice_entry_bounds_3 (h2 : symplectic_action_axiom) (d1 : standard_and_rational_evaluation) (f1 : bilinear_form_shift_operator.solve_linear_system) : module_rank_bound_property := fun g M c 𝒯 b hM R₀ hR h_beta_le_iterate beta_plus_one_le_iter => by
  classical
  have galois_pullback_actions : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (separating_model_data g M → separating_model_data g M)) ×ˢ
    Fintype.piFinset fun _ : separating_model_data g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  have eval_rename_sum_exists : F.card ≤ (M ^ (2 * g)) ^ M ^ (2 * g) * (8 * M ^ 2) ^ M ^ (2 * g) := by
    simp only [F, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_piFinset, Finset.prod_const,
      Fintype.card_fin, Fintype.card_sum, ← two_mul]
    gcongr
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  refine ⟨F.card, eval_rename_sum_exists.trans (approximation_growth_bounds.le_one_of_le_enum hR (by repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)), fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := f1 k (separating_model_data g M × separating_model_data g M) (fun p => growth_factor_growth_sequence_moments M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * rational_theta_series M w.2 (w.1.1 p.2) / (w.1.2 p.1 * rational_theta_series M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, kappa_witness, v⟩ := m.val
      obtain ⟨π, ζ, integer_matrix_one, -, total_scale⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := total_scale τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff galois_pullback_actions.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 c0_prime_bound using fun c : separating_model_data g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (rational_theta_series M τ c) = κ / s * (ξ c / ζ (f c) * rational_theta_series M (multiplicative_action_instance γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using integer_matrix_one (f c)
        rw [c0_prime_bound] at this
        rw [s2, show σ (rational_theta_series M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), multiplicative_action_instance γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset galois_pullback_actions _).2 (by rw [div_pow, x1, integer_matrix_one, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [growth_factor_growth_sequence_moments, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero kappa_witness s0)]
  exact ⟨k₁, ⟨m.src, a1, a2 hζ, fun c₀ c => a_le_t_minus_invR_times_J_with_Q (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

end matrix_quadratic_form_bounds.gaussian_sum_period_domain.T
