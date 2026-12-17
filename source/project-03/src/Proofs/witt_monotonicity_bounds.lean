module
public import Proofs.rational_function_persistence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.V.number_field_p_adic_transfer
open bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)

private theorem dominates_tower.quartic_lower_bound {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

private theorem dominates_tower.iterate_linear_lower_bound_growth_function_bounds {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := hG.quartic_lower_bound x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

private theorem poly_degree_monotone_algebraic_independence_bounding {ι : Type} {P : MvPolynomial ι ℤ} {g g' : ℕ} (h : main_estimates_and_descent g P)
    (hg : g ≤ g') : main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem witt_bound_monotone_in_k {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type}
    {k k' : ℕ} (h : k ≤ k') :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 (k : ℝ) ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem witt_function_monotone_in_k {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}
    {k k' : ℕ} (r : tree_truncation_data p κ (computable_with_exp_bound K fun _ : ι => n)) (h : k ≤ k') :
    evaluation_submodule_bounded_height_framework p K n k r ≤ evaluation_submodule_bounded_height_framework p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (witt_bound_monotone_in_k h))

private theorem witt_condition_monotone_in_k_number_field_approximation_and_witt_vectors {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α}
    {u : α} {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ}
    (h : submodule_approximation_condition_number_field_p_adic_transfer_2 p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    submodule_approximation_condition_number_field_p_adic_transfer_2 p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, h_alg_indep_apply, h_extra_31, hH⟩ := h
  refine ⟨𝒳, h1.trans (witt_bound_monotone_in_k hk), h2, fun Q hQ => ?_, H, h_alg_indep_apply, h_extra_31,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (witt_function_monotone_in_k _ hk) _) (witt_bound_monotone_in_k hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, witt_bound_monotone_in_k hk hB,
    SetLike.le_def.1 (mul_le_mul' (witt_function_monotone_in_k _ hk) (witt_bound_monotone_in_k hk)) hB'⟩

private theorem monotonicity_in_degree_bound {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : ℤ}
    (h : number_field_data_structure_number_field_p_adic_transfer_2 den num k ρ J c z τ M) (hk : k ≤ k') (left_kernel_of_one_minus_eps : 0 ≤ J) :
    number_field_data_structure_number_field_p_adic_transfer_2 den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  positive_det_nonzero_entry := h.positive_det_nonzero_entry
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) left_kernel_of_one_minus_eps)⟩

private theorem one_le_denominator_bound (F : Type) [Field F] [NumberField F] : 1 ≤ discr_log_bound_height_bound_monomial_system F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  simp only [bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system]
  linarith

theorem main_result_instance_number_field_approximation_and_witt_vectors_4 : step_rational_variant := by
  intro a G G' reduce_polynomial_identity_to_S main_nonvanishing_estimate bound seq_elem γ α β σ _ _ _ _ den num e u n k d κ g Q r hσ hn hk hg
    hden hnum hr
  classical
  have hG := reduce_polynomial_identity_to_S.1
  have hmono := hG.1
  have h_det_nonzero := (bound γ α den g hden).1
  have log_abs_ideal_bound := fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, h_forall_b_y⟩ := main_nonvanishing_estimate n g hn
  set A : ℕ := k * (d * k * t + 1) with hA
  obtain ⟨E, k', desc_factor, hk'⟩ := h_forall_b_y k κ A
  set log2_color_count : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + d + A + A + κ + E + card γ + card α + card β + card σ ≤ log2_color_count := by
    omega
  obtain ⟨ρ, hρ, log_bound⟩ := seq_elem γ α β σ den num e u n (max k k') d A A κ E log2_color_count Q r hσ hn hsize
    (poly_degree_monotone_algebraic_independence_bounding hden (by omega)) (fun l => poly_degree_monotone_algebraic_independence_bounding (hnum l) (by omega)) hr
  have hg1 : 2 * g ≤ G g := by have := hG.iterate_linear_lower_bound_growth_function_bounds g; omega
  have height_of_pair_u_one : t ≤ G (G g) := ht.trans (hmono (by omega))
  have hg2 : g ≤ G (G g) := by
    have h1 := hG.iterate_linear_lower_bound_growth_function_bounds g
    have h2 := hG.iterate_linear_lower_bound_growth_function_bounds (G g)
    omega
  have coeff_map_2 : A ≤ G (G (G g)) := by
    refine le_trans ?_ (hG.quartic_lower_bound _)
    have transfer_prop_a : k ≤ G (G g) := by omega
    have modular_difference_expression_derivative : d ≤ G (G g) := by omega
    have h1 : d * k * t ≤ G (G g) * G (G g) * G (G g) :=
      Nat.mul_le_mul (Nat.mul_le_mul modular_difference_expression_derivative transfer_prop_a) height_of_pair_u_one
    have h2 : A ≤ G (G g) * (G (G g) * G (G g) * G (G g) + 1) :=
      Nat.mul_le_mul transfer_prop_a (by omega)
    refine h2.trans ?_
    set y := G (G g)
    nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]
  have hg3 : g ≤ G (G (G g)) := hg2.trans (by have := hG.iterate_linear_lower_bound_growth_function_bounds (G (G g)); omega)
  have w_iterated_growth : E + k' ≤ G (G (G (G (G g)))) := by
    refine desc_factor.trans (hmono ?_)
    have := hG.iterate_linear_lower_bound_growth_function_bounds (G (G (G g)))
    omega
  have h_iterated_bound_2 : log2_color_count ≤ G (G (G (G (G (G g))))) := by
    have h4 := hG.iterate_linear_lower_bound_growth_function_bounds (G (G (G g)))
    have h5 := hG.iterate_linear_lower_bound_growth_function_bounds (G (G (G (G g))))
    have reduction_coordinate_height_dichotomy := hG.iterate_linear_lower_bound_growth_function_bounds (G (G (G (G (G g)))))
    omega
  have h_derivation_bounds : G log2_color_count ≤ G' g := by
    refine (hmono h_iterated_bound_2).trans ?_
    refine le_trans ?_ (reduce_polynomial_identity_to_S.2 g)
    have z_sub_x_ne_zero := hG.iterate_linear_lower_bound_growth_function_bounds (G (G (G (G (G (G (G g)))))))
    have h7 := hG.iterate_linear_lower_bound_growth_function_bounds (G (G (G (G (G (G g))))))
    have h_sub_ne_zero := hG.iterate_linear_lower_bound_growth_function_bounds (G (G (G (G (G (G (G (G g))))))))
    have bilinear_vanishing_main_implication : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [bilinear_vanishing_main_implication]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G log2_color_count := by positivity
  have h_delta_bound_4 : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) h_derivation_bounds) h_delta_bound_4.le), ?_⟩
  intro F _ _ hd J γ' c z τ M hP hγ hnorm weighted_monomial_function
  have left_kernel_of_one_minus_eps : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((one_le_denominator_bound F).trans hP.discr)) h_delta_bound_4.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (Real.log_nonneg (le_max_left _ _)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have transition_matrix_existence : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine log_bound F hd J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (monotonicity_in_degree_bound hP (le_max_left _ _) left_kernel_of_one_minus_eps.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (A : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp h_mem_filter_snd s den_le_n
    exact witt_condition_monotone_in_k_number_field_approximation_and_witt_vectors (hk' p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (h_det_nonzero _ _) (fun l => log_abs_ideal_bound l _ _) den_le_n
      hτ (weighted_monomial_function p (lt_of_le_of_lt (le_max_left _ _) hp) h_mem_filter_snd s)) (le_max_right _ _)

end bounded_height_framework.V.four_distinct_indices
