import Proofs.number_field_height_bounds_2
import Proofs.height_bound_estimates_2

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex matrix_quadratic_form_bounds NumberField
open good_triples_height.P (h_lift_zmod cyclic_vector_property_cartan_subalgebra_spectral height_bound_condition_valuation_equivalence_asymptotics matrix_block_inverse_formula height_automorphism_invariant)
variable {g r : ℕ}

lemma conjugate_orbit_bound (wt : flat_instance_indexed_norm_entropy_fiber) (h0 : quotient_ker_one_minus_sigma_mod_range) (k : vector_field_and_frame_conditions) [NumberField k] {x : ℂ} {σ₀ : ℂ ≃+* ℂ} (m : x ∈ k) (m' : σ₀ x ∈ k)
    (ne : σ₀ x ≠ x) {H : ℝ} (h : h_lift_zmod x ≤ H) : p_adic_condition k (fun O => ∃ σ, valuation_ring_contraction O σ ∧ σ₀ x = σ x) (3 * H + 1) := by
  have x0 : x ≠ 0 := fun z => ne (by simp [z])
  let z : Bool → k := fun b => cond b (⟨_, m'⟩ - ⟨x, m⟩) (⟨x, m⟩ : k)⁻¹
  have z0 : ∀ b, z b ≠ 0 := by
    rintro (_ | _)
    exacts [inv_ne_zero fun c => x0 (congrArg Subtype.val c), sub_ne_zero.2 fun c => ne (congrArg Subtype.val c)]
  refine ((wt k).1 Bool Finset.univ _ _ _ (fun b _ => (wt k).2.2.1 (z b) 1 (z0 b) one_pos) ?_).mono (fun _ x => x) ?_
  · rintro O - ⟨σ, s1, s2⟩
    by_cases c : x ∈ O
    · have := s1 x (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.elements_of_k_are_algebraic k m) c
      rw [← s2] at this
      exact ⟨true, Finset.mem_univ _, z true, this, (pow_one _).ge⟩
    · have : O.valuation x⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 ((O.valuation_le_one_iff x).not.2 c))
      exact ⟨false, Finset.mem_univ _, z false, this, (pow_one _).ge⟩
  · have f_i_nonzero : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
    have a := Height.logHeight₁_sub_le (⟨_, m'⟩ : k) ⟨x, m⟩
    rw [totalWeight_eq_finrank] at a
    have h1 := (div_le_iff₀ f_i_nonzero).1 ((matrix_block_inverse_formula h0 k ⟨x, m⟩).symm.trans_le h)
    have h2 := (div_le_iff₀ f_i_nonzero).1 ((matrix_block_inverse_formula h0 k ⟨_, m'⟩).symm.trans_le ((height_automorphism_invariant h0 σ₀ x).trans_le h))
    simp only [Fintype.sum_bool, Nat.cast_one, div_one, z, cond_true, cond_false, Height.logHeight₁_inv]
    rw [← add_div, div_le_iff₀ f_i_nonzero]
    nlinarith [Real.log_two_lt_d9]

lemma polynomial_substitution_degree_bound (h0 : quotient_ker_one_minus_sigma_mod_range) {κ κ' : Type} {x : κ → ℂ} {d R : ℕ} {t : ℝ} (α : κ' → κ →₀ ℕ) (h : cyclic_vector_property_cartan_subalgebra_spectral x d) (h' : height_bound_condition_valuation_equivalence_asymptotics x t) (t0 : 0 ≤ t)
    (hα : ∀ i, (α i).degree ≤ R) : cyclic_vector_property_cartan_subalgebra_spectral (monomial_two_var α x) d ∧ height_bound_condition_valuation_equivalence_asymptotics (monomial_two_var α x) (R * t) := by
  obtain ⟨k, _, a, b⟩ := h
  refine ⟨⟨k, inferInstance, a, fun i => prod_mem fun j _ => pow_mem (b j) _⟩, fun i => ?_⟩
  have e : monomial_two_var α x i = ((∏ j ∈ (α i).support, (⟨x j, b j⟩ : k) ^ α i j : k) : ℂ) := by simp [monomial_two_var, Finsupp.prod]
  rw [e, matrix_block_inverse_formula h0]
  refine (div_le_div_of_nonneg_right (Height.logHeight₁_prod_le _ _) (Nat.cast_nonneg _)).trans ?_
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum (g := fun j => (α i j : ℝ) * t) fun j _ => ?_).trans ?_
  · rw [Height.logHeight₁_pow, mul_div_assoc, ← matrix_block_inverse_formula h0]
    exact mul_le_mul_of_nonneg_left (h' j) (Nat.cast_nonneg _)
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finsupp.degree_apply _).symm.trans_le (hα i)) t0

lemma evaluation_invariance_under_equivalence {M : ℕ} {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲) {x y : coefficient_sum_type g r M → ℂ} (h : valid_params_probabilistic_independence_bounds x y) :
    scaling_factor_existence (monomial_two_var D.α y) = scaling_factor_existence (monomial_two_var D.α x) := by
  obtain ⟨s, s0, rfl⟩ := h
  have e : ∀ i, monomial_two_var D.α (s • x) i = s ^ (D.α i).degree * monomial_two_var D.α x i := fun i => by
    simp only [monomial_two_var, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  ext i
  rw [scaling_factor_existence, scaling_factor_existence, e, e, (D.hom i.1 i.2).1, mul_div_mul_left _ _ (pow_ne_zero _ s0)]

lemma main_inequality_bound_quadratic_form_packing_bounds {h H W : ℝ} {U Q c δ d : ℕ} (H0 : 0 ≤ H) (vanishing_propagation : 0 ≤ W) (q_bracket_bound : U + 2 * U * (5 + ((U ^ 3 + U) * W + 1)) + 2 ≤ Q)
    (pm_identity : δ ≤ Q * d) (ev_negation_identity : 2 * c + 2 + 1 ≤ Q) (e : U * δ + h + 2 ≤ (U + 2 * |(U : ℝ)| *
      (|Real.log 4 + Real.log (1 : ℕ) + H| + (3 * H + 1) + (U ^ 3 + U) * W + 1) + 2) * (δ : ℝ) ^ (2 * c + 2)) :
    h ≤ (Q * (d + H + 2)) ^ Q := by
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg U
  have bad_prime_condition : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have choice_cp_log_q_bound := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  rw [Nat.cast_one, Real.log_one, add_zero, abs_of_nonneg u0, abs_of_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) H0),
    add_assoc _ _ (1 : ℝ)] at e
  have edge_valuation_dichotomy : 0 ≤ ((U : ℝ) ^ 3 + U) * W + 1 := by positivity
  generalize ((U : ℝ) ^ 3 + U) * W + 1 = Z at *
  have a1 : U + 2 * U * (Real.log 4 + H + (3 * H + 1) + Z) + 2 ≤ Q * (d + H + 2) := by
    have bound_iterated := mul_le_mul_of_nonneg_right q_bracket_bound (show 0 ≤ d + H + 2 by positivity)
    have k_leq_R_bound := mul_nonneg (show 0 ≤ U + 2 * U * Z + 2 by positivity) (show 0 ≤ d + H + 1 by positivity)
    have card_le_two_pow_T := mul_le_mul_of_nonneg_left (show Real.log 4 + H + (3 * H + 1) ≤ 5 * (d + H + 2) by linarith) u0
    linarith
  have a2 : (δ : ℝ) ≤ Q * (d + H + 2) := (show (δ : ℝ) ≤ Q * d by exact_mod_cast pm_identity).trans (by gcongr; linarith)
  have a3 := e.trans (mul_le_mul a1 (pow_le_pow_left₀ (Nat.cast_nonneg _) a2 _) (by positivity) (by positivity))
  rw [← pow_succ'] at a3
  have := a3.trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le bad_prime_condition (by linarith)) ev_negation_identity)
  linarith [mul_nonneg u0 (Nat.cast_nonneg δ)]
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
