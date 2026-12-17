module
public import Proofs.fast_growing_iterate_bounds
public import Proofs.polynomial_specialize_rename
public import Proofs.companion_matrix_content
public import Proofs.polynomial_coefficient_sums

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open MvPolynomial bounded_height_framework.V.number_field_p_adic_transfer bounded_height_framework.V.number_field_p_adic_transfer.polynomial_specialize_rename_compat
open size_bound_class.algebraic_sum_product_matrix (degree_of_sum content_mul_add_le height_le_mono)
open combined_six_hypotheses_bundle.auxiliary_singularity_bound (degree_of_rename height_neg_preserved)

namespace finsupp_degree_bounds

abbrev finsupp_degree_eq (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (finsupp_degree_eq σ κ) := (Finsupp.finite_of_degree_eq κ).to_subtype

noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (finsupp_degree_eq σ κ) := Fintype.ofFinite _

theorem finsupp_degree_eq_card_bound (σ : Type) [Fintype σ] (κ : ℕ) :
    Fintype.card (finsupp_degree_eq σ κ) ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  have h := Fintype.card_le_of_injective
    (fun b : finsupp_degree_eq σ κ => fun s : σ =>
      (⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩ : Fin (κ + 1)))
    (fun b b' h => Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s)))
  simpa [Fintype.card_fun, Fintype.card_fin] using h

theorem monomial_algebraic_independence_bounding_3 {τ : Type} (s : τ →₀ ℕ) : main_estimates_and_descent s.degree (monomial s (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial s one_ne_zero).trans_le (le_of_eq rfl), ?_⟩
  simpa [support_monomial] using Nat.one_le_two_pow

theorem degree_X_is_one {τ : Type} (i : τ) : main_estimates_and_descent 1 (X i : MvPolynomial τ ℤ) := by
  have h := monomial_algebraic_independence_bounding_3 (Finsupp.single i 1)
  rw [Finsupp.degree_single] at h
  exact h

theorem difference_increases_degree_bound {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g Q) :
    main_estimates_and_descent (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact degree_of_sum hP (height_neg_preserved hQ)

theorem opaque_bound_auxiliary_polynomial {γ α β σ μ : Type} (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) (a E g : ℕ) (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (hden : main_estimates_and_descent g den)
    (hnum : ∀ l, main_estimates_and_descent g (num l)) (ha : a ≤ g) (hE : E ≤ g) (h_nat_degree_bound_3 : ∀ i, (mon i).degree ≤ g)
    (q : β ⊕ Bool ⊕ μ × μ) : main_estimates_and_descent (2 * g + 4) (generator_system den num e u a E mon q) := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [generator_system]
    exact height_le_mono (by omega) (difference_increases_degree_bound (content_mul_add_le (degree_of_rename _ hden) (degree_X_is_one _))
      (height_le_mono (by omega) (degree_of_rename _ (hnum l))))
  · cases b
    · simp only [generator_system]
      exact height_le_mono (by omega) (difference_increases_degree_bound (height_le_mono (by omega : 1 ≤ 1 + g) (degree_X_is_one _))
        (content_mul_add_le (degree_X_is_one _) (degree_of_rename _ hden)))
    · simp only [generator_system]
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      have hm := monomial_algebraic_independence_bounding_3 ((Finsupp.single (Sum.inr (Sum.inl (Sum.inl u)) : γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) a) +
        Finsupp.single (Sum.inr (Sum.inr (Sum.inl 1))) E)
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hm
      exact height_le_mono (by omega) (difference_increases_degree_bound (height_le_mono (by omega : 1 ≤ 2 * g + 3) (degree_X_is_one _))
        (height_le_mono (by omega : a + E ≤ 2 * g + 3) hm))
  · simp only [generator_system]
    have h1 := content_mul_add_le (degree_X_is_one (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ))
      (degree_of_rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial_algebraic_independence_bounding_3 (mon i)))
    have h2 := content_mul_add_le (degree_X_is_one (Sum.inr (Sum.inr (Sum.inl 3)) : γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ))
      (degree_X_is_one (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ))
    have h3 := degree_of_sum (height_le_mono (by have := h_nat_degree_bound_3 i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (height_le_mono (by omega : 1 + 1 ≤ g + 1) h2)
    exact height_le_mono (by omega) (difference_increases_degree_bound (height_le_mono (by omega : 1 ≤ g + 1 + 1) (degree_X_is_one _)) h3)

section iterative_sequence_structure
variable {G : ℕ → ℕ} {b i j x y : ℕ}

theorem growing_sum_bound_finsupp_degree_bounds (h : good_function_structure_probabilistic_independence_bounds G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  h.l_function_monotone_under_subsets (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem growing_product_bound (h : good_function_structure_probabilistic_independence_bounds G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  h.matrix_mul_span_mem (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem growing_power_bound (h : good_function_structure_probabilistic_independence_bounds G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  h.two_pow_q_leq_C (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem growing_apply_bound (h : good_function_structure_probabilistic_independence_bounds G) (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := h.iterate_bound_apply_g hx

end iterative_sequence_structure

theorem geometric_partial_sum_bound_finsupp_degree_bounds (A W r : ℝ) (d B Q : ℕ) (Γ : ℕ → ℕ) (hΓ : ∀ j, Γ j = B * Q ^ j)
    (hB : A ≤ r / 4 * B) (hQ : W * d ≤ r / 4 * ((Q : ℝ) - 1)) (j : ℕ) :
    A + W * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j := by
  simp only [hΓ]
  have h_geom_sum : (∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1) = (Q : ℝ) ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, (Q : ℝ) ^ i := Finset.sum_nonneg fun i _ => by positivity
  push_cast
  rw [← Finset.mul_sum]
  have h_b_nonneg : (0 : ℝ) ≤ B := by positivity
  have hX : 0 ≤ (B : ℝ) * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i := by positivity
  calc A + W * d * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i)
      ≤ r / 4 * B + r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) := by
        have := mul_le_mul_of_nonneg_right hQ hX
        linarith
    _ = r / 4 * (B * (Q : ℝ) ^ j) := by
        rw [show r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) =
          r / 4 * B * ((∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1)) by ring, h_geom_sum]
        ring

theorem geometric_sum_linear_bound (B Q d : ℕ) (Γ : ℕ → ℕ) (hΓ : ∀ j, Γ j = B * Q ^ j) (hQ : 1 ≤ Q) :
    ∑ j ∈ Finset.range d, Γ j ≤ d * (B * Q ^ d) := by
  calc ∑ j ∈ Finset.range d, Γ j ≤ ∑ j ∈ Finset.range d, B * Q ^ d :=
        Finset.sum_le_sum fun j hj => by
          rw [hΓ]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ (Finset.mem_range.mp hj).le)
    _ = d * (B * Q ^ d) := by simp

theorem one_le_c_min_of_one_le_c_mul {c x y : ℝ} (hx : 1 ≤ c * x) (hy : 1 ≤ c * y) : 1 ≤ c * min x y := by
  rcases min_cases x y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption

theorem one_le_b_times_nested_mins {b g C E d N G : ℕ} {r ρ' : ℝ} (f1 : 1 ≤ b) (f2 : g * (4 * (C + 1)) ≤ b)
    (l_fixes_vector_c : 8 * E * d ^ 2 + 1 ≤ b) (bracket_mul_vec_commute_phi : G * (N + 1) ≤ b) (hr : 1 ≤ g * r) (hr0 : 0 < r) (h_one_le_rho_2 : 1 ≤ G * ρ')
    (h_rho_prime_pos : 0 < ρ') :
    1 ≤ (b : ℝ) * min (min 1 (r / (4 * (C + 1)))) (min (1 / (8 * E * d ^ 2 + 1)) (ρ' / (N + 1))) := by
  refine one_le_c_min_of_one_le_c_mul (one_le_c_min_of_one_le_c_mul ?_ ?_) (one_le_c_min_of_one_le_c_mul ?_ ?_)
  · have : (1 : ℝ) ≤ b := by exact_mod_cast f1
    linarith
  · have h2 : (g : ℝ) * (4 * (C + 1)) ≤ b := by exact_mod_cast f2
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right h2 hr0.le
    have h4 := mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ 4 * (C + 1))
    linarith
  · rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast l_fixes_vector_c
  · have h2 : (G : ℝ) * (N + 1) ≤ b := by exact_mod_cast bracket_mul_vec_commute_phi
    rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
    have h5 := mul_le_mul_of_nonneg_right h2 h_rho_prime_pos.le
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left h_one_le_rho_2 (by positivity : (0 : ℝ) ≤ N + 1)
    linarith

end finsupp_degree_bounds

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
