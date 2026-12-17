module
public import Proofs.fast_growing_iterate_bounds
public import Proofs.polynomial_specialize_rename
public import Proofs.companion_matrix_content
public import Proofs.polynomial_coefficient_sums

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.primcodable_structure.matrix_word_data
open MvPolynomial bounded_height_framework_2.V.number_field_p_adic_transfer bounded_height_framework_2.V.number_field_p_adic_transfer.polynomial_specialize_rename_compat
open size_bound_class.algebraic_sum_product_matrix (degree_add_height_degree_bounds_2 coeff_bound_mul_coefficient_bound_shift poly_degree_monotone_algebraic_independence_bounding)
open height_bound_implication_chain.auxiliary_singularity_bound (height_rename_height_degree_bounds_2 degree_neg_height_degree_bounds_2)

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

theorem monomial_algebraic_independence_bounding_3 {τ : Type} (s : τ →₀ ℕ) : bounded_height_number_field_conditions s.degree (monomial s (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial s one_ne_zero).trans_le (le_of_eq rfl), ?_⟩
  simpa [support_monomial] using Nat.one_le_two_pow

theorem coeff_bound_variable_coefficient_bound_shift {τ : Type} (i : τ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial τ ℤ) := by
  have h := monomial_algebraic_independence_bounding_3 (Finsupp.single i 1)
  rw [Finsupp.degree_single] at h
  exact h

theorem difference_increases_degree_bound {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g Q) :
    bounded_height_number_field_conditions (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact degree_add_height_degree_bounds_2 hP (degree_neg_height_degree_bounds_2 hQ)

theorem opaque_bound_auxiliary_polynomial {γ α β σ μ : Type} (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) (a E g : ℕ) (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (hden : bounded_height_number_field_conditions g den)
    (hnum : ∀ l, bounded_height_number_field_conditions g (num l)) (ha : a ≤ g) (hE : E ≤ g) (h_nat_degree_bound_3 : ∀ i, (mon i).degree ≤ g)
    (q : β ⊕ Bool ⊕ μ × μ) : bounded_height_number_field_conditions (2 * g + 4) (generator_system den num e u a E mon q) := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [generator_system]
    exact poly_degree_monotone_algebraic_independence_bounding (by omega) (difference_increases_degree_bound (coeff_bound_mul_coefficient_bound_shift (height_rename_height_degree_bounds_2 _ hden) (coeff_bound_variable_coefficient_bound_shift _))
      (poly_degree_monotone_algebraic_independence_bounding (by omega) (height_rename_height_degree_bounds_2 _ (hnum l))))
  · cases b
    · simp only [generator_system]
      exact poly_degree_monotone_algebraic_independence_bounding (by omega) (difference_increases_degree_bound (poly_degree_monotone_algebraic_independence_bounding (by omega : 1 ≤ 1 + g) (coeff_bound_variable_coefficient_bound_shift _))
        (coeff_bound_mul_coefficient_bound_shift (coeff_bound_variable_coefficient_bound_shift _) (height_rename_height_degree_bounds_2 _ hden)))
    · simp only [generator_system]
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      have hm := monomial_algebraic_independence_bounding_3 ((Finsupp.single (Sum.inr (Sum.inl (Sum.inl u)) : γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ) a) +
        Finsupp.single (Sum.inr (Sum.inr (Sum.inl 1))) E)
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hm
      exact poly_degree_monotone_algebraic_independence_bounding (by omega) (difference_increases_degree_bound (poly_degree_monotone_algebraic_independence_bounding (by omega : 1 ≤ 2 * g + 3) (coeff_bound_variable_coefficient_bound_shift _))
        (poly_degree_monotone_algebraic_independence_bounding (by omega : a + E ≤ 2 * g + 3) hm))
  · simp only [generator_system]
    have h1 := coeff_bound_mul_coefficient_bound_shift (coeff_bound_variable_coefficient_bound_shift (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ))
      (height_rename_height_degree_bounds_2 (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial_algebraic_independence_bounding_3 (mon i)))
    have h2 := coeff_bound_mul_coefficient_bound_shift (coeff_bound_variable_coefficient_bound_shift (Sum.inr (Sum.inr (Sum.inl 3)) : γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ))
      (coeff_bound_variable_coefficient_bound_shift (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ variable_index_type_number_field_p_adic_transfer α β μ))
    have h3 := degree_add_height_degree_bounds_2 (poly_degree_monotone_algebraic_independence_bounding (by have := h_nat_degree_bound_3 i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (poly_degree_monotone_algebraic_independence_bounding (by omega : 1 + 1 ≤ g + 1) h2)
    exact poly_degree_monotone_algebraic_independence_bounding (by omega) (difference_increases_degree_bound (poly_degree_monotone_algebraic_independence_bounding (by omega : 1 ≤ g + 1 + 1) (coeff_bound_variable_coefficient_bound_shift _)) h3)

section step_finite_decomposition
variable {G : ℕ → ℕ} {b i j x y : ℕ}

theorem growing_sum_bound_finsupp_degree_bounds (h : good_basis_data G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem growing_product_bound (h : good_basis_data G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  h.valuation_mul_mono (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem growing_power_bound (h : good_basis_data G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  h.two_pow_q_le_C (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem growing_apply_bound (h : good_basis_data G) (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := h.iterate_bound_apply_g hx

end step_finite_decomposition

theorem geometric_series_bound_iterate_growth_coefficient (A W r : ℝ) (d B Q : ℕ) (Γ : ℕ → ℕ) (hΓ : ∀ j, Γ j = B * Q ^ j)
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
    (pair_three_eq_not : 8 * E * d ^ 2 + 1 ≤ b) (pair_four_eq_and : G * (N + 1) ≤ b) (hr : 1 ≤ g * r) (hr0 : 0 < r) (h_one_le_rho : 1 ≤ G * ρ')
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
    exact_mod_cast pair_three_eq_not
  · have h2 : (G : ℝ) * (N + 1) ≤ b := by exact_mod_cast pair_four_eq_and
    rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
    have h5 := mul_le_mul_of_nonneg_right h2 h_rho_prime_pos.le
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left h_one_le_rho (by positivity : (0 : ℝ) ≤ N + 1)
    linarith

end finsupp_degree_bounds

end bounded_height_framework_2.V.primcodable_structure.matrix_word_data
