import Proofs.lattice_linear_form
import Proofs.scaled_space_membership
import Proofs.weighted_valuation_polynomial

noncomputable section

namespace multivariate_polynomial_homogeneous.substitution_coefficient_estimates

open MvPolynomial valuation_weight_filtration

def up_succ_decomposition_operator_norm_indicator_properties {R : Type} [CommRing R] {s m : ℕ} (i₀ : Fin s) (η : Fin m → number_field_height_closure.mv_polynomial_indexed R s
    m) (M' : R)
    (N : ℕ) (Q : number_field_height_closure.mv_polynomial_indexed R s m) : number_field_height_closure.mv_polynomial_indexed R s m :=
  C (M' ^ N) * aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) Q

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem inverse_power_decomposition {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    (Φ : number_field_height_closure.filtered_ring K R s H) {M M' : R} {g : ℕ} (m_le_m_sq : M * M' = 1) (hM : M ∈ Φ.space
        g)
    (hM' : M' ∈ Φ.space g) (N d B : ℕ) (h₁ : N ≤ d + B) (h₂ : d ≤ N + B) :
    ∃ U ∈ Φ.space (g * B), M' ^ N = U * M' ^ d := by
  rcases le_total d N with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨M' ^ k, Φ.mono (by gcongr; omega) (power_in_scaled_space Φ hM' k), by rw [pow_add, mul_comm]⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨M ^ k, Φ.mono (by gcongr; omega) (power_in_scaled_space Φ hM k), ?_⟩
    rw [pow_add, mul_left_comm, ← mul_pow, m_le_m_sq, one_pow, mul_one]

private theorem weight_const_pow_prod {R σ τ : Type} [CommRing R] (w : σ → ℕ) (a : R) (b : σ →₀ ℕ) :
    (C (a ^ Finsupp.weight w b) : MvPolynomial τ R) = b.prod fun v e => C (a ^ w v) ^ e := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, smul_eq_mul, ← map_pow,
    ← map_prod, ← pow_mul, Finset.prod_pow_eq_pow_sum, Nat.mul_comm]

private theorem weight_as_integer_sum {σ : Type} (w : σ → ℕ) (b : σ →₀ ℕ) :
    (Finsupp.weight w b : ℤ) = ∑ v ∈ b.support, (b v : ℤ) * w v := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem weighted_sum_of_powers (p : ℕ) {s m : ℕ} (r : Fin s → ℤ) (v : Fin s × Fin m) :
    ∑ i, r i * (number_field_height_closure.modified_weight p i v : ℤ) = r v.1 * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [number_field_height_closure.modified_weight, mul_ite]

private theorem support_weight_identity (p : ℕ) {s m : ℕ} (α g : ℕ) (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    ∑ v ∈ b.support, (b v : ℤ) *
        ((α * ((v.2 : ℕ) + 1) - degree_weight_function_witt_verschiebung_filtration g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) =
      α * (Finsupp.weight (number_field_height_closure.secondary_exponent p) b : ℤ) -
        ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * (Finsupp.weight (number_field_height_closure.modified_weight p i) b : ℤ) := by
  simp only [weight_as_integer_sum, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * ((b v : ℤ) * (number_field_height_closure.modified_weight p i v : ℤ)) =
      (b v : ℤ) * ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * (number_field_height_closure.modified_weight p i v : ℤ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, weighted_sum_of_powers p (fun i => (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ)) v]
  simp only [number_field_height_closure.secondary_exponent]
  push_cast
  ring

private theorem filtration_membership_of_substituted_poly {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : number_field_height_closure.filtered_ring K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m →
        number_field_height_closure.mv_polynomial_indexed R s m) (Q : number_field_height_closure.mv_polynomial_indexed R s m)
    (m_le_m_sq : M * M' = 1) (hM : M ∈ Φ.space g) (hM' : M' ∈ Φ.space g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, polynomial_support_condition p K Φ g α i₀
      ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (h_approx_cond : ∀ b ∈ Q.support, weight_condition_substitution_coefficient_estimates p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) (α : ℕ)
    (hα : α ≥ 8 * g) :
    polynomial_support_condition p K Φ g α i₀ ((D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
      ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m))
      (up_succ_decomposition_operator_norm_indicator_properties i₀ η M' (l * p ^ m) Q) := by
  set Ψ := graded_ideal_def p K Φ m g α i₀
  let φ : Fin s × Fin m → number_field_height_closure.mv_polynomial_indexed R s m := fun v => if v.1 = i₀ then η v.2 else X v
  let total_cost_group_permutation_cost_bounds : Fin s × Fin m → ℤ := fun v =>
    (α * ((v.2 : ℕ) + 1) - degree_weight_function_witt_verschiebung_filtration g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)
  have h_homogeneous_2 : ∀ v, C (M' ^ number_field_height_closure.modified_weight p i₀ v) * φ v ∈ Ψ.F (total_cost_group_permutation_cost_bounds v) := by
    intro v
    by_cases boolean_component_weight : v.1 = i₀
    · have h := (graded_ideal_membership_iff Φ m g α i₀ _ _).mpr (hη α hα v.2)
      simp only [φ, total_cost_group_permutation_cost_bounds, number_field_height_closure.modified_weight, degree_weight_function_witt_verschiebung_filtration, boolean_component_weight]
      exact_mod_cast h
    · simpa [φ, total_cost_group_permutation_cost_bounds, number_field_height_closure.modified_weight, boolean_component_weight] using variable_in_graded_degree Φ m g α i₀ v
  rw [← graded_ideal_membership_iff Φ m, up_succ_decomposition_operator_norm_indicator_properties, Q.as_sum, map_sum, Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  obtain ⟨h_scaled_bound_7, hwt, -⟩ := h_approx_cond b hb
  obtain ⟨U, hU, h_decomposition_3⟩ := inverse_power_decomposition Φ m_le_m_sq hM hM' (l * p ^ m)
    (Finsupp.weight (number_field_height_closure.modified_weight p i₀) b) (c * p ^ m)
        (by zify; linarith [(abs_le.mp (h_scaled_bound_7 i₀)).1])
    (by zify; linarith [(abs_le.mp (h_scaled_bound_7 i₀)).2])
  have heq : C (M' ^ (l * p ^ m)) * aeval φ (monomial b (Q.coeff b)) =
      C (Q.coeff b) * C U * b.prod
          fun v e => (C (M' ^ number_field_height_closure.modified_weight p i₀ v) * φ v) ^ e := by
    simp only [aeval_monomial, algebraMap_eq, mul_pow, Finsupp.prod_mul,
      ← weight_const_pow_prod (τ := Fin s × Fin m) (number_field_height_closure.modified_weight p i₀) M' b, h_decomposition_3, map_mul]
    ring
  have hle : (D : ℤ) + ((g * (c * p ^ m) : ℕ) : ℤ) + ∑ v ∈ b.support, (b v : ℤ) * total_cost_group_permutation_cost_bounds v ≤
      (D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
        ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) := by
    rw [support_weight_identity p α g i₀ b]
    have h1 : (α : ℤ) * (Finsupp.weight (number_field_height_closure.secondary_exponent p) b : ℤ) ≤ α * w₀ := by gcongr
    have h2 : ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) ≤
        ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * (Finsupp.weight (number_field_height_closure.modified_weight p i) b : ℤ) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (h_scaled_bound_7 i)).1]) (by positivity)
    push_cast
    linarith
  rw [heq]
  exact graded_ideal_monotone Φ m g α i₀ hle <| Ψ.mul (Ψ.mul
    (constant_in_graded_degree Φ m g α i₀ D _ (hD b)) (constant_in_graded_degree Φ m g α i₀ _ U hU))
    (valuation_product_sum Ψ b.support _ _ fun v _ => valuation_power_mul_multivariate_polynomial_homogeneous Ψ (h_homogeneous_2 v) (b v))

theorem substituted_poly_coefficient_filtration {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : number_field_height_closure.filtered_ring K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m →
        number_field_height_closure.mv_polynomial_indexed R s m) (Q : number_field_height_closure.mv_polynomial_indexed R s m)
    (m_le_m_sq : M * M' = 1) (hM : M ∈ Φ.space g) (hM' : M' ∈ Φ.space g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, polynomial_support_condition p K Φ g α i₀
      ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (h_approx_cond : ∀ b ∈ Q.support, weight_condition_substitution_coefficient_estimates p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) :
    mv_polynomial_weight_bounded (number_field_height_closure.secondary_exponent p) w₀ (up_succ_decomposition_operator_norm_indicator_properties i₀ η M' (l * p ^ m) Q) ∧
      ∀ y ≥ c, ∀ b, weight_condition_substitution_coefficient_estimates p l y w₀ b →
        (up_succ_decomposition_operator_norm_indicator_properties i₀ η M' (l * p ^ m) Q).coeff b ∈ Φ.space (D + 25 * g * s * y * p ^ m) := by
  have key := filtration_membership_of_substituted_poly Φ i₀ η Q m_le_m_sq hM hM' hη h_approx_cond hD
  refine ⟨fun b hb => ?_, fun y hy b hb => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    set Z : ℤ := (D : ℤ) + g * (c * (p : ℤ) ^ m) -
        ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
        ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * (Finsupp.weight (number_field_height_closure.modified_weight p i) b : ℤ)
    refine (MvPolynomial.mem_support_iff.mp hb) ((key (8 * g + Z.toNat + 1) (by omega) b).1 ?_)
    have morphism_evaluation_at_points : Z ≤ (Z.toNat : ℤ) := Int.self_le_toNat Z
    have hw : (w₀ : ℤ) + 1 ≤ (Finsupp.weight (number_field_height_closure.secondary_exponent p) b : ℤ) := by omega
    have H_product_rule : ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * ((w₀ : ℤ) + 1) ≤
        ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * (Finsupp.weight (number_field_height_closure.secondary_exponent p) b : ℤ) :=
            by gcongr
    simp only [lattice_linear_form]
    push_cast at H_product_rule ⊢
    linarith [Nat.cast_nonneg (α := ℤ) g]
  · refine Φ.mono (Int.toNat_le.mpr ?_) (key (8 * g) le_rfl b).2
    obtain ⟨h_scaled_bound_7, -, exists_lift_with_decomposition⟩ := hb
    have hs : (1 : ℤ) ≤ s := by have := Fin.pos i₀; omega
    have h_smul_eq : (c : ℤ) ≤ y := by exact_mod_cast hy
    have hsum : ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * (Finsupp.weight (number_field_height_closure.modified_weight p i) b : ℤ) ≤
        ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
      have hc : ∑ _i : Fin s, (8 * g * ((y + c) * (p : ℤ) ^ m) : ℤ) =
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by simp
      rw [← hc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hr : (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) ≤ 8 * g := by
        unfold degree_weight_function_witt_verschiebung_filtration; split_ifs <;> push_cast <;> linarith
      have hd := (abs_le.mp (h_scaled_bound_7 i)).2
      have h1 := mul_le_mul_of_nonneg_left (show (Finsupp.weight (number_field_height_closure.modified_weight p i) b : ℤ)
          -
        ((l : ℤ) - c) * (p : ℤ) ^ m ≤ (y + c) * (p : ℤ) ^ m by linarith)
        (show (0 : ℤ) ≤ degree_weight_function_witt_verschiebung_filtration g i₀ i by positivity)
      have h2 := mul_le_mul_of_nonneg_right hr
        (show (0 : ℤ) ≤ (y + c) * (p : ℤ) ^ m by positivity)
      linarith
    have hW : (w₀ : ℤ) ≤ Finsupp.weight (number_field_height_closure.secondary_exponent p) b + y * (p : ℤ) ^ m :=
        by exact_mod_cast exists_lift_with_decomposition
    have e1 := mul_le_mul_of_nonneg_left
      (show (w₀ : ℤ) - Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ y * (p : ℤ) ^ m by linarith)
      (show (0 : ℤ) ≤ 8 * g by positivity)
    have e2 : (g : ℤ) * (c * (p : ℤ) ^ m) ≤ g * (y * (p : ℤ) ^ m) := by gcongr
    have eval_rename_sum_inr_eq_aeval_map : (s : ℤ) * (8 * g * ((y + c) * (p : ℤ) ^ m)) ≤
        s * (8 * g * ((y + y) * (p : ℤ) ^ m)) := by gcongr
    have bounded_rational_projection_from_linear_map : (g : ℤ) * (y * (p : ℤ) ^ m) * 9 ≤ g * (y * (p : ℤ) ^ m) * 9 * s := by
      have : (0 : ℤ) ≤ g * (y * (p : ℤ) ^ m) * 9 := by positivity
      nlinarith
    simp only [lattice_linear_form]
    push_cast at hsum ⊢
    linarith

end multivariate_polynomial_homogeneous.substitution_coefficient_estimates
