module
public import Auxiliary.witt_vector_map_commutes
public import Auxiliary.witt_vector_frobenius

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

namespace rank_bounded_filtration
def rank_bounded_subring (k : Type*) [Field k] (n m : ℕ) : step_function_structure_entropy_decomposition_determinant (MvPolynomial (V n) k) where
  F _ := (supported k {v : V n | v.2 ≤ m}).toSubring.toAddSubgroup
  one := Subalgebra.one_mem _
  mul := fun ha hb => Subalgebra.mul_mem _ ha hb

theorem filtration_membership_iff_support {m : ℕ} {x : ℤ} {P : MvPolynomial (V n) k} :
    P ∈ (rank_bounded_subring k n m).F x ↔ P ∈ supported k {v : V n | v.2 ≤ m} := Iff.rfl
theorem filtration_monotone_rank_bounded_filtration (m : ℕ) : Monotone (rank_bounded_subring k n m).F := by
  exact fun _ _ _ => le_rfl
theorem filtration_contains_constants (m : ℕ) (c : k) :
    algebraMap k (MvPolynomial (V n) k) c ∈ (rank_bounded_subring k n m).F 0 := by
  exact filtration_membership_iff_support.2 (Subalgebra.algebraMap_mem _ c)
theorem filtration_contains_variables {m : ℕ} {v : V n} (boolean_component_weight : v.2 ≤ m) (x : ℤ) :
    (X v : MvPolynomial (V n) k) ∈ (rank_bounded_subring k n m).F x := by
  exact filtration_membership_iff_support.2 (X_mem_supported.2 boolean_component_weight)
theorem filtration_witt_vector_property (m : ℕ) (i : Fin n) :
    coeff_in_filter_scaled (rank_bounded_subring k n m) 0 m (trivial_intertwining_iff_identity p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j hj
  rw [filtration_membership_iff_support]
  simp only [trivial_intertwining_iff_identity, WittVector.coeff_mk]
  split_ifs
  exacts [Subalgebra.one_mem _, X_mem_supported.2 hj]
private theorem filtration_witt_vector_general {Φ : step_function_structure_entropy_decomposition_determinant (MvPolynomial (V n) k)} {γ : ℤ} {m : ℕ} (e : Fin n → ℕ)
    (i0 i : Fin n) (h0 : (X (i, 0) : MvPolynomial (V n) k) ∈ Φ.F γ)
    (h1 : ∀ i, coeff_in_filter_scaled Φ 0 m (trivial_intertwining_iff_identity p fun j => (X (i, j) : MvPolynomial (V n) k))) :
    coeff_in_filter_scaled Φ γ m (p_adic_lift_bound p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have h := (coeff_in_filter_scaled.teichmuller_valuation (p := p) (m := m) h0).mul ((h1 i0).pow (e i))
  unfold p_adic_lift_bound
  split_ifs
  · simpa using h
  · simpa using h.mul (h1 i)
theorem filtration_witt_vector_explicit (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    coeff_in_filter_scaled (rank_bounded_subring k n m) 0 m (p_adic_lift_bound p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  exact filtration_witt_vector_general e i0 i (filtration_contains_variables (Nat.zero_le m) 0) (filtration_witt_vector_property m)
end rank_bounded_filtration

open rank_bounded_filtration in
theorem evaluation_preserves_support {m : ℕ} {z : Fin n → WittVector p (MvPolynomial (V n) k)}
    (hz : ∀ i, ∀ j ≤ m, (z i).coeff j ∈ supported k {v : V n | v.2 ≤ m})
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m}) :
    ev k (multiplicative_action_instance B z) P ∈ supported k {v : V n | v.2 ≤ m} := by
  have hz' : ∀ i, coeff_in_filter_scaled (rank_bounded_subring k n m) 0 m (z i) := fun i j hj => filtration_membership_iff_support.2 (hz i j hj)
  have h := step_function_structure_entropy_decomposition_determinant.valuation_filter_aeval_le (rank_bounded_subring k n m) (filtration_monotone_rank_bounded_filtration m) (filtration_contains_constants m) (fun _ : V n => (0 : ℤ))
    (fun v => (multiplicative_action_instance B z v.1).coeff v.2) 0 P (fun v h => by
      have := coeff_in_filter_scaled.multiplicative_action_instance (filtration_contains_constants (n := n) m) B hz' v.1 v.2 (mem_supported.1 hP h)
      rw [filtration_membership_iff_support] at this ⊢
      exact this) (fun a _ => by simp [Finsupp.weight_apply])
  rw [filtration_membership_iff_support] at h
  exact h
theorem witt_coefficients_in_support (m : ℕ) (i : Fin n) :
    ∀ j ≤ m, (teichm_ller_lift p k i).coeff j ∈ supported k {v : V n | v.2 ≤ m} := by
  intro j hj
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  exact X_mem_supported.2 hj
open rank_bounded_filtration in
theorem coeff_supported_in_bounded_set (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    ∀ j ≤ m, (p_adic_lift_bound p e i0 (X : V n → MvPolynomial (V n) k) i).coeff j ∈
      supported k {v : V n | v.2 ≤ m} := by
  exact fun j hj => filtration_membership_iff_support.1 (filtration_witt_vector_explicit m e i0 i j hj)
namespace rank_bounded_filtration
variable {s : ℕ}

theorem evaluation_in_filter (Φ : step_function_structure_entropy_decomposition_determinant (MvPolynomial (V n) k)) (hm : Monotone Φ.F)
    (hk : ∀ c : k, algebraMap k (MvPolynomial (V n) k) c ∈ Φ.F 0)
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p (MvPolynomial (V n) k))
    (hz : ∀ i m, coeff_in_filter_shifted Φ 1 m (z i)) {P : MvPolynomial (V n) k} (hP : mv_polynomial_weight_bounded (weight_times_exponent p) s P) :
    ev k (multiplicative_action_instance B z) P ∈ Φ.F s := by
  refine step_function_structure_entropy_decomposition_determinant.valuation_filter_aeval_le Φ hm hk (fun v => (weight_times_exponent p v : ℤ)) (fun v => (multiplicative_action_instance B z v.1).coeff v.2) s P
    (fun v _ => ?_) (weight_filtration_mem_iff.1 (mem_filter_iff_nat_val.2 hP))
  convert coeff_in_filter_shifted.multiplicative_action_instance hm hk B (fun i => hz i v.2) v.1 v.2 le_rfl using 2
  simp only [weight_times_exponent]
  push_cast
  ring
theorem algebraMap_in_filter_zero (u : V n → ℤ) (c : k) :
    algebraMap k (MvPolynomial (V n) k) c ∈ (weight_filtration_valuation_weight_filtration k u).F 0 := by
  rw [MvPolynomial.algebraMap_eq]
  exact constant_in_flag_zero u c
theorem teichmuller_variable_condition (m : ℕ) (i : Fin n) :
    coeff_in_filter_shifted (weight_filtration_valuation_weight_filtration k fun v : V n => (weight_with_prime_power p v : ℤ)) 0 m
      (trivial_intertwining_iff_identity p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j _
  simp only [trivial_intertwining_iff_identity, WittVector.coeff_mk]
  split_ifs with h
  · subst h
    simpa using (weight_filtration_valuation_weight_filtration k fun v : V n => (weight_with_prime_power p v : ℤ)).one
  · convert monomial_in_finite_support_set (R := k) (fun v : V n => (weight_with_prime_power p v : ℤ)) (i, j) using 2
    simp [weight_with_prime_power, h]
theorem constructed_poly_growth_condition (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    coeff_in_filter_shifted (weight_filtration_valuation_weight_filtration k fun v : V n => (weight_with_prime_power p v : ℤ)) 1 m
      (p_adic_lift_bound p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have hm := weighted_flag_monotone (R := k) (fun v : V n => (weight_with_prime_power p v : ℤ))
  have h1 : coeff_in_filter_shifted (weight_filtration_valuation_weight_filtration k fun v : V n => (weight_with_prime_power p v : ℤ)) 1 m
      (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) :=
    coeff_in_filter_scaled.toR hm (coeff_in_filter_scaled.teichmuller_valuation (by
      simpa [weight_with_prime_power] using monomial_in_finite_support_set (R := k) (fun v : V n => (weight_with_prime_power p v : ℤ)) (i, 0)))
  have h := coeff_in_filter_shifted.mul hm h1 (coeff_in_filter_shifted.pow hm (teichmuller_variable_condition m i0) (e i))
  unfold p_adic_lift_bound
  split_ifs
  · simpa using h
  · simpa using coeff_in_filter_shifted.mul hm h (teichmuller_variable_condition m i)
theorem negated_filter_variable_condition (m : ℕ) (i i_two_ge_one : Fin n) :
    coeff_in_filter_scaled (weight_filtration_valuation_weight_filtration k fun v : V n => -(w_is_grade_zero i v : ℤ)) 0 m
      (trivial_intertwining_iff_identity p fun j => (X (i_two_ge_one, j) : MvPolynomial (V n) k)) := by
  intro j _
  simp only [trivial_intertwining_iff_identity, WittVector.coeff_mk]
  split_ifs with h
  · simpa using (weight_filtration_valuation_weight_filtration k fun v : V n => -(w_is_grade_zero i v : ℤ)).one
  · convert monomial_in_finite_support_set (R := k) (fun v : V n => -(w_is_grade_zero i v : ℤ)) (i_two_ge_one, j) using 2
    simp [w_is_grade_zero, h]
theorem negated_filter_constructed_poly_condition (m : ℕ) (e : Fin n → ℕ) (i0 i i' : Fin n) :
    coeff_in_filter_scaled (weight_filtration_valuation_weight_filtration k fun v : V n => -(w_is_grade_zero i v : ℤ)) (if i' = i then -1 else 0) m
      (p_adic_lift_bound p e i0 (X : V n → MvPolynomial (V n) k) i') := by
  refine filtration_witt_vector_general e i0 i' ?_ (negated_filter_variable_condition m i)
  convert monomial_in_finite_support_set (R := k) (fun v : V n => -(w_is_grade_zero i v : ℤ)) (i', 0) using 2
  by_cases h : i' = i <;> simp [w_is_grade_zero, h]
end rank_bounded_filtration

open rank_bounded_filtration in
theorem evaluation_preserves_degree_bound_valuation_weight_filtration_3 (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k} {s : ℕ}
    (hP : mv_polynomial_weight_bounded (weight_times_exponent p) s P) : mv_polynomial_weight_bounded (weight_times_exponent p) s (ev k (multiplicative_action_instance B (teichm_ller_lift p k)) P) := by
  refine mem_filter_iff_nat_val.1 (evaluation_in_filter (weight_filtration_valuation_weight_filtration k fun v : V n => (weight_times_exponent p v : ℤ))
    (weighted_flag_monotone _) (algebraMap_in_filter_zero _) B _ (fun i m j _ => ?_) hP)
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  convert monomial_in_finite_support_set (R := k) (fun v : V n => (weight_times_exponent p v : ℤ)) (i, j) using 2
  simp only [weight_times_exponent]
  push_cast
  ring
open rank_bounded_filtration in
theorem evaluation_preserves_degree_bound_constructed (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 : Fin n)
    {P : MvPolynomial (V n) k} {s : ℕ} (hP : mv_polynomial_weight_bounded (weight_times_exponent p) s P) :
    mv_polynomial_weight_bounded (weight_with_prime_power p) s (ev k (multiplicative_action_instance B (p_adic_lift_bound p e i0 (X : V n → MvPolynomial (V n) k))) P) := by
  exact mem_filter_iff_nat_val.1 (evaluation_in_filter (weight_filtration_valuation_weight_filtration k fun v : V n => (weight_with_prime_power p v : ℤ))
    (weighted_flag_monotone _) (algebraMap_in_filter_zero _) B _ (fun i m => constructed_poly_growth_condition m e i0 i) hP)
open rank_bounded_filtration in
theorem valuation_transfer_between_evaluations (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 i : Fin n)
    {P : MvPolynomial (V n) k} {μ : ℕ} (hP : mv_polynomial_weight_lower_bound (weight_value_at p i) μ (ev k (multiplicative_action_instance B (teichm_ller_lift p k)) P)) :
    mv_polynomial_weight_lower_bound (w_is_grade_zero i) μ (ev k (multiplicative_action_instance B (p_adic_lift_bound p e i0 (X : V n → MvPolynomial (V n) k))) P) := by
  set c := p_adic_lift_bound p e i0 (X : V n → MvPolynomial (V n) k)
  have e1 : ev k (multiplicative_action_instance B c) P = ev k c (ev k (multiplicative_action_instance B (teichm_ller_lift p k)) P) := by
    rw [ev_commutes_with_alg_hom_graded_ideal_witt_constructions]
    simp only [witt_matrix_action_commutes_with_map, witt_variable_maps_to_component]
  have h := step_function_structure_entropy_decomposition_determinant.valuation_filter_aeval_le (weight_filtration_valuation_weight_filtration k fun v : V n => -(w_is_grade_zero i v : ℤ)) (weighted_flag_monotone _) (algebraMap_in_filter_zero _)
    (fun v : V n => -(weight_value_at p i v : ℤ)) (fun v => (c v.1).coeff v.2) (-(μ : ℤ))
    (ev k (multiplicative_action_instance B (teichm_ller_lift p k)) P) (fun v _ => by
      convert negated_filter_constructed_poly_condition (p := p) (k := k) v.2 e i0 i v.1 v.2 le_rfl using 2
      by_cases boolean_component_weight : v.1 = i <;> simp [weight_value_at, boolean_component_weight]) (weight_filtration_mem_iff.1 (mem_filter_iff_neg_val.2 hP))
  rw [e1]
  exact mem_filter_iff_neg_val.1 h
end valuation_weight_filtration
