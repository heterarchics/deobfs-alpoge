module
public import Auxiliary.witt_vector_map_ev
public import Auxiliary.witt_vector_teichmuller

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

theorem rank_bounded_subring_membership {m : ℕ} {x : ℤ} {P : MvPolynomial (V n) k} :
    P ∈ (rank_bounded_subring k n m).F x ↔ P ∈ supported k {v : V n | v.2 ≤ m} := Iff.rfl

theorem rank_bounded_subring_monotone (m : ℕ) : Monotone (rank_bounded_subring k n m).F := fun _ _ _ => le_rfl

theorem scalars_in_zero_filtration (m : ℕ) (c : k) : algebraMap k (MvPolynomial (V n) k) c ∈ (rank_bounded_subring k n m).F 0 :=
  (supported k _).algebraMap_mem c

theorem variables_in_filtration {m : ℕ} {v : V n} (boolean_component_weight : v.2 ≤ m) (x : ℤ) :
    (X v : MvPolynomial (V n) k) ∈ (rank_bounded_subring k n m).F x :=
  rank_bounded_subring_membership.2 (X_mem_supported.2 boolean_component_weight)

theorem frobenius_twist_on_generator (m : ℕ) (i : Fin n) :
    coeff_in_filter_scaled (rank_bounded_subring k n m) 0 m (unit_witt_vector p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j hj
  by_cases h : j = 0
  · simp only [unit_witt_vector, WittVector.coeff_mk, h, if_true]
    exact (rank_bounded_subring k n m).one |> fun h1 => by simpa using h1
  · simp only [unit_witt_vector, WittVector.coeff_mk, h, if_false]
    exact variables_in_filtration hj _

theorem frobenius_twist_on_derivative (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    coeff_in_filter_scaled (rank_bounded_subring k n m) 0 m (adjoin_subalgebra p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have h1 : coeff_in_filter_scaled (rank_bounded_subring k n m) 0 m (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) :=
    coeff_in_filter_scaled.witt_vector_predicate_teichmuller (variables_in_filtration (Nat.zero_le m) 0)
  have h2 := coeff_in_filter_scaled.pow (frobenius_twist_on_generator (p := p) (k := k) m i0) (e i)
  have h3 : coeff_in_filter_scaled (rank_bounded_subring k n m) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else unit_witt_vector p fun j => X (i, j)) := by
    split_ifs
    · exact coeff_in_filter_scaled.multiset_nil
    · exact frobenius_twist_on_generator m i
  have := coeff_in_filter_scaled.mul (coeff_in_filter_scaled.mul h1 h2) h3
  simpa [adjoin_subalgebra] using this

end rank_bounded_filtration

open rank_bounded_filtration in
theorem evaluation_preserves_support_bound {m : ℕ} {z : Fin n → WittVector p (MvPolynomial (V n) k)}
    (hz : ∀ i, ∀ j ≤ m, (z i).coeff j ∈ supported k {v : V n | v.2 ≤ m})
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m}) :
    ev k (base_tag_true B z) P ∈ supported k {v : V n | v.2 ≤ m} := by
  have hz' : ∀ i, coeff_in_filter_scaled (rank_bounded_subring k n m) 0 m (z i) := fun i j hj => rank_bounded_subring_membership.2 (hz i j hj)
  have hact := fun i => coeff_in_filter_scaled.base_tag_true (scalars_in_zero_filtration m) B hz' i
  have : ev k (base_tag_true B z) P ∈ (rank_bounded_subring k n m).F 0 := by
    refine step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_bounded_weight (rank_bounded_subring k n m) (rank_bounded_subring_monotone m) (scalars_in_zero_filtration m) (fun _ => 0) _ 0 P ?_ ?_
    · intro v boolean_component_weight
      have global_presentation_existence_conjecture_trivial : v.2 ≤ m := (mem_supported.1 hP) boolean_component_weight
      exact rank_bounded_subring_membership.2 (rank_bounded_subring_membership.1 (hact v.1 v.2 global_presentation_existence_conjecture_trivial))
    · intro a _; simp [Finsupp.weight_apply]
  exact rank_bounded_subring_membership.1 this

theorem witt_vector_generator_coefficients_supported (m : ℕ) (i : Fin n) :
    ∀ j ≤ m, (teichm_ller_lift p k i).coeff j ∈ supported k {v : V n | v.2 ≤ m} := by
  intro j hj
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  exact X_mem_supported.2 hj

open rank_bounded_filtration in
theorem divided_power_coefficients_supported (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    ∀ j ≤ m, (adjoin_subalgebra p e i0 (X : V n → MvPolynomial (V n) k) i).coeff j ∈
      supported k {v : V n | v.2 ≤ m} := fun j hj =>
  rank_bounded_subring_membership.1 (frobenius_twist_on_derivative m e i0 i j hj)

namespace rank_bounded_filtration
variable {s : ℕ}

theorem evaluation_in_filter_for_monotone_filter (Φ : step_function_structure_entropy_decomposition_determinant (MvPolynomial (V n) k)) (hm : Monotone Φ.F)
    (hk : ∀ c : k, algebraMap k (MvPolynomial (V n) k) c ∈ Φ.F 0)
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p (MvPolynomial (V n) k))
    (hz : ∀ i m, coeff_in_filter_shifted Φ 1 m (z i)) {P : MvPolynomial (V n) k} (hP : mv_polynomial_weight_bounded (weight_times_exponent p) s P) :
    ev k (base_tag_true B z) P ∈ Φ.F s := by
  refine step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_bounded_weight Φ hm hk (fun v => (weight_times_exponent p v : ℤ)) _ s P ?_ ?_
  · intro v _
    have := coeff_in_filter_shifted.base_tag_true hm hk B (fun i => hz i v.2) v.1 v.2 le_rfl
    convert this using 2
    simp only [weight_times_exponent]; push_cast; ring
  · intro a ha
    rw [weight_nat_to_int_cast (w := weight_times_exponent p)]
    exact_mod_cast hP a ha

theorem algebra_map_in_weight_filter (u : V n → ℤ) (c : k) :
    algebraMap k (MvPolynomial (V n) k) c ∈ (weight_filtration_valuation_weight_filtration k u).F 0 := by
  rw [algebraMap_eq]; exact constant_in_weight_filtration_zero u c

theorem generator_in_weight_filter (m : ℕ) (i : Fin n) :
    coeff_in_filter_shifted (weight_filtration_valuation_weight_filtration k fun v : V n => (weight_with_prime_power p v : ℤ)) 0 m
      (unit_witt_vector p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [unit_witt_vector, WittVector.coeff_mk, if_true]
    simpa using (weight_filtration_valuation_weight_filtration k fun v : V n => (weight_with_prime_power p v : ℤ)).one
  · simp only [unit_witt_vector, WittVector.coeff_mk, h, if_false]
    convert variable_in_weight_filtration_valuation_weight_filtration (R := k) (fun v : V n => (weight_with_prime_power p v : ℤ)) (i, j) using 2
    simp [weight_with_prime_power, h]

theorem divided_power_in_weight_filter (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    coeff_in_filter_shifted (weight_filtration_valuation_weight_filtration k fun v : V n => (weight_with_prime_power p v : ℤ)) 1 m
      (adjoin_subalgebra p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have hm := weight_filtration_monotone (R := k) fun v : V n => (weight_with_prime_power p v : ℤ)
  have h1 : coeff_in_filter_shifted (weight_filtration_valuation_weight_filtration k fun v : V n => (weight_with_prime_power p v : ℤ)) 1 m
      (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) := by
    refine coeff_in_filter_scaled.toR hm (coeff_in_filter_scaled.witt_vector_predicate_teichmuller ?_)
    convert variable_in_weight_filtration_valuation_weight_filtration (R := k) (fun v : V n => (weight_with_prime_power p v : ℤ)) (i, 0) using 2
    simp [weight_with_prime_power]
  have h2 := coeff_in_filter_shifted.pow hm (generator_in_weight_filter (p := p) (k := k) m i0) (e i)
  have h3 : coeff_in_filter_shifted (weight_filtration_valuation_weight_filtration k fun v : V n => (weight_with_prime_power p v : ℤ)) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else unit_witt_vector p fun j => X (i, j)) := by
    split_ifs
    · exact coeff_in_filter_scaled.toR hm coeff_in_filter_scaled.multiset_nil
    · exact generator_in_weight_filter m i
  have := coeff_in_filter_shifted.mul hm (coeff_in_filter_shifted.mul hm h1 h2) h3
  simpa [adjoin_subalgebra] using this

theorem negated_weight_generator_membership (m : ℕ) (i choice_I2_lower_bound : Fin n) :
    coeff_in_filter_scaled (weight_filtration_valuation_weight_filtration k fun v : V n => -(kronecker_delta_index i v : ℤ)) 0 m
      (unit_witt_vector p fun j => (X (choice_I2_lower_bound, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [unit_witt_vector, WittVector.coeff_mk, if_true]
    simpa using (weight_filtration_valuation_weight_filtration k fun v : V n => -(kronecker_delta_index i v : ℤ)).one
  · simp only [unit_witt_vector, WittVector.coeff_mk, h, if_false]
    convert variable_in_weight_filtration_valuation_weight_filtration (R := k) (fun v : V n => -(kronecker_delta_index i v : ℤ)) (choice_I2_lower_bound, j) using 2
    simp [kronecker_delta_index, h]

theorem negated_weight_divided_power_membership (m : ℕ) (e : Fin n → ℕ) (i0 i i' : Fin n) :
    coeff_in_filter_scaled (weight_filtration_valuation_weight_filtration k fun v : V n => -(kronecker_delta_index i v : ℤ)) (if i' = i then -1 else 0) m
      (adjoin_subalgebra p e i0 (X : V n → MvPolynomial (V n) k) i') := by
  have h1 : coeff_in_filter_scaled (weight_filtration_valuation_weight_filtration k fun v : V n => -(kronecker_delta_index i v : ℤ)) (if i' = i then -1 else 0) m
      (WittVector.teichmuller p (X (i', 0) : MvPolynomial (V n) k)) := by
    refine coeff_in_filter_scaled.witt_vector_predicate_teichmuller ?_
    convert variable_in_weight_filtration_valuation_weight_filtration (R := k) (fun v : V n => -(kronecker_delta_index i v : ℤ)) (i', 0) using 2
    by_cases h : i' = i <;> simp [kronecker_delta_index, h]
  have h2 := coeff_in_filter_scaled.pow (negated_weight_generator_membership (p := p) (k := k) m i i0) (e i')
  have h3 : coeff_in_filter_scaled (weight_filtration_valuation_weight_filtration k fun v : V n => -(kronecker_delta_index i v : ℤ)) 0 m
      (if i' = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else unit_witt_vector p fun j => X (i', j)) := by
    split_ifs
    · exact coeff_in_filter_scaled.multiset_nil
    · exact negated_weight_generator_membership m i i'
  have := coeff_in_filter_scaled.mul (coeff_in_filter_scaled.mul h1 h2) h3
  simpa [adjoin_subalgebra] using this

end rank_bounded_filtration

open rank_bounded_filtration in
theorem evaluation_preserves_degree_bound_valuation_weight_filtration_2 (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k} {s : ℕ}
    (hP : mv_polynomial_weight_bounded (weight_times_exponent p) s P) : mv_polynomial_weight_bounded (weight_times_exponent p) s (ev k (base_tag_true B (teichm_ller_lift p k)) P) := by
  have hz : ∀ i m, coeff_in_filter_shifted (weight_filtration_valuation_weight_filtration k fun v : V n => (weight_times_exponent p v : ℤ)) 1 m (teichm_ller_lift p k i) := by
    intro i m j _
    simp only [teichm_ller_lift, WittVector.coeff_mk]
    convert variable_in_weight_filtration_valuation_weight_filtration (R := k) (fun v : V n => (weight_times_exponent p v : ℤ)) (i, j) using 2
    simp only [weight_times_exponent]; push_cast; ring
  exact weight_filtration_nat_iff_le.1 (evaluation_in_filter_for_monotone_filter _ (weight_filtration_monotone _) (algebra_map_in_weight_filter _) B _ hz hP)

open rank_bounded_filtration in
theorem evaluation_preserves_degree_bound_divided_power (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 : Fin n)
    {P : MvPolynomial (V n) k} {s : ℕ} (hP : mv_polynomial_weight_bounded (weight_times_exponent p) s P) :
    mv_polynomial_weight_bounded (weight_with_prime_power p) s (ev k (base_tag_true B (adjoin_subalgebra p e i0 (X : V n → MvPolynomial (V n) k))) P) :=
  weight_filtration_nat_iff_le.1 (evaluation_in_filter_for_monotone_filter _ (weight_filtration_monotone _) (algebra_map_in_weight_filter _) B _
    (fun i m => divided_power_in_weight_filter m e i0 i) hP)

open rank_bounded_filtration in
theorem degree_transfer_between_generators (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 i : Fin n)
    {P : MvPolynomial (V n) k} {μ : ℕ} (hP : mv_polynomial_weight_lower_bound (weight_value_at p i) μ (ev k (base_tag_true B (teichm_ller_lift p k)) P)) :
    mv_polynomial_weight_lower_bound (kronecker_delta_index i) μ (ev k (base_tag_true B (adjoin_subalgebra p e i0 (X : V n → MvPolynomial (V n) k))) P) := by
  set z := adjoin_subalgebra p e i0 (X : V n → MvPolynomial (V n) k) with z_def
  have heq : ev k (base_tag_true B z) P = ev k z (ev k (base_tag_true B (teichm_ller_lift p k)) P) := by
    rw [ev_map_commute]; simp only [matrix_apply_map_commute, map_ev_ghostComponent]
  rw [heq]
  refine weight_filtration_neg_iff.1 ?_
  refine step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_bounded_weight _ (weight_filtration_monotone _) (algebra_map_in_weight_filter _) (fun v => -(weight_value_at p i v : ℤ)) _ (-μ) _ ?_
    (weight_filtration_mem_iff.1 (weight_filtration_neg_iff.2 hP))
  intro v _
  have := negated_weight_divided_power_membership (p := p) (k := k) v.2 e i0 i v.1 v.2 le_rfl
  convert this using 2
  by_cases h : v.1 = i <;> simp [weight_value_at, h]

end valuation_weight_filtration
