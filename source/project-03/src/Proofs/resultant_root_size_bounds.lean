module
public import Proofs.iterate_size_bounds

@[expose] public section

noncomputable section

open bounded_height_framework.V.algebraic_independence_bounding Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {R : Type} [CommRing R] {ν : subadditive_monotone_functional R} {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} {s : graph_data_with_weight_condition} {ψ φ : Type}
include hG

theorem subadditive_monotone_functional.root_size_bound_linear_recurrence_and_polynomial_bounds {q : R[X]} (hq : ν.poly_height_instance.size q ≤ G^[i] b) {z : R} (hz : z ∈ coeff_range q) :
    ν.size z ≤ G^[i + 1] b := by
  obtain ⟨k, rfl⟩ := hz
  exact ν.coeff_bound_via_house hG hq k

theorem subadditive_monotone_functional.bivariate_root_size_bound {q : R[X][Y]} (hq : ν.half_module.size q ≤ G^[i] b) {z : R} (hz : z ∈ bivariate_coeff_range q) :
    ν.size z ≤ G^[i + 2] b := by
  obtain ⟨⟨k, l⟩, rfl⟩ := hz
  exact ν.coeff_bound_via_house hG (ν.poly_height_instance.coeff_bound_via_house hG hq l) k

private theorem power_size_bound_linear_recurrence_and_polynomial_bounds {x : R} {n : ℕ} (hx : ν.size x ≤ G^[i] b) (hn : n ≤ 1) :
    ν.size (x ^ n) ≤ G^[i + 2] b :=
  ν.two_pow_q_le_C hG (i := i + 1) (hG.up hx (by omega)) (hn.trans hG.lam_ge_1)

theorem table_data.model_bounded.polynomial_system_size_bound {t : table_data s φ R} {u : coefficient_data s R} (ht : t.model_bounded ν (G^[i] b))
    (hu : u.model_bounded ν (G^[i] b)) (c : covering_data_linear_recurrence_and_polynomial_bounds s φ) (f : φ) : ∀ z ∈ t.curry_at_pair c u f, ν.size z ≤ G^[i + 3] b := by
  intro z hz
  simp only [table_data.curry_at_pair, hilbert_iancu_auxiliary_data.bad_prime_set, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
  rcases hz with rfl | ⟨η, -, ⟨c', hz⟩ | ⟨γ, hz⟩⟩
  · exact hG.up (power_size_bound_linear_recurrence_and_polynomial_bounds hG hu.computable_inv_computable_function_closure_2 (c.epsilon_upper_bound_one_over_hundred f)) (by omega)
  · exact hG.up (subadditive_monotone_functional.bivariate_root_size_bound hG ((ht.table f η).eqn c') hz) (by omega)
  · exact hG.up (subadditive_monotone_functional.root_size_bound_linear_recurrence_and_polynomial_bounds hG ((ht.table f η).trace γ) hz) (by omega)

theorem pair_data_linear_recurrence_and_polynomial_bounds.model_bounded.polynomial_system_size_bound {P : pair_data_linear_recurrence_and_polynomial_bounds R} {u : coefficient_data s R} (hP : P.model_bounded ν (G^[i] b))
    (hu : u.model_bounded ν (G^[i] b)) (hs : s.model_bounded (G^[i] b)) (A : s.σ.Γ) {e : ℕ} (he : e ≤ G^[i] b) :
    ∀ z ∈ P.curry_at_pair u A e, ν.size z ≤ G^[i + 22] b := by
  intro z hz
  have hE := coefficient_data.model_bounded.size_bound_size_bound_group_2 hG hu hs A
  simp only [pair_data_linear_recurrence_and_polynomial_bounds.curry_at_pair, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion, or_assoc] at hz
  rcases hz with rfl | h | h | h | h | h | h | h | h | ⟨k, h⟩
  · exact hG.up hu.U (by omega)
  · exact hG.up (subadditive_monotone_functional.bivariate_root_size_bound hG hE h) (by omega)
  · exact hG.up (subadditive_monotone_functional.bivariate_root_size_bound hG hP.num h) (by omega)
  · exact hG.up (subadditive_monotone_functional.bivariate_root_size_bound hG hP.den h) (by omega)
  · exact hG.up (subadditive_monotone_functional.bivariate_root_size_bound hG hP.poly_ring_2 h) (by omega)
  · exact hG.up (subadditive_monotone_functional.bivariate_root_size_bound hG hP.bivariate_poly h) (by omega)
  · exact hG.up (subadditive_monotone_functional.root_size_bound_linear_recurrence_and_polynomial_bounds hG hP.poly h) (by omega)
  · exact hG.up (subadditive_monotone_functional.root_size_bound_linear_recurrence_and_polynomial_bounds hG hP.inverse h) (by omega)
  · have hN := ν.poly_height_instance.two_pow_q_le_C hG (i := i + 2) (pair_data_linear_recurrence_and_polynomial_bounds.model_bounded.size_bound_polynomial_element hG hP) (hG.up he (by omega))
    exact hG.up (subadditive_monotone_functional.root_size_bound_linear_recurrence_and_polynomial_bounds hG hN h) (by omega)
  · have hM := ν.poly_height_instance.valuation_bound_poly_mod_iterated hG (coefficient_data.model_bounded.size_bound_size_bound_group_3 hG hu hs A (s.basis k)) hE
    exact hG.up (subadditive_monotone_functional.bivariate_root_size_bound hG hM h) (by omega)

theorem cell_solution_data.model_bounded.polynomial_system_size_bound {t : cell_solution_data s φ R} (ht : t.model_bounded ν (G^[i] b)) (c : cell_data s φ) (f : φ) :
    ∀ z ∈ t.curry_at_pair c f, ν.size z ≤ G^[i + 3] b := by
  intro z hz
  simp only [cell_solution_data.curry_at_pair, Set.mem_union, Set.mem_range] at hz
  rcases hz with (hz | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact table_data.model_bounded.polynomial_system_size_bound hG ht.classes ht.base c.tocovering_data_linear_recurrence_and_polynomial_bounds f z hz
  · exact hG.up (ht.quotient f a) (by omega)
  · exact hG.up (ht.matrix f a) (by omega)

theorem cell_solution_data.model_bounded.size_bound_triple_iteration {t : cell_solution_data s φ R} (ht : t.model_bounded ν (G^[i] b)) (c : cell_data s φ) (f : φ) :
    ν.size (t.summand_weight c f) ≤ G^[i + 3] b :=
  ν.dual_scalar_mul_le hG (i := i + 2) (hG.up ht.base.h_coefficient_2 (by omega)) (power_size_bound_linear_recurrence_and_polynomial_bounds hG ht.base.computable_inv_computable_function_closure_2 (c.epsilon_upper_bound_one_over_hundred f))

theorem full_data_linear_recurrence_and_polynomial_bounds.model_bounded.small_element_bound {t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ R} (ht : t.model_bounded ν (G^[i] b)) (c : extended_structure_with_pivot s ψ φ) (f : φ) :
    ν.size (t.small c f) ≤ G^[i] b :=
  ν.size_ite_le_iterated_bound hG ht.base.U ht.base.h_coefficient_2

theorem full_data_linear_recurrence_and_polynomial_bounds.model_bounded.polynomial_system_size_bound {t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ R} (ht : t.model_bounded ν (G^[i] b)) (hs : s.model_bounded (G^[i] b))
    {c : extended_structure_with_pivot s ψ φ} (hc : c.model_bounded (G^[i] b)) (f : ψ ⊕ φ) : ∀ z ∈ t.curry_at_pair c f, ν.size z ≤ G^[i + 22] b := by
  intro z hz
  rcases f with f | f
  · exact pair_data_linear_recurrence_and_polynomial_bounds.model_bounded.polynomial_system_size_bound hG (ht.pair f) ht.base hs (c.first f) hc.power z hz
  · simp only [full_data_linear_recurrence_and_polynomial_bounds.curry_at_pair, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range, or_assoc] at hz
    rcases hz with rfl | h | ⟨q, -, rfl⟩ | ⟨⟨k, l⟩, rfl⟩ | ⟨⟨k, l⟩, rfl⟩
    · exact hG.up (full_data_linear_recurrence_and_polynomial_bounds.model_bounded.small_element_bound hG ht c f) (by omega)
    · exact hG.up (table_data.model_bounded.polynomial_system_size_bound hG ht.classes ht.base c.tocovering_data_linear_recurrence_and_polynomial_bounds f z h) (by omega)
    · exact hG.up (coefficient_data.model_bounded.ratio_bounded_by_two hG ht.base q) (by omega)
    · exact hG.up (ht.part f k l) (by omega)
    · exact hG.up (ht.coeff_map_3 f k l) (by omega)

theorem full_data_linear_recurrence_and_polynomial_bounds.model_bounded.size_bound_triple_iteration {t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ R} (ht : t.model_bounded ν (G^[i] b)) (c : extended_structure_with_pivot s ψ φ)
    (f : ψ ⊕ φ) : ν.size (t.summand_weight c f) ≤ G^[i + 3] b := by
  rcases f with f | f
  · exact hG.up ht.base.h_coefficient_2 (by omega)
  · have h₁ : ν.size (t.complement_value c f) ≤ G^[i + 2] b := hG.up (ν.size_ite_le_iterated_bound hG ht.base.h_coefficient_2 ht.base.U) (by omega)
    exact ν.dual_scalar_mul_le hG (i := i + 2) h₁ (power_size_bound_linear_recurrence_and_polynomial_bounds hG ht.base.computable_inv_computable_function_closure_2 (c.epsilon_upper_bound_one_over_hundred f))

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
