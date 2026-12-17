module
public import Proofs.germ_properties
public import Proofs.mv_poly_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

namespace germ_generators

theorem mv_poly_linear_factor_property {σ : Type} {N L : ℕ} (hN : 2 ≤ N) (i : σ) (Q : MvPolynomial σ ℤ)
    (hd : Q.totalDegree ≤ 1) (hn : mv_polynomial_l1_norm_polynomial_l1_norm_height Q ≤ 1) : MainHypothesis N (size L) (MvPolynomial.X i - Q) := by
  have h1 : 1 ≤ size L := Nat.one_le_two_pow
  have h_homogeneous_4 : mv_polynomial_l1_norm_polynomial_l1_norm_height (MvPolynomial.X i : MvPolynomial σ ℤ) = 1 := by
    rw [show (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl,
      l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_monomial]
    rfl
  refine ⟨?_, ?_⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X]
    exact (max_le le_rfl hd).trans h1
  · rw [sub_eq_add_neg]
    refine (l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_add_le _ _).trans ?_
    rw [l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_neg, h_homogeneous_4]
    calc 1 + mv_polynomial_l1_norm_polynomial_l1_norm_height Q ≤ N := by omega
      _ = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ size L := Nat.pow_le_pow_right (by omega) h1

theorem field_element_small_integer_property {s : ℕ} {K : Type} [Field K] {N L : ℕ} (hN : 2 ≤ N) (T : Fin s → K)
    (n : ℤ) (hn : n.natAbs ≤ 1) : field_extension_data N L T (n : K) := by
  refine ⟨MvPolynomial.X none - C n, fun h => ?_, mv_poly_linear_factor_property hN none (C n) ?_ ?_, ?_⟩
  · have := congrArg (eval fun _ => (n + 1 : ℤ)) h
    simp at this
  · rw [totalDegree_C]; exact Nat.zero_le 1
  · rw [show (C n : MvPolynomial (Option (Fin s)) ℤ) = monomial 0 n from rfl,
      l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_monomial]
    exact hn
  · simp

theorem field_element_tuple_entry_property_size_growth_decomposition_conditions {s : ℕ} {K : Type} [Field K] {N L : ℕ} (hN : 2 ≤ N) (T : Fin s → K)
    (i : Fin s) : field_extension_data N L T (T i) := by
  classical
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some i), fun h => ?_, mv_poly_linear_factor_property hN none _ ?_ ?_, ?_⟩
  · have := congrArg (eval fun o : Option (Fin s) => if o = none then (1 : ℤ) else 0) h
    simp at this
  · rw [totalDegree_X]
  · rw [show (MvPolynomial.X (some i) : MvPolynomial (Option (Fin s)) ℤ) = monomial (Finsupp.single (some i) 1) 1
      from rfl, l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_monomial]
    rfl
  · simp

end germ_generators

open germ_generators in
theorem germ_generators_assembly : germ_generators := by
  intro F _ 𝒢 X L hX
  refine ⟨⟨?_, fun a i => ?_⟩, fun i => ⟨𝒢.mem i, field_element_tuple_entry_property_size_growth_decomposition_conditions hX 𝒢.T i⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    have := congrArg (fun d : Derivation ℚ 𝒢.K 𝒢.K => Derivation.coeFnAddMonoidHom d (𝒢.T j)) hg
    simpa [map_sum, Finset.sum_apply, 𝒢.dual] using this
  · rw [𝒢.dual]
    split_ifs
    · exact ⟨𝒢.z.A.one_mem, by exact_mod_cast field_element_small_integer_property hX 𝒢.T 1 le_rfl⟩
    · exact ⟨𝒢.z.A.zero_mem, by exact_mod_cast field_element_small_integer_property hX 𝒢.T 0 (Nat.zero_le 1)⟩

end bounded_height_framework.V.height_bound_roth_theorem
