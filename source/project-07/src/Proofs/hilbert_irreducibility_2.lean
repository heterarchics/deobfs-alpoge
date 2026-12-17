module
public import Proofs.bivariate_poly_density
public import Proofs.bivariate_poly_equivalence
public import Proofs.polynomial_substitution_rationality
public import Proofs.bivariate_poly_degree_bound
public import Proofs.bivariate_poly_decomposition

@[expose] public section

noncomputable section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main

open MvPolynomial
open scoped Polynomial

theorem hilbert_irreducible_parametrization_main : bivariate_poly_equivalence := by
  intro G p q hG hpq continuous_on
  obtain ⟨c, p₁, q₁, A, B, hc, rfl, rfl, hB, hAB⟩ := bivariate_poly_equivalence.bivariate_poly_equivalence_2.existence_of_decomposition_bivariate_poly_equivalence hpq
  have hG₁ : aeval ![p₁, q₁] G = 0 := by
    apply bivariate_poly_equivalence.bivariate_poly_equivalence_2.comp_eq_zero_implies_zero hc
    rw [← bivariate_poly_equivalence.bivariate_poly_equivalence_2.aeval_comp_commute_bivariate_poly_equivalence_3]
    exact continuous_on
  have h_degree_pos : 0 < p₁.natDegree ∨ 0 < q₁.natDegree := by
    rcases hpq with h | h
    · left
      rw [Polynomial.natDegree_comp] at h
      exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    · right
      rw [Polynomial.natDegree_comp] at h
      exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
  have h_extra_8 : ¬ G ∣ B := by
    rintro ⟨K, rfl⟩
    exact hB (by rw [map_mul, hG₁, zero_mul])
  have hU : ∀ (w : ℚ[X]) (j : Fin 2), ![p₁, q₁] j = w →
      G ∣ bivariate_poly_equivalence.bivariate_poly_equivalence_2.of_level_set_bound w A B - X j * B ^ w.natDegree := by
    intro w j hj
    apply bivariate_poly_equivalence.bivariate_poly_equivalence_2.irreducible_divides_if_vanishes hG h_degree_pos hG₁
    rw [map_sub, bivariate_poly_equivalence.bivariate_poly_equivalence_2.algHom_w_div_eval _ w A B Polynomial.X hAB, map_mul, map_pow,
      aeval_X, hj,
      Polynomial.aeval_X_left_apply]
    ring
  obtain ⟨w, hw, i, hi⟩ : ∃ w : ℚ[X], 0 < w.natDegree ∧ ∃ i : Fin 2, ![p₁, q₁] i = w := by
    rcases h_degree_pos with h | h
    exacts [⟨p₁, h, 0, rfl⟩, ⟨q₁, h, 1, rfl⟩]
  obtain ⟨a, ha, hden⟩ := bivariate_poly_equivalence.bivariate_poly_equivalence_2.rational_root_rationality w hw
  refine ⟨p₁.comp (Polynomial.C a⁻¹ * Polynomial.X), q₁.comp (Polynomial.C a⁻¹ * Polynomial.X),
    (bivariate_poly_equivalence.bivariate_poly_equivalence_2.common_zeros_finite hG h_extra_8).toFinset, ?_⟩
  intro z hz h_z_bounded
  have h_fiber_eq : val B z ≠ 0 := fun h => h_z_bounded ((Set.Finite.mem_toFinset _).2 ⟨hz, h⟩)
  have hf : ∀ F : lie_adjoint_and_bilinear_forms, aeval ![(z.1 : ℚ), (z.2 : ℚ)] F = val F z := fun _ => rfl
  have key : ∀ (w' : ℚ[X]) (j : Fin 2), ![p₁, q₁] j = w' →
      w'.eval (val A z / val B z) = ![(z.1 : ℚ), (z.2 : ℚ)] j := by
    intro w' j hj
    obtain ⟨K, hK⟩ := hU w' j hj
    have h0 := congrArg (aeval ![(z.1 : ℚ), (z.2 : ℚ)]) hK
    rw [map_mul, hf G, hz, zero_mul, map_sub,
      bivariate_poly_equivalence.bivariate_poly_equivalence_2.algHom_w_div_eval _ w' A B (val A z / val B z)
        (by rw [hf, hf, div_mul_cancel₀ _ h_fiber_eq]),
      map_mul, map_pow, aeval_X, hf B, Polynomial.coe_aeval_eq_eval] at h0
    have h1 : (Polynomial.eval (val A z / val B z) w' - ![(z.1 : ℚ), (z.2 : ℚ)] j) *
        val B z ^ w'.natDegree = 0 := by
      rw [← h0]
      ring
    rcases mul_eq_zero.1 h1 with h0 | h0
    · exact sub_eq_zero.1 h0
    · exact absurd (pow_eq_zero_iff'.1 h0).1 h_fiber_eq
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (t : ℚ) = a * (val A z / val B z) := by
    refine hden _ (![z.1, z.2] i) ?_
    rw [key w i hi]
    fin_cases i <;> simp
  refine ⟨t, ?_⟩
  have hτ : a⁻¹ * (t : ℚ) = val A z / val B z := by
    rw [ht, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hτ]
  rw [key p₁ 0 rfl, key q₁ 1 rfl]
  simp

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
