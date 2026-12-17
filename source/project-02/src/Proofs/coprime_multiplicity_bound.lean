import Proofs.bivariate_poly_split
import Proofs.coprime_monic_polynomial

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.valuation_lattice_point_counting

open bounded_height_framework.reduced_basis_valuation

theorem negative_value_not_in_base_field {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {t : F} (ht : P.to_fin_conversion t < 0) (c : k) : t ≠ algebraMap k F c := by
  rintro rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, P.valuation_alt_zero_maps_to_zero] at ht
    exact lt_irrefl _ ht
  · rw [hL.trivial_on_base k F P c hc] at ht
    exact lt_irrefl _ ht

theorem negative_value_not_root {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    (P : valuation_subring_data_reduced_basis_valuation k F) {t : F} (ht : P.to_fin_conversion t < 0) : ¬ P.upper_tail_sup 0 t := by
  rintro (h | h)
  · rw [h, P.valuation_alt_zero_maps_to_zero] at ht
    exact lt_irrefl _ ht
  · exact absurd h (not_le.mpr ht)

theorem coprime_exponent_multiplicity_bound {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    (hL : conjecture_bundle_reduced_basis_valuation) {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : valuation_subring_data_reduced_basis_valuation k F}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a.Coprime b) (hIs : derivation_extension_lattice_reduction.quadratic_extension_data F a b c x y P)
    (p : Fin 2 → k) (hp : derivation_extension_lattice_reduction.singular_point (derivation_extension_lattice_reduction.half_module a b c) p) :
    (∃ Q : valuation_subring_data_reduced_basis_valuation k F, ∀ i, Q.upper_tail_sup 1 (![x, y] i - algebraMap k F (p i))) ∧
    ∀ Q : valuation_subring_data_reduced_basis_valuation k F, (∀ i, Q.upper_tail_sup 1 (![x, y] i - algebraMap k F (p i))) →
      (∀ Q' : valuation_subring_data_reduced_basis_valuation k F, (∀ i, Q'.upper_tail_sup 1 (![x, y] i - algebraMap k F (p i))) → Q' = Q) →
      ∀ i, Q.upper_tail_sup 2 (![x, y] i - algebraMap k F (p i)) := by
  have hxa : P.to_fin_conversion x < 0 := by rw [hIs.pole.1]; omega
  have hyb : P.to_fin_conversion y < 0 := by rw [hIs.pole.2]; omega
  have hxy : ∀ Q : valuation_subring_data_reduced_basis_valuation k F, Q.upper_tail_sup 0 x → Q.upper_tail_sup 0 y := fun Q hQ => by
    by_cases hQP : Q = P
    · subst hQP; exact absurd hQ (negative_value_not_root Q hxa)
    · exact (hIs.reg Q hQP).2
  have hyx : ∀ Q : valuation_subring_data_reduced_basis_valuation k F, Q.upper_tail_sup 0 y → Q.upper_tail_sup 0 x := fun Q hQ => by
    by_cases hQP : Q = P
    · subst hQP; exact absurd hQ (negative_value_not_root Q hyb)
    · exact (hIs.reg Q hQP).1
  have hc := boundary_coefficient_nonzero hL ha hb hab hIs
  obtain ⟨hm1, moller_column_decomposition⟩ := univariate_monic_degree_a (a := a) (b := b) c
  obtain ⟨hm0, moller_character_formula⟩ := normalized_monic_degree_b (a := a) c (by omega) (by omega) hc
  have hpx := sum_neg_valuation_finite hL P x a (by omega) hIs.pole.1 fun Q hQ => (hIs.reg Q hQ).1
  have hpy := sum_neg_valuation_finite hL P y b (by omega) hIs.pole.2 fun Q hQ => (hIs.reg Q hQ).2
  have heq : MvPolynomial.aeval ![x, y] (derivation_extension_lattice_reduction.half_module a b c) = 0 := hIs.eq
  have hX := main_two_var_result hL 0 1 (by decide) ![x, y] (derivation_extension_lattice_reduction.half_module a b c) heq hm1
    (by rw [moller_column_decomposition]; simpa using hpx.symm) (by simpa using hIs.gen) (by simpa using hxy)
    (by simpa using negative_value_not_in_base_field hL P hxa) p hp.1
  have hY := main_two_var_result hL 1 0 (by decide) ![x, y]
    (MvPolynomial.C (c (b, 0))⁻¹ * derivation_extension_lattice_reduction.half_module a b c) (by rw [map_mul, heq, mul_zero]) hm0
    (by rw [moller_character_formula]; simpa using hpy.symm) (by rw [Set.pair_comm]; simpa using hIs.gen)
    (by simpa using hyx) (by simpa using negative_value_not_in_base_field hL P hyb) p
    (by rw [map_mul, hp.1, mul_zero])
  refine ⟨hX.1, fun Q hQ hu i => ?_⟩
  fin_cases i
  · exact hX.2 Q hQ hu (hp.2 1)
  · refine hY.2 Q hQ hu ?_
    rw [MvPolynomial.pderiv_C_mul, map_mul, hp.2 0, mul_zero]

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.valuation_lattice_point_counting
