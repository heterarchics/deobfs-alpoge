module
public import Proofs.witt_vector_coefficients_7

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.differential_operator_structure
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.bounded_pole_structure

variable (p : ℕ)

def monomial_generator_poly {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) : MvPolynomial (index_type_witt_coefficient_bounds s m) R :=
  X (Sum.inl (some v.1, v.2.succ)) * X (Sum.inr v.1) ^ p ^ (v.2 + 1 : ℕ)

def monomial_generator_exponent {s m : ℕ} (v : Fin s × Fin m) : index_type_witt_coefficient_bounds s m →₀ ℕ :=
  Finsupp.single (Sum.inl (some v.1, v.2.succ)) 1 + Finsupp.single (Sum.inr v.1) (p ^ (v.2 + 1 : ℕ))

theorem monomial_generator_is_monomial {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    (monomial_generator_poly p v : MvPolynomial (index_type_witt_coefficient_bounds s m) R) = monomial (monomial_generator_exponent p v) 1 := by
  simp only [monomial_generator_poly, monomial_generator_exponent, X, monomial_pow, one_pow, Finsupp.smul_single_one, monomial_mul_monomial,
    mul_one]

theorem finsupp_weight_of_indexed_pair {s m : ℕ} (v : Fin s × Fin m) :
    Finsupp.weight (index_to_nat_witt_coefficient_bounds p) (monomial_generator_exponent p v) = 2 * p ^ (v.2 + 1 : ℕ) := by
  simp [monomial_generator_exponent, map_add, Finsupp.weight_apply, index_to_nat_witt_coefficient_bounds, Fin.val_succ]
  ring

theorem bind1_expansion_as_sum_of_monomials {R : Type} [CommRing R] {s m : ℕ} (q : mv_poly_ring_witt_verschiebung_filtration R s m) :
    bind₁ (monomial_generator_poly p) q =
      ∑ b ∈ q.support, monomial (∑ v ∈ b.support, b v • monomial_generator_exponent p v) (q.coeff b) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [bind₁_monomial, monomial_generator_is_monomial, monomial_pow, one_pow, ← monomial_sum_one,
    C_mul_monomial, mul_one]

theorem bind1_coeff_in_submodule {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ}
    (V : Submodule K R) (q : mv_poly_ring_witt_verschiebung_filtration R s m) (hq : ∀ b, q.coeff b ∈ V) (a : index_type_witt_coefficient_bounds s m →₀ ℕ) :
    (bind₁ (monomial_generator_poly p) q).coeff a ∈ V := by
  rw [bind1_expansion_as_sum_of_monomials, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact hq b
  · exact V.zero_mem

theorem bind1_preserves_weight_bound {R : Type} [CommRing R] {s m W : ℕ} (q : mv_poly_ring_witt_verschiebung_filtration R s m) (hW : mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) W q) :
    mv_polynomial_weight_bounded (index_to_nat_witt_coefficient_bounds p) (2 * W) (bind₁ (monomial_generator_poly p) q) := by
  intro a ha
  rw [bind1_expansion_as_sum_of_monomials] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  rw [Finset.mem_singleton.mp (support_monomial_subset hab), map_sum]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (hW b hb))
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [map_nsmul, finsupp_weight_of_indexed_pair, smul_eq_mul, smul_eq_mul, degree_weight_witt_verschiebung_filtration]
  calc b v * (2 * p ^ (v.2 + 1 : ℕ)) = 2 * (b v * (1 * p ^ (v.2 + 1 : ℕ))) := by ring
    _ ≤ 2 * (b v * ((v.2 + 1 : ℕ) * p ^ (v.2 + 1 : ℕ))) := by
      gcongr
      omega

end bounded_height_framework.height_bound_implications.differential_operator_structure

theorem bounded_height_framework.height_bound_implications.differential_operator_structure.main_result_prime_field_3 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    bounded_height_framework.height_bound_implications.differential_operator_structure.base_case_from_eval_identity p K := by
  intro p _ K _ _ _ R _ _ s m W V q hq hW
  refine ⟨MvPolynomial.bind₁ (bounded_height_framework.height_bound_implications.differential_operator_structure.monomial_generator_poly p) q,
    bounded_height_framework.height_bound_implications.differential_operator_structure.bind1_coeff_in_submodule p V q hq,
    bounded_height_framework.height_bound_implications.differential_operator_structure.bind1_preserves_weight_bound p q hW, ?_⟩
  intro A _ _ f x u' u x' t hx' _ ht hxu
  have hcoeff : ∀ i, ∀ j ≤ m, (x i).coeff j = (u' i).coeff j := by
    intro i j hj
    simpa using hxu i j hj
  have hinv : ∀ i, x' i = t i := by
    intro i
    have h1 := hx' i
    have h2 := ht i
    rw [hcoeff i 0 (Nat.zero_le m)] at h1
    rw [pow_zero] at h2
    calc x' i = (t i * (u' i).coeff 0) * x' i := by rw [h2, one_mul]
      _ = t i * ((u' i).coeff 0 * x' i) := by ring
      _ = t i := by rw [h1, mul_one]
  rw [pow_zero, one_mul, ← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂Hom_bind₁]
  congr 1
  congr 1
  funext v
  simp only [bounded_height_framework.height_bound_implications.differential_operator_structure.monomial_generator_poly, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_pow, bounded_height_framework.height_bound_implications.differential_operator_structure.witt_coeff_extraction_witt_coefficient_bounds, Sum.elim_inl, Sum.elim_inr,
    Option.elim_some, Fin.val_succ, hinv]
  rw [hcoeff v.1 (v.2 + 1) v.2.isLt]
