import Proofs.nondegenerate_polynomial
set_option autoImplicit false

open MvPolynomial
open scoped InnerProductSpace
namespace derivation_frame_existence.spectral_sl2_analytic.grid_pair
variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

theorem hensel_derivative_val_one_factorization (M : cone_data_transcendence_cone_existence n S) (h : M.operator_relations) {u v : S} (hu : ∀ i, M.c i u = 0) (ratio_le_sum_cross : ∀ i, M.c i v = 0) (i : Fin n) (g g' : hermitian_complex_structure n) :
    ⟪M.m (X i * g') v, M.m g u⟫_ℂ = ⟪M.m g' v, M.m (pderiv i g) u⟫_ℂ := by
  have h1 : M.c (.inr i) (M.m g' v) = 0 := (LinearMap.congr_fun (h.cm i g').2.1.eq v).trans (by rw [Module.End.mul_apply, ratio_le_sum_cross, map_zero])
  rw [map_mul, M.h_height_bound_25, Module.End.mul_apply, LinearMap.add_apply, h1, add_zero, (M.alg.adj _).symm, ← (h.cm i g).1, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply, hu, map_zero, sub_zero]

theorem split (α : Fin n →₀ ℕ) (i : Fin n) (h : α i ≠ 0) : ∃ α', α = α' + Finsupp.single i 1 :=
  ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h))).symm⟩

theorem product_powers (α : Fin n →₀ ℕ) (i : Fin n) : (monomial (α + Finsupp.single i 1) 1 : hermitian_complex_structure n) = X i * monomial α 1 := by
  rw [monomial_add_single, pow_one, mul_comm]

theorem factorization_into_roots (α : Fin n →₀ ℕ) (i : Fin n) :
    ∏ j, (((α + Finsupp.single i 1 : Fin n →₀ ℕ) j).factorial : ℂ) = (α + Finsupp.single i 1 : Fin n →₀ ℕ) i * ∏ j, ((α j).factorial : ℂ) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.factorial_succ, Nat.cast_mul, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]

theorem quadratic_form_gamma_determinant (M : cone_data_transcendence_cone_existence n S) (h : M.operator_relations) {u v : S} (hu : ∀ i, M.c i u = 0) (ratio_le_sum_cross : ∀ i, M.c i v = 0) (k : ℕ) : ∀ α β : Fin n →₀ ℕ, β.degree = k →
    ⟪M.m (monomial β 1) v, M.m (monomial α 1) u⟫_ℂ = (if α = β then ∏ i, ((α i).factorial : ℂ) else 0) * ⟪v, u⟫_ℂ := by
  induction k with
  | zero =>
    intro α β e
    obtain rfl := (Finsupp.degree_eq_zero_iff β).1 e
    by_cases z : α = 0
    · simp [z]
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 z
      obtain ⟨α', rfl⟩ := split α i hi
      rw [product_powers, ← inner_conj_symm, hensel_derivative_val_one_factorization M h ratio_le_sum_cross hu, ite_eq_right z]
      simp
  | succ k ih =>
    intro α β e
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (show β ≠ 0 by rintro rfl; simp at e)
    obtain ⟨β', rfl⟩ := split β i hi
    have e1 : pderiv i (monomial α 1 : hermitian_complex_structure n) = (α i : ℂ) • monomial (α - Finsupp.single i 1) 1 := by
      rw [pderiv_monomial, smul_monomial, one_mul, smul_eq_mul, mul_one]
    rw [product_powers, hensel_derivative_val_one_factorization M h hu ratio_le_sum_cross, e1, map_smul, LinearMap.smul_apply, inner_smul_right, ih _ β' (by simpa using e), ← mul_assoc]
    congr 1
    by_cases z : α i = 0
    · rw [z, Nat.cast_zero, zero_mul, ite_eq_right]
      rintro rfl
      exact hi z
    · obtain ⟨α', rfl⟩ := split α i z
      simp only [add_tsub_cancel_right, add_left_inj, factorization_into_roots, mul_ite, mul_zero]

end derivation_frame_existence.spectral_sl2_analytic.grid_pair

theorem derivation_frame_existence.spectral_sl2_analytic.implies_opaque_to_opaque : derivation_frame_existence.spectral_sl2_analytic.entropy_admissibility → derivation_frame_existence.spectral_sl2_analytic.monomial_inner_product_formula := fun h n S _ _ M α β _ _ hu ratio_le_sum_cross => derivation_frame_existence.spectral_sl2_analytic.grid_pair.quadratic_form_gamma_determinant M (h n S M) hu ratio_le_sum_cross _ α β rfl
