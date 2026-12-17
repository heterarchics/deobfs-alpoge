module
public import Proofs.resultant_size_bounds
public import Proofs.polynomial_lifting_pointwise
import all Proofs.polynomial_lifting_pointwise

@[expose] public section

noncomputable section

open NumberField Polynomial
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

private theorem resultant_nonzero_under_specialization_linear_recurrence_and_polynomial_bounds {R : Type} [CommRing R] {k K : Type} [Field k] [Field K]
    [Algebra k K] (φ : R →+* k) {x y : K} {n : ℕ} {E : R[X][Y]} (hE : coeff_one_and_degree_le n E)
    (hxy : transcendental_pair_structure x y (E.map (mapRingHom φ))) (Q : R[X][Y])
    (hQ : aevalAeval x y (Q.map (mapRingHom φ)) ≠ 0) :
    (resultant E Q n Q.natDegree).map φ ≠ 0 := by
  have := hxy.finite_dimensional_extension_adjoin_eval_coefficients
  have hnorm := hxy.aeval_resultant_eq_norm (Q.map (mapRingHom φ)) natDegree_map_le
  rw [(hE.map _).nat_degree_equals_A_degree, resultant_map_map, coe_mapRingHom] at hnorm
  intro h0
  rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hnorm
  exact hQ hnorm

theorem subadditive_monotone_functional.exists_divisibility_factorization {R : Type} [CommRing R] (ν : subadditive_monotone_functional R) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {E Q : R[X][Y]} (hE : coeff_one_and_degree_le n E) {π : R[X]} (hπ : coeff_one_and_degree_le m π) {c ρ ρ' : R}
    (hρ : ρ * ρ' = 1) (hn' : n ≤ G^[i] b) (hm' : m ≤ G^[i] b) (h_k_exists_2 : ν.half_module.size E ≤ G^[i] b)
    (hQ : ν.half_module.size Q ≤ G^[i] b) (hπ' : ν.poly_height_instance.size π ≤ G^[i] b) (hc : ν.size c ≤ G^[i] b)
    (h_psi_prop_4 : ν.size ρ ≤ G^[i] b) (rho_two_exists : ν.size ρ' ≤ G^[i] b) :
    ∃ (U : R[X][Y]) (D : R[X]), ν.half_module.size U ≤ G^[i + 50] b ∧ ν.poly_height_instance.size D ≤ G^[i + 50] b ∧
      E ∣ U * Q - C (D.comp (C ρ' * (π - C c))) ∧
      ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (φ : R →+* k) (x y : K),
        transcendental_pair_structure x y (E.map (mapRingHom φ)) → aevalAeval x y (Q.map (mapRingHom φ)) ≠ 0 → D.map φ ≠ 0 := by
  have hq_exists : Q.natDegree ≤ G^[i] b := ν.poly_height_instance.natDegree_bounded_by_family hG hQ
  obtain ⟨u, v, -, -, huv, -, boolean_component_weight⟩ :=
    ν.poly_height_instance.resultant_bezout_coefficients_bound hG h_k_exists_2 hQ hn' hq_exists hE.2 le_rfl (Or.inl hn.ne')
  set r := resultant E Q n Q.natDegree
  have hr : ν.poly_height_instance.size r ≤ G^[i + 5] b := ν.poly_height_instance.resultant_size_bound_monomial_size_bound_group hG h_k_exists_2 hQ hn' hq_exists
  set h_poly_def_3 : R[X][X] := π.map C - C (C ρ * X + C c)
  have nat_degree_le_m : h_poly_def_3.natDegree ≤ m :=
    (natDegree_sub_le_of_le (natDegree_map_le.trans hπ.2) (natDegree_C _).le).trans (max_le le_rfl (Nat.zero_le _))
  have h_linear_map_3 : ν.poly_height_instance.size (C ρ * X + C c) ≤ G^[i + 3] b :=
    ν.poly_height_instance.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (ν.poly_height_instance.dual_scalar_mul_le hG (hG.up (ν.constant_poly_size_bound hG h_psi_prop_4) (by omega)) (ν.indeterminate_size_bound hG))
      (hG.up (ν.constant_poly_size_bound hG hc) (by omega))
  have pair_size_bound : ν.half_module.size h_poly_def_3 ≤ G^[i + 5] b :=
    hG.up (ν.half_module.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (hG.up (ν.map_C_size_bound hG hπ') (by omega)) (ν.poly_height_instance.constant_poly_size_bound hG h_linear_map_3)) (by omega)
  have h_r_ne_zero : ν.half_module.size (r.map C) ≤ G^[i + 5] b := ν.map_C_size_bound hG hr
  have hrd : r.natDegree ≤ G^[i + 5] b := ν.natDegree_bounded_by_family hG hr
  have h_max_lt_chain : m ≤ G^[i + 5] b := hG.up hm' (by omega)
  obtain ⟨a', b', -, -, hab, -, hb'⟩ :=
    ν.poly_height_instance.resultant_bezout_coefficients_bound hG pair_size_bound h_r_ne_zero h_max_lt_chain hrd nat_degree_le_m natDegree_map_le (Or.inl hm.ne')
  have hD : ν.poly_height_instance.size (resultant h_poly_def_3 (r.map C) m r.natDegree) ≤ G^[i + 10] b :=
    ν.poly_height_instance.resultant_size_bound_monomial_size_bound_group hG pair_size_bound h_r_ne_zero h_max_lt_chain hrd
  set w : R[X] := C ρ' * (π - C c)
  have hw : ν.poly_height_instance.size w ≤ G^[i + 2] b :=
    ν.poly_height_instance.dual_scalar_mul_le hG (hG.up (ν.constant_poly_size_bound hG rho_two_exists) (by omega)) (ν.poly_height_instance.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG hπ' (ν.constant_poly_size_bound hG hc))
  set ψ : R[X][X] →+* R[X] := eval₂RingHom (compRingHom w) X
  have h_sum_bound_3 : ν.poly_height_instance.size (ψ b') ≤ G^[i + 24] b := by
    have he : ψ b' = (b'.map (compRingHom w)).eval X := by
      rw [eval_map]
      rfl
    have total_coeff_degree : (b'.map (compRingHom w)).natDegree ≤ G^[i + 19] b :=
      natDegree_map_le.trans (hG.up (ν.poly_height_instance.natDegree_bounded_by_family hG hb') (by omega))
    have h_deg : ∀ j, ν.poly_height_instance.size ((b'.map (compRingHom w)).coeff j) ≤ G^[i + 19] b := by
      intro j
      rw [coeff_map, coe_compRingHom_apply]
      exact ν.comp_size_bound hG (ν.poly_height_instance.coeff_bound_via_house hG hb' j) (hG.up hw (by omega))
    rw [he]
    exact ν.poly_height_instance.eval_preserves_valuation_bound_hensel_valuation_divisibility hG (ν.poly_height_instance.poly_size_bound_from_degree_and_coeffs hG total_coeff_degree h_deg) (ν.indeterminate_size_bound hG)
  have h_fixes : ∀ s : R[X], ψ (s.map C) = s := fun s => by
    have : (compRingHom w).comp C = C := RingHom.ext fun a => by simp
    simp only [ψ, coe_eval₂RingHom, eval₂_map, this, eval₂_C_X]
  have psi_zero_eq : ∀ s : R[X], ψ (C s) = s.comp w := fun s => by
    simp [ψ]
  have h_psi_ne_zero_2 : ψ h_poly_def_3 = 0 := by
    have h_one_le_rho : C ρ * C ρ' = (1 : R[X]) := by rw [← C_mul, hρ, C_1]
    simp only [h_poly_def_3, map_sub, h_fixes, psi_zero_eq, add_comp, mul_comp, C_comp, X_comp, w]
    linear_combination (-(π - C c)) * h_one_le_rho
  have hcomp : (resultant h_poly_def_3 (r.map C) m r.natDegree).comp w = r * ψ b' := by
    have := congrArg ψ hab
    rw [map_add, map_mul, map_mul, h_psi_ne_zero_2, zero_mul, zero_add, h_fixes, psi_zero_eq] at this
    exact this.symm
  refine ⟨C (ψ b') * v, resultant h_poly_def_3 (r.map C) m r.natDegree,
    hG.up (ν.half_module.dual_scalar_mul_le hG (i := i + 24) (ν.poly_height_instance.constant_poly_size_bound hG h_sum_bound_3) (hG.up boolean_component_weight (by omega))) (by omega),
    hG.up hD (by omega), ⟨-(C (ψ b') * u), ?_⟩, ?_⟩
  · rw [hcomp, C_mul]
    linear_combination (C (ψ b')) * huv
  · intro k K _ _ _ φ x y hxy h_log_height_nonneg_2
    have hr0 : r.map φ ≠ 0 := resultant_nonzero_under_specialization_linear_recurrence_and_polynomial_bounds φ hE hxy Q h_log_height_nonneg_2
    have hc0 : φ ρ ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← map_mul, hρ, map_one])
    have e : (resultant h_poly_def_3 (r.map C) m r.natDegree).map φ =
        resultant ((π.map φ).map C - C (C (φ ρ) * X + C (φ c))) ((r.map φ).map C) m r.natDegree := by
      rw [← coe_mapRingHom, ← resultant_map_map]
      congr 1
      · simp [h_poly_def_3, Polynomial.map_map, mapRingHom_comp_C]
      · simp [Polynomial.map_map, mapRingHom_comp_C]
    rw [e]
    exact bounded_subring_linear_recurrence_and_polynomial_bounds.resultant_linear_shift_nonzero hm (hπ.map _) hr0 natDegree_map_le hc0

theorem bounded_subring_linear_recurrence_and_polynomial_bounds.exists_low_degree_factor {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)]
    [∀ o, NumberField (F o)] {H : Ω → ℝ} (D : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X]) (hD : ∀ o, D.map (bounded_subring_linear_recurrence_and_polynomial_bounds.branch_scalar o) ≠ 0) :
    ∃ l : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X], product_coeff_one D.natDegree l D ∧ l.natDegree ≤ D.natDegree := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (branch_scalar o)).natDegree
  obtain ⟨l, hl', hl⟩ := exists_polynomial_lift
    (fun o => X ^ s o * (C (D.map (branch_scalar o)).leadingCoeff⁻¹ * (1 : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X]).map (branch_scalar o)))
    (D.natDegree + (1 : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X]).natDegree)
    (fun o => (natDegree_bound_scaled_monomial 1 o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)) (pad_to_length_preserves_property 1 D s)
  refine ⟨l, ring_homomorphism_family_jointly_injective.divisibility_by_family fun o => ?_, by simpa using hl'⟩
  unfold product_coeff_one
  rw [hl, Polynomial.map_one, mul_one, mul_assoc]
  exact (monic_normalization_in_span (hD o) natDegree_map_le).1

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
