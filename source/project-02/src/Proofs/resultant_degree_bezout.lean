module
public import Proofs.adjoin_integral_degree
public import Proofs.poly_degree_bound

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

section
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ} {G : R[X][Y]}

theorem resultant_commutes_with_ring_map_linear_recurrence_and_polynomial_bounds (n : ℕ) (G : R[X][Y]) (f : R →+* S) :
    discriminant_resultant_linear_recurrence_and_polynomial_bounds n (G.map (mapRingHom f)) = (discriminant_resultant_linear_recurrence_and_polynomial_bounds n G).map f := by
  rw [discriminant_resultant_linear_recurrence_and_polynomial_bounds, discriminant_resultant_linear_recurrence_and_polynomial_bounds, derivative_map, resultant_map_map, coe_mapRingHom]

theorem resultant_degree_bound_linear_recurrence_and_polynomial_bounds (hG : ∀ j, (G.coeff j).natDegree ≤ n) :
    (discriminant_resultant_linear_recurrence_and_polynomial_bounds n G).natDegree ≤ 2 * n ^ 2 := by
  have hM : ∀ i j, (sylvester G (derivative G) n (n - 1) i j).natDegree ≤ n := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · rw [coeff_derivative, ← Nat.cast_succ]
        exact natDegree_mul_le.trans (by simpa using hG _)
      · simp
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hG _
      · simp
  rw [discriminant_resultant_linear_recurrence_and_polynomial_bounds, resultant, Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R[X], smul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ n fun i _ => hM _ _).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  calc (n + (n - 1)) * n ≤ 2 * n * n := Nat.mul_le_mul_right n (by omega)
    _ = 2 * n ^ 2 := by ring

theorem bezout_identity_for_resultant (hn : 0 < n) (hG : G.natDegree ≤ n) :
    ∃ U V : R[X][Y], G * U + derivative G * V = C (discriminant_resultant_linear_recurrence_and_polynomial_bounds n G) := by
  obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant G (derivative G) hG
    ((natDegree_derivative_le G).trans (Nat.sub_le_sub_right hG 1)) (Or.inl hn.ne')
  exact ⟨p, q, h⟩

end

theorem monic_divisor_exists {F : Type} [Field F] {r : ℕ} {N : F[X]} (hN : N ≠ 0) (hr : N.natDegree ≤ r) :
    (reversed_polynomial r N).Monic ∧ (reversed_polynomial r N).natDegree = r ∧ N ∣ reversed_polynomial r N := by
  have hm : (N * C N.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hN
  have hd : (N * C N.leadingCoeff⁻¹).natDegree = N.natDegree :=
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hN))
  unfold reversed_polynomial
  refine ⟨(monic_X_pow _).mul hm, ?_, dvd_mul_of_dvd_right (dvd_mul_right _ _) _⟩
  rw [(monic_X_pow _).natDegree_mul hm, natDegree_X_pow, hd]
  omega

variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {x y : L} {G : k[X][Y]}

theorem transcendental_pair_structure.resultant_nonzero_under_condition (h : transcendental_pair_structure x y G) (hx : transcendental_separable_field_extension_valuation k x) :
    discriminant_resultant_linear_recurrence_and_polynomial_bounds G.natDegree G ≠ 0 := by
  have exists_orthogonal_nilpotent_element := h.power_basis_setup_minpoly_eq
  have hinj : Function.Injective (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯).toRingHom := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have hp' : aeval x p = 0 := by
      rw [← AdjoinSimple.algebraMap_gen k x, aeval_algebraMap_apply]
      simpa using congrArg (algebraMap k⟮x⟯ L) hp
    exact (injective_iff_map_eq_zero _).1 (transcendental_iff_injective.1 h.transcendental) p hp'
  generalize (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯).toRingHom = φ at exists_orthogonal_nilpotent_element hinj
  have hfm : (G.map φ).Monic := h.monic.map φ
  have total_coeff_degree : (G.map φ).natDegree = G.natDegree := h.monic.natDegree_map φ
  have hsep : IsCoprime (G.map φ) (derivative (G.map φ)) := by
    rw [← exists_orthogonal_nilpotent_element]
    have := hx.2
    exact Algebra.IsSeparable.isSeparable k⟮x⟯ y
  intro h0
  have hres : resultant (G.map φ) (derivative (G.map φ)) G.natDegree (G.natDegree - 1) = 0 := by
    rw [derivative_map, resultant_map_map, ← discriminant_resultant_linear_recurrence_and_polynomial_bounds, h0, map_zero]
  obtain ⟨j, hj⟩ : ∃ j, G.natDegree - 1 = (derivative (G.map φ)).natDegree + j :=
    ⟨_, (Nat.add_sub_cancel' (total_coeff_degree ▸ natDegree_derivative_le (G.map φ))).symm⟩
  have hc : (G.map φ).coeff G.natDegree = 1 := by rw [← total_coeff_degree]; exact hfm.coeff_natDegree
  rw [hj, resultant_add_right_deg _ _ _ _ _ le_rfl, hc, one_pow, one_mul] at hres
  exact resultant_ne_zero _ _ hsep (by rwa [total_coeff_degree])

theorem transcendental_pair_structure.resultant_nonvanishing_implies_property (h : transcendental_pair_structure x y G) {P : place_type_measure_minkowski_constructions k L} (hx : P.1 x ≤ 1)
    (hN : P.1 (aeval x (discriminant_resultant_linear_recurrence_and_polynomial_bounds G.natDegree G)) = 1) : valuation_derivative_bound_linear_recurrence_and_polynomial_bounds x y G P := by
  obtain ⟨U, V, hUV⟩ := bezout_identity_for_resultant (G := G) h.power_basis_setup_degree_positive le_rfl
  have hy := valuation_y_bound_from_monic_poly P h.monic h.aeval_eq_zero hx
  have hUV' := congrArg (aevalAeval x y) hUV
  rw [map_add, map_mul, map_mul, h.aeval_eq_zero, zero_mul, zero_add, aevalAeval_C] at hUV'
  refine ⟨hx, le_antisymm (valuation_le_one_on_aevalAeval P hx hy _) ?_⟩
  calc 1 = P.1 (aevalAeval x y (derivative G)) * P.1 (aevalAeval x y V) := by
        rw [← map_mul, hUV', hN]
    _ ≤ P.1 (aevalAeval x y (derivative G)) :=
        mul_le_of_le_one_right' (valuation_le_one_on_aevalAeval P hx hy V)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
