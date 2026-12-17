import Mathlib

noncomputable section

namespace multivariate_polynomial_homogeneous.power_basis_discriminant

open NumberField Polynomial

variable {F : Type} [Field F] [NumberField F]

private theorem aeval_eq_fin_sum {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : S)
    (d : ℕ) (r : R[X]) (h : r.natDegree < d) :
    aeval x r = ∑ a : Fin d, r.coeff a • x ^ (a : ℕ) := by
  rw [aeval_eq_sum_range' h, Finset.sum_range]

private theorem linear_independence_implies_zero_poly {d : ℕ} {θ : F}
    (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ))) (r : ℚ[X]) (h : r.natDegree < d)
    (h0 : aeval θ r = 0) : r = 0 := by
  rw [aeval_eq_fin_sum θ d r h] at h0
  ext i
  rw [coeff_zero]
  by_cases hi : i < d
  · exact Fintype.linearIndependent_iff.1 hind _ h0 ⟨i, hi⟩
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem positive_degree_ne_one {f : ℤ[X]} (h : 0 < f.natDegree) : f ≠ 1 := by
  rintro rfl
  simp at h

private theorem basis_repr_of_powers {d : ℕ} {θ : F} (b : Module.Basis (Fin d) ℚ F)
    (hb : ∀ a, b a = θ ^ (a : ℕ)) (r : ℤ[X]) (h : r.natDegree < d) (i : Fin d) :
    b.repr (aeval θ r) i = r.coeff i := by
  rw [aeval_eq_fin_sum θ d r h]
  simp_rw [← hb, ← Int.cast_smul_eq_zsmul ℚ, b.repr_sum_self]

omit [NumberField F] in
theorem aeval_coercion_commutes_power_basis_discriminant (θ : 𝓞 F) (p : ℤ[X]) : ((aeval θ p : 𝓞 F) : F) = aeval (θ : F) p :=
  (aeval_algebraMap_apply F θ p).symm

theorem int_to_rat_linear_independence (d : ℕ) (θ : 𝓞 F)
    (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))) :
    LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
  refine (LinearIndependent.iff_fractionRing ℤ ℚ).1 ?_
  simpa [Function.comp_def] using hind.map' (algebraMap (𝓞 F) F).toIntAlgHom.toLinearMap
    (LinearMap.ker_eq_bot.2 RingOfIntegers.coe_injective)

theorem minpoly_of_monic_annihilator (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (f : ℤ[X]) (h_nat_degree_bound : f.Monic) (total_coeff_degree : f.natDegree = d) (hf : aeval θ f = 0) :
    minpoly ℚ θ = f.map (algebraMap ℤ ℚ) := by
  have hint : IsIntegral ℚ θ := .of_finite ℚ θ
  have hdvd : minpoly ℚ θ ∣ f.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ θ (by rwa [aeval_map_algebraMap])
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (h_nat_degree_bound.map _) hdvd ?_).symm
  rw [natDegree_map_eq_of_injective (RingHom.injective_int _), total_coeff_degree]
  by_contra! hlt
  exact minpoly.ne_zero hint (linear_independence_implies_zero_poly hind _ hlt (minpoly.aeval ℚ θ))

def power_basis_from_independent_powers (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (factorial_smul_divided_power : 0 < d) : PowerBasis ℚ F where
  gen := θ
  dim := d
  basis := haveI : Nonempty (Fin d) := ⟨⟨0, factorial_smul_divided_power⟩⟩
    basisOfLinearIndependentOfCardEqFinrank hind (by simp [hd])
  basis_eq_pow := by intro i; simp

theorem power_basis_eq_powers (d : ℕ) (θ : F)
    (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ))) (hd : Module.finrank ℚ F = d)
    (factorial_smul_divided_power : 0 < d) (a : Fin d) :
    (power_basis_discriminant.power_basis_from_independent_powers d θ hind hd factorial_smul_divided_power).basis a = θ ^ (a : ℕ) :=
  (power_basis_discriminant.power_basis_from_independent_powers d θ hind hd factorial_smul_divided_power).basis_eq_pow a

theorem discriminant_formula_power_basis_discriminant (d : ℕ) (θ : F)
    (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ))) (hd : Module.finrank ℚ F = d)
    (factorial_smul_divided_power : 0 < d) (f : ℤ[X]) (h_nat_degree_bound : f.Monic) (total_coeff_degree : f.natDegree = d) (hf : aeval θ f = 0) :
    Algebra.discr ℚ (power_basis_discriminant.power_basis_from_independent_powers d θ hind hd factorial_smul_divided_power).basis =
      (-1) ^ (d * (d - 1) / 2) * Algebra.norm ℚ (aeval θ (derivative f)) := by
  have hgen : (power_basis_discriminant.power_basis_from_independent_powers d θ hind hd factorial_smul_divided_power).gen = θ := rfl
  rw [Algebra.discr_powerBasis_eq_norm, hd, hgen,
    power_basis_discriminant.minpoly_of_monic_annihilator d θ hind f h_nat_degree_bound total_coeff_degree hf,
    derivative_map, aeval_map_algebraMap]

theorem discr_multiple_in_integer_span (d : ℕ) (θ : 𝓞 F)
    (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (factorial_smul_divided_power : 0 < d) (f : ℤ[X]) (h_nat_degree_bound : f.Monic)
    (total_coeff_degree : f.natDegree = d) (hf : aeval θ f = 0) (Δ : ℤ)
    (hΔ : (Δ : ℚ) = Algebra.discr ℚ (power_basis_discriminant.power_basis_from_independent_powers d (θ : F) hind hd factorial_smul_divided_power).basis)
    (x : 𝓞 F) :
    ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) := by
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ
    (B := power_basis_discriminant.power_basis_from_independent_powers d (θ : F) hind hd factorial_smul_divided_power) (RingOfIntegers.isIntegral_coe θ)
    (RingOfIntegers.isIntegral_coe x)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  replace hp : aeval (θ : F) p =
      Algebra.discr ℚ (power_basis_discriminant.power_basis_from_independent_powers d (θ : F) hind hd factorial_smul_divided_power).basis • (x : F) := hp
  have hlt : (p %ₘ f).natDegree < d :=
    (natDegree_modByMonic_lt p h_nat_degree_bound (positive_degree_ne_one (by omega))).trans_eq total_coeff_degree
  refine ⟨fun a => (p %ₘ f).coeff a, ?_⟩
  rw [← aeval_eq_fin_sum θ d _ hlt, aeval_modByMonic_eq_self_of_root hf]
  apply RingOfIntegers.ext
  rw [power_basis_discriminant.aeval_coercion_commutes_power_basis_discriminant, hp, ← hΔ, Algebra.smul_def, map_intCast]
  simp

private def multiplication_matrix_mod_f_power_basis_discriminant (d : ℕ) (f : ℤ[X]) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => ((derivative f * X ^ (j : ℕ)) %ₘ f).coeff i

theorem norm_derivative_bezout (d : ℕ) (θ : F)
    (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ))) (hd : Module.finrank ℚ F = d)
    (factorial_smul_divided_power : 0 < d) (f : ℤ[X]) (h_nat_degree_bound : f.Monic) (total_coeff_degree : f.natDegree = d) (hf : aeval θ f = 0) :
    ∃ N : ℤ, (N : ℚ) = Algebra.norm ℚ (aeval θ (derivative f)) ∧
      ∃ A B : ℤ[X], A * f + B * derivative f = C N := by
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin d) ℚ F, ∀ a, b a = θ ^ (a : ℕ) :=
    ⟨_, power_basis_discriminant.power_basis_eq_powers d θ hind hd factorial_smul_divided_power⟩
  set M := multiplication_matrix_mod_f_power_basis_discriminant d f
  have hf1 := positive_degree_ne_one (f := f) (by omega)
  have hM : Algebra.leftMulMatrix b (aeval θ (derivative f)) = M.map (algebraMap ℤ ℚ) := by
    ext i j
    have e : aeval θ (derivative f) * θ ^ (j : ℕ) =
        aeval θ ((derivative f * X ^ (j : ℕ)) %ₘ f) := by
      rw [aeval_modByMonic_eq_self_of_root hf, map_mul, map_pow, aeval_X]
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb j, e,
      basis_repr_of_powers b hb _ ((natDegree_modByMonic_lt _ h_nat_degree_bound hf1).trans_eq total_coeff_degree)]
    rfl
  have hP : aeval (aeval θ (derivative f)) M.charpoly = 0 := by
    rw [← aeval_map_algebraMap ℚ]
    apply Algebra.leftMulMatrix_injective b
    rw [← aeval_algHom_apply, map_zero, hM, ← Matrix.charpoly_map, Matrix.aeval_self_charpoly]
  obtain ⟨g, hg⟩ : f ∣ derivative f * (divX M.charpoly).comp (derivative f) +
      C (M.charpoly.coeff 0) := by
    rw [← modByMonic_eq_zero_iff_dvd h_nat_degree_bound]
    refine (Polynomial.map_eq_zero_iff (RingHom.injective_int (algebraMap ℤ ℚ))).1
      (linear_independence_implies_zero_poly hind _ ?_ ?_)
    · rw [natDegree_map_eq_of_injective (RingHom.injective_int _)]
      exact (natDegree_modByMonic_lt _ h_nat_degree_bound hf1).trans_eq total_coeff_degree
    · rw [aeval_map_algebraMap, aeval_modByMonic_eq_self_of_root hf, ← hP]
      conv_rhs => rw [← X_mul_divX_add M.charpoly]
      simp only [map_add, map_mul, aeval_comp, aeval_X, aeval_C]
  refine ⟨M.det, ?_, C ((-1) ^ d) * g, -(C ((-1) ^ d) * (divX M.charpoly).comp (derivative f)), ?_⟩
  · rw [Algebra.norm_eq_matrix_det b, hM]
    exact RingHom.map_det (algebraMap ℤ ℚ) M
  · rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, C_mul]
    linear_combination (-C ((-1 : ℤ) ^ d)) * hg

end multivariate_polynomial_homogeneous.power_basis_discriminant

end
