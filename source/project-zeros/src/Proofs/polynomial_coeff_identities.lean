module
public import Proofs.twisted_subspace_growth

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant.matrix_step_filtration_foundations Polynomial

theorem poly_coefficient_expansion (p : ℤ[X]) (N : ℕ) (hp : p.degree < N) :
    p = ∑ s ∈ Finset.range N, C (p.coeff s) * X ^ s := by
  rcases eq_or_ne p 0 with h0 | h0
  · subst h0; simp
  · conv_lhs => rw [p.as_sum_range' N ((natDegree_lt_iff_degree_lt h0).2 hp)]
    exact Finset.sum_congr rfl fun s _ => (C_mul_X_pow_eq_monomial).symm

theorem coeff_sum_product_identity (b p : ℤ[X]) (k r : ℕ) (hp : p.degree < k) :
    ∑ s : Fin k, (b * X ^ (s : ℕ)).coeff r * p.coeff s = (b * p).coeff r := by
  conv_rhs => rw [poly_coefficient_expansion p k hp, Finset.mul_sum, finsetSum_coeff, Finset.sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem coeff_mod_sum_identity (b p : ℤ[X]) (N r : ℕ) (hp : p.degree < N) :
    ∑ s : Fin N, (X ^ (s : ℕ) %ₘ b).coeff r * p.coeff s = (p %ₘ b).coeff r := by
  conv_rhs => rw [poly_coefficient_expansion p N hp]
  rw [← modByMonicHom_apply, map_sum, finsetSum_coeff,
    Fin.sum_univ_eq_sum_range (fun s => (X ^ s %ₘ b).coeff r * p.coeff s) N]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← smul_eq_C_mul, map_smul, modByMonicHom_apply, coeff_smul, smul_eq_mul, mul_comm]

theorem coeff_quotient_sum_identity (b p : ℤ[X]) (N r : ℕ) (hp : p.degree < N) :
    ∑ s : Fin N, (X ^ (s : ℕ) /ₘ b).coeff r * p.coeff s = (p /ₘ b).coeff r := by
  let F : ℤ[X] →+ ℤ[X] := AddMonoidHom.mk' (fun q => q /ₘ b) (fun q₁ q₂ => add_divByMonic q₁ q₂)
  have hF : ∀ q, F q = q /ₘ b := fun q => rfl
  conv_rhs => rw [poly_coefficient_expansion p N hp, ← hF, map_sum, finsetSum_coeff]
  rw [Fin.sum_univ_eq_sum_range (fun s => (X ^ s /ₘ b).coeff r * p.coeff s) N]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hF, ← smul_eq_C_mul, smul_divByMonic, coeff_smul, smul_eq_mul, mul_comm]

theorem monic_poly_properties (v : ℤ) (P J : ℕ) : (arithmetic_polynomial v P J).Monic ∧ (arithmetic_polynomial v P J).natDegree = J := by
  refine ⟨monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _, ?_⟩
  unfold arithmetic_polynomial
  rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _,
    Finset.sum_congr rfl fun j _ => natDegree_X_sub_C _]
  simp

theorem poly_degree_eq_J (v : ℤ) (P J : ℕ) : (arithmetic_polynomial v P J).degree = J := by
  rw [degree_eq_natDegree (monic_poly_properties v P J).1.ne_zero, (monic_poly_properties v P J).2]

theorem bezout_identities (v : ℤ) (P J k : ℕ) :
    identity_matrix_exponential_sum_lattice_energy J (k + J) * remainder_matrix (arithmetic_polynomial v P J) J (k + J) +
        poly_coeff_matrix_matrix_step_filtration_foundations (arithmetic_polynomial v P J) k (k + J) * quotient_matrix (arithmetic_polynomial v P J) k (k + J) = 1 ∧
      remainder_matrix (arithmetic_polynomial v P J) J (k + J) * identity_matrix_exponential_sum_lattice_energy J (k + J) = 1 ∧
      quotient_matrix (arithmetic_polynomial v P J) k (k + J) * poly_coeff_matrix_matrix_step_filtration_foundations (arithmetic_polynomial v P J) k (k + J) = 1 ∧
      remainder_matrix (arithmetic_polynomial v P J) J (k + J) * poly_coeff_matrix_matrix_step_filtration_foundations (arithmetic_polynomial v P J) k (k + J) = 0 := by
  set b := arithmetic_polynomial v P J with b_def_3
  have hb : b.Monic := (monic_poly_properties v P J).1
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : b.degree = J := poly_degree_eq_J v P J
  have main_result_assembled_ultrametric_germ_davenport : ∀ p : ℤ[X], (b * p).degree = (J : WithBot ℕ) + p.degree := fun p => by
    rw [degree_mul, homogeneous_poly_eval_bound_galois_valuation_analytic_structure]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext r i
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
    have infimum_related_value : (X ^ (i : ℕ) %ₘ b).degree < J := homogeneous_poly_eval_bound_galois_valuation_analytic_structure ▸ degree_modByMonic_lt _ hb
    have h_quotient_bound : (X ^ (i : ℕ) /ₘ b).degree < k := by
      by_cases h_not_mem : (i : ℕ) < J
      · rw [(divByMonic_eq_zero_iff hb).2 (by rw [degree_X_pow, homogeneous_poly_eval_bound_galois_valuation_analytic_structure]; exact_mod_cast h_not_mem), degree_zero]
        exact WithBot.bot_lt_coe _
      · refine lt_of_le_of_lt degree_le_natDegree ?_
        rw [natDegree_divByMonic _ hb, natDegree_X_pow, (monic_poly_properties v P J).2]
        exact_mod_cast (show (i : ℕ) - J < k by omega)
    have h1 : ∑ s : Fin J, identity_matrix_exponential_sum_lattice_energy J (k + J) r s * remainder_matrix b J (k + J) s i = (X ^ (i : ℕ) %ₘ b).coeff r := by
      simp only [identity_matrix_exponential_sum_lattice_energy, remainder_matrix, ite_mul, one_mul, zero_mul]
      by_cases hr : (r : ℕ) < J
      · rw [Finset.sum_eq_single ⟨r, hr⟩]
        · simp
        · intro s _ hs
          have kernel_nonzero_2 : ¬ ((r : ℕ) = (s : ℕ)) := fun h => hs (Fin.ext h.symm)
          simp [kernel_nonzero_2]
        · simp
      · rw [Finset.sum_eq_zero]
        · exact (coeff_eq_zero_of_degree_lt (lt_of_lt_of_le infimum_related_value (by exact_mod_cast (not_lt.1 hr)))).symm
        · intro s _
          have kernel_nonzero_2 : ¬ ((r : ℕ) = (s : ℕ)) := fun h => hr (h ▸ s.2)
          simp [kernel_nonzero_2]
    have h2 : ∑ s : Fin k, poly_coeff_matrix_matrix_step_filtration_foundations b k (k + J) r s * quotient_matrix b k (k + J) s i = (b * (X ^ (i : ℕ) /ₘ b)).coeff r :=
      coeff_sum_product_identity b _ k r h_quotient_bound
    rw [h1, h2, ← coeff_add, modByMonic_add_div, coeff_X_pow]
    simp only [Fin.ext_iff]
  · ext r i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hX : ((X : ℤ[X]) ^ (i : ℕ)).degree < ((k + J : ℕ) : WithBot ℕ) := by
      rw [degree_X_pow]; exact_mod_cast (show (i : ℕ) < k + J by omega)
    have h := coeff_mod_sum_identity b (X ^ (i : ℕ)) (k + J) r hX
    have hs : ∀ s : Fin (k + J), remainder_matrix b J (k + J) r s * identity_matrix_exponential_sum_lattice_energy J (k + J) s i =
        (X ^ (s : ℕ) %ₘ b).coeff r * (X ^ (i : ℕ) : ℤ[X]).coeff s := fun s => by
      simp only [remainder_matrix, identity_matrix_exponential_sum_lattice_energy, coeff_X_pow]
    rw [Finset.sum_congr rfl fun s _ => hs s, h,
      (modByMonic_eq_self_iff hb).2 (by rw [degree_X_pow, homogeneous_poly_eval_bound_galois_valuation_analytic_structure]; exact_mod_cast i.2), coeff_X_pow]
    simp only [Fin.ext_iff]
  · ext r i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hd : (b * X ^ (i : ℕ)).degree < ((k + J : ℕ) : WithBot ℕ) := by
      rw [main_result_assembled_ultrametric_germ_davenport, degree_X_pow]; exact_mod_cast (show J + (i : ℕ) < k + J by omega)
    rw [show (∑ s : Fin (k + J), quotient_matrix b k (k + J) r s * poly_coeff_matrix_matrix_step_filtration_foundations b k (k + J) s i) =
        ∑ s : Fin (k + J), (X ^ (s : ℕ) /ₘ b).coeff r * (b * X ^ (i : ℕ)).coeff s from rfl,
      coeff_quotient_sum_identity b _ (k + J) r hd, mul_divByMonic_cancel_left _ hb, coeff_X_pow]
    simp only [Fin.ext_iff]
  · ext r i
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hd : (b * X ^ (i : ℕ)).degree < ((k + J : ℕ) : WithBot ℕ) := by
      rw [main_result_assembled_ultrametric_germ_davenport, degree_X_pow]; exact_mod_cast (show J + (i : ℕ) < k + J by omega)
    rw [show (∑ s : Fin (k + J), remainder_matrix b J (k + J) r s * poly_coeff_matrix_matrix_step_filtration_foundations b k (k + J) s i) =
        ∑ s : Fin (k + J), (X ^ (s : ℕ) %ₘ b).coeff r * (b * X ^ (i : ℕ)).coeff s from rfl,
      coeff_mod_sum_identity b _ (k + J) r hd,
      (modByMonic_eq_zero_iff_dvd hb).2 (dvd_mul_right _ _), coeff_zero]

theorem evaluation_multiplicative_exponential_sum_lattice_energy (v : ℤ) (P J k : ℕ) :
    power_matrix_exponential_sum_lattice_energy v P J (k + J) = power_matrix_exponential_sum_lattice_energy v P J J * remainder_matrix (arithmetic_polynomial v P J) J (k + J) := by
  set b := arithmetic_polynomial v P J with b_def_3
  have hb : b.Monic := (monic_poly_properties v P J).1
  ext j i
  rw [Matrix.mul_apply]
  set u : ℤ := v + (P : ℤ) * (j : ℕ) with hu
  have bounded_integral_power_and_root : b.eval u = 0 := by
    rw [b_def_3, arithmetic_polynomial, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hu])
  have h := congrArg (eval u) (modByMonic_add_div (X ^ (i : ℕ)) b)
  rw [eval_add, eval_mul, bounded_integral_power_and_root, zero_mul, add_zero, eval_pow, eval_X] at h
  have left_kernel_of_one_minus_eps : 0 < J := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  have hb1 : b ≠ 1 := by
    intro h1
    have := (monic_poly_properties v P J).2
    rw [← b_def_3, h1, natDegree_one] at this
    omega
  have hlt : (X ^ (i : ℕ) %ₘ b).natDegree < J := by
    have := natDegree_modByMonic_lt (X ^ (i : ℕ)) hb hb1
    rwa [(monic_poly_properties v P J).2] at this
  show u ^ (i : ℕ) = _
  rw [← h, eval_eq_sum_range' hlt,
    ← Fin.sum_univ_eq_sum_range (fun s => (X ^ (i : ℕ) %ₘ b).coeff s * u ^ s) J]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [power_matrix_exponential_sum_lattice_energy, remainder_matrix, ← hu]
  ring

end additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
