import Proofs.intertwining_matrix_subgroup
import Proofs.lattice_property_transfer
import Proofs.posdef_integer_matrix_bounds
import Proofs.factorial_bound_idempotent

namespace matrix_quadratic_forms_2

open Matrix lattice_embedding_norm_bounds Polynomial

open private star_analytic_gauge_data.matrix_mul_left_cancel star_analytic_gauge_data.exists_int_matrix_lift valid_polarization_structure.lattice_property_transfer from Proofs.lattice_property_transfer

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {g h : ℕ}

omit [DecidableEq κ'] in
theorem star_analytic_gauge_data.matrix_factorization_existence_matrix_quadratic_forms {P : Matrix (Fin g) κ ℂ} {P' : Matrix (Fin h) κ' ℂ} (p : star_analytic_gauge_data P j)
    (p' : star_analytic_gauge_data P' j') {a : Matrix κ' κ ℤ} (ha : a ∈ intertwining_add_subgroup_matrix_quadratic_forms j j') :
    ∃ T : Matrix (Fin h) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  choose x hx using fun a : Fin g => p.2.2 (Pi.single a 1)
  obtain ⟨X, hX⟩ : ∃ X : Matrix κ (Fin g) ℝ, P * X.map ((↑) : ℝ → ℂ) = 1 := ⟨of fun i a => x a i, by
    ext b a
    simpa [mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, one_apply] using congrFun (hx a) b⟩
  have split : (P.map Complex.re).map ((↑) : ℝ → ℂ) + Complex.I • (P.map Complex.im).map ((↑) : ℝ → ℂ) = P := by
    ext a b
    simp [mul_comm Complex.I]
  have key {n : ℕ} (Y : Matrix (Fin n) κ ℂ) (hY : Y * j.map ((↑) : ℝ → ℂ) = Complex.I • Y) :
      Y * (X * P.map Complex.re + j * (X * P.map Complex.im)).map ((↑) : ℝ → ℂ) = Y * X.map ((↑) : ℝ → ℂ) * P := by
    rw [Matrix.map_add _ Complex.ofReal_add, Matrix.mul_add, real_matrix_map_commutes_with_mul, real_matrix_map_commutes_with_mul, real_matrix_map_commutes_with_mul,
      ← Matrix.mul_assoc Y (j.map _), hY, Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add,
      ← Matrix.mul_add, split, Matrix.mul_assoc]
  have one : X * P.map Complex.re + j * (X * P.map Complex.im) = 1 := p.map_gl_mul_inv (by
    rw [key P p.1, hX, Matrix.one_mul, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one])
  refine ⟨P' * a.map ((↑) : ℤ → ℂ) * X.map ((↑) : ℝ → ℂ), ?_⟩
  rw [← key, one, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one]
  rw [← integer_to_complex_via_real_embedding, Matrix.mul_assoc, ← real_matrix_map_commutes_with_mul, ha, real_matrix_map_commutes_with_mul, ← Matrix.mul_assoc, p'.1,
    Matrix.smul_mul]

theorem valid_polarization_structure.posdef_sum_form (hE : valid_polarization_structure j E) (h_k_exists_2 : valid_polarization_structure j' E') {r : ℕ} {a : Fin r → Matrix κ' κ ℤ}
    (ha : ∀ i, a i ∈ intertwining_add_subgroup_matrix_quadratic_forms j j') (free : ∀ x, (∀ i, (a i).map ((↑) : ℤ → ℝ) *ᵥ x = 0) → x = 0) :
    (jᵀ * E.map ((↑) : ℤ → ℝ) * (∑ i, E⁻¹ * (a i)ᵀ * E' * a i).map ((↑) : ℤ → ℝ)).PosDef := by
  have e : jᵀ * E.map ((↑) : ℤ → ℝ) * (∑ i, E⁻¹ * (a i)ᵀ * E' * a i).map ((↑) : ℤ → ℝ) =
      ∑ i, ((a i).map ((↑) : ℤ → ℝ))ᴴ * (j'ᵀ * E'.map ((↑) : ℤ → ℝ)) * (a i).map ((↑) : ℤ → ℝ) := by
    change _ * (Int.castRingHom ℝ).mapMatrix _ = _
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, ← hE.transpose_intertwining_identity (ha i), Matrix.mul_assoc _ _ ((a i).map _),
      ← int_matrix_map_mul_matrix_quadratic_forms_2]
    rfl
  rw [e]
  have ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling (i) := h_k_exists_2.positive.posSemidef.conjTranspose_mul_mul_same ((a i).map ((↑) : ℤ → ℝ))
  refine .of_dotProduct_mulVec_pos (Matrix.posSemidef_sum _ fun i _ => ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling i).isHermitian fun x x₀ => ?_
  obtain ⟨i, hi⟩ := not_forall.1 (mt (free x) x₀)
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_pos' (fun i _ => (ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling i).dotProduct_mulVec_nonneg x) ⟨i, Finset.mem_univ i, ?_⟩
  simpa only [star_mulVec, dotProduct_mulVec, vecMul_vecMul] using h_k_exists_2.positive.dotProduct_mulVec_pos hi

omit [DecidableEq κ'] in
theorem valid_polarization_structure.hasse_deriv_quadratic_identity (hE : valid_polarization_structure j E) (alt : E'ᵀ = -E') {r : ℕ} (a : Fin r → Matrix κ' κ ℤ)
    {s : Matrix κ κ ℤ} (hs : ∑ i, E⁻¹ * (a i)ᵀ * E' * a i = s) (q : ℤ[X]) :
    ∑ i, (a i * aeval s q)ᵀ * E' * (a i * aeval s q) = E * (aeval s q * s * aeval s q) := by
  have e : E * s = ∑ i, (a i)ᵀ * (E' * a i) := by
    simp only [← hs, Finset.mul_sum, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hE.det_is_unit_5]
  have symm : sᵀ * E = E * s := neg_injective (by
    rw [← mul_neg, ← hE.alternating, ← transpose_mul, e, transpose_sum, ← Finset.sum_neg_distrib]
    simp only [transpose_mul, transpose_transpose, alt, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc])
  have poly : (aeval s q)ᵀ * E = E * aeval s q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, transpose_add, add_mul, mul_add, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, ← Algebra.smul_def, transpose_smul, transpose_pow, smul_mul_assoc, mul_smul_comm,
        ((show SemiconjBy E s sᵀ from symm.symm).pow_right n).eq]
  rw [← mul_assoc, ← mul_assoc, ← poly, mul_assoc _ E, e, Finset.mul_sum, Finset.sum_mul]
  simp only [transpose_mul, Matrix.mul_assoc]

def complexity_bound_function (t : ℕ) : ℕ := t * t * (factorial_t_times_t2_pow_t (t * t) * t.factorial * two_m_times_m_factorial (t * t)) ^ 2 + t

theorem complexity_bound_computable_matrix_quadratic_forms : Computable complexity_bound_function := by
  have := computable_auxiliary_function
  have : Computable factorial_t_times_t2_pow_t := by
    unfold factorial_t_times_t2_pow_t
    fun_prop
  unfold complexity_bound_function
  fun_prop

theorem computable_lattice_bound_exists_matrix_quadratic_forms_2 : computable_lattice_bound_exists_matrix_quadratic_forms_3 := by
  obtain ⟨H, hH, norm_and_distance_bounds_for_embeddings⟩ := posdef_integer_decomposition
  have := complexity_bound_computable_matrix_quadratic_forms
  refine ⟨fun t => H (complexity_bound_function t) + t * t, by fun_prop, ?_⟩
  rintro g h t Λ W j' Ω ht ⟨hW, M, Q, n_count, hQ, hM⟩ p' span ⟨sym_implies, N, N₀, h₁, h₂⟩
  obtain ⟨j, p, pr⟩ := polarized_implies_complex_structure_exists sym_implies
  obtain ⟨j'', p'', h_annihilator_2⟩ := polarized_implies_complex_structure_exists hW
  obtain rfl : j' = j'' := p'.map_gl_mul_inv (p'.1.trans p''.1.symm)
  have le : g ≤ h := by simpa [n_count] using (rank_mul_le_left Q M).trans (rank_le_width Q)
  have card : Fintype.card (Fin g ⊕ Fin g) ≤ t := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have card' : Fintype.card (Fin h ⊕ Fin h) ≤ t := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have u : IsUnit N.det := isUnit_iff_ne_zero.2 N₀
  obtain ⟨A, hA, lambda_slope⟩ := star_analytic_gauge_data.exists_int_matrix_lift p' p (T := N⁻¹ * Q) fun m => membership_in_orbit_characterization.1 (h₁ _ (by
    rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u]
    exact hQ _ (membership_in_orbit_characterization.2 ⟨m, rfl⟩)))
  obtain ⟨B, hB, h_lin_indep_11⟩ := star_analytic_gauge_data.exists_int_matrix_lift p p' (T := M * (t.factorial • N)) fun m => membership_in_orbit_characterization.1 (by
    rw [← mulVec_mulVec, smul_mulVec]
    exact (hM _).1 (h₂ _ (membership_in_orbit_characterization.2 ⟨m, rfl⟩)))
  obtain ⟨r, hr, a, ha, short, free⟩ := pr.factor_matrix_trace_bound h_annihilator_2 (valid_polarization_structure.lattice_property_transfer h_annihilator_2 card' span)
    (Nat.factorial_ne_zero _) t.factorial_ne_zero (Nat.mul_le_mul card card') lambda_slope h_lin_indep_11 (star_analytic_gauge_data.matrix_mul_left_cancel p (by
      have c : (t.factorial • (1 : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ)).map ((↑) : ℤ → ℂ) = t.factorial • 1 :=
        (map_nsmul (Int.castRingHom ℂ).mapMatrix _ 1).trans (by rw [map_one])
      rw [int_matrix_map_mul_matrix_quadratic_forms_2, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, c, ← Matrix.mul_assoc, Matrix.mul_assoc N⁻¹,
        ← Matrix.mul_assoc Q, n_count, Matrix.one_mul, Matrix.mul_smul, nonsing_inv_mul _ u, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]))
  obtain ⟨r', q, hr', hq⟩ := norm_and_distance_bounds_for_embeddings _ _ _ (complexity_bound_function t) (card.trans le_add_self) pr.positive
    (pr.posdef_sum_form h_annihilator_2 ha free) (by
      rw [trace_sum, complexity_bound_function]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => short i).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact_mod_cast le_add_right (Nat.mul_le_mul_right _ hr))
  have mem : ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i ∈ integer_centralizer_subring j := intertwining_equiv_characterization.1
    (sum_mem fun i _ => intertwining_composition (pr.mem_under_E h_annihilator_2 (ha i)) (ha i))
  have pull := pr.hasse_deriv_quadratic_identity h_annihilator_2.alternating a rfl
  generalize ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i = s at hq mem pull
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial (le_self_add (a := H (complexity_bound_function t)) (b := t * t))
  let Φ (x : Fin r' × Fin r) := c • (a x.2 * aeval s (q x.1))
  choose T hT using fun x => p.matrix_factorization_existence_matrix_quadratic_forms p' (a := Φ x) (nsmul_mem (intertwining_composition (ha _)
    (intertwining_equiv_characterization.2 (by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => zsmul_mem (pow_mem mem i) _))) c)
  refine ⟨r' * r, (Nat.mul_le_mul hr' (hr.trans (Nat.self_le_factorial _))).trans
    (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)),
    T ∘ finProdFinEquiv.symm, Φ ∘ finProdFinEquiv.symm, fun i => hT _,
    (finProdFinEquiv.symm.sum_comp fun x => (Φ x)ᵀ * J (Fin h) ℤ * Φ x).trans ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib, neg_inj] at pull
  simp only [Φ, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← Finset.smul_sum, pull, ← Finset.mul_sum, hq, hc,
    mul_one, smul_smul]
  congr 1
  ring

end matrix_quadratic_forms_2
