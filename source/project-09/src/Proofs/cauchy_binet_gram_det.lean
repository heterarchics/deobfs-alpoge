import Proofs.viscosity_solution_equiv

noncomputable section

open Matrix
open scoped ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation

private theorem norm_sq_eq_star_dot_self {N : ℕ} (v : complex_vector_main_multivariable_approximation N) : (squared_norm_sum_main_multivariable_approximation v : ℂ) = star v ⬝ᵥ v := by
  simp only [squared_norm_sum_main_multivariable_approximation, dotProduct, Complex.ofReal_sum, Complex.ofReal_pow, Pi.star_apply, Complex.star_def,
    Complex.conj_mul']

private theorem norm_squared_nonneg {N : ℕ} (v : complex_vector_main_multivariable_approximation N) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem norm_pos_on_sphere {N : ℕ} {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation y := by
  refine (norm_squared_nonneg y).lt_of_ne fun h => hy ?_
  have : star y ⬝ᵥ y = 0 := by rw [← norm_sq_eq_star_dot_self, ← h, Complex.ofReal_zero]
  exact dotProduct_star_self_eq_zero.mp this

private theorem cauchy_binet_det_expansion {R : Type} [CommRing R] {k N : ℕ} (A : Matrix (Fin k) (Fin N) R)
    (C : Matrix (Fin N) (Fin k) R) :
    (A * C).det = ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det * ∏ i, C (p i) i := by
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

private theorem cauchy_binet_perm_invariance {R : Type} [CommRing R] {k N : ℕ} (A : Matrix (Fin k) (Fin N) R)
    (C : Matrix (Fin N) (Fin k) R) (τ : Equiv.Perm (Fin k)) :
    ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det * ∏ i, C (p i) i =
      ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det *
        ((Equiv.Perm.sign τ : ℤ) * ∏ j, C (p j) (τ.symm j)) := by
  rw [← Equiv.sum_comp (Equiv.arrowCongr τ.symm (Equiv.refl (Fin N)))]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (of fun a b => A a ((Equiv.arrowCongr τ.symm (Equiv.refl (Fin N)) p) b)) =
      (of fun a b => A a (p b)).submatrix id τ := by
    ext a b; rfl
  have h2 : ∏ i, C ((Equiv.arrowCongr τ.symm (Equiv.refl (Fin N)) p) i) i = ∏ j, C (p j) (τ.symm j) := by
    rw [← Equiv.prod_comp τ (fun j => C (p j) (τ.symm j))]
    simp only [Equiv.symm_apply_apply]; rfl
  rw [h1, h2, det_permute']
  ring

private theorem cauchy_binet_formula_main_multivariable_approximation {R : Type} [CommRing R] {k N : ℕ} (A : Matrix (Fin k) (Fin N) R)
    (C : Matrix (Fin N) (Fin k) R) :
    (k.factorial : R) * (A * C).det =
      ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det * (of fun a b => C (p a) b).det := by
  have hk : (k.factorial : R) * (A * C).det = ∑ τ : Equiv.Perm (Fin k), (A * C).det := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hk]
  rw [Finset.sum_congr rfl fun τ _ => (cauchy_binet_det_expansion A C).trans (cauchy_binet_perm_invariance A C τ)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← det_transpose, det_apply']
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun τ => ?_
  simp [Equiv.Perm.inv_def]

private theorem gram_det_complex {N k : ℕ} (B : Fin k → complex_vector_main_multivariable_approximation N) :
    (k.factorial : ℂ) * (of fun a b => star (B a) ⬝ᵥ B b).det = (squared_norm_sum_main_multivariable_approximation (reindexed_matrix_det B) : ℂ) := by
  have hAC : (of fun a b => star (B a) ⬝ᵥ B b) =
      (of fun a i => star (B a i)) * (of fun i b => B b i : Matrix (Fin N) (Fin k) ℂ) := by
    ext a b; simp [mul_apply, dotProduct]
  rw [hAC, cauchy_binet_formula_main_multivariable_approximation]
  unfold squared_norm_sum_main_multivariable_approximation
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (of fun a b => (of fun a i => star (B a i) : Matrix (Fin k) (Fin N) ℂ) a (p b)).det =
      starRingEnd ℂ (reindexed_matrix_det B p) := by
    rw [reindexed_matrix_det, RingHom.map_det]; rfl
  have h2 : (of fun a b => (of fun i b => B b i : Matrix (Fin N) (Fin k) ℂ) (p a) b).det = reindexed_matrix_det B p := by
    rw [reindexed_matrix_det, ← det_transpose]; rfl
  rw [h1, h2, Complex.conj_mul']

private theorem gram_det_real {N k : ℕ} (B : Fin k → complex_vector_main_multivariable_approximation N) :
    (k.factorial : ℝ) * inner_product_of_up_maps_formula B = squared_norm_sum_main_multivariable_approximation (reindexed_matrix_det B) := by
  have h := congrArg Complex.re (gram_det_complex B)
  simpa [inner_product_of_up_maps_formula] using h

private theorem gram_det_pos_iff_linindep {N k : ℕ} (B : Fin k → complex_vector_main_multivariable_approximation N) : 0 < inner_product_of_up_maps_formula B ↔ LinearIndependent ℂ B := by
  classical
  set G := (of fun a b => star (B a) ⬝ᵥ B b : Matrix (Fin k) (Fin k) ℂ) with hG
  have hnn : 0 ≤ inner_product_of_up_maps_formula B := by
    have h := gram_det_real B
    have : 0 ≤ squared_norm_sum_main_multivariable_approximation (reindexed_matrix_det B) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← h] at this
    exact nonneg_of_mul_nonneg_right this (by exact_mod_cast Nat.factorial_pos k)
  have det_bound_divisibility : G.det = (inner_product_of_up_maps_formula B : ℂ) := by
    have h1 := gram_det_complex B
    rw [← gram_det_real B] at h1
    have kernel_nonzero : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    apply mul_left_cancel₀ kernel_nonzero
    rw [h1]; push_cast; ring
  have gram_det_result : Matrix.gram ℂ (fun a => (WithLp.toLp 2 (B a) : EuclideanSpace ℂ (Fin N))) = G := by
    ext a b
    simp [hG, PiLp.inner_apply, dotProduct, mul_comm]
  rw [hnn.lt_iff_ne', ← Complex.ofReal_ne_zero, ← det_bound_divisibility, ← gram_det_result,
    Matrix.det_gram_ne_zero_iff_linearIndependent]
  constructor
  · intro h
    exact LinearIndependent.of_comp (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).symm.toLinearMap h
  · intro h
    exact LinearIndependent.of_comp (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).toLinearMap h

private theorem gram_det_transform {N k : ℕ} (B : Fin k → complex_vector_main_multivariable_approximation N) (M : Matrix (Fin k) (Fin k) ℂ) :
    inner_product_of_up_maps_formula (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * inner_product_of_up_maps_formula B := by
  have h_matrix_def_2 : (of fun a b => star (∑ c, M a c • B c) ⬝ᵥ ∑ d, M b d • B d : Matrix (Fin k) (Fin k) ℂ) =
      M.map (starRingEnd ℂ) * (of fun a b => star (B a) ⬝ᵥ B b) * Mᵀ := by
    ext a b
    simp only [of_apply, star_sum, star_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, mul_apply, map_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [Complex.star_def]
    ring
  unfold inner_product_of_up_maps_formula
  rw [h_matrix_def_2, det_mul, det_mul, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    mul_comm _ M.det, ← mul_assoc, mul_comm M.det, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]

private theorem gram_det_cons_orthogonal_decomp {N k : ℕ} (y : complex_vector_main_multivariable_approximation N) (hy : y ≠ 0) (V : Fin k → complex_vector_main_multivariable_approximation N) :
    inner_product_of_up_maps_formula (Fin.cons y V : Fin (k + 1) → complex_vector_main_multivariable_approximation N) =
      squared_norm_sum_main_multivariable_approximation y * inner_product_of_up_maps_formula (fun j => V j - (star y ⬝ᵥ V j / (squared_norm_sum_main_multivariable_approximation y : ℂ)) • y) := by
  set c : Fin k → ℂ := fun j => star y ⬝ᵥ V j / (squared_norm_sum_main_multivariable_approximation y : ℂ) with hc
  set W : Fin k → complex_vector_main_multivariable_approximation N := fun j => V j - c j • y with hW
  have hny : (squared_norm_sum_main_multivariable_approximation y : ℂ) ≠ 0 := by
    rw [norm_sq_eq_star_dot_self]
    intro h
    exact hy (dotProduct_star_self_eq_zero.mp h)
  set M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    of fun a b => (if a = b then 1 else 0) - (if b = 0 then (Fin.cons 0 c : Fin (k + 1) → ℂ) a else 0) with hM
  have hMdet : M.det = 1 := by
    rw [det_of_isLowerTriangular M ?_]
    · refine Finset.prod_eq_one fun i _ => ?_
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [hM]
    · intro i j hij
      have hj : j ≠ 0 := by rintro rfl; exact absurd hij (Fin.not_lt_zero _)
      have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      simp [hM, hj, ne_of_lt hij']
  have ps_val_galois : (fun a => ∑ b, M a b • (Fin.cons y V : Fin (k + 1) → complex_vector_main_multivariable_approximation N) b) = Fin.cons y W := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [Fin.sum_univ_succ]
      simp [hM, Fin.succ_ne_zero]
      exact Finset.sum_eq_zero fun x _ => by simp [(Fin.succ_ne_zero x).symm]
    · rw [Fin.sum_univ_succ]
      simp only [hM, of_apply, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ite_false, ite_true,
        Fin.succ_inj, sub_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, hW]
      simp [sub_eq_add_neg, add_comm]
  have h1 := gram_det_transform (Fin.cons y V : Fin (k + 1) → complex_vector_main_multivariable_approximation N) M
  rw [ps_val_galois, hMdet, norm_one, one_pow, one_mul] at h1
  rw [← h1]
  unfold inner_product_of_up_maps_formula
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have hz : ∀ j : Fin k, star y ⬝ᵥ W j = 0 := by
    intro j
    simp only [hW, hc, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← norm_sq_eq_star_dot_self]
    field_simp
    ring
  simp only [of_apply, Fin.cons_zero, Fin.cons_succ, hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Fin.val_zero, pow_zero, one_mul, ← norm_sq_eq_star_dot_self, Fin.succAbove_zero]
  rw [Complex.re_ofReal_mul]
  rfl

private theorem product_le_am_gm {k : ℕ} (z : Fin k → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / k) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => (1 : ℝ)) z (fun _ _ => zero_le_one)
    (by simp; exact_mod_cast hk) (fun i _ => hz i)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_mul] at h
  have hp : 0 ≤ ∏ i, z i := Finset.prod_nonneg fun i _ => hz i
  calc ∏ i, z i = ((∏ i, z i) ^ ((k : ℝ)⁻¹)) ^ k := (Real.rpow_inv_natCast_pow hp hk.ne').symm
    _ ≤ ((∑ i, z i) / k) ^ k := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h k

private theorem gram_det_le_am_gm {N k : ℕ} (W : Fin k → complex_vector_main_multivariable_approximation N) :
    inner_product_of_up_maps_formula W ≤ ((∑ j, squared_norm_sum_main_multivariable_approximation (W j)) / k) ^ k := by
  set G : Matrix (Fin k) (Fin k) ℂ := of fun a b => star (W a) ⬝ᵥ W b with hG
  have hG' : G = Matrix.gram ℂ (fun a => WithLp.toLp 2 (W a) : Fin k → EuclideanSpace ℂ (Fin N)) := by
    ext a b
    simp [hG, Matrix.gram_apply, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have quadratic_form_nonneg : G.PosSemidef := hG' ▸ Matrix.posSemidef_gram ℂ _
  have h2 : G.trace = ∑ j, (squared_norm_sum_main_multivariable_approximation (W j) : ℂ) := by simp [Matrix.trace, hG, norm_sq_eq_star_dot_self]
  have pred_trace : ∑ j, squared_norm_sum_main_multivariable_approximation (W j) = ∑ i, quadratic_form_nonneg.isHermitian.eigenvalues i := by
    have := congrArg Complex.re (h2.symm.trans quadratic_form_nonneg.isHermitian.trace_eq_sum_eigenvalues)
    simpa using this
  have det_bound_divisibility : inner_product_of_up_maps_formula W = ∏ i, quadratic_form_nonneg.isHermitian.eigenvalues i := by
    show G.det.re = _
    rw [quadratic_form_nonneg.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    exact Complex.ofReal_re _
  rw [det_bound_divisibility, pred_trace]
  exact product_le_am_gm _ quadratic_form_nonneg.eigenvalues_nonneg

private theorem norm_sq_orthogonal_projection_identity {N : ℕ} (y : complex_vector_main_multivariable_approximation N) (hy : y ≠ 0) (V : complex_vector_main_multivariable_approximation N) :
    squared_norm_sum_main_multivariable_approximation (V - (star y ⬝ᵥ V / (squared_norm_sum_main_multivariable_approximation y : ℂ)) • y) = squared_norm_sum_main_multivariable_approximation y * normalized_schur_complement y V := by
  have hn : (squared_norm_sum_main_multivariable_approximation y : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_on_sphere hy).ne'
  have hconj : star (star y ⬝ᵥ V) = star V ⬝ᵥ y := by
    simp [dotProduct, mul_comm]
  have hnorm : ((‖star y ⬝ᵥ V‖ ^ 2 : ℝ) : ℂ) = (star V ⬝ᵥ y) * (star y ⬝ᵥ V) := by
    rw [← hconj, Complex.ofReal_pow, Complex.star_def]; exact (Complex.conj_mul' _).symm
  apply Complex.ofReal_injective
  rw [norm_sq_eq_star_dot_self (V - _)]
  simp only [normalized_schur_complement, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow, hnorm]
  simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    star_div₀, hconj, Complex.star_def, Complex.conj_ofReal, ← norm_sq_eq_star_dot_self]
  field_simp
  ring

private theorem log_hessian_eq_divergence (hL : second_derivative_axioms) {N : ℕ} (y : complex_vector_main_multivariable_approximation N) (hy : y ≠ 0) (V : complex_vector_main_multivariable_approximation N) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => Real.log (squared_norm_sum_main_multivariable_approximation z)) y V = normalized_schur_complement y V := by
  have hpos := norm_pos_on_sphere hy
  have analytic_at_squared_norm : ContDiffAt ℝ 2 (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) y := by
    have : ContDiff ℝ 2 (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) :=
      ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
    exact this.contDiffAt
  have nonvanishing_log_representation : ContDiffAt ℝ 2 Real.log (squared_norm_sum_main_multivariable_approximation y) := Real.contDiffAt_log.mpr hpos.ne'
  have h := hL.2.2.1 (complex_vector_main_multivariable_approximation N) Real.log squared_norm_sum_main_multivariable_approximation y V analytic_at_squared_norm nonvanishing_log_representation
  have hd : deriv (deriv Real.log) (squared_norm_sum_main_multivariable_approximation y) = -(squared_norm_sum_main_multivariable_approximation y ^ 2)⁻¹ := by
    rw [Real.deriv_log', deriv_inv]
  change complex_hessian_quadratic_form_main_multivariable_approximation (Real.log ∘ squared_norm_sum_main_multivariable_approximation) y V = _
  rw [h, hd, Real.deriv_log, (hL.2.2.2 N y V).1, (hL.2.2.2 N y V).2, normalized_schur_complement]
  field_simp
  ring

private theorem divergence_nonneg_main_multivariable_approximation {N : ℕ} (y V : complex_vector_main_multivariable_approximation N) : 0 ≤ normalized_schur_complement y V := by
  by_cases hy : y = 0
  · simp [normalized_schur_complement, hy, squared_norm_sum_main_multivariable_approximation]
  have h := norm_sq_orthogonal_projection_identity y hy V
  have := norm_squared_nonneg (V - (star y ⬝ᵥ V / (squared_norm_sum_main_multivariable_approximation y : ℂ)) • y)
  exact nonneg_of_mul_nonneg_right (h ▸ this) (norm_pos_on_sphere hy)

private theorem divergence_upper_bound {N : ℕ} (y : complex_vector_main_multivariable_approximation N) (hy : y ≠ 0) (V : complex_vector_main_multivariable_approximation N) :
    normalized_schur_complement y V ≤ squared_norm_sum_main_multivariable_approximation V / squared_norm_sum_main_multivariable_approximation y := by
  have h := norm_pos_on_sphere hy
  rw [normalized_schur_complement, div_le_div_iff₀ (by positivity) h]
  nlinarith [sq_nonneg ‖star y ⬝ᵥ V‖, norm_squared_nonneg V]

private theorem divergence_invariance {N : ℕ} (y : complex_vector_main_multivariable_approximation N) (hy : y ≠ 0) (V : complex_vector_main_multivariable_approximation N) (c a : ℂ) (hc : c ≠ 0) :
    normalized_schur_complement (c • y) (c • V + a • y) = normalized_schur_complement y V := by
  have hny : (squared_norm_sum_main_multivariable_approximation y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_on_sphere hy).ne'
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hconj : (starRingEnd ℂ) (star y ⬝ᵥ V) = star V ⬝ᵥ y := by
    simp [dotProduct, map_sum, mul_comm]
  apply Complex.ofReal_injective
  simp only [normalized_schur_complement]
  push_cast
  simp only [norm_sq_eq_star_dot_self, ← Complex.ofReal_pow, hsq]
  simp only [star_add, star_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, map_add, map_mul, Complex.star_def, Complex.conj_conj, hconj]
  rw [← norm_sq_eq_star_dot_self] at *
  rw [Complex.conj_ofReal]
  have hc' : (starRingEnd ℂ) c ≠ 0 := (map_ne_zero _).mpr hc
  field_simp
  ring

theorem main_result_22 : prop_implication_chain_f_main_multivariable_approximation := by
  intro hL N k
  refine ⟨fun B => ⟨gram_det_real B, gram_det_pos_iff_linindep B, gram_det_transform B⟩, fun y hy => ⟨fun V => ?_,
    fun V => ⟨log_hessian_eq_divergence hL y hy V, divergence_nonneg_main_multivariable_approximation y V, divergence_upper_bound y hy V,
      fun c a hc => divergence_invariance y hy V c a hc⟩⟩⟩
  have hy0 : 0 < squared_norm_sum_main_multivariable_approximation y := norm_pos_on_sphere hy
  rw [gram_det_cons_orthogonal_decomp y hy V]
  calc squared_norm_sum_main_multivariable_approximation y * inner_product_of_up_maps_formula (fun j => V j - (star y ⬝ᵥ V j / (squared_norm_sum_main_multivariable_approximation y : ℂ)) • y)
      ≤ squared_norm_sum_main_multivariable_approximation y * ((∑ j, squared_norm_sum_main_multivariable_approximation (V j - (star y ⬝ᵥ V j / (squared_norm_sum_main_multivariable_approximation y : ℂ)) • y)) / k) ^ k :=
        mul_le_mul_of_nonneg_left (gram_det_le_am_gm _) hy0.le
    _ = squared_norm_sum_main_multivariable_approximation y ^ (k + 1) * ((∑ j, normalized_schur_complement y (V j)) / k) ^ k := by
        simp_rw [norm_sq_orthogonal_projection_identity y hy, ← Finset.mul_sum, mul_div_assoc, mul_pow, pow_succ]
        ring

end bounded_height_framework.main_multivariable_approximation
