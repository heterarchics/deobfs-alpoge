module
public import Proofs.specialization_height_bound_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.chart_data_matrix_quadratic_forms
open diophantine_approximation_height_bounds MvPolynomial

theorem derivation_vanishes_on_number_field_height_bound_specialization {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L]
    (D : Derivation ℚ L L) (ι : K →+* L) (c : K) : D (ι c) = 0 := by
  have hint : IsIntegral ℚ (ι c) := (Algebra.IsIntegral.isIntegral (R := ℚ) c).map ι.toRatAlgHom
  have h0 : Polynomial.aeval (ι c) (minpoly ℚ (ι c)) = 0 := minpoly.aeval ℚ (ι c)
  have hsep : (minpoly ℚ (ι c)).Separable := (minpoly.irreducible hint).separable
  have hd := D.map_aeval (minpoly ℚ (ι c)) (ι c)
  rw [h0, map_zero] at hd
  exact (smul_eq_zero.mp hd.symm).resolve_left (hsep.aeval_derivative_ne_zero h0)

theorem derivation_multivariate_polynomial_eval {K L σ : Type} [CommRing K] [Field L] [CharZero L] [Fintype σ] [DecidableEq σ]
    (D : Derivation ℚ L L) (ι : K →+* L) (hι : ∀ c, D (ι c) = 0) (z : σ → L) (p : MvPolynomial σ K) :
    D (eval₂ ι z p) = ∑ l, eval₂ ι z (pderiv l p) * D (z l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hι]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
    rw [add_comm]
    congr 1
    simp [apply_ite (eval₂ ι z)]

theorem eval_homogeneous_scaling_height_bound_specialization {K L σ : Type} [CommRing K] [CommRing L] [Fintype σ]
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) (ι : K →+* L) (c : L) (w : σ → L) :
    eval₂ ι (fun l => c * w l) p = c ^ d * eval₂ ι w p := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : ∑ i, s i = d := by
    have := hp (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs']
  ring

theorem det_cons_single_row_expansion {R : Type} [CommRing R] {n : ℕ} (k : Fin (n + 1)) (c : R)
    (row_at_label : Fin n → Fin (n + 1) → R) :
    (Matrix.of (Fin.cons (Pi.single k c) row_at_label : Fin (n + 1) → Fin (n + 1) → R)).det =
      (-1) ^ (k : ℕ) * c * (Matrix.of fun r l => row_at_label r (k.succAbove l)).det := by
  rw [Matrix.det_succ_row _ 0, Finset.sum_eq_single k]
  · simp [Matrix.submatrix]
  · intro l _ hl
    simp [Pi.single_apply, hl]
  · simp

theorem det_unit_first_row_expansion {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i : Fin (n + 1)) (h0 : M 0 i = 1) (hs : ∀ a : Fin n, M a.succ i = 0) :
    M.det = (-1) ^ (i : ℕ) * (M.submatrix Fin.succ i.succAbove).det := by
  rw [Matrix.det_succ_column _ i, Fin.sum_univ_succ]
  simp [h0, hs]

theorem det_cramer_ratio {R : Type} [CommRing R] {n : ℕ} (row_at_label : Fin n → Fin (n + 1) → R)
    (v : Fin (n + 1) → R) (frame_derivative_formula : ∀ r, ∑ l, row_at_label r l * v l = 0) (k k' : Fin (n + 1)) :
    (Matrix.of (Fin.cons (Pi.single k' 1) row_at_label : Fin (n + 1) → Fin (n + 1) → R)).det * v k =
      (Matrix.of (Fin.cons (Pi.single k 1) row_at_label : Fin (n + 1) → Fin (n + 1) → R)).det * v k' := by
  set A := Matrix.of (Fin.cons (Pi.single k' 1) row_at_label : Fin (n + 1) → Fin (n + 1) → R) with hA
  have hAv : A.mulVec v = Pi.single 0 (v k') := by
    funext r
    refine Fin.cases ?_ (fun r => ?_) r
    · simp [hA, Matrix.mulVec, dotProduct, Pi.single_apply]
    · simp [hA, Matrix.mulVec, dotProduct, frame_derivative_formula r, Pi.single_apply, Fin.succ_ne_zero]
  have h := congrArg (fun u => (A.adjugate.mulVec u) k) hAv
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  have h_update_col : A.updateRow 0 (Pi.single k 1) =
      Matrix.of (Fin.cons (Pi.single k 1) row_at_label : Fin (n + 1) → Fin (n + 1) → R) := by
    ext r l
    refine Fin.cases ?_ (fun r => ?_) r
    · simp
    · simp [hA, Matrix.updateRow_ne (Fin.succ_ne_zero r)]
  rw [← h_update_col, ← Matrix.adjugate_apply]
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm] using h

theorem det_special_matrix_sign {R : Type} [CommRing R] {n : ℕ} (z : Fin (n + 2) → R)
    (h_structure : Fin n → Fin (n + 2) → R) (h0 : z 0 = 1) (hD0 : ∀ a, h_structure a 0 = 0)
    (hD : ∀ a c : Fin n, h_structure a c.succ.castSucc = if c = a then 1 else 0) :
    (Matrix.of (Fin.cons (Pi.single (Fin.last _) 1) (Fin.cons z h_structure) : Fin (n + 2) → Fin (n + 2) → R)).det =
      (-1) ^ (n + 1) := by
  rw [det_cons_single_row_expansion, det_unit_first_row_expansion _ 0]
  · have h1 : ((Matrix.of fun r l => (Fin.cons z h_structure : Fin (n + 1) → Fin (n + 2) → R) r
        ((Fin.last _).succAbove l)).submatrix Fin.succ (0 : Fin (n + 1)).succAbove) = 1 := by
      ext a c
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ, Fin.succAbove_last, Fin.succAbove_zero,
        hD, Matrix.one_apply]
      by_cases h : a = c
      · simp [h]
      · simp [h, Ne.symm h]
    rw [h1]
    simp
  · simp [h0]
  · intro a
    simp [hD0]

theorem weight_transfer_via_matrix {R : Type} [CommRing R] {n : ℕ} (y z w : Fin (n + 2) → R) (h_structure arithmetic_expression_p_a_N : Fin n → Fin (n + 2) → R)
    (c : R) (d : Fin n → R) (hz : ∀ l, z l = c * w l) (hD : ∀ a l, h_structure a l = d a * w l + c * arithmetic_expression_p_a_N a l) :
    (Matrix.of (Fin.cons y (Fin.cons z h_structure) : Fin (n + 2) → Fin (n + 2) → R)) =
      Matrix.of (Fin.cons (Pi.single 0 1) (Fin.cons (c • Pi.single 1 1)
        fun a => d a • Pi.single 1 1 + c • Pi.single a.succ.succ 1) : Fin (n + 2) → Fin (n + 2) → R) *
      Matrix.of (Fin.cons y (Fin.cons w arithmetic_expression_p_a_N) : Fin (n + 2) → Fin (n + 2) → R) := by
  ext r l
  rw [Matrix.mul_apply]
  refine Fin.cases ?_ (fun r => ?_) r
  · simp [Pi.single_apply]
  · refine Fin.cases ?_ (fun a => ?_) r
    · simp [Pi.single_apply, hz]
    · simp [Pi.single_apply, add_mul, Finset.sum_add_distrib, hD]

theorem det_structured_matrix_power {R : Type} [CommRing R] {n : ℕ} (c : R) (d : Fin n → R) :
    (Matrix.of (Fin.cons (Pi.single 0 1) (Fin.cons (c • Pi.single 1 1)
      fun a => d a • Pi.single 1 1 + c • Pi.single a.succ.succ 1) : Fin (n + 2) → Fin (n + 2) → R)).det =
      c ^ (n + 1) := by
  have house_one_le_one_house_function_and_theta_polynomials : ∀ l : Fin (n + 1), Fin.succ l = 1 ↔ l = 0 := fun l => by
    rw [← Fin.succ_zero_eq_one, Fin.succ_inj]
  have e1 : (Matrix.of fun r l => (Fin.cons (c • Pi.single 1 1)
      fun a => d a • Pi.single 1 1 + c • Pi.single a.succ.succ 1 : Fin (n + 1) → Fin (n + 2) → R) r
        ((0 : Fin (n + 2)).succAbove l)) =
      Matrix.of (Fin.cons (Pi.single 0 c) (fun a => d a • Pi.single 0 1 + c • Pi.single a.succ 1) :
        Fin (n + 1) → Fin (n + 1) → R) := by
    ext r l
    refine Fin.cases ?_ (fun a => ?_) r
    · simp [Pi.single_apply, house_one_le_one_house_function_and_theta_polynomials]
    · simp [Pi.single_apply, house_one_le_one_house_function_and_theta_polynomials, Fin.succ_inj]
  have e2 : (Matrix.of fun (a : Fin n) (l : Fin n) =>
      (d a • Pi.single 0 1 + c • Pi.single a.succ 1 : Fin (n + 1) → R) ((0 : Fin (n + 1)).succAbove l)) =
      c • (1 : Matrix (Fin n) (Fin n) R) := by
    ext a l
    simp [Pi.single_apply, Matrix.one_apply, Fin.succ_ne_zero, eq_comm]
  rw [det_cons_single_row_expansion, e1, det_cons_single_row_expansion, e2, Matrix.det_smul, Matrix.det_one]
  simp only [Fin.val_zero, pow_zero, one_mul, Fintype.card_fin, mul_one]
  ring

theorem prime_ideal_extension_to_alg_closure {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℚ R]
    [Algebra.FiniteType ℚ R] (ιR : K →+* R) (p : Ideal R) [hp : p.IsPrime] :
    ∃ ψ : R →+* AlgebraicClosure K, ψ.comp ιR = algebraMap K (AlgebraicClosure K) ∧ ∀ r ∈ p, ψ r = 0 := by
  obtain ⟨m, hm, pm_intertwining⟩ := Ideal.exists_le_maximal p hp.ne_top
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType ℚ (R ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ m) (Ideal.Quotient.mkₐ_surjective ℚ m)
  haveI : Module.Finite ℚ (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (R ⧸ m)
  letI : Algebra K (R ⧸ m) := ((Ideal.Quotient.mk m).comp ιR).toAlgebra
  haveI : IsScalarTower ℚ K (R ⧸ m) := IsScalarTower.of_algebraMap_eq fun x =>
    RingHom.congr_fun (RingHom.ext_rat _ ((algebraMap K (R ⧸ m)).comp (algebraMap ℚ K))) x
  haveI : Algebra.IsAlgebraic K (R ⧸ m) := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let φ : (R ⧸ m) →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk m), ?_, fun r hr => ?_⟩
  · ext c
    exact φ.commutes c
  · simp [Ideal.Quotient.eq_zero_iff_mem.mpr (pm_intertwining hr)]

theorem instance_height_bound_specialization : residue_condition := by
  intro K _ _ P N F X hN hF hsmooth i b q
  classical
  obtain ⟨k, rfl⟩ : ∃ k, N = P.n + 3 + k := ⟨N - (P.n + 3), by omega⟩
  have h_z_ne_zero : ∀ l, X.z l ≠ 0 := by
    intro l
    obtain ⟨c, hc⟩ := X.surjective_cover l
    have h := P.x_ne c
    rw [X.x_inl_formula, hc] at h
    exact right_ne_zero_of_mul h
  have hγ_ne : ∀ c, X.ι (X.γ c) ≠ 0 := fun c => left_ne_zero_of_mul (X.x_inl_formula c ▸ P.x_ne c)
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = X.z (X.e b) := ⟨_, rfl⟩
  have h_c0_ne_zero_2 : c0 ≠ 0 := hc0 ▸ h_z_ne_zero _
  obtain ⟨w, hw⟩ : ∃ w : Fin (P.n + 2) → P.K, ∀ l, w l = X.z l / c0 := ⟨_, fun _ => rfl⟩
  have hzw : ∀ l, X.z l = c0 * w l := fun l => by rw [hw]; field_simp
  have h_z_eq_2 : X.z = fun l => c0 * w l := funext hzw
  have h_weight_eq_one : w (X.e b) = 1 := by rw [hw, ← hc0]; exact div_self h_c0_ne_zero_2
  have hw0 : w 0 = c0⁻¹ := by rw [hw, X.z_zero, one_div]
  have embed_preserves_closed_ball : ∀ l, w l ∈ P.local_deriv_bound b := by
    intro l
    obtain ⟨c, hc⟩ := X.surjective_cover l
    have h1 : P.x c / P.x b ∈ P.local_deriv_bound b := Algebra.subset_adjoin ⟨c, rfl⟩
    have h2 : X.ι (X.γ b / X.γ c) ∈ P.local_deriv_bound b := X.constant_function_in_set b _
    have : w l = P.x c / P.x b * X.ι (X.γ b / X.γ c) := by
      rw [hw, X.x_inl_formula, X.x_inl_formula, hc, map_div₀, hc0]
      field_simp [hγ_ne b, hγ_ne c, h_z_ne_zero l, h_z_ne_zero (X.e b)]
    rw [this]
    exact Subalgebra.mul_mem _ h1 h2
  haveI : Algebra.FiniteType ℚ (P.local_deriv_bound b) :=
    (Subalgebra.fg_iff_finiteType _).mp ⟨Finset.univ.image (fun i => P.x i / P.x b), by simp [Pair.local_deriv_bound]⟩
  let ιR : K →+* P.local_deriv_bound b := X.ι.codRestrict (P.local_deriv_bound b) (X.constant_function_in_set b)
  let choice_extension : Fin (P.n + 2) → P.local_deriv_bound b := fun l => ⟨w l, embed_preserves_closed_ball l⟩
  have complex_sign_to_zmod2 : ∀ p : MvPolynomial (Fin (P.n + 2)) K, ((eval₂ ιR choice_extension p : P.local_deriv_bound b) : P.K) = eval₂ X.ι w p := by
    intro p
    have h1 : ((P.local_deriv_bound b).val.toRingHom).comp ιR = X.ι := RingHom.ext fun _ => rfl
    have h2 : (P.local_deriv_bound b).val.toRingHom ∘ choice_extension = w := rfl
    have := MvPolynomial.eval₂_comp_left ((P.local_deriv_bound b).val.toRingHom) ιR choice_extension p
    rw [h1, h2] at this
    exact this
  have h_partial_choice : choice_extension (X.e b) = 1 := Subtype.ext (by simp [choice_extension, h_weight_eq_one])
  have h_normalized_ratio : eval₂ X.ι X.z F = 0 := (X.lifted_polynomial _ F hF).mpr dvd_rfl
  have h_nested_poly_bounded : eval₂ X.ι w F = 0 := by
    have h := eval_homogeneous_scaling_height_bound_specialization hF X.ι c0 w
    rw [← h_z_eq_2, h_normalized_ratio] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ h_c0_ne_zero_2)
  have h_euler_relation : ∑ l, choice_extension l * eval₂ ιR choice_extension (pderiv l F) = 0 := by
    have h := congrArg (eval₂Hom ιR choice_extension) hF.sum_X_mul_pderiv
    simp only [map_sum, map_mul, map_nsmul, coe_eval₂Hom, eval₂_X] at h
    refine h.trans ?_
    have : eval₂ ιR choice_extension F = 0 := Subtype.ext (by rw [complex_sign_to_zmod2]; exact h_nested_poly_bounded)
    rw [this, smul_zero]
  obtain ⟨j, hj, h_j_in_q⟩ : ∃ j, j ≠ X.e b ∧ eval₂ ιR choice_extension (pderiv j F) ∉ q.asIdeal := by
    by_contra hcon
    push_neg at hcon
    have cubic_diophantine_bound_for_helper_fn : ∀ l, eval₂ ιR choice_extension (pderiv l F) ∈ q.asIdeal := by
      intro l
      rcases eq_or_ne l (X.e b) with rfl | hl
      · have hsum := h_euler_relation
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (X.e b)), h_partial_choice, one_mul] at hsum
        rw [eq_neg_of_add_eq_zero_left hsum]
        exact q.asIdeal.neg_mem_iff.mpr (q.asIdeal.sum_mem fun l' hl' =>
          q.asIdeal.mul_mem_left _ (hcon l' (Finset.ne_of_mem_erase hl')))
      · exact hcon l hl
    obtain ⟨ψ, prime_ext_holds, h_ideal_5⟩ := prime_ideal_extension_to_alg_closure ιR q.asIdeal
    have existence_special_eigenvector := hsmooth (fun l => ψ (choice_extension l)) (fun l => by
      rw [aeval_def, ← prime_ext_holds]
      exact (MvPolynomial.eval₂_comp_left ψ ιR choice_extension (pderiv l F)).symm.trans (h_ideal_5 _ (cubic_diophantine_bound_for_helper_fn l)))
    have := congrFun existence_special_eigenvector (X.e b)
    simp only [h_partial_choice, map_one, Pi.zero_apply] at this
    exact one_ne_zero this
  obtain ⟨h_succ_above, h_not_in_ideal⟩ := Fin.exists_succAbove_eq hj.symm
  have h_pderiv_ne_zero_2 : eval₂ X.ι w (pderiv j F) ≠ 0 := by
    intro h0
    apply h_j_in_q
    have : eval₂ ιR choice_extension (pderiv j F) = 0 := Subtype.ext (by rw [complex_sign_to_zmod2]; exact h0)
    rw [this]
    exact q.asIdeal.zero_mem
  have integral_valued_implies_bounded_denominator : (1 : P.local_deriv_bound b) ∉ q.asIdeal := (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top
  let σ : Fin P.n → Fin (P.n + 2) := fun c => j.succAbove (h_succ_above.succAbove c)
  let teich_def : Fin P.n → P.local_deriv_bound b := fun c => if choice_extension (σ c) ∈ q.asIdeal then choice_extension (σ c) + 1 else choice_extension (σ c)
  have h_subset_closure_3 : ∀ c, teich_def c ∉ q.asIdeal := by
    intro c
    by_cases h : choice_extension (σ c) ∈ q.asIdeal
    · simp only [teich_def, if_pos h]
      intro h'
      exact integral_valued_implies_bounded_denominator (by simpa using q.asIdeal.sub_mem h' h)
    · simpa [teich_def, if_neg h] using h
  let U : Fin P.n → P.K := fun c => (teich_def c : P.K)
  have h_nonzero_15 : ∀ c, U c ≠ 0 := fun c h => h_subset_closure_3 c (by
    have : teich_def c = 0 := Subtype.ext h
    rw [this]
    exact q.asIdeal.zero_mem)
  have h_mul_le_12 : ∀ a c, P.shift_deriv a (U c) = P.shift_deriv a (w (σ c)) := by
    intro a c
    by_cases h : choice_extension (σ c) ∈ q.asIdeal <;> simp [U, teich_def, h, choice_extension, Derivation.map_one_eq_zero]
  have dual_alg_hom : ∀ a c, P.shift_deriv a (X.ι c) = 0 := fun a c => derivation_vanishes_on_number_field_height_bound_specialization _ _ _
  have weight_component : ∀ r, ∑ l, (Fin.cons X.z (fun a l => P.shift_deriv a (X.z l)) : Fin (P.n + 1) → Fin (P.n + 2) → P.K) r l *
      eval₂ X.ι X.z (pderiv l F) = 0 := by
    intro r
    refine Fin.cases ?_ (fun a => ?_) r
    · have h := congrArg (eval₂Hom X.ι X.z) hF.sum_X_mul_pderiv
      simp only [map_sum, map_mul, map_nsmul, coe_eval₂Hom, eval₂_X] at h
      simpa [h_normalized_ratio] using h
    · have h := derivation_multivariate_polynomial_eval (P.shift_deriv a) X.ι (dual_alg_hom a) X.z F
      rw [h_normalized_ratio, map_zero] at h
      simpa [mul_comm] using h.symm
  have hadj := det_cramer_ratio (Fin.cons X.z (fun a l => P.shift_deriv a (X.z l)))
    (fun l => eval₂ X.ι X.z (pderiv l F)) weight_component j (Fin.last _)
  have h_det_prod_eq := det_special_matrix_sign X.z (fun a l => P.shift_deriv a (X.z l)) X.z_zero
    (fun a => by rw [X.z_zero]; exact Derivation.map_one_eq_zero _) (fun a c => X.dual c a)
  have h_support_finite_6 := weight_transfer_via_matrix (Pi.single j 1) X.z w (fun a l => P.shift_deriv a (X.z l)) (fun a l => P.shift_deriv a (w l)) c0
    (fun a => P.shift_deriv a c0) hzw (fun a l => by rw [hzw l, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring)
  have det_eq_one_2 := det_structured_matrix_power c0 (fun a => P.shift_deriv a c0)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (Matrix.of fun a c => P.shift_deriv a (w (σ c))).det := ⟨_, rfl⟩
  have h_det_eq_9 : (Matrix.of (Fin.cons (Pi.single j 1) (Fin.cons w fun a l => P.shift_deriv a (w l)) :
      Fin (P.n + 2) → Fin (P.n + 2) → P.K)).det = (-1) ^ (j : ℕ) * ((-1) ^ (h_succ_above : ℕ) * Δ) := by
    rw [det_cons_single_row_expansion, det_unit_first_row_expansion _ h_succ_above, hΔ, mul_one]
    · congr 3
    · simp [h_not_in_ideal, h_weight_eq_one]
    · intro a
      simp [h_not_in_ideal, h_weight_eq_one, Derivation.map_one_eq_zero]
  have length_le_diam : P.determinant_ratio U = (∏ c, U c)⁻¹ * Δ := by
    rw [hΔ, ← Matrix.det_transpose, ← Finset.prod_inv_distrib, ← Matrix.det_mul_column]
    unfold Pair.determinant_ratio
    congr 1
    ext c a
    simp [h_mul_le_12, div_eq_inv_mul]
  have h_j_bound_3 : eval₂ X.ι X.z (pderiv j F) = c0 ^ (P.n + 2 + k) * eval₂ X.ι w (pderiv j F) := by
    have h := eval_homogeneous_scaling_height_bound_specialization (hF.pderiv (i := j)) X.ι c0 w
    rw [← h_z_eq_2, show P.n + 3 + k - 1 = P.n + 2 + k by omega] at h
    exact h
  have v_le_bound_expr : (-1 : P.K) ^ (P.n + 1) * eval₂ X.ι X.z (pderiv j F) =
      c0 ^ (P.n + 1) * ((-1) ^ (j : ℕ) * ((-1) ^ (h_succ_above : ℕ) * Δ)) * eval₂ X.ι X.z (pderiv (Fin.last _) F) := by
    have h := hadj
    rw [h_det_prod_eq, h_support_finite_6, Matrix.det_mul, det_eq_one_2, h_det_eq_9] at h
    linear_combination h
  have v_eval_ratio_eq : eval₂ X.ι X.z (pderiv (Fin.last _) F) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, h_j_bound_3] at v_le_bound_expr
    have : c0 ^ (P.n + 2 + k) * eval₂ X.ι w (pderiv j F) = 0 := by simpa using v_le_bound_expr
    exact mul_ne_zero (pow_ne_zero _ h_c0_ne_zero_2) h_pderiv_ne_zero_2 this
  have hsq : ∀ m : ℕ, ((-1 : P.K) ^ m) * (-1) ^ m = 1 := fun m => by rw [← mul_pow]; norm_num
  obtain ⟨ε, hε⟩ : ∃ ε : P.K, ε = (-1) ^ (P.n + 1) * (-1) ^ (j : ℕ) * (-1) ^ (h_succ_above : ℕ) := ⟨_, rfl⟩
  have h_eps_sq_eq_one : ε * ε = 1 := by
    rw [hε]
    linear_combination ((-1 : P.K) ^ (j : ℕ) * (-1) ^ (j : ℕ) * (-1) ^ (h_succ_above : ℕ) * (-1) ^ (h_succ_above : ℕ)) * hsq (P.n + 1) +
      ((-1 : P.K) ^ (h_succ_above : ℕ) * (-1) ^ (h_succ_above : ℕ)) * hsq j + hsq h_succ_above
  have hε_ne : ε ≠ 0 := fun h => by simp [h] at h_eps_sq_eq_one
  have pderiv_eval_eq : Δ * eval₂ X.ι X.z (pderiv (Fin.last _) F) = ε * c0 ^ (k + 1) * eval₂ X.ι w (pderiv j F) := by
    apply mul_left_cancel₀ (pow_ne_zero (P.n + 1) h_c0_ne_zero_2)
    rw [hε]
    linear_combination (-((-1 : P.K) ^ (j : ℕ) * (-1) ^ (h_succ_above : ℕ))) * v_le_bound_expr +
      ((-1 : P.K) ^ (P.n + 1) * (-1) ^ (j : ℕ) * (-1) ^ (h_succ_above : ℕ)) * h_j_bound_3 -
      (c0 ^ (P.n + 1) * Δ * eval₂ X.ι X.z (pderiv (Fin.last _) F)) * hsq j -
      (c0 ^ (P.n + 1) * Δ * eval₂ X.ι X.z (pderiv (Fin.last _) F) * ((-1 : P.K) ^ (j : ℕ)) ^ 2) * hsq h_succ_above
  have hneg : ∀ m : ℕ, ((-1 : P.K) ^ m) ∈ P.local_deriv_bound b := fun m =>
    Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) m
  have u_le_u_sq : ∀ c, (teich_def c : P.K) * (U c)⁻¹ = 1 := fun c => mul_inv_cancel₀ (h_nonzero_15 c)
  have hP : (∏ c, U c) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => h_nonzero_15 c
  refine ⟨1, fun _ => w i * w 0 ^ k * (∏ c, U c) / (ε * eval₂ X.ι w (pderiv j F)), fun _ _ => U, ?_, ?_, ?_⟩
  · intro _
    unfold Pair.algebraic_dependence_pair
    refine ⟨eval₂ ιR choice_extension (pderiv j F), h_j_in_q, ?_⟩
    rw [complex_sign_to_zmod2]
    have : eval₂ X.ι w (pderiv j F) * (w i * w 0 ^ k * (∏ c, U c) / (ε * eval₂ X.ι w (pderiv j F))) =
        w i * w 0 ^ k * (∏ c, U c) * ε := by
      rw [div_eq_mul_inv, mul_inv, inv_eq_of_mul_eq_one_right h_eps_sq_eq_one]
      field_simp <;> ring
    rw [this]
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (embed_preserves_closed_ball i)
      (Subalgebra.pow_mem _ (embed_preserves_closed_ball 0) _)) (Subalgebra.prod_mem _ fun c _ => (teich_def c).2)) ?_
    rw [hε]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hneg _) (hneg _)) (hneg _)
  · intro _ _ c
    show P.unit_condition b q (U c)
    unfold Pair.unit_condition Pair.algebraic_dependence_pair
    refine ⟨h_nonzero_15 c, fun j' => ⟨0, ⟨1, integral_valued_implies_bounded_denominator, ?_⟩, ⟨teich_def c, h_subset_closure_3 c, ?_⟩⟩⟩
    · rw [pow_zero, one_mul]
      exact Subalgebra.mul_mem _ (1 : P.local_deriv_bound b).2 (teich_def c).2
    · simp only [pow_zero, one_mul, u_le_u_sq]
      exact Subalgebra.one_mem _
  · simp only [pow_zero, div_one, Finset.univ_unique, Finset.sum_singleton, Finset.prod_singleton]
    rw [length_le_diam, hzw i, hw0, div_eq_iff v_eval_ratio_eq]
    have e1 : c0⁻¹ ^ k * c0 ^ (k + 1) = c0 := by
      rw [inv_pow, pow_succ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h_c0_ne_zero_2), one_mul]
    have e2 : (∏ c, U c) * (∏ c, U c)⁻¹ = 1 := mul_inv_cancel₀ hP
    have eval_one_neg_three_sum_twelve : (ε * eval₂ X.ι w (pderiv j F))⁻¹ * (ε * eval₂ X.ι w (pderiv j F)) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero hε_ne h_pderiv_ne_zero_2)
    calc c0 * w i = w i * (c0⁻¹ ^ k * c0 ^ (k + 1)) * ((∏ c, U c) * (∏ c, U c)⁻¹) *
          ((ε * eval₂ X.ι w (pderiv j F))⁻¹ * (ε * eval₂ X.ι w (pderiv j F))) := by
            rw [e1, e2, eval_one_neg_three_sum_twelve]; ring
      _ = w i * c0⁻¹ ^ k * (∏ c, U c) / (ε * eval₂ X.ι w (pderiv j F)) * (∏ c, U c)⁻¹ *
          (ε * c0 ^ (k + 1) * eval₂ X.ι w (pderiv j F)) := by rw [div_eq_mul_inv]; ring
      _ = _ := by rw [← pderiv_eval_eq]; ring

end bounded_height_framework.V.chart_data_matrix_quadratic_forms
