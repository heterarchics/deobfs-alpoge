module
public import Proofs.valuation_heights_kahler
public import Proofs.subfield_kernel_scaling

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.heights_valuations_kahler

open Polynomial IntermediateField

namespace resultant_degree_bounds_3

lemma nat_degree_matrix_det_bound {k : Type} [Field k] {m e : ℕ} (M : Matrix (Fin m) (Fin m) k[X])
    (hM : ∀ i j, (M i j).natDegree ≤ e) : M.det.natDegree ≤ m * e := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin m, e := Finset.sum_le_sum fun i _ => hM _ _
    _ = m * e := by simp

lemma resultant_degree_bound_resultant_degree_bounds_2 {k : Type} [Field k] {e : ℕ} (f g : k[X][X]) (a b : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ e) (hg : ∀ i, (g.coeff i).natDegree ≤ e) :
    (resultant f g a b).natDegree ≤ (a + b) * e := by
  refine nat_degree_matrix_det_bound _ fun i j => ?_
  induction j using Fin.addCases <;> simp only [sylvester, Matrix.of_apply, Fin.addCases_left,
    Fin.addCases_right] <;> split_ifs <;> simp [hf, hg]

lemma eval_eval_eq_map_eval_resultant_degree_bounds_2 {k : Type} [Field k] (f : k[X][X]) (x y : k) :
    f.evalEval x y = (f.map (evalRingHom x)).eval y := by
  rw [evalEval, eval_map, ← coe_evalRingHom, eval, hom_eval₂]
  simp

lemma resultant_vanishes_at_common_root {k : Type} [Field k] (f g : k[X][X]) {a b : ℕ} (ha : a ≠ 0)
    (bilinear_form_add_left_pointwise_product_bilinear_shift : f.natDegree ≤ a) (hgb : g.natDegree ≤ b) {x y : k} (hf : f.evalEval x y = 0)
    (hg : g.evalEval x y = 0) : (resultant f g a b).eval x = 0 := by
  rw [← coe_evalRingHom, ← resultant_map_map]
  obtain ⟨u, v, -, -, huv⟩ := exists_mul_add_mul_eq_C_resultant (f.map (evalRingHom x)) (g.map (evalRingHom x))
    ((natDegree_map_le).trans bilinear_form_add_left_pointwise_product_bilinear_shift) ((natDegree_map_le).trans hgb) (Or.inl ha)
  have := congrArg (eval y) huv
  rw [eval_add, eval_mul, eval_mul, eval_C, ← eval_eval_eq_map_eval_resultant_degree_bounds_2, ← eval_eval_eq_map_eval_resultant_degree_bounds_2, hf, hg] at this
  simpa using this.symm

end resultant_degree_bounds_3

namespace resultant_degree_bounds_3

lemma primitive_divisibility {k : Type} [Field k] {G H : k[X][X]} (hP : G.IsPrimitive) {d : ℕ}
    (hg0 : G.coeff d ≠ 0) (hGH : ∀ i, G.coeff d * H.coeff i = H.coeff d * G.coeff i) :
    ∃ s : k[X], H = C s * G := by
  classical
  obtain ⟨g', h', hg, hh, hu⟩ := extract_gcd (G.coeff d) (H.coeff d)
  have hq : gcd (G.coeff d) (H.coeff d) ≠ 0 := fun h0 => hg0 (by rw [hg, h0, zero_mul])
  have hcop : IsCoprime g' h' := (gcd_isUnit_iff_isRelPrime.mp hu).isCoprime
  have h_iterate_le_3 : ∀ i, g' * H.coeff i = h' * G.coeff i := fun i => by
    apply mul_left_cancel₀ hq
    linear_combination hGH i - H.coeff i * hg + G.coeff i * hh
  have hunit : IsUnit g' := hP g' ((C_dvd_iff_dvd_coeff _ _).mpr fun i =>
    hcop.dvd_of_dvd_mul_left ⟨H.coeff i, (h_iterate_le_3 i).symm⟩)
  refine ⟨↑hunit.unit⁻¹ * h', ext fun i => ?_⟩
  rw [coeff_C_mul, mul_assoc, ← h_iterate_le_3 i, ← mul_assoc, IsUnit.val_inv_mul, one_mul]

lemma primitive_poly_resultant_zero_implies_scalar_multiple {k K : Type} [Field k] [Field K] [Algebra k K] {G H : k[X][X]} {t y : K}
    {e : ℕ} (hM : entropy_axioms_full G t y) (hP : G.IsPrimitive) (hmax : ∃ i, G.coeff i ≠ 0 ∧ (G.coeff i).natDegree = e)
    (hH : H.natDegree ≤ G.natDegree) (h_nonneg_11 : ∀ i, (H.coeff i).natDegree ≤ e)
    (hR : resultant G H G.natDegree G.natDegree = 0) : ∃ a : k, H = C (C a) * G := by
  set d := G.natDegree
  let φ : k[X] →+* k⟮t⟯ := (aeval (⟨t, mem_adjoin_simple_self k t⟩ : k⟮t⟯)).toRingHom
  have h_phi_le_s : (algebraMap k⟮t⟯ K).comp φ = (aeval t : k[X] →ₐ[k] K).toRingHom :=
    ringHom_ext (fun a => by simp [φ]) (by simp [φ])
  have hinj : Function.Injective φ := fun a b hab => by
    apply transcendental_iff_injective.mp hM.transcendental
    have := congrArg (algebraMap k⟮t⟯ K) hab
    rwa [← RingHom.comp_apply, ← RingHom.comp_apply, h_phi_le_s] at this
  have h_min_spec : G ≠ 0 := fun h => by simpa [h] using hM.natDegree_pos
  have total_coeff_degree : (G.map φ).natDegree = d := natDegree_map_eq_of_injective hinj G
  have hlc : (G.map φ).coeff d ≠ 0 := by
    rw [coeff_map]; exact (map_ne_zero_iff φ hinj).mpr (leadingCoeff_ne_zero.mpr h_min_spec)
  have h_diff_on_ball_2 : (H.map φ).natDegree ≤ d := natDegree_map_le.trans hH
  have hRE : resultant (G.map φ) (H.map φ) = 0 := by
    have h1 : resultant (G.map φ) (H.map φ) d ((H.map φ).natDegree + (d - (H.map φ).natDegree)) = 0 := by
      rw [Nat.add_sub_cancel' h_diff_on_ball_2, resultant_map_map, hR, map_zero]
    rw [resultant_add_right_deg (hg := le_rfl)] at h1
    rw [total_coeff_degree]
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hlc)
  have hnc : ¬ IsCoprime (G.map φ) (H.map φ) := (resultant_eq_zero_iff.mp hRE).2
  have hfin : Module.finrank k⟮t⟯ K = d := hM.natDegree_eq.symm
  have : FiniteDimensional k⟮t⟯ K := Module.finite_of_finrank_pos (hfin ▸ hM.natDegree_pos)
  have hint : IsIntegral k⟮t⟯ y := .of_finite _ y
  have htop : k⟮t⟯⟮y⟯ = ⊤ := by
    apply restrictScalars_injective k
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact hM.adjoin_eq
  have h_degree_bound_12 : (minpoly k⟮t⟯ y).natDegree = d := by
    rw [← adjoin.finrank hint, htop, finrank_top', hfin]
  have bounded_integral_power_and_root : aeval y (G.map φ) = 0 := by
    rw [aeval_def, eval₂_map, h_phi_le_s]; exact hM.root
  have hm0 := minpoly.ne_zero hint
  obtain ⟨r, hr⟩ := minpoly.dvd _ y bounded_integral_power_and_root
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact (Polynomial.map_ne_zero_iff hinj).mpr h_min_spec (by simpa using hr)
  have h_r_bound : r.natDegree = 0 := by
    have := congrArg natDegree hr
    rw [natDegree_mul hm0 hr0, total_coeff_degree, h_degree_bound_12] at this
    omega
  have hdvd : minpoly k⟮t⟯ y ∣ H.map φ := by
    by_contra hnd
    apply hnc
    rw [hr, eq_C_of_natDegree_eq_zero h_r_bound, mul_comm, isCoprime_mul_unit_left_left]
    · exact ((Irreducible.coprime_iff_not_dvd (minpoly.irreducible hint)).mpr hnd)
    · rw [isUnit_C, isUnit_iff_ne_zero]
      intro h0
      exact hr0 (by rw [eq_C_of_natDegree_eq_zero h_r_bound, h0, map_zero])
  obtain ⟨s, hs⟩ := hdvd
  have h_degree_2 : s.natDegree = 0 := by
    rcases eq_or_ne s 0 with rfl | hs0
    · simp
    · have := congrArg natDegree hs
      rw [natDegree_mul hm0 hs0, h_degree_bound_12] at this
      omega
  have hGH : ∀ i, G.coeff d * H.coeff i = H.coeff d * G.coeff i := fun i => by
    apply hinj
    have coeff_zero_ne := congrArg (coeff · i) hr
    have h_log_height_bound_6 := congrArg (coeff · d) hr
    have h_inv_hermitian := congrArg (coeff · i) hs
    have h_coeff_eq_4 := congrArg (coeff · d) hs
    rw [eq_C_of_natDegree_eq_zero h_r_bound] at coeff_zero_ne h_log_height_bound_6
    rw [eq_C_of_natDegree_eq_zero h_degree_2] at h_inv_hermitian h_coeff_eq_4
    simp only [coeff_map, coeff_mul_C] at coeff_zero_ne h_log_height_bound_6 h_inv_hermitian h_coeff_eq_4
    rw [map_mul, map_mul, coeff_zero_ne, h_log_height_bound_6, h_inv_hermitian, h_coeff_eq_4]
    ring
  obtain ⟨s', rfl⟩ := primitive_divisibility hP (leadingCoeff_ne_zero.mpr h_min_spec) hGH
  refine ⟨s'.coeff 0, ?_⟩
  suffices s'.natDegree = 0 by rw [← eq_C_of_natDegree_eq_zero this]
  obtain ⟨i, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, h_level_bound_3⟩ := hmax
  rcases eq_or_ne s' 0 with rfl | hs0
  · simp
  · have := h_nonneg_11 i
    rw [coeff_C_mul, natDegree_mul hs0 kernel_preservation_bounded_height_polynomials_and_eigenform_exi, h_level_bound_3] at this
    omega

end resultant_degree_bounds_3

namespace resultant_degree_bounds_3

variable {k : Type} [Field k] {d e : ℕ}

def bivariate_poly_from_flat_coefficients (d e : ℕ) (w : Fin ((d + 1) * (e + 1)) → k) : k[X][X] :=
  ∑ nat_log_eval : Fin (d + 1) × Fin (e + 1), monomial (nat_log_eval.1 : ℕ) (monomial (nat_log_eval.2 : ℕ) (w (finProdFinEquiv nat_log_eval)))

lemma bivariate_poly_natDegree_le_d (w : Fin ((d + 1) * (e + 1)) → k) : (bivariate_poly_from_flat_coefficients d e w).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun nat_log_eval _ => (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp nat_log_eval.1.2)

lemma bivariate_poly_coeff_natDegree_le_e (w : Fin ((d + 1) * (e + 1)) → k) (i : ℕ) :
    ((bivariate_poly_from_flat_coefficients d e w).coeff i).natDegree ≤ e := by
  rw [bivariate_poly_from_flat_coefficients, finsetSum_coeff]
  refine natDegree_sum_le_of_forall_le _ _ fun nat_log_eval _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp nat_log_eval.2.2)
  · simp

lemma bivariate_poly_coeff_extract_resultant_degree_bounds_2 (w : Fin ((d + 1) * (e + 1)) → k) (i : Fin (d + 1)) (j : Fin (e + 1)) :
    ((bivariate_poly_from_flat_coefficients d e w).coeff i).coeff j = w (finProdFinEquiv (i, j)) := by
  simp [bivariate_poly_from_flat_coefficients, coeff_monomial, Fin.val_inj, Fintype.sum_prod_type]

lemma bivariate_poly_eval_eval (w : Fin ((d + 1) * (e + 1)) → k) (x y : k) :
    (bivariate_poly_from_flat_coefficients d e w).evalEval x y =
      ∑ c, x ^ ((finProdFinEquiv.symm c).2 : ℕ) * y ^ ((finProdFinEquiv.symm c).1 : ℕ) * w c := by
  rw [bivariate_poly_from_flat_coefficients, evalEval_finsetSum, ← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun nat_log_eval _ => ?_
  simp [evalEval, eval_monomial]
  ring

end resultant_degree_bounds_3

open resultant_degree_bounds_3 in
theorem galois_interpolation_main : resultant_degree_bounds_3 := by
  intro k K _ _ _ G t y n hM hP hD k₀ p hinj hp
  classical
  set d := G.natDegree
  have h_min_spec : G ≠ 0 := fun h => by simpa [h] using hM.natDegree_pos
  obtain ⟨i₀, hi₀, hmax⟩ :=
    G.support.exists_max_image (fun i => (G.coeff i).natDegree) (support_nonempty.mpr h_min_spec)
  set e := (G.coeff i₀).natDegree
  have he : ∀ i, (G.coeff i).natDegree ≤ e := fun i => by
    by_cases hi : i ∈ G.support
    · exact hmax i hi
    · simp [notMem_support_iff.mp hi]
  have lift_zeros_mod_nilpotent : e ≤ n := hD.2 i₀
  have hdn : d ≤ n := hD.1
  have moller_character_formula : d ≠ 0 := hM.natDegree_pos.ne'
  let A : Matrix (Fin (2 * n ^ 2 + 1)) (Fin ((d + 1) * (e + 1))) k₀ := .of fun l c =>
    ⟨(p l).1, (hp l).1⟩ ^ ((finProdFinEquiv.symm c).2 : ℕ) * ⟨(p l).2, (hp l).2.1⟩ ^ ((finProdFinEquiv.symm c).1 : ℕ)
  have hA : ∀ w, (A.map k₀.subtype).mulVec w = fun l => (bivariate_poly_from_flat_coefficients d e w).evalEval (p l).1 (p l).2 := fun w => by
    ext l
    simp only [Matrix.mulVec, dotProduct, bivariate_poly_eval_eval]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [A]
  let v : Fin ((d + 1) * (e + 1)) → k := fun c =>
    (G.coeff (finProdFinEquiv.symm c).1).coeff (finProdFinEquiv.symm c).2
  have boolean_component_weight : bivariate_poly_from_flat_coefficients d e v = G := by
    ext i j
    by_cases hi : i ≤ d
    · by_cases hj : j ≤ e
      · have := bivariate_poly_coeff_extract_resultant_degree_bounds_2 v ⟨i, by omega⟩ ⟨j, by omega⟩
        simp only [v, Equiv.symm_apply_apply] at this
        exact this
      · rw [coeff_eq_zero_of_natDegree_lt ((bivariate_poly_coeff_natDegree_le_e v i).trans_lt (by omega)),
          coeff_eq_zero_of_natDegree_lt ((he i).trans_lt (by omega))]
    · rw [coeff_eq_zero_of_natDegree_lt ((bivariate_poly_natDegree_le_d v).trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (show d < i by omega)]
  have cons_le_sum_pairs : v ≠ 0 := fun h => h_min_spec (by rw [← boolean_component_weight, h]; simp [bivariate_poly_from_flat_coefficients])
  have hAv : (A.map k₀.subtype).mulVec v = 0 := by
    rw [hA, boolean_component_weight]
    ext l
    exact (hp l).2.2
  have has_deriv_at_smul_single : ∀ w, (A.map k₀.subtype).mulVec w = 0 → ∃ a : k, w = a • v := by
    intro w hw
    rw [hA] at hw
    have hR : resultant G (bivariate_poly_from_flat_coefficients d e w) d d = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
        (fun l => resultant_vanishes_at_common_root _ _ moller_character_formula le_rfl (bivariate_poly_natDegree_le_d w) (hp l).2.2 (congrFun hw l)) ?_
      calc (resultant G (bivariate_poly_from_flat_coefficients d e w) d d).natDegree ≤ (d + d) * e :=
            resultant_degree_bound_resultant_degree_bounds_2 _ _ _ _ he (bivariate_poly_coeff_natDegree_le_e w)
        _ ≤ 2 * n ^ 2 := by nlinarith
        _ < Fintype.card (Fin (2 * n ^ 2 + 1)) := by simp
    obtain ⟨a, ha⟩ := primitive_poly_resultant_zero_implies_scalar_multiple hM hP ⟨i₀, mem_support_iff.mp hi₀, rfl⟩
      (bivariate_poly_natDegree_le_d w) (bivariate_poly_coeff_natDegree_le_e w) hR
    refine ⟨a, funext fun c => ?_⟩
    have := bivariate_poly_coeff_extract_resultant_degree_bounds_2 w (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply, ha] at this
    simpa [v, coeff_C_mul] using this.symm
  obtain ⟨c, hc0, hc⟩ := bounded_height_framework.height_conjectures_and_cross_ratio.subfield_kernel_scaling_property k k₀ _ _ A v cons_le_sum_pairs hAv has_deriv_at_smul_single
  refine ⟨c, hc0, fun i j => ?_⟩
  by_cases hi : i ≤ d
  · by_cases hj : j ≤ e
    · have := hc (finProdFinEquiv (⟨i, by omega⟩, ⟨j, by omega⟩))
      simp only [v, Equiv.symm_apply_apply] at this
      exact this
    · rw [coeff_eq_zero_of_natDegree_lt ((he i).trans_lt (by omega)), mul_zero]
      exact zero_mem _
  · rw [coeff_eq_zero_of_natDegree_lt (show d < i by omega), coeff_zero, mul_zero]
    exact zero_mem _

end valuation_height_bounds_4.heights_valuations_kahler
