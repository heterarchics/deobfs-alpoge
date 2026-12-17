import Proofs.bounded_height_growth
import Proofs.polynomial_height_substitution
import Proofs.triangular_poly_substitution
import Proofs.integral_closure_height
section

namespace multivariate_polynomial_homogeneous.number_field_height_closure.step_down_property
open MvPolynomial IntermediateField height_bound_arithmetic

def f_double_plus_sq (b : ℕ) : ℕ := b + b * (b + 1)

def f_plus_one_term (b : ℕ) : ℕ := f_double_plus_sq b + b * f_double_plus_sq b + 1

def f_sq_plus_one_term (b : ℕ) : ℕ := (b * b + 1) * f_plus_one_term b + (b * b + 1) + 1

def f_times_b_plus_g (b : ℕ) : ℕ := f_double_plus_sq b * b + b + f_plus_one_term b

def large_bound_expr (b : ℕ) : ℕ :=
  b * (b * b * (f_times_b_plus_g b + f_sq_plus_one_term b) + b * b) + 3 * b + (f_double_plus_sq b * b + b)

private theorem f_double_plus_sq_le_f_plus_one_term (b : ℕ) : f_double_plus_sq b ≤ f_plus_one_term b := by
  unfold f_plus_one_term
  omega

private theorem difference_abs_bound {X b e : ℕ} {x y : ℤ} (hX : 2 ≤ X) (he : e ≤ b)
    (hx : x.natAbs ≤ X ^ b) (hy : y.natAbs ≤ X ^ b) : (x - e * y).natAbs ≤ X ^ (2 * b) := by
  have h1 : (x - e * y).natAbs ≤ x.natAbs + e * y.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_sub_le x (e * y)
  have h2 : b + 1 ≤ X ^ b := Nat.lt_pow_self (by omega)
  have h3 := Nat.mul_le_mul he hy
  rw [two_mul, pow_add]
  nlinarith

private theorem weighted_sum_abs_bound {X b s : ℕ} {x : ℤ} {e : Fin s → ℕ} {y : Fin s → ℤ}
    (hX : 2 ≤ X) (hs : s ≤ b) (he : ∀ i, e i ≤ b) (hx : x.natAbs ≤ X ^ b)
    (hy : ∀ i, (y i).natAbs ≤ X ^ b) : (x + ∑ i, (e i : ℤ) * y i).natAbs ≤ X ^ (3 * b) := by
  have hsum : (∑ i, (e i : ℤ) * y i).natAbs ≤ s * (b * X ^ b) := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    simpa [Int.natAbs_mul] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Nat.mul_le_mul (he i) (hy i)
  have hb : b + 1 ≤ X ^ b := Nat.lt_pow_self (by omega)
  have quadratic_form_bound_by_rank := Nat.mul_le_mul_right (b * X ^ b) hs
  calc (x + ∑ i, (e i : ℤ) * y i).natAbs ≤ X ^ b + s * (b * X ^ b) :=
        (Int.natAbs_add_le _ _).trans (Nat.add_le_add hx hsum)
    _ ≤ (b + 1) * (b + 1) * X ^ b := by nlinarith
    _ ≤ X ^ b * X ^ b * X ^ b := by gcongr
    _ = X ^ (3 * b) := by ring

private theorem power_product_abs_bound {X B m b : ℕ} {h c : ℤ} (hX : 2 ≤ X) (hh : h.natAbs ≤ X ^ B)
    (hc : c.natAbs ≤ X ^ b) (hm : m ≤ b) : (h ^ m * c).natAbs ≤ X ^ (B * b + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, pow_add, pow_mul]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left hh m).trans (Nat.pow_le_pow_right (by positivity) hm))
    hc

private theorem minpoly_eval_vanishes_under_specialization {s : ℕ} (χ : integral_closure_of_multivariate_polys s →+* ℂ) (t' : Fin s → ℚ)
    (hχ : χ.comp poly_to_integral_closure_map = (algebraMap ℚ ℂ).comp (aeval t').toRingHom) (y : integral_closure_of_multivariate_polys s) (v : ℚ)
    (hy : χ y = algebraMap ℚ ℂ v) : (minpoly (mv_polynomial_int s) y).eval₂ (aeval t').toRingHom v = 0 := by
  apply (algebraMap ℚ ℂ).injective
  rw [map_zero, Polynomial.hom_eval₂, ← hχ, ← hy, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
    minpoly.aeval, map_zero]

theorem monic_poly_coeff_formula_polynomial_substitution_evaluation_2 {R : Type} [CommRing R] (n : ℕ) (z : ℕ → R) (j : ℕ) :
    (Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k).coeff j =
      if j = n then 1 else if j < n then z j else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs <;> first | omega | simp

theorem extend_solution_bound (hSC : polynomial_height_closure_props) (h_height_axiom : integral_element_height_closure_props) (h_intro_4 : dual_number_derivation)
    (h_sigma_4 : root_height_bound_number_field_height_closure)
    (hr_applied : root_existence_lift) (h_house_bound_3 : field_element_height_bounds) {G : ℕ → ℕ} (hG : ∀ b, large_bound_expr b ≤ G b)
    {X b s r d : ℕ}
    {a : Fin d → ℚ} (S : galois_descent_data_galois_descent_heights X b (s + 1) r a) (hd : s + 1 + r = d) (hX : 2 ≤ X) (hdb : d ≤ b)
    (hrel : exists_bounded_vanishing_polynomial_algebraic_height_bounds_5 X b S.restrict_evaluation_to_finset) : Nonempty (galois_descent_data_galois_descent_heights X (G b) s (r + 1) a) := by
  obtain ⟨H, h_alg_indep_apply, hHs, h_def_eq⟩ := hrel
  have hb : 1 ≤ b := by omega
  have hX1 : 1 ≤ X := by omega
  have approx_comap_prop := hG b
  have b_norm_bound : 3 * b ≤ G b := ((Nat.le_add_left (3 * b) _).trans (Nat.le_add_right _ _)).trans approx_comap_prop
  have h_f_plus_b_le_g : f_double_plus_sq b * b + b ≤ G b := (Nat.le_add_left _ _).trans approx_comap_prop
  have hbound : ∀ β, β ≤ f_times_b_plus_g b + f_sq_plus_one_term b → (s + 1) * (b * b * β + b * b) ≤ G b :=
    fun β hβ =>
      (Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hβ) _)).trans
        (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans approx_comap_prop)
  obtain ⟨e, h₀, he, hh₀, hlc⟩ := exists_evaluation_with_nonzero_leading_coeff H h_alg_indep_apply
  have coroot_commutes_with_other_e : ∀ i, e i ≤ b := fun i => (he i).trans hHs.1
  obtain ⟨h_transformed_poly, h_degree_bound_10⟩ := transformed_polynomial_degree_and_valuation hSC e H hX coroot_commutes_with_other_e hHs
  have h_eval_transformed_eq_aeval := eval2_substitution_identity e H S.restrict_evaluation_to_finset
  rw [h_def_eq] at h_eval_transformed_eq_aeval
  set t' : Fin s → ℚ := fun i => S.restrict_evaluation_to_finset i.succ - e i * S.restrict_evaluation_to_finset 0 with ht'
  have h_nat_abs_bound : h₀.natAbs ≤ X ^ f_double_plus_sq b := by
    have h := h_transformed_poly.2 (upper_unipotent_3x3 e H).natDegree
    rw [Polynomial.coeff_natDegree, hlc] at h
    exact const_height_bound_backward h
  have hD : 1 ≤ (upper_unipotent_3x3 e H).natDegree := by
    by_contra h0
    have k_nonneg : (upper_unipotent_3x3 e H).natDegree = 0 := by omega
    have hc0 : (upper_unipotent_3x3 e H).coeff 0 = C h₀ := by rw [← k_nonneg, Polynomial.coeff_natDegree, hlc]
    rw [Polynomial.eq_C_of_natDegree_eq_zero k_nonneg, hc0, Polynomial.eval₂_C] at h_eval_transformed_eq_aeval
    exact hh₀ (by simpa using h_eval_transformed_eq_aeval)
  obtain ⟨χ, h_chi⟩ := h_intro_4 s fun i => algebraMap ℚ ℂ (t' i)
  have hχ : χ.comp poly_to_integral_closure_map = (algebraMap ℚ ℂ).comp (aeval t').toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int ((χ.comp poly_to_integral_closure_map).comp C)
        (((algebraMap ℚ ℂ).comp (aeval t').toRingHom).comp C)) c
    · simp [h_chi]
  have comp_ring_hom_eq_2 : ∀ c : ℤ, χ (poly_to_integral_closure_map (C c)) = (c : ℂ) := fun c => by
    rw [← RingHom.comp_apply, hχ]
    simp
  have h_claim_2 : upper_unipotent_3x3 e H ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hD; omega
  have hqm : ((Polynomial.integralNormalization (upper_unipotent_3x3 e H)).map poly_to_integral_closure_map).Monic :=
    (Polynomial.monic_integralNormalization h_claim_2).map _
  have leading_coeff_eq : (χ.comp poly_to_integral_closure_map) (upper_unipotent_3x3 e H).leadingCoeff = (h₀ : ℂ) := by
    rw [hlc, RingHom.comp_apply, comp_ring_hom_eq_2]
  have bounded_integral_power_and_root : (((Polynomial.integralNormalization (upper_unipotent_3x3 e H)).map poly_to_integral_closure_map).map χ).IsRoot
      ((h₀ : ℂ) * algebraMap ℚ ℂ (S.restrict_evaluation_to_finset 0)) := by
    rw [Polynomial.IsRoot.def, Polynomial.map_map, Polynomial.eval_map, ← leading_coeff_eq,
      Polynomial.integralNormalization_eval₂_leadingCoeff_mul hD, hχ, ← Polynomial.hom_eval₂,
      h_eval_transformed_eq_aeval, map_zero, mul_zero]
  obtain ⟨τ, tau_exists, h_tau⟩ := hr_applied s _ χ _ hqm bounded_integral_power_and_root
  have h_tau_map : bounded_growth_embeddings X (f_plus_one_term b) τ := by
    refine h_sigma_4 X (f_double_plus_sq b + b * f_double_plus_sq b) s _ τ hX hqm (fun j => ?_) tau_exists
    rw [Polynomial.coeff_map, Polynomial.integralNormalization_coeff]
    split_ifs
    · rw [map_one]
      exact one_bounded_growth_and_height_estimates hX _
    · rw [hlc, map_mul, map_pow]
      refine monotone_exponent_bounded_growth_and_height_estimates h_height_axiom hX (height_mul_le_add_bounded_growth_and_height_estimates h_height_axiom hX (height_val_of_height_bound h_height_axiom hX (h_transformed_poly.2 j))
        (height_pow_le_mul_bounded_growth_and_height_estimates h_height_axiom hX (height_val_of_height_bound h_height_axiom hX (const_height_bound_forward (σ := Fin s) h_nat_abs_bound)) _)) ?_
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hq_bound : (((Polynomial.integralNormalization (upper_unipotent_3x3 e H)).map poly_to_integral_closure_map).map
      (integral_closure_of_multivariate_polys s).val.toRingHom).natDegree ≤ b :=
    (Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le).trans
      (Polynomial.natDegree_integralNormalization.trans_le h_degree_bound_10)
  have complex_sign_to_zmod2 : ∀ y : integral_closure_of_multivariate_polys s, (integral_closure_of_multivariate_polys s).val.toRingHom y = (y : algebraic_closure_rational_function s) := fun _ => rfl
  obtain ⟨h_root_field, -, e_le_tau_pow, h_root_field_bound, root_field_bound⟩ := root_field_degree_bound_polynomial_substitution_evaluation_2
    (⊥ : IntermediateField (fraction_ring_mv_poly_int s) (algebraic_closure_rational_function s)) b (τ : algebraic_closure_rational_function s) _ (hqm.map _) hq_bound
    (fun j => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, complex_sign_to_zmod2, algebra_map_compatibility_polynomial_substitution_evaluation_2]
      exact IntermediateField.algebraMap_mem _ _)
    (Polynomial.IsRoot.map tau_exists)
  rw [IntermediateField.finrank_bot, one_mul] at root_field_bound
  have h_bounded_growth_2 : bounded_growth_embeddings X (f_times_b_plus_g b) (poly_to_integral_closure_map (C (h₀ ^ (b - 1) * S.scale)) * τ) :=
    height_mul_le_add_bounded_growth_and_height_estimates h_height_axiom hX (height_val_of_height_bound h_height_axiom hX
      (const_height_bound_forward (power_product_abs_bound hX h_nat_abs_bound S.scale_nonzero_bound.2 (by omega)))) h_tau_map
  have poly_map_in_set : ((poly_to_integral_closure_map (C (h₀ ^ (b - 1) * S.scale)) * τ : integral_closure_of_multivariate_polys s) : algebraic_closure_rational_function s) ∈ h_root_field := by
    rw [MulMemClass.coe_mul, algebra_map_compatibility_polynomial_substitution_evaluation_2]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) e_le_tau_pow
  have term_qjfjgf : χ (poly_to_integral_closure_map (C (h₀ ^ (b - 1) * S.scale)) * τ) =
      algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * S.restrict_evaluation_to_finset 0) := by
    have house_pow_le_pow_house : (h₀ : ℂ) ^ b = (h₀ : ℂ) ^ (b - 1) * h₀ := by
      rw [← pow_succ, Nat.sub_add_cancel hb]
    rw [map_mul, comp_ring_hom_eq_2, h_tau, map_mul, map_mul, map_pow, map_intCast, map_intCast, house_pow_le_pow_house]
    push_cast
    ring
  have group_convolution_form : ∀ j : Fin r, ∃ y : integral_closure_of_multivariate_polys s, bounded_growth_embeddings X (f_sq_plus_one_term b) y ∧
      (∃ E : IntermediateField (fraction_ring_mv_poly_int s) (algebraic_closure_rational_function s), (y : algebraic_closure_rational_function s) ∈ E ∧
        FiniteDimensional (fraction_ring_mv_poly_int s) E ∧ Module.finrank (fraction_ring_mv_poly_int s) E ≤ b * b) ∧
      χ y = algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l) := by
    intro j
    obtain ⟨m_le_threshold, hMs, norm_sum_eq_m⟩ := S.monic_height_bound j
    generalize S.eqn j = M at m_le_threshold hMs norm_sum_eq_m
    generalize ∑ l, (S.left (Sum.inr j) l : ℚ) * a l = u at norm_sum_eq_m ⊢
    have h_eval_scaled_u : M.eval₂ (aeval S.restrict_evaluation_to_finset).toRingHom (S.scale * u) = 0 := norm_sum_eq_m
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m_le_threshold.coeff_natDegree, map_one,
      one_mul] at h_eval_scaled_u
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h_eval_scaled_u
    have hz : ∀ k : ℕ, ∃ z : integral_closure_of_multivariate_polys s,
        bounded_growth_embeddings X ((b * (M.natDegree - k) + 1) * f_plus_one_term b + (b * (M.natDegree - k) + 1)) z ∧
        (z : algebraic_closure_rational_function s) ∈ (fraction_ring_mv_poly_int s)⟮(τ : algebraic_closure_rational_function s)⟯ ∧
        ∀ (χ' : integral_closure_of_multivariate_polys s →+* ℂ) (c : ℂ), χ' τ = h₀ * c →
          χ' z = h₀ ^ (b * (M.natDegree - k)) * (upper_unipotent_3x3 e (M.coeff k)).eval₂ (χ'.comp poly_to_integral_closure_map) c := by
      intro k
      obtain ⟨q_in_set, hq_remaining⟩ := transformed_polynomial_degree_and_valuation hSC e (M.coeff k) hX coroot_commutes_with_other_e (hMs.2 k)
      refine exists_element_with_prescribed_eval h_height_axiom hX _ (q_in_set.mono hX1 le_rfl (f_double_plus_sq_le_f_plus_one_term b)) ?_ h₀
        (h_nat_abs_bound.trans (Nat.pow_le_pow_right hX1 (f_double_plus_sq_le_f_plus_one_term b))) τ h_tau_map
      rcases lt_or_ge k M.natDegree with hk | hk
      · exact hq_remaining.trans (Nat.le_mul_of_pos_right b (by omega))
      · rcases eq_or_lt_of_le hk with hk' | hk'
        · rw [← hk', m_le_threshold.coeff_natDegree]
          simp [upper_unipotent_3x3]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk']
          simp [upper_unipotent_3x3]
    choose z h_mem_6 z_in_closed_ball h_witness_14 using hz
    have hnb : M.natDegree ≤ b := hMs.1
    generalize M.natDegree = n at h_eval_scaled_u h_mem_6 h_witness_14 hnb
    have chi_eval_formula : ∀ k, χ (z k) =
        algebraMap ℚ ℂ ((h₀ : ℚ) ^ (b * (n - k)) * aeval S.restrict_evaluation_to_finset (M.coeff k)) := by
      intro k
      rw [h_witness_14 k χ _ h_tau, hχ, ← Polynomial.hom_eval₂, ht', eval2_substitution_identity, map_mul, map_pow,
        map_intCast]
    have key : ((h₀ : ℚ) ^ b * S.scale * u) ^ n + ∑ k ∈ Finset.range n,
        (h₀ : ℚ) ^ (b * (n - k)) * aeval S.restrict_evaluation_to_finset (M.coeff k) * ((h₀ : ℚ) ^ b * S.scale * u) ^ k
        = 0 := by
      have e1 : ∀ k ∈ Finset.range n, (h₀ : ℚ) ^ (b * (n - k)) * aeval S.restrict_evaluation_to_finset (M.coeff k) *
          ((h₀ : ℚ) ^ b * S.scale * u) ^ k =
            (h₀ : ℚ) ^ (b * n) * (aeval S.restrict_evaluation_to_finset (M.coeff k) * (S.scale * u) ^ k) := by
        intro k hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.mp hk)
        rw [show k + m + 1 - k = m + 1 by omega]
        ring
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, mul_pow, mul_pow, ← pow_mul, mul_comm b n,
        mul_assoc, ← mul_add, add_comm, ← mul_pow, h_eval_scaled_u, mul_zero]
    set Q : Polynomial (integral_closure_of_multivariate_polys s) :=
      Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k with hQ
    have one_minus_eps_commutes_with_ad : ∀ j, Q.coeff j = if j = n then 1 else if j < n then z j else 0 :=
      monic_poly_coeff_formula_polynomial_substitution_evaluation_2 n z
    have h_aeval_bound : Q.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
      rw [one_minus_eps_commutes_with_ad, ite_eq_right (by omega), ite_eq_right (by omega)]
    have h_witness_exists : Q.Monic :=
      Polynomial.monic_of_natDegree_le_of_coeff_eq_one n h_aeval_bound (by rw [one_minus_eps_commutes_with_ad, ite_eq_left rfl])
    have h_polynomial_case : (Q.map χ).IsRoot (algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * u)) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, hQ]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, chi_eval_formula]
      rw [← map_zero (algebraMap ℚ ℂ), ← key]
      simp only [map_add, map_sum, map_mul, map_pow]
    obtain ⟨y, all_roots_of_q, third_component⟩ := hr_applied s Q χ _ h_witness_exists h_polynomial_case
    refine ⟨y, ?_, ?_, third_component⟩
    · refine h_sigma_4 X ((b * b + 1) * f_plus_one_term b + (b * b + 1)) s Q y hX h_witness_exists (fun k => ?_) all_roots_of_q
      rw [one_minus_eps_commutes_with_ad]
      split_ifs
      · exact one_bounded_growth_and_height_estimates hX _
      · have hm : b * (n - k) ≤ b * b := Nat.mul_le_mul_left b (by omega)
        exact monotone_exponent_bounded_growth_and_height_estimates h_height_axiom hX (h_mem_6 k)
          (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)) (Nat.succ_le_succ hm))
      · exact zero_bounded_growth_and_height_estimates hX _
    · have hle : (fraction_ring_mv_poly_int s)⟮(τ : algebraic_closure_rational_function s)⟯ ≤ h_root_field := IntermediateField.adjoin_simple_le_iff.mpr e_le_tau_pow
      obtain ⟨E, -, h_y_witness, term_xaegad, hE⟩ := root_field_degree_bound_polynomial_substitution_evaluation_2 h_root_field n (y : algebraic_closure_rational_function s)
        (Q.map (integral_closure_of_multivariate_polys s).val.toRingHom) (h_witness_exists.map _) (Polynomial.natDegree_map_le.trans h_aeval_bound)
        (fun k => by
          rw [Polynomial.coeff_map, one_minus_eps_commutes_with_ad]
          split_ifs
          · rw [map_one]
            exact one_mem _
          · rw [complex_sign_to_zmod2]
            exact hle (z_in_closed_ball k)
          · rw [map_zero]
            exact zero_mem _)
        (Polynomial.IsRoot.map all_roots_of_q)
      exact ⟨E, h_y_witness, term_xaegad, hE.trans (Nat.mul_le_mul root_field_bound hnb)⟩
  choose height_bound_from_derivations_weight_support_and_adic_conditions h_height_bound_12 choose_height_bound h_adic_condition using group_convolution_form
  have h_analytic_at_2 : (fun j : Fin s =>
      ∑ l, (((elementary_matrix_left_polynomial_substitution_evaluation_2 (r := r) e * S.left) (Sum.inl j) l : ℤ) : ℚ) * a l) = t' := by
    funext j
    simp only [elem_matrix_left_row_action, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul,
      Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rfl
  have h_form_2 : ∑ l, (((elementary_matrix_left_polynomial_substitution_evaluation_2 (r := r) e * S.left) (Sum.inr 0) l : ℤ) : ℚ) * a l =
      S.restrict_evaluation_to_finset 0 := by
    simp only [elem_matrix_left_col_action, Fin.cons_zero]
    rfl
  have h_matrix_entry_sum : ∀ j : Fin r,
      ∑ l, (((elementary_matrix_left_polynomial_substitution_evaluation_2 (r := r) e * S.left) (Sum.inr j.succ) l : ℤ) : ℚ) * a l =
        ∑ l, (S.left (Sum.inr j) l : ℚ) * a l := fun j => by
    simp only [elem_matrix_left_col_action, Fin.cons_succ]
  refine ⟨{
    left := elementary_matrix_left_polynomial_substitution_evaluation_2 (r := r) e * S.left
    right := S.right * elementary_matrix_right (r := r) e
    inv := ⟨?_, ?_, ?_, ?_⟩
    scale := h₀ ^ b * S.scale
    scale_nonzero_bound := ⟨mul_ne_zero (pow_ne_zero _ hh₀) S.scale_nonzero_bound.1,
      (power_product_abs_bound hX h_nat_abs_bound S.scale_nonzero_bound.2 le_rfl).trans (Nat.pow_le_pow_right hX1 h_f_plus_b_le_g)⟩
    eqn := Fin.cons (minpoly (mv_polynomial_int s) (poly_to_integral_closure_map (C (h₀ ^ (b - 1) * S.scale)) * τ))
      fun j => minpoly (mv_polynomial_int s) (height_bound_from_derivations_weight_support_and_adic_conditions j)
    monic_height_bound := fun i => ?_ }⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.left, S.inv.1, Matrix.one_mul,
      elem_matrices_are_inverses]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (elementary_matrix_right e), elementary_matrix_right_mul_left_eq_one,
      Matrix.one_mul, S.inv.2.1]
  · rintro (i | j) l
    · rw [elem_matrix_left_row_action]
      exact (difference_abs_bound hX (coroot_commutes_with_other_e i) (S.inv.2.2.1 _ _) (S.inv.2.2.1 _ _)).trans
        (Nat.pow_le_pow_right hX1 (by omega))
    · rw [elem_matrix_left_col_action]
      exact (S.inv.2.2.1 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · rintro l (i | j)
    · rw [elem_matrix_right_col_action]
      exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [elem_matrix_right_zero_col]
        exact (weighted_sum_abs_bound hX (by omega) coroot_commutes_with_other_e (S.inv.2.2.2 _ _)
          (fun _ => S.inv.2.2.2 _ _)).trans (Nat.pow_le_pow_right hX1 b_norm_bound)
      · rw [matrix_mul_succ_shift_eq]
        exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · refine Fin.cases ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      (fun j => ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩) i
    · exact (@h_house_bound_3 X (f_times_b_plus_g b) (b * b) s h_root_field h_root_field_bound _ poly_map_in_set hX
        (root_field_bound.trans (Nat.le_mul_of_pos_left b hb)) h_bounded_growth_2).1.mono hX1 le_rfl
        (hbound _ (Nat.le_add_right _ _))
    · rw [Fin.cons_zero, h_analytic_at_2, h_form_2, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * S.restrict_evaluation_to_finset 0 =
        (h₀ : ℚ) ^ b * S.scale * S.restrict_evaluation_to_finset 0 by push_cast; ring]
      exact minpoly_eval_vanishes_under_specialization χ t' hχ _ _ term_qjfjgf
    · obtain ⟨E, h_y_witness, term_xaegad, hE⟩ := choose_height_bound j
      exact (@h_house_bound_3 X (f_sq_plus_one_term b) (b * b) s E term_xaegad _ h_y_witness hX hE (h_height_bound_12 j)).1.mono hX1 le_rfl
        (hbound _ (Nat.le_add_left _ _))
    · rw [Fin.cons_succ, h_analytic_at_2, h_matrix_entry_sum, show ((h₀ ^ b * S.scale : ℤ) : ℚ) *
          ∑ l, (S.left (Sum.inr j) l : ℚ) * a l =
        (h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l by push_cast; ring]
      exact minpoly_eval_vanishes_under_specialization χ t' hχ _ _ (h_adic_condition j)

end multivariate_polynomial_homogeneous.number_field_height_closure.step_down_property

namespace multivariate_polynomial_homogeneous.number_field_height_closure
open step_down_property

theorem main_theorem_implication_number_field_height_closure_3 : main_theorem_height_closure_implication :=
  fun hSC h_height_axiom h_intro_4 h_sigma_4 _ hr_applied _ h_house_bound_3 => ⟨large_bound_expr, fun _ _ hG _ _ _ _ _ _ S hd hX hdb hrel =>
    extend_solution_bound hSC h_height_axiom h_intro_4 h_sigma_4 hr_applied h_house_bound_3 hG S hd hX hdb hrel⟩

end multivariate_polynomial_homogeneous.number_field_height_closure
