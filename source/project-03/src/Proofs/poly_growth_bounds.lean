module
public import Proofs.bounded_growth_embeddings_2
public import Proofs.mv_poly_eval_succ

@[expose] public section

namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.dual_extension_main_theorem
open MvPolynomial IntermediateField

def f_double_plus_sq (b : ℕ) : ℕ := b + b * (b + 1)

def f_plus_one_term (b : ℕ) : ℕ := f_double_plus_sq b + b * f_double_plus_sq b + 1

def f_sq_plus_one_term (b : ℕ) : ℕ := (b * b + 1) * f_plus_one_term b + (b * b + 1) + 1

def f_times_b_plus_g (b : ℕ) : ℕ := f_double_plus_sq b * b + b + f_plus_one_term b

def large_bound_expr (b : ℕ) : ℕ :=
  b * (b * b * (f_times_b_plus_g b + f_sq_plus_one_term b) + b * b) + 3 * b + (f_double_plus_sq b * b + b)

theorem f_le_g (b : ℕ) : f_double_plus_sq b ≤ f_plus_one_term b :=
  (Nat.le_add_right (f_double_plus_sq b) (b * f_double_plus_sq b)).trans (Nat.le_succ _)

theorem b_plus_one_le_X_pow_b {X : ℕ} (hX : 2 ≤ X) : ∀ b : ℕ, b + 1 ≤ X ^ b
  | 0 => by simp
  | b + 1 => by
    have := b_plus_one_le_X_pow_b hX b
    rw [pow_succ]; nlinarith

theorem diff_mul_abs_bound {X b e : ℕ} {x y : ℤ} (hX : 2 ≤ X) (he : e ≤ b) (hx : x.natAbs ≤ X ^ b)
    (hy : y.natAbs ≤ X ^ b) : (x - e * y).natAbs ≤ X ^ (2 * b) := by
  have h1 : (x - e * y).natAbs ≤ x.natAbs + e * y.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_sub_le x (e * y)
  have h2 := Nat.mul_le_mul_right (X ^ b) (b_plus_one_le_X_pow_b hX b)
  have h3 := Nat.mul_le_mul he hy
  rw [two_mul, pow_add]
  nlinarith

theorem sum_mul_abs_bound {X b s : ℕ} {x : ℤ} {e : Fin s → ℕ} {y : Fin s → ℤ} (hX : 2 ≤ X) (hs : s ≤ b)
    (he : ∀ i, e i ≤ b) (hx : x.natAbs ≤ X ^ b) (hy : ∀ i, (y i).natAbs ≤ X ^ b) :
    (x + ∑ i, (e i : ℤ) * y i).natAbs ≤ X ^ (3 * b) := by
  have hy' : ∀ i, |y i| ≤ (X : ℤ) ^ b := fun i => by have := hy i; zify at this; exact this
  have hx' : |x| ≤ (X : ℤ) ^ b := by zify at hx; exact hx
  have hP : (b : ℤ) + 1 ≤ (X : ℤ) ^ b := by exact_mod_cast b_plus_one_le_X_pow_b hX b
  have hs' : (s : ℤ) ≤ b := by exact_mod_cast hs
  have hP0 : (0 : ℤ) ≤ (X : ℤ) ^ b := by positivity
  have hsum : |∑ i, (e i : ℤ) * y i| ≤ s * (b * (X : ℤ) ^ b) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ Finset.univ, |(e i : ℤ) * y i| ≤ b * (X : ℤ) ^ b := fun i _ => by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul (by exact_mod_cast he i) (hy' i) (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp
  zify
  have h3 : (X : ℤ) ^ (3 * b) = (X : ℤ) ^ b * (X : ℤ) ^ b * (X : ℤ) ^ b := by
    rw [show 3 * b = b + b + b by ring, pow_add, pow_add]
  rw [h3]
  have hsq : 1 + (b : ℤ) * b ≤ (X : ℤ) ^ b * (X : ℤ) ^ b := by nlinarith
  have quadratic_form_bound_by_rank : (s : ℤ) * (b * (X : ℤ) ^ b) ≤ b * (b * (X : ℤ) ^ b) :=
    mul_le_mul_of_nonneg_right hs' (by positivity)
  calc |x + ∑ i, (e i : ℤ) * y i| ≤ |x| + |∑ i, (e i : ℤ) * y i| := abs_add_le _ _
    _ ≤ (X : ℤ) ^ b + b * (b * (X : ℤ) ^ b) := add_le_add hx' (hsum.trans quadratic_form_bound_by_rank)
    _ = (1 + (b : ℤ) * b) * (X : ℤ) ^ b := by ring
    _ ≤ (X : ℤ) ^ b * (X : ℤ) ^ b * (X : ℤ) ^ b := mul_le_mul_of_nonneg_right hsq hP0

theorem pow_mul_abs_bound {X B m b' : ℕ} {h c : ℤ} (hX : 2 ≤ X) (hh : h.natAbs ≤ X ^ B)
    (hc : c.natAbs ≤ X ^ b') (hm : m ≤ b') : (h ^ m * c).natAbs ≤ X ^ (B * b' + b') := by
  rw [Int.natAbs_mul, Int.natAbs_pow, pow_add]
  refine Nat.mul_le_mul ((Nat.pow_le_pow_left hh m).trans ?_) hc
  rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hm)

theorem integralNormalization_natDegree_le {R : Type} [CommRing R] (p : Polynomial R) :
    (Polynomial.integralNormalization p).natDegree ≤ p.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
  rw [Polynomial.integralNormalization_coeff, ite_eq_right, Polynomial.coeff_eq_zero_of_natDegree_lt hN, zero_mul]
  intro h
  have := Polynomial.natDegree_eq_of_degree_eq_some h
  omega

theorem monic_poly_coeff_formula_gaussian_theta_transformations {R : Type} [CommRing R] (n : ℕ) (z : ℕ → R) (j : ℕ) :
    (Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k).coeff j =
      if j = n then 1 else if j < n then z j else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases h1 : j = n <;> by_cases h2 : j < n <;> first | omega | simp [h1, h2, Finset.mem_range]

theorem minpoly_eval_vanishes {s : ℕ} (χ : integral_closure_of_poly_in_alg_closure s →+* ℂ) (t' : Fin s → ℚ)
    (hχ : χ.comp poly_to_integral_closure_map = (algebraMap ℚ ℂ).comp (aeval t').toRingHom) (y : integral_closure_of_poly_in_alg_closure s) (v : ℚ)
    (hy : χ y = algebraMap ℚ ℂ v) : (minpoly (mv_poly_over_int s) y).eval₂ (aeval t').toRingHom v = 0 := by
  apply (algebraMap ℚ ℂ).injective
  rw [map_zero, Polynomial.hom_eval₂, ← hχ, ← hy, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
    minpoly.aeval, map_zero]

theorem nonempty_extension_of_bound (hSC : mv_polynomial_height_axioms) (h_height_axiom : height_axiom_system_algebraic_height_and_house_bound) (h_intro_10 : dual_number_derivation_2) (h_sigma_11 : root_height_bound_algebraic_height_bounds_5_2)
    (hr_applied : root_existence_lift) (h_house_bound_3 : number_field_height_bounds_algebraic_height_bounds_5) {G : ℕ → ℕ} (hG : ∀ b, large_bound_expr b ≤ G b) {X b s r d : ℕ}
    {a : Fin d → ℚ} (S : galois_descent_data_galois_descent_heights X b (s + 1) r a) (hd : s + 1 + r = d) (hX : 2 ≤ X) (hdb : d ≤ b)
    (hrel : height_bound_exists_diophantine_approximation_framework_2 X b S.preimage_coeff) : Nonempty (galois_descent_data_galois_descent_heights X (G b) s (r + 1) a) := by
  obtain ⟨H, h_alg_indep_apply, hHs, h_def_eq⟩ := hrel
  have hb : 1 ≤ b := by omega
  have quadratic_form_bound_by_rank : s + 1 ≤ b := by omega
  have hX1 : 1 ≤ X := by omega
  have approx_comap_prop := hG b
  have b_norm_bound : 3 * b ≤ G b := ((Nat.le_add_left (3 * b) _).trans (Nat.le_add_right _ _)).trans approx_comap_prop
  have h_f_plus_b_le_g : f_double_plus_sq b * b + b ≤ G b := (Nat.le_add_left _ _).trans approx_comap_prop
  have hbound : ∀ β, β ≤ f_times_b_plus_g b + f_sq_plus_one_term b → (s + 1) * (b * b * β + b * b) ≤ G b := fun β hβ =>
    (Nat.mul_le_mul quadratic_form_bound_by_rank (Nat.add_le_add_right (Nat.mul_le_mul_left _ hβ) _)).trans
      (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans approx_comap_prop)
  obtain ⟨e, h₀, he, hh₀, hlc⟩ := exists_nonzero_leading_coeff_polynomial_evaluation_and_degree_bounds H h_alg_indep_apply
  have coroot_commutes_with_other_e : ∀ i, e i ≤ b := fun i => (he i).trans hHs.1
  obtain ⟨h_transformed_poly, h_degree_bound_21⟩ := transformed_poly_bounded_degree hSC e H hX coroot_commutes_with_other_e hHs
  have h_eval_transformed_eq_aeval := eval_transformed_equals_aeval e H S.preimage_coeff
  rw [h_def_eq] at h_eval_transformed_eq_aeval
  set t' : Fin s → ℚ := fun i => S.preimage_coeff i.succ - e i * S.preimage_coeff 0 with ht'
  have h_nat_abs_bound : h₀.natAbs ≤ X ^ f_double_plus_sq b := by
    have h := h_transformed_poly.2 (eval_succ_poly e H).natDegree
    rw [Polynomial.coeff_natDegree, hlc] at h
    exact implies_bound_nat_abs h
  have hD : 1 ≤ (eval_succ_poly e H).natDegree := by
    by_contra h0
    have k_nonneg : (eval_succ_poly e H).natDegree = 0 := by omega
    have hc0 : (eval_succ_poly e H).coeff 0 = C h₀ := by rw [← k_nonneg, Polynomial.coeff_natDegree, hlc]
    rw [Polynomial.eq_C_of_natDegree_eq_zero k_nonneg, hc0, Polynomial.eval₂_C] at h_eval_transformed_eq_aeval
    simp at h_eval_transformed_eq_aeval
    exact hh₀ h_eval_transformed_eq_aeval
  obtain ⟨χ, h_chi_5⟩ := h_intro_10 s fun i => algebraMap ℚ ℂ (t' i)
  have hχ : χ.comp poly_to_integral_closure_map = (algebraMap ℚ ℂ).comp (aeval t').toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int ((χ.comp poly_to_integral_closure_map).comp C)
        (((algebraMap ℚ ℂ).comp (aeval t').toRingHom).comp C)) c
    · simp [h_chi_5]
  have h_chi_aeval : ∀ P : mv_poly_over_int s, χ (poly_to_integral_closure_map P) = algebraMap ℚ ℂ (aeval t' P) := fun P => RingHom.congr_fun hχ P
  have comp_ring_hom_eq_2 : ∀ c : ℤ, χ (poly_to_integral_closure_map (C c)) = (c : ℂ) := fun c => by rw [h_chi_aeval]; simp
  have h_claim_3 : eval_succ_poly e H ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hD; omega
  have hqm : ((Polynomial.integralNormalization (eval_succ_poly e H)).map poly_to_integral_closure_map).Monic :=
    (Polynomial.monic_integralNormalization h_claim_3).map _
  have leading_coeff_eq : (χ.comp poly_to_integral_closure_map) (eval_succ_poly e H).leadingCoeff = (h₀ : ℂ) := by rw [hlc, RingHom.comp_apply, comp_ring_hom_eq_2]
  have bounded_integral_power_and_root : (((Polynomial.integralNormalization (eval_succ_poly e H)).map poly_to_integral_closure_map).map χ).IsRoot
      ((h₀ : ℂ) * algebraMap ℚ ℂ (S.preimage_coeff 0)) := by
    rw [Polynomial.IsRoot.def, Polynomial.map_map, Polynomial.eval_map, ← leading_coeff_eq,
      Polynomial.integralNormalization_eval₂_leadingCoeff_mul hD, hχ, ← Polynomial.hom_eval₂, h_eval_transformed_eq_aeval, map_zero,
      mul_zero]
  obtain ⟨τ, tau_exists, h_tau⟩ := hr_applied s _ χ _ hqm bounded_integral_power_and_root
  have h_tau_map : bounded_growth_embeddings X (f_plus_one_term b) τ := by
    refine h_sigma_11 X (f_double_plus_sq b + b * f_double_plus_sq b) s _ τ hX hqm (fun j => ?_) tau_exists
    rw [Polynomial.coeff_map, Polynomial.integralNormalization_coeff]
    split_ifs
    · rw [map_one]; exact valuation_monotone_tower_bounds_and_valuations h_height_axiom hX (one_polynomial_evaluation_and_degree_bounds h_height_axiom hX) (Nat.zero_le _)
    · rw [hlc, map_mul, map_pow]
      refine valuation_monotone_tower_bounds_and_valuations h_height_axiom hX (mul_polynomial_evaluation_and_degree_bounds h_height_axiom hX (of_polynomial_evaluation_and_degree_bounds h_height_axiom hX (h_transformed_poly.2 j))
        (pow_polynomial_evaluation_and_degree_bounds h_height_axiom hX (of_polynomial_evaluation_and_degree_bounds h_height_axiom hX (bound_nat_abs_implies (σ := Fin s) h_nat_abs_bound)) _)) ?_
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hq_bound_2 : (((Polynomial.integralNormalization (eval_succ_poly e H)).map poly_to_integral_closure_map).map (integral_closure_of_poly_in_alg_closure s).val.toRingHom).natDegree
      ≤ b := le_trans (by apply Polynomial.natDegree_map_le) (le_trans (by apply Polynomial.natDegree_map_le)
        ((integralNormalization_natDegree_le _).trans h_degree_bound_21))
  have complex_sign_to_zmod2 : ∀ y : integral_closure_of_poly_in_alg_closure s, (integral_closure_of_poly_in_alg_closure s).val.toRingHom y = (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := fun _ => rfl
  obtain ⟨h_root_field, -, e_le_tau_pow, h_root_field_bound, root_field_bound⟩ := root_field_extension_bound (⊥ : IntermediateField (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) b
    (τ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) _ (hqm.map _) hq_bound_2
    (fun j => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, complex_sign_to_zmod2, algebra_map_commutes_polynomial_evaluation_and_degree_bounds]
      exact IntermediateField.algebraMap_mem _ _)
    (Polynomial.IsRoot.map tau_exists)
  rw [IntermediateField.finrank_bot, one_mul] at root_field_bound
  have h_bounded_growth_2 : bounded_growth_embeddings X (f_times_b_plus_g b) (poly_to_integral_closure_map (C (h₀ ^ (b - 1) * S.scale)) * τ) :=
    mul_polynomial_evaluation_and_degree_bounds h_height_axiom hX (of_polynomial_evaluation_and_degree_bounds h_height_axiom hX (bound_nat_abs_implies (pow_mul_abs_bound hX h_nat_abs_bound S.scale_nonzero_bound.2 (by omega)))) h_tau_map
  have poly_map_in_set : ((poly_to_integral_closure_map (C (h₀ ^ (b - 1) * S.scale)) * τ : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ h_root_field := by
    have hc : ((poly_to_integral_closure_map (C (h₀ ^ (b - 1) * S.scale)) : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ h_root_field := by
      rw [algebra_map_commutes_polynomial_evaluation_and_degree_bounds]; exact IntermediateField.algebraMap_mem _ _
    rw [MulMemClass.coe_mul]; exact mul_mem hc e_le_tau_pow
  have house_pow_le_pow_house : (h₀ : ℂ) ^ b = (h₀ : ℂ) ^ (b - 1) * h₀ := by rw [← pow_succ, Nat.sub_add_cancel hb]
  have term_tdxuln : χ (poly_to_integral_closure_map (C (h₀ ^ (b - 1) * S.scale)) * τ) =
      algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * S.preimage_coeff 0) := by
    rw [map_mul, comp_ring_hom_eq_2, h_tau, map_mul, map_mul, map_pow, map_intCast, map_intCast, house_pow_le_pow_house]
    push_cast; ring
  have group_convolution_form : ∀ j : Fin r, ∃ y : integral_closure_of_poly_in_alg_closure s, bounded_growth_embeddings X (f_sq_plus_one_term b) y ∧
      (∃ E : IntermediateField (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s), (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ E ∧ FiniteDimensional (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) E ∧
        Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) E ≤ b * b) ∧
      χ y = algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l) := by
    intro j
    obtain ⟨m_le_threshold, hMs, norm_sum_eq_m⟩ := S.monic_height_bound j
    generalize S.eqn j = M at m_le_threshold hMs norm_sum_eq_m
    generalize ∑ l, (S.left (Sum.inr j) l : ℚ) * a l = u at norm_sum_eq_m ⊢
    have h_eval_scaled_u : M.eval₂ (aeval S.preimage_coeff).toRingHom (S.scale * u) = 0 := norm_sum_eq_m
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m_le_threshold.coeff_natDegree, map_one, one_mul] at h_eval_scaled_u
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h_eval_scaled_u
    have hz : ∀ k : ℕ, ∃ z : integral_closure_of_poly_in_alg_closure s,
        bounded_growth_embeddings X ((b * (M.natDegree - k) + 1) * f_plus_one_term b + (b * (M.natDegree - k) + 1)) z ∧
        (z : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(τ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯ ∧
        ∀ (χ' : integral_closure_of_poly_in_alg_closure s →+* ℂ) (c : ℂ), χ' τ = h₀ * c →
          χ' z = h₀ ^ (b * (M.natDegree - k)) * (eval_succ_poly e (M.coeff k)).eval₂ (χ'.comp poly_to_integral_closure_map) c := by
      intro k
      obtain ⟨q_in_set, hq_remaining⟩ := transformed_poly_bounded_degree hSC e (M.coeff k) hX coroot_commutes_with_other_e (hMs.2 k)
      refine main_approximation_theorem_polynomial_evaluation_and_degree_bounds h_height_axiom hX _ (q_in_set.mono hX1 le_rfl (f_le_g b)) ?_ h₀
        (h_nat_abs_bound.trans (Nat.pow_le_pow_right hX1 (f_le_g b))) τ h_tau_map
      rcases lt_or_ge k M.natDegree with hk | hk
      · exact hq_remaining.trans (Nat.le_mul_of_pos_right b (by omega))
      · rcases eq_or_lt_of_le hk with hk' | hk'
        · rw [← hk', m_le_threshold.coeff_natDegree]; simp [eval_succ_poly]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk']; simp [eval_succ_poly]
    choose z h_mem_11 z_in_closed_ball h_witness_23 using hz
    have hnb : M.natDegree ≤ b := hMs.1
    generalize M.natDegree = n at h_eval_scaled_u h_mem_11 h_witness_23 hnb
    have chi_eval_formula : ∀ k, χ (z k) = algebraMap ℚ ℂ ((h₀ : ℚ) ^ (b * (n - k)) * aeval S.preimage_coeff (M.coeff k)) := by
      intro k
      rw [h_witness_23 k χ _ h_tau, hχ, ← Polynomial.hom_eval₂, ht', eval_transformed_equals_aeval, map_mul, map_pow, map_intCast]
    have key : ((h₀ : ℚ) ^ b * S.scale * u) ^ n + ∑ k ∈ Finset.range n,
        (h₀ : ℚ) ^ (b * (n - k)) * aeval S.preimage_coeff (M.coeff k) * ((h₀ : ℚ) ^ b * S.scale * u) ^ k = 0 := by
      have e1 : ∀ k ∈ Finset.range n, (h₀ : ℚ) ^ (b * (n - k)) * aeval S.preimage_coeff (M.coeff k) *
          ((h₀ : ℚ) ^ b * S.scale * u) ^ k = (h₀ : ℚ) ^ (b * n) * (aeval S.preimage_coeff (M.coeff k) * (S.scale * u) ^ k) := by
        intro k hk
        have hk' : k ≤ n := (Finset.mem_range.mp hk).le
        have : (h₀ : ℚ) ^ (b * n) = (h₀ : ℚ) ^ (b * (n - k)) * (h₀ : ℚ) ^ (b * k) := by
          rw [← pow_add, ← mul_add, Nat.sub_add_cancel hk']
        rw [this]; ring
      have h2 : ((h₀ : ℚ) ^ b * S.scale * u) ^ n = (h₀ : ℚ) ^ (b * n) * (S.scale * u) ^ n := by ring
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, h2, ← mul_add, add_comm, h_eval_scaled_u, mul_zero]
    set Q : Polynomial (integral_closure_of_poly_in_alg_closure s) := Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k
      with hQ
    have one_minus_eps_commutes_with_ad : ∀ j, Q.coeff j = if j = n then 1 else if j < n then z j else 0 := monic_poly_coeff_formula_gaussian_theta_transformations n z
    have h_aeval_bound_2 : Q.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
      rw [one_minus_eps_commutes_with_ad, ite_eq_right (by omega), ite_eq_right (by omega)]
    have h_witness_exists_3 : Q.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one n h_aeval_bound_2 (by rw [one_minus_eps_commutes_with_ad, ite_eq_left rfl])
    have h_polynomial_case : (Q.map χ).IsRoot (algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * u)) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, hQ]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, chi_eval_formula]
      rw [← map_zero (algebraMap ℚ ℂ), ← key]
      simp only [map_add, map_sum, map_mul, map_pow]
    obtain ⟨y, all_roots_of_q, third_component_2⟩ := hr_applied s Q χ _ h_witness_exists_3 h_polynomial_case
    refine ⟨y, ?_, ?_, third_component_2⟩
    · refine h_sigma_11 X ((b * b + 1) * f_plus_one_term b + (b * b + 1)) s Q y hX h_witness_exists_3 (fun k => ?_) all_roots_of_q
      rw [one_minus_eps_commutes_with_ad]
      split_ifs with h1 h2
      · exact valuation_monotone_tower_bounds_and_valuations h_height_axiom hX (one_polynomial_evaluation_and_degree_bounds h_height_axiom hX) (Nat.zero_le _)
      · have hm : b * (n - k) ≤ b * b := Nat.mul_le_mul_left b (by omega)
        exact valuation_monotone_tower_bounds_and_valuations h_height_axiom hX (h_mem_11 k)
          (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)) (Nat.succ_le_succ hm))
      · exact zero_polynomial_evaluation_and_degree_bounds h_height_axiom hX _
    · have hle : (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(τ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯ ≤ h_root_field := IntermediateField.adjoin_simple_le_iff.mpr e_le_tau_pow
      obtain ⟨E, -, h_y_witness, term_eekiub, hE⟩ := root_field_extension_bound h_root_field n (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) (Q.map (integral_closure_of_poly_in_alg_closure s).val.toRingHom)
        (h_witness_exists_3.map _) (le_trans (by apply Polynomial.natDegree_map_le) h_aeval_bound_2)
        (fun k => by
          rw [Polynomial.coeff_map, one_minus_eps_commutes_with_ad]
          split_ifs
          · rw [map_one]; exact one_mem _
          · rw [complex_sign_to_zmod2]; exact hle (z_in_closed_ball k)
          · rw [map_zero]; exact zero_mem _)
        (Polynomial.IsRoot.map all_roots_of_q)
      exact ⟨E, h_y_witness, term_eekiub, hE.trans (Nat.mul_le_mul root_field_bound hnb)⟩
  choose height_bound_from_derivations_weight_support_and_adic_conditions h_height_bound_41 choose_height_bound h_adic_condition using group_convolution_form
  have h_analytic_at_2 : (fun j : Fin s => ∑ l, (((matrix_sum_elim_construction (r := r) e * S.left) (Sum.inl j) l : ℤ) : ℚ) * a l) = t' := by
    funext j
    simp only [elementary_matrix_left_mul_apply_inl, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    rfl
  have h_form_2 : ∑ l, (((matrix_sum_elim_construction (r := r) e * S.left) (Sum.inr 0) l : ℤ) : ℚ) * a l = S.preimage_coeff 0 := by
    simp only [elementary_matrix_left_mul_apply_inr, Fin.cons_zero]; rfl
  have h_matrix_entry_sum : ∀ j : Fin r, ∑ l, (((matrix_sum_elim_construction (r := r) e * S.left) (Sum.inr j.succ) l : ℤ) : ℚ) * a l =
      ∑ l, (S.left (Sum.inr j) l : ℚ) * a l := fun j => by simp only [elementary_matrix_left_mul_apply_inr, Fin.cons_succ]
  refine ⟨{
    left := matrix_sum_elim_construction (r := r) e * S.left
    right := S.right * elementary_matrix_left_polynomial_evaluation_and_degree_bounds (r := r) e
    inv := ⟨?_, ?_, ?_, ?_⟩
    scale := h₀ ^ b * S.scale
    scale_nonzero_bound := ⟨mul_ne_zero (pow_ne_zero _ hh₀) S.scale_nonzero_bound.1,
      (pow_mul_abs_bound hX h_nat_abs_bound S.scale_nonzero_bound.2 le_rfl).trans (Nat.pow_le_pow_right hX1 h_f_plus_b_le_g)⟩
    eqn := Fin.cons (minpoly (mv_poly_over_int s) (poly_to_integral_closure_map (C (h₀ ^ (b - 1) * S.scale)) * τ)) fun j => minpoly (mv_poly_over_int s) (height_bound_from_derivations_weight_support_and_adic_conditions j)
    monic_height_bound := fun i => ?_ }⟩
  · show matrix_sum_elim_construction (r := r) e * S.left * (S.right * elementary_matrix_left_polynomial_evaluation_and_degree_bounds (r := r) e) = 1
    calc matrix_sum_elim_construction (r := r) e * S.left * (S.right * elementary_matrix_left_polynomial_evaluation_and_degree_bounds (r := r) e) = matrix_sum_elim_construction (r := r) e * (S.left * S.right) * elementary_matrix_left_polynomial_evaluation_and_degree_bounds (r := r) e := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [S.inv.1, Matrix.mul_one, elementary_matrix_left_mul_right_eq_one]
  · show S.right * elementary_matrix_left_polynomial_evaluation_and_degree_bounds (r := r) e * (matrix_sum_elim_construction (r := r) e * S.left) = 1
    calc S.right * elementary_matrix_left_polynomial_evaluation_and_degree_bounds (r := r) e * (matrix_sum_elim_construction (r := r) e * S.left) = S.right * (elementary_matrix_left_polynomial_evaluation_and_degree_bounds (r := r) e * matrix_sum_elim_construction (r := r) e) * S.left := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [elementary_matrix_right_mul_left_eq_one, Matrix.mul_one, S.inv.2.1]
  · intro x l
    rcases x with i | j
    · rw [elementary_matrix_left_mul_apply_inl]
      exact (diff_mul_abs_bound hX (coroot_commutes_with_other_e i) (S.inv.2.2.1 _ _) (S.inv.2.2.1 _ _)).trans
        (Nat.pow_le_pow_right hX1 (by omega))
    · rw [elementary_matrix_left_mul_apply_inr]
      exact (S.inv.2.2.1 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · intro l x
    rcases x with i | j
    · rw [elementary_matrix_right_mul_apply_inl_succ]
      exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [elementary_matrix_right_mul_apply_inr_zero]
        exact (sum_mul_abs_bound hX (by omega) coroot_commutes_with_other_e (S.inv.2.2.2 _ _) (fun _ => S.inv.2.2.2 _ _)).trans
          (Nat.pow_le_pow_right hX1 b_norm_bound)
      · rw [elementary_matrix_right_mul_apply_inr_succ]
        exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      · exact (@h_house_bound_3 X (f_times_b_plus_g b) (b * b) s h_root_field h_root_field_bound _ poly_map_in_set hX (root_field_bound.trans (Nat.le_mul_of_pos_left b hb))
          h_bounded_growth_2).1.mono hX1 le_rfl (hbound _ (Nat.le_add_right _ _))
      · simp only [Fin.cons_zero]
        rw [h_analytic_at_2, h_form_2, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * S.preimage_coeff 0 =
          (h₀ : ℚ) ^ b * S.scale * S.preimage_coeff 0 by push_cast; ring]
        exact minpoly_eval_vanishes χ t' hχ _ _ term_tdxuln
    · refine ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      · obtain ⟨E, h_y_witness, term_eekiub, hE⟩ := choose_height_bound j
        exact (@h_house_bound_3 X (f_sq_plus_one_term b) (b * b) s E term_eekiub _ h_y_witness hX hE (h_height_bound_41 j)).1.mono hX1 le_rfl
          (hbound _ (Nat.le_add_left _ _))
      · simp only [Fin.cons_succ]
        rw [h_analytic_at_2, h_matrix_entry_sum, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l =
          (h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l by push_cast; ring]
        exact minpoly_eval_vanishes χ t' hχ _ _ (h_adic_condition j)

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.dual_extension_main_theorem

namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open dual_extension_main_theorem

theorem congruence_condition_d_holds : congruence_condition_d := by
  intro hSC h_height_axiom h_intro_10 h_sigma_11 _ hr_applied _ h_house_bound_3
  exact ⟨large_bound_expr, fun G _ hG X b s r d a S hd hX hdb hrel =>
    nonempty_extension_of_bound hSC h_height_axiom h_intro_10 h_sigma_11 hr_applied h_house_bound_3 hG S hd hX hdb hrel⟩

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
