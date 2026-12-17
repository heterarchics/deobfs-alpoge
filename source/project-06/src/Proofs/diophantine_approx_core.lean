import Proofs.house_bound_evaluation
import Proofs.shear_irreducibility_transcendence
import Proofs.integral_coefficient_approximation
import Proofs.gauss_norm_poly_bounds
import Proofs.root_height_bound_2

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds.main_bivariate_statement
open NumberField Polynomial IntermediateField Module height_bound_transcendence D

theorem bivariate_poly_nonvanishing {R : Type} [CommRing R] [IsDomain R] [CharZero R] (G : MvPolynomial (Fin 2) R)
    (h_min_spec : G ≠ 0) : ∃ κ ≤ G.totalDegree, (homogeneous_part G G.totalDegree).eval (κ : R) ≠ 0 := by
  classical
  set N := G.totalDegree with hN
  have kernel_nonzero : G.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h ↦ h_min_spec (MvPolynomial.support_eq_empty.mp h)
  obtain ⟨d, hd, term_dolple⟩ := Finset.exists_mem_eq_sup G.support kernel_nonzero (fun s ↦ s.sum fun _ e ↦ e)
  have h_d_le_n : d 0 + d 1 = N := by
    have h : N = d.sum fun _ e ↦ e := term_dolple
    rw [h, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  have hcoeff : (homogeneous_part G N).coeff (d 0) = G.coeff d := by
    rw [homogeneous_part, finset_sum_coeff, Finset.sum_eq_single d]
    · rw [if_pos h_d_le_n, coeff_monomial, if_pos rfl]
    · intro b _ homogeneous_poly_eval_bound_galois_valuation_analytic_structure
      split_ifs with h
      · rw [coeff_monomial, if_neg]
        intro h0
        apply homogeneous_poly_eval_bound_galois_valuation_analytic_structure
        ext k
        fin_cases k
        · exact h0
        · show b 1 = d 1
          omega
      · rfl
    · intro h
      exact absurd hd h
  have hp0 : homogeneous_part G N ≠ 0 := fun h ↦ by
    have h' := hcoeff
    rw [h, coeff_zero] at h'
    exact (MvPolynomial.mem_support_iff.mp hd) h'.symm
  have total_coeff_degree : (homogeneous_part G N).natDegree ≤ N := natDegree_sum_le_of_forall_le _ _ fun b hb ↦ by
    have := support_degree_bound_fin2 le_rfl hb
    split_ifs
    · exact (natDegree_monomial_le _).trans (by omega)
    · simp
  by_contra cubic_diophantine_bound_for_helper_fn
  push_neg at cubic_diophantine_bound_for_helper_fn
  have hsub : ((Finset.range (N + 1)).image (fun k : ℕ ↦ (k : R))).val ⊆ (homogeneous_part G N).roots := by
    intro r hr
    rw [Finset.mem_val, Finset.mem_image] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    rw [mem_roots hp0]
    exact cubic_diophantine_bound_for_helper_fn k (by rw [Finset.mem_range] at hk; omega)
  have hcard := card_le_degree_of_subset_roots hsub
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hcard
  omega

theorem algebraic_inequality_bound_diophantine_approximation_core (δ d : ℕ) (hδ : 1 ≤ δ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) :
    (2 * (δ : ℝ) + 2) * (2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + δ * (δ + 2) + 1) ≤
      6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 1 ≤ H + 1 := by linarith
  have h_is_unit_diff : 1 ≤ (d : ℝ) * (H + 1) := by nlinarith
  have h1 : 2 * (δ : ℝ) + 2 ≤ 2 * ((δ : ℝ) + 2) := by linarith
  have h2 : 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) ≤ 2 * d * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
    have : ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by gcongr; linarith
    have h0 : 0 ≤ 2 * (d : ℝ) * (H + 1) := by positivity
    nlinarith
  have h3 : (δ : ℝ) * (δ + 2) + 1 ≤ d * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
    have h4 : (δ : ℝ) * (δ + 2) + 1 ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
    have h5 : ((δ : ℝ) + 2) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 * (d * (H + 1)) := le_mul_of_one_le_right (by positivity) h_is_unit_diff
    nlinarith
  calc (2 * (δ : ℝ) + 2) * (2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + δ * (δ + 2) + 1)
      ≤ (2 * ((δ : ℝ) + 2)) * (3 * (d * ((δ : ℝ) + 2) ^ 2 * (H + 1))) :=
        mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    _ = 6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) := by ring

theorem logarithmic_growth_bound_diophantine_approximation_core (δ d : ℕ) (hδ : 1 ≤ δ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) :
    ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) + 1) +
      Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ ((δ : ℝ) * d + 2) ^ 20 * (H + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 1 ≤ H + 1 := by linarith
  set u : ℝ := (δ : ℝ) + 2 with hu
  set D : ℝ := (d : ℝ) with hD
  have hu3 : 3 ≤ u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have h_is_unit_diff : 1 ≤ D * (H + 1) := by nlinarith
  have hn : ((2 * δ ^ 3 : ℕ) : ℝ) = 2 * (δ : ℝ) ^ 3 := by push_cast; ring
  have norm_sq_eq_2 : 2 * (δ : ℝ) ^ 3 ≤ 2 * u ^ 3 := by gcongr; linarith
  have one_le_u_cubed : 1 ≤ u ^ 3 := one_le_pow₀ hu1
  have find_greatest_le_six : u ^ 3 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have hP : 1 ≤ D * u ^ 6 * (H + 1) := by
    have : 1 ≤ u ^ 6 := one_le_pow₀ hu1
    nlinarith
  have nonvanishing_log_representation : Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) ≤ 9 * (D * u ^ 6 * (H + 1)) := by
    have h := Real.log_le_sub_one_of_pos (x := 4 * (2 * (δ : ℝ) ^ 3) + 4) (by positivity)
    have : u ^ 3 ≤ D * u ^ 6 * (H + 1) := by nlinarith
    nlinarith
  have one_le_lambda : u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) ≤ 7 * (D * u ^ 6 * (H + 1)) := by
    have : u ^ 3 ≤ D * u ^ 6 * (H + 1) := by nlinarith
    nlinarith
  rw [hn]
  have hsum : u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) ≤
      16 * (D * u ^ 6 * (H + 1)) := by linarith
  have hnn : 0 ≤ u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) := by
    have h1 := Real.log_nonneg (show (1 : ℝ) ≤ 4 * (2 * (δ : ℝ) ^ 3) + 4 by
      nlinarith [pow_nonneg (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ) 3])
    have h2 : 0 ≤ 6 * D * u ^ 3 * (H + 1) + 1 := by nlinarith
    nlinarith
  have boolean_component_weight : u ≤ (δ : ℝ) * D + 2 := by rw [hu]; nlinarith
  have h_denominator_one : D ≤ (δ : ℝ) * D + 2 := by nlinarith
  have hv1 : 1 ≤ (δ : ℝ) * D + 2 := by linarith
  calc 2 * (δ : ℝ) ^ 3 * (u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4))
      ≤ 2 * u ^ 3 * (16 * (D * u ^ 6 * (H + 1))) := mul_le_mul norm_sq_eq_2 hsum hnn (by nlinarith)
    _ = 32 * D * u ^ 9 * (H + 1) := by ring
    _ ≤ u ^ 4 * D * u ^ 9 * (H + 1) := by
        have : (32 : ℝ) ≤ u ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hu3 4]
        gcongr
    _ = D * u ^ 13 * (H + 1) := by ring
    _ ≤ ((δ : ℝ) * D + 2) * ((δ : ℝ) * D + 2) ^ 13 * (H + 1) := by gcongr
    _ = ((δ : ℝ) * D + 2) ^ 14 * (H + 1) := by ring
    _ ≤ ((δ : ℝ) * D + 2) ^ 20 * (H + 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hv1 (by norm_num)) (by linarith)

theorem poly_bound_monotone {K : Type} [Field K] [NumberField K] {P : (𝓞 K)[X][X]} {n : ℕ} {Λ Λ' : ℝ}
    (h : height_bound_transcendence.field_extension_data P n Λ) (hΛ : Λ ≤ Λ') : height_bound_transcendence.field_extension_data P n Λ' :=
  ⟨h.1, fun k ↦ ⟨(h.2 k).1, fun j ↦ ((h.2 k).2 j).trans hΛ⟩⟩

set_option maxHeartbeats 800000 in
theorem index_type_constructor (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (G : MvPolynomial (Fin 2) K)
    (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (x y : Ω) (d : ℕ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) (Λ : ℝ)
    (hΛ : ((δ : ℝ) * d + 2) ^ 20 * (H + 1) ≤ Λ) (c : 𝓞 K) (hc : c ≠ 0) (G₀ : MvPolynomial (Fin 2) (𝓞 K))
    (hG₀ : G₀.map (algebraMap (𝓞 K) K) = MvPolynomial.C (c : K) * G)
    (h_coeff_bound_2 : ∀ deg_lex_monomial_order, Real.log (max 1 (house ((G₀.coeff deg_lex_monomial_order : 𝓞 K) : K))) ≤ 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1))
    (hδ : G.totalDegree ≤ δ) (hgen : ranked_field_data (MvPolynomial.map i G) x y) :
    ∃ (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (C : step_function_structure_matrix_step_filtration_foundations Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧ a₀ ≠ 0 ∧
      Real.log (max 1 (house (a₀ : K))) ≤ Λ ∧ C.t = x - κ * y ∧
      M.good_hypothesis i C (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (i a₀) * y) ∧ energy_sum_def M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → extend_eval_to_K (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0 := by
  obtain ⟨hirr, hx, hxy, bounded_integral_power_and_root⟩ := hgen
  have halg : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  set f : 𝓞 K →+* algebraic_closure_Q_galois_stabilizer_arithmetic := i.comp (algebraMap (𝓞 K) K) with hf_def
  have hf : Function.Injective f := i.injective.comp halg
  have hfK : Function.Injective (mapRingHom f) := fun p q h ↦ Polynomial.map_injective f hf h
  have h_alg_map_in_e : (c : K) ≠ 0 := fun h ↦ hc (halg (by simpa using h))
  have h_f_eq_enreal : MvPolynomial.map f G₀ = MvPolynomial.C (i c) * MvPolynomial.map i G := by
    rw [hf_def, ← MvPolynomial.map_map, hG₀, map_mul, MvPolynomial.map_C]
  have h_irreducible_ef : Irreducible (MvPolynomial.map f G₀) := by
    rw [h_f_eq_enreal]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ((_root_.map_ne_zero i).mpr h_alg_map_in_e)).map MvPolynomial.C)).mpr hirr
  have aeval_zero_2 : MvPolynomial.aeval ![x, y] (MvPolynomial.map f G₀) = 0 := by rw [h_f_eq_enreal, map_mul, bounded_integral_power_and_root, mul_zero]
  have h_g0_ne_zero : G₀ ≠ 0 := fun h ↦ h_irreducible_ef.ne_zero (by rw [h, map_zero])
  have h_delta_nonneg : G₀.totalDegree ≤ δ := by
    have h1 : (G₀.map (algebraMap (𝓞 K) K)).totalDegree = G₀.totalDegree := by
      unfold MvPolynomial.totalDegree; rw [MvPolynomial.support_map_of_injective _ halg]
    rw [← h1, hG₀]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hδ)
  set N := G₀.totalDegree with card_def_2
  have hN1 : 1 ≤ N := by
    by_contra h0
    have valuation_bound_submodule_2 : N = 0 := by omega
    have hc0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp valuation_bound_submodule_2
    rw [hc0, MvPolynomial.map_C] at h_irreducible_ef
    by_cases hz : f (G₀.coeff 0) = 0
    · exact h_irreducible_ef.ne_zero (by rw [hz, map_zero])
    · exact h_irreducible_ef.not_isUnit ((isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C)
  have hδ1 : 1 ≤ δ := hN1.trans h_delta_nonneg
  obtain ⟨κ, h_nonneg_product_5, ha0⟩ := bivariate_poly_nonvanishing G₀ h_g0_ne_zero
  set a₀ : 𝓞 K := (homogeneous_part G₀ N).eval (κ : 𝓞 K) with ha₀
  set g := shear_map G₀ N a₀ κ with hg
  obtain ⟨h_nat_degree_bound_2, h_g_le_n⟩ := monic_polynomial_degree_N G₀ N a₀ (κ : 𝓞 K) hN1 le_rfl
  have h_sum_bound_8 : energy_sum_def g N := unnamed_diophantine_approximation_core_4 G₀ N a₀ (κ : 𝓞 K) le_rfl
  have hA : f a₀ ≠ 0 := (map_ne_zero_iff f hf).mpr ha0
  have hA' : algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (f a₀) ≠ 0 := (_root_.map_ne_zero _).mpr hA
  have homogeneous_form_eval_diophantine_approximation_main_2 : MvPolynomial.eval₂ ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp f) ![x, y] G₀ = 0 := by
    have h : MvPolynomial.aeval ![x, y] (MvPolynomial.map f G₀) =
        MvPolynomial.eval₂ ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp f) ![x, y] G₀ := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rw [← h, aeval_zero_2]
  have complex_sign_to_zmod2 : g.eval₂ (eval₂RingHom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp f) (x - κ * y)) (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (f a₀) * y) = 0 := by
    have h := eval_ring_homomorphism_identity ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp f) G₀ N (κ : 𝓞 K) hN1 le_rfl (x - κ * y) y
    rw [map_natCast, sub_add_cancel, homogeneous_form_eval_diophantine_approximation_main_2, mul_zero] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hA'
    · exact h
  have pred_trace := transcendence_preserved_under_shear f g h_nat_degree_bound_2 x y (f a₀) hA κ hx complex_sign_to_zmod2
  have h_sober := field_generation_under_shear x y (f a₀) hA κ hxy
  have h_irreducible_image := irreducibility_preserved_under_shear f G₀ N κ hN1 le_rfl hA h_irreducible_ef
  have zmod_two_2 : MvPolynomial.aeval ![x - κ * y, algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (f a₀) * y] (univariate_to_bivariate_eval_height_bound_transcendence (g.map (mapRingHom f))) = 0 := by
    rw [aeval_eval2_commutes_diophantine_approximation_core]
    exact complex_sign_to_zmod2
  obtain ⟨C', c_prime_exists_2, h_homomorphism_bound⟩ := exists_containment_element _ _ _ 0 pred_trace h_sober zmod_two_2 h_irreducible_image
  have h_pairing_le_n0 : C'.adjoin_finite_rank = N := by
    rw [h_homomorphism_bound, univariate_to_bivariate_roundtrip, natDegree_map_eq_of_injective hfK, h_g_le_n]
  have heq : algebraic_closure_Q_galois_stabilizer_arithmetic⟮x - κ * y⟯ = algebraic_closure_Q_galois_stabilizer_arithmetic⟮C'.t⟯ := by
    rw [c_prime_exists_2, map_zero, sub_zero]
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
    · have h := inv_mem (mem_adjoin_simple_self algebraic_closure_Q_galois_stabilizer_arithmetic (x - κ * y)⁻¹)
      rwa [inv_inv] at h
    · exact inv_mem (mem_adjoin_simple_self algebraic_closure_Q_galois_stabilizer_arithmetic _)
  have hfin : FiniteDimensional algebraic_closure_Q_galois_stabilizer_arithmetic⟮x - κ * y⟯ Ω := by rw [heq]; exact C'.finite
  have : valuation_derivation_degree.V.transcendental_extension_class_valuation_derivation_degree algebraic_closure_Q_galois_stabilizer_arithmetic Ω := ⟨⟨x - κ * y, pred_trace, hfin⟩⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).injective
  have hsep : char_p_frobenius_coefficients.transcendental_separable_char_p_frobenius_coefficients algebraic_closure_Q_galois_stabilizer_arithmetic (x - κ * y) := ⟨pred_trace, inferInstance⟩
  let C : step_function_structure_matrix_step_filtration_foundations Ω := ⟨x - κ * y, pred_trace, hfin, char_p_frobenius_coefficients.dual_derivation algebraic_closure_Q_galois_stabilizer_arithmetic (x - κ * y), char_p_frobenius_coefficients.differential_at_tangent_vector_of_unit hsep⟩
  have h_homomorphism_result : C.adjoin_finite_rank = N := by
    show finrank algebraic_closure_Q_galois_stabilizer_arithmetic⟮x - κ * y⟯ Ω = N
    rw [heq]
    exact h_pairing_le_n0
  have trdeg_bound : Function.Injective (aeval C.t : algebraic_closure_Q_galois_stabilizer_arithmetic[X] →ₐ[algebraic_closure_Q_galois_stabilizer_arithmetic] Ω) := transcendental_iff_injective.mp C.transcendental
  have hcomp : (aeval C.t).toRingHom.comp (mapRingHom f) = eval₂RingHom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp f) C.t := by
    refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_ <;> simp
  have hp0 : (g.map (mapRingHom f)).eval₂ (aeval C.t).toRingHom (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (f a₀) * y) = 0 := by
    rw [eval₂_map, hcomp]
    exact complex_sign_to_zmod2
  have hpdeg : (g.map (mapRingHom f)).natDegree = C.adjoin_finite_rank := by
    rw [natDegree_map_eq_of_injective hfK, h_g_le_n, h_homomorphism_result]
  have h_separable_2 := separability_from_monic_root C (g.map (mapRingHom f)) (h_nat_degree_bound_2.map _) _ hp0 hpdeg h_sober
  rw [Polynomial.map_map] at h_separable_2
  set L₀ : ℝ := 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) with l_nonneg
  have l_pos : 0 ≤ L₀ := by positivity
  have hE : ∀ deg_lex_monomial_order, house ((G₀.coeff deg_lex_monomial_order : 𝓞 K) : K) ≤ Real.exp L₀ := fun deg_lex_monomial_order ↦ by
    have h := h_coeff_bound_2 deg_lex_monomial_order
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at h
    exact (le_max_right _ _).trans h
  have h_power_bound : N ≤ δ := h_delta_nonneg
  obtain ⟨h_factor_nonzero, hgs⟩ := house_eval_bound G₀ hN1 h_power_bound le_rfl h_nonneg_product_5 (Real.one_le_exp l_pos) hE
  set q_expansion_image_ball : ℝ := 2 * Real.exp L₀ * ((δ : ℝ) + 1) ^ (δ + 2) with h_extra_bound_2
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ1
  have q_expansion_ge_one : 1 ≤ q_expansion_image_ball := by
    have h1 : 1 ≤ ((δ : ℝ) + 1) ^ (δ + 2) := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ Real.exp L₀ := Real.one_le_exp l_pos
    rw [h_extra_bound_2]; nlinarith
  have log_b_nonneg : Real.log q_expansion_image_ball ≤ L₀ + δ * (δ + 2) + 1 := by
    rw [h_extra_bound_2, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_exp, Real.log_pow]
    have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (x := 2) (by norm_num)]
    have h2 : Real.log ((δ : ℝ) + 1) ≤ δ := by
      linarith [Real.log_le_sub_one_of_pos (x := (δ : ℝ) + 1) (by positivity)]
    have h3 : ((δ + 2 : ℕ) : ℝ) * Real.log ((δ : ℝ) + 1) ≤ ((δ : ℝ) + 2) * δ := by
      push_cast; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  set set_param : ℝ := 6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) with h_def_2
  have nonnegativity : 0 ≤ set_param := by positivity
  have log_q_bound : (2 * δ + 2 : ℕ) * Real.log q_expansion_image_ball ≤ set_param := by
    have h := algebraic_inequality_bound_diophantine_approximation_core δ d hδ1 hd H hH
    have h0 : 0 ≤ Real.log q_expansion_image_ball := Real.log_nonneg q_expansion_ge_one
    calc ((2 * δ + 2 : ℕ) : ℝ) * Real.log q_expansion_image_ball ≤ (2 * (δ : ℝ) + 2) * (L₀ + δ * (δ + 2) + 1) := by
          push_cast; exact mul_le_mul_of_nonneg_left log_b_nonneg (by positivity)
      _ ≤ set_param := h
  have hsize : ∀ k j, Real.log (max 1 (house (((g.coeff k).coeff j : 𝓞 K) : K))) ≤ set_param := fun k j ↦ by
    have h1 := (house_coeff_le_house_norm g k j).trans hgs
    calc Real.log (max 1 (house (((g.coeff k).coeff j : 𝓞 K) : K))) ≤ Real.log (q_expansion_image_ball ^ (2 * δ + 2)) :=
          Real.log_le_log (by positivity) (max_le (one_le_pow₀ q_expansion_ge_one) h1)
      _ = (2 * δ + 2 : ℕ) * Real.log q_expansion_image_ball := Real.log_pow _ _
      _ ≤ set_param := log_q_bound
  have log_a_pos : Real.log (max 1 (house (a₀ : K))) ≤ set_param := by
    calc Real.log (max 1 (house (a₀ : K))) ≤ Real.log q_expansion_image_ball := Real.log_le_log (by positivity) (max_le q_expansion_ge_one h_factor_nonzero)
      _ ≤ (2 * δ + 2 : ℕ) * Real.log q_expansion_image_ball := le_mul_of_one_le_left (Real.log_nonneg q_expansion_ge_one) (by
          push_cast; linarith)
      _ ≤ set_param := log_q_bound
  have hw : ∀ k, (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := fun k ↦ by
    rw [h_g_le_n]
    by_cases hk : g.coeff k = 0
    · rw [hk, natDegree_zero]; exact Nat.zero_le _
    · have h := h_sum_bound_8 k hk
      have : N - k ≤ δ * (N - k) := Nat.le_mul_of_pos_left _ hδ1
      omega
  obtain ⟨B, Δ, h_bezout, hΔ, h_deriv_bound_2, bezout_size⟩ := monic_poly_bezout_with_size_bound g δ set_param nonnegativity h_nat_degree_bound_2 (by rw [h_g_le_n]; exact hN1)
    (by rw [h_g_le_n]; exact h_power_bound) hw hsize
    ⟨Ω, inferInstance, (aeval C.t).toRingHom.comp (mapRingHom f), trdeg_bound.comp hfK, h_separable_2⟩
  have one_le_lambda : 0 ≤ ((δ : ℝ) + 2) ^ 3 * (set_param + 1) := by positivity
  obtain ⟨R, h_factor_bound, h_witness_12, h_factor_height⟩ := separable_factor_height_bound Δ (2 * δ ^ 3) _ one_le_lambda hΔ bezout_size
  have h_aux_5 := logarithmic_growth_bound_diophantine_approximation_core δ d hδ1 hd H hH
  have rank_exp_bound : ((δ : ℝ) + 2) ^ 3 * (set_param + 1) ≤ Λ := by
    have h_log_nonneg_16 : 0 ≤ Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    have hn : (1 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := by
      have : 1 ≤ 2 * δ ^ 3 := by have := Nat.one_le_pow 3 δ hδ1; omega
      exact_mod_cast this
    have h := le_mul_of_one_le_left (add_nonneg one_le_lambda h_log_nonneg_16) hn
    linarith
  have h_delta_bound_3 : set_param ≤ ((δ : ℝ) + 2) ^ 3 * (set_param + 1) := by
    have : 1 ≤ ((δ : ℝ) + 2) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have card_le_three_2 : ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (set_param + 1) + Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ Λ :=
    h_aux_5.trans hΛ
  have hδδ' : δ * δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have h_field_extension : height_bound_transcendence.field_extension_data g (2 * δ ^ 3) Λ := by
    refine ⟨by rw [h_g_le_n]; nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ], fun k ↦ ⟨?_, fun j ↦
      (hsize k j).trans (h_delta_bound_3.trans rank_exp_bound)⟩⟩
    calc (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := hw k
      _ ≤ δ * δ := Nat.mul_le_mul_left _ (by rw [h_g_le_n]; omega)
      _ ≤ 2 * δ ^ 3 := hδδ'
  have h_weighted_bound_2 : energy_sum_def g g.natDegree := by rw [h_g_le_n]; exact h_sum_bound_8
  refine ⟨⟨g, B, Δ, R, h_nat_degree_bound_2, by rw [h_g_le_n]; exact h_power_bound, hw, h_bezout, hΔ, h_factor_bound, h_witness_12,
    ⟨h_field_extension, poly_bound_monotone h_deriv_bound_2 rank_exp_bound, poly_bound_monotone bezout_size rank_exp_bound, poly_bound_monotone h_factor_height card_le_three_2⟩⟩,
    C, κ, a₀, h_nonneg_product_5.trans h_power_bound, ha0, log_a_pos.trans (h_delta_bound_3.trans rank_exp_bound), rfl, ⟨complex_sign_to_zmod2, h_sober, h_homomorphism_result.trans h_g_le_n.symm⟩,
    h_weighted_bound_2, ?_⟩
  intro P hP
  have h := eval_ring_homomorphism_identity (algebraMap (𝓞 K) K) G₀ N (κ : 𝓞 K) hN1 le_rfl (P 0 - κ * P 1) (P 1)
  rw [map_natCast, sub_add_cancel] at h
  have hP' : (![P 0, P 1] : Fin 2 → K) = P := by
    funext k
    fin_cases k <;> rfl
  have f_eval_zero : MvPolynomial.eval₂ (algebraMap (𝓞 K) K) ![P 0, P 1] G₀ = 0 := by
    rw [hP', ← MvPolynomial.eval_map, hG₀, map_mul, MvPolynomial.eval_C, hP, mul_zero]
  rw [f_eval_zero, mul_zero] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h ((map_ne_zero_iff _ halg).mpr ha0)
  · exact h

theorem _root_.bounded_height_framework.irreducibility_height_bounds.multivariate_result_with_coefficients_instance : main_bivariate_statement := by
  intro δ K _ _ i G H Ω _ _ x y hδ hH hgen
  obtain ⟨m, G₀, hm, hG₀, -, h_coeff_bound_2⟩ := integral_coefficient_approximation G δ H hδ hH
  have h_alg_indep_apply : 0 ≤ H := by
    have hz : G.coeff (Finsupp.single 0 (δ + 1)) = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [Finsupp.support_single _ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
      omega
    have h := hH (Finsupp.single 0 (δ + 1))
    rwa [hz, show diophantine_approximation_height_bounds.ht (0 : K) = 0 by simp [diophantine_approximation_height_bounds.ht, Height.logHeight₁_zero]] at h
  have hm0 : (m : 𝓞 K) ≠ 0 := by exact_mod_cast hm.ne'
  have h_map_eq : G₀.map (algebraMap (𝓞 K) K) = MvPolynomial.C (((m : 𝓞 K) : K)) * G := by
    rw [hG₀, MvPolynomial.smul_eq_C_mul]
    simp
  exact index_type_constructor δ K i G Ω x y (finrank ℚ K) Module.finrank_pos H h_alg_indep_apply _ (by push_cast; exact le_rfl) (m : 𝓞 K) hm0 G₀
    h_map_eq h_coeff_bound_2 hδ hgen

end bounded_height_framework.irreducibility_height_bounds.main_bivariate_statement
