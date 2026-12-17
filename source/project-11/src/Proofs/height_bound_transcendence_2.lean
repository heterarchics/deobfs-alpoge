import Proofs.log_height_house_bound
import Proofs.univariate_bivariate_transform
import Proofs.separable_specialization_resultant
import Proofs.bivariate_poly_reduction
import Proofs.house_gauss_norm_bounds_3
import Proofs.gauss_norm_height_bounds
import Proofs.house_gauss_norm_bounds_2
import Proofs.valuation_polynomial_bounds
import Proofs.iterated_poly_equivalence
import Proofs.root_height_bounds_4

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module bounded_height_framework.D

private theorem monotonicity_of_height_bound_transcendence {K : Type} [Field K] [NumberField K] {P : (𝓞 K)[X][X]} {n : ℕ} {Λ Λ' : ℝ}
    (h : poly_bounded_predicate P n Λ) (hΛ : Λ ≤ Λ') : poly_bounded_predicate P n Λ' :=
  ⟨h.1, fun k => ⟨(h.2 k).1, fun j => ((h.2 k).2 j).trans hΛ⟩⟩

private theorem good_seq_iterated_bound (δ : ℕ) (hδ : 1 ≤ δ) (L : ℝ) (hL : 0 ≤ L) :
    0 ≤ ((δ : ℝ) + 2) ^ 3 * (L + 1) ∧ 0 ≤ ((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) ∧
    ((δ : ℝ) + 2) ^ 3 * (L + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ∧
    ((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ∧
    ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) +
      Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have analytic_equiv_property_implication : (3 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
  have hp : (27 : ℝ) ≤ ((δ : ℝ) + 2) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) analytic_equiv_property_implication 3; norm_num at this; linarith
  have hn : ((2 * δ ^ 3 : ℕ) : ℝ) ≤ 2 * ((δ : ℝ) + 2) ^ 3 := by
    push_cast; gcongr; linarith
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_log_nonneg_7 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * ((2 * δ ^ 3 : ℕ) : ℝ) +
      4 by positivity)
  have h_log_nonneg_14 : 0 ≤ Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) := Real.log_nonneg (by linarith)
  have bilinear_vanishing_main_implication : ((δ : ℝ) + 2) ^ 9 = ((δ : ℝ) + 2) ^ 3 * ((δ : ℝ) + 2) ^ 3 * ((δ : ℝ) + 2) ^ 3 := by ring
  rw [bilinear_vanishing_main_implication]
  generalize ((δ : ℝ) + 2) ^ 3 = p at *
  generalize Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) = l at *
  generalize ((2 * δ ^ 3 : ℕ) : ℝ) = n at *
  have hu : 1 ≤ L + 1 := by linarith
  generalize L + 1 = u at *
  have hpu : 1 ≤ p * u := by nlinarith
  have hpp : 27 * p ≤ p * p := by nlinarith
  have rank_exp_bound : p * (p * u + 1) ≤ 2 * (p * p * u) := by nlinarith
  have hl : l ≤ p * p * u / 2 := by nlinarith
  refine ⟨by positivity, by positivity, by nlinarith, by nlinarith, ?_⟩
  calc n * (p * (p * u + 1) + l) ≤ (2 * p) * (2 * (p * p * u) + p * p * u / 2) :=
        mul_le_mul hn (by linarith) (by positivity) (by positivity)
    _ = 5 * (p * p * p) * u := by ring

private theorem log_bound_for_e_in_terms_of_delta (e δ : ℕ) (he : e ≤ 2 * δ ^ 2 + δ) :
    Real.log (e + 1) + Real.log 2 ≤ 2 * δ + 2 := by
  have coroot_commutes_with_other_e : ((e : ℝ) + 1) ≤ 2 * ((δ : ℝ) + 1) ^ 2 := by
    have : (e : ℝ) ≤ 2 * (δ : ℝ) ^ 2 + δ := by exact_mod_cast he
    nlinarith
  have h1 : Real.log (e + 1) ≤ Real.log 2 + 2 * Real.log ((δ : ℝ) + 1) := by
    calc Real.log (e + 1) ≤ Real.log (2 * ((δ : ℝ) + 1) ^ 2) := Real.log_le_log (by positivity) coroot_commutes_with_other_e
      _ = Real.log 2 + 2 * Real.log ((δ : ℝ) + 1) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have h2 : Real.log ((δ : ℝ) + 1) ≤ δ := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (δ : ℝ) + 1 by positivity); linarith
  have h3 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  linarith

private theorem delta_bound_inequality (δ : ℕ) {A c : ℝ} (hA : 1 ≤ A) (hc : c ≤ 2 * δ + 2) :
    ((δ : ℝ) + 2) ^ 4 * (A + c) ≤ ((δ : ℝ) + 2) ^ 6 * A := by
  have h1 : A + c ≤ ((δ : ℝ) + 2) ^ 2 * A := by
    have h0 : (0 : ℝ) ≤ δ := by positivity
    have e : ((δ : ℝ) + 2) ^ 2 * A = A + ((δ : ℝ) ^ 2 + 4 * δ + 3) * A := by ring
    have h2 : ((δ : ℝ) ^ 2 + 4 * δ + 3) * 1 ≤ ((δ : ℝ) ^ 2 + 4 * δ + 3) * A :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    nlinarith
  calc ((δ : ℝ) + 2) ^ 4 * (A + c) ≤ ((δ : ℝ) + 2) ^ 4 * (((δ : ℝ) + 2) ^ 2 * A) := by gcongr
    _ = ((δ : ℝ) + 2) ^ 6 * A := by ring

private theorem normalized_log_height_nonneg_number_field_log_height_bounds {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ diophantine_approximation_height_bounds.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_zero_height_bound_transcendence {K : Type} [Field K] [NumberField K] : diophantine_approximation_height_bounds.ht (0 : K) = 0 := by
  simp [diophantine_approximation_height_bounds.ht, Height.logHeight₁_zero]

theorem bivariate_height_bound_with_number_field (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic)
    (G : MvPolynomial (Fin 2) K) (H : ℝ) (hδ : G.totalDegree ≤ δ) (hG : good_polynomial_height_bound_transcendence (MvPolynomial.map i G))
    (hH : ∀ m, diophantine_approximation_height_bounds.ht (G.coeff m) ≤ H) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) (c : K) (hc : c ≠ 0)
    (hG₀ : G₀.map (algebraMap (𝓞 K) K) = c • G) (L : ℝ) (hL : 0 ≤ L)
    (h_coeff_bound_2 : ∀ deg_lex_monomial_order, Real.log (max 1 (house ((G₀.coeff deg_lex_monomial_order : 𝓞 K) : K))) ≤ L) :
    ∃ (M : auxiliary_data_structure_house_gauss_norm_bounds K δ (5 * (δ + 2) ^ 9 * (L + 1))) (Ω : Type) (_ : Field Ω) (_ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω)
        (C : step_function_structure_matrix_step_filtration_foundations Ω)
      (y : Ω) (g : ℕ), M.good_hypothesis i C y ∧ C.valuation_t_bound ∧ 2 ≤ g ∧ integral_covering_and_lifting Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, diophantine_approximation_height_bounds.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, tensor_table_evaluate (RingHom.id K) t₀ y₀ M.g = 0 ∧ diophantine_approximation_height_bounds.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + diophantine_approximation_height_bounds.ht t₀) := by
  have hG' := hG
  obtain ⟨hirr, Ω, _, _, x, y, gg, hx, hgen, hxy, hg2, gen_bound⟩ := hG
  have halg : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  set f : 𝓞 K →+* algebraic_closure_Q_galois_stabilizer_arithmetic := i.comp (algebraMap (𝓞 K) K) with hf_def
  have hf : Function.Injective f := i.injective.comp halg
  have hfK : Function.Injective (mapRingHom f) := fun p q h => Polynomial.map_injective f hf h
  set F := MvPolynomial.map f G₀ with h_theta_zero_linear
  have h_f_eq_enreal : F = MvPolynomial.C (i c) * MvPolynomial.map i G := by
    rw [h_theta_zero_linear, hf_def, ← MvPolynomial.map_map, hG₀, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.map_C]
  have h_irreducible_ef : Irreducible F := by
    rw [h_f_eq_enreal]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ((map_ne_zero i).mpr hc)).map
        MvPolynomial.C)).mpr hirr
  have aeval_zero_2 : MvPolynomial.aeval ![x, y] F = 0 := by rw [h_f_eq_enreal, map_mul, hxy, mul_zero]
  have good_poly_bound : good_polynomial_height_bound_transcendence (MvPolynomial.map i (G₀.map (algebraMap (𝓞 K) K))) := by
    rw [MvPolynomial.map_map]
    exact ⟨h_irreducible_ef, Ω, inferInstance, inferInstance, x, y, gg, hx, hgen, aeval_zero_2, hg2, gen_bound⟩
  have h_pos_n : 0 < (mv_to_univariate_eval_height_bound_transcendence G₀).natDegree := by
    have h := transform_nat_degree_positive good_poly_bound
    rwa [univariate_reduction_commutes_with_ring_hom, natDegree_map_eq_of_injective
        (fun p q h => Polynomial.map_injective _ halg h)] at h
  have primitive_recursive_primitive_recursive_approximation_3 : (mv_to_univariate_eval_height_bound_transcendence F).natDegree = (mv_to_univariate_eval_height_bound_transcendence G₀).natDegree := by
    rw [h_theta_zero_linear, univariate_reduction_commutes_with_ring_hom, natDegree_map_eq_of_injective hfK]
  have h_delta_nonneg : G₀.totalDegree ≤ δ := by
    have h1 : (G₀.map (algebraMap (𝓞 K) K)).totalDegree = G₀.totalDegree := by
      unfold MvPolynomial.totalDegree; rw [MvPolynomial.support_map_of_injective _ halg]
    rw [← h1, hG₀]; exact (MvPolynomial.totalDegree_smul_le c G).trans hδ
  have h_power_bound : (mv_to_univariate_eval_height_bound_transcendence G₀).natDegree ≤ δ := (univariate_natDegree_le_totalDegree_height_bound_transcendence G₀).trans h_delta_nonneg
  have hδ1 : 1 ≤ δ := h_pos_n.trans_le h_power_bound
  have h_alg_indep_apply : 0 ≤ H := by
    have hz : G.coeff (Finsupp.single 0 (δ + 1)) = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [Finsupp.support_single _ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
      omega
    have h := hH (Finsupp.single 0 (δ + 1))
    rwa [hz, height_zero_height_bound_transcendence] at h
  obtain ⟨e, he, hlead, hsep⟩ := separable_specialization_existence G₀ i δ h_delta_nonneg h_irreducible_ef h_pos_n
  obtain ⟨C, h_c_le_t, h_homomorphism_result⟩ := valuation_of_inverse_difference F x y (e : algebraic_closure_Q_galois_stabilizer_arithmetic) hx hgen aeval_zero_2 h_irreducible_ef
  have hxe : x - (e : Ω) ≠ 0 := by
    intro h
    apply hx
    rw [sub_eq_zero.mp h, ← map_natCast (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω) e]
    exact isAlgebraic_algebraMap _
  have h_c_eq_inv : C.t = (x - (e : Ω))⁻¹ := by rw [h_c_le_t, map_natCast]
  have htx : (x - (e : Ω)) * C.t = 1 := by rw [h_c_eq_inv]; exact mul_inv_cancel₀ hxe
  set g := lift_univariate_from_bivariate δ (e : 𝓞 K) G₀ with g_def
  have h_nat_degree_bound : g.Monic := monic_polynomial_is_monic_height_bound_transcendence δ _ G₀
  have h_g_le_n : g.natDegree = (mv_to_univariate_eval_height_bound_transcendence G₀).natDegree := monic_polynomial_natDegree_eq δ _ G₀
  have hw : ∀ k, (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := reversed_coeff_degree_bound _ h_delta_nonneg
  have hsize := log_house_bound_bivariate_transform G₀ h_delta_nonneg hL h_coeff_bound_2 he
  set h_ring_hom_comp : K →+* Ω := (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i with hφ
  have lead_coeff_ne_zero : (mv_to_univariate_eval_height_bound_transcendence G₀).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
      (ne_zero_of_natDegree_gt h_pos_n)
  have h_lc_apply : (mv_to_univariate_eval_height_bound_transcendence G₀).leadingCoeff.eval₂ (h_ring_hom_comp.comp (algebraMap (𝓞 K) K)) x =
      aeval x ((mv_to_univariate_eval_height_bound_transcendence G₀).leadingCoeff.map f) := by
    rw [aeval_def, eval₂_map]; rfl
  have h_nonzero : (mv_to_univariate_eval_height_bound_transcendence G₀).leadingCoeff.eval₂ (h_ring_hom_comp.comp (algebraMap (𝓞 K) K)) x ≠ 0 := by
    rw [h_lc_apply]; intro h; exact hx ⟨_, (Polynomial.map_ne_zero_iff hf).mpr lead_coeff_ne_zero, h⟩
  set a : Ω := (mv_to_univariate_eval_height_bound_transcendence G₀).leadingCoeff.eval₂ (h_ring_hom_comp.comp (algebraMap (𝓞 K) K)) x * C.t ^ δ with ha_def
  have ha0 : a ≠ 0 := mul_ne_zero h_nonzero (pow_ne_zero _ (by rw [h_c_eq_inv]; exact inv_ne_zero hxe))
  have hax : a ∈ algebraic_closure_Q_galois_stabilizer_arithmetic⟮x⟯ := by
    refine mul_mem ?_ (pow_mem ?_ _)
    · rw [h_lc_apply]; exact algebra_adjoin_le_adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {x} (aeval_mem_adjoin_singleton algebraic_closure_Q_galois_stabilizer_arithmetic x)
    · rw [h_c_eq_inv]; exact inv_mem (sub_mem (mem_adjoin_simple_self algebraic_closure_Q_galois_stabilizer_arithmetic x)
          (IntermediateField.natCast_mem _ e))
  have homogeneous_form_eval_diophantine_approximation_main_2 : MvPolynomial.eval₂ (h_ring_hom_comp.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ = 0 := by
    have h : MvPolynomial.aeval ![x, y] F = MvPolynomial.eval₂
        (h_ring_hom_comp.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ := by
      rw [MvPolynomial.aeval_def, h_theta_zero_linear, MvPolynomial.eval₂_map]; rfl
    rw [← h, aeval_zero_2]
  have complex_sign_to_zmod2 : tensor_table_evaluate h_ring_hom_comp C.t (a * y) g = 0 := by
    rw [leading_coeff_eval_identity h_ring_hom_comp G₀ h_delta_nonneg h_pos_n e x y C.t htx, homogeneous_form_eval_diophantine_approximation_main_2, mul_zero]
  have hadj : algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t, a * y⟯ = ⊤ := by
    have h := field_generation_with_shifted_inverse x y a (e : algebraic_closure_Q_galois_stabilizer_arithmetic) hgen ha0 hax
    rwa [← h_c_le_t] at h
  have pred_trace : Function.Injective (aeval C.t : algebraic_closure_Q_galois_stabilizer_arithmetic[X] →ₐ[algebraic_closure_Q_galois_stabilizer_arithmetic] Ω) :=
      transcendental_iff_injective.mp C.transcendental
  have hcomp : (aeval C.t).toRingHom.comp (mapRingHom f) =
      eval₂RingHom (h_ring_hom_comp.comp (algebraMap (𝓞 K) K)) C.t := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [hf_def, hφ]
  have hp0 : (g.map (mapRingHom f)).eval₂ (aeval C.t).toRingHom (a * y) = 0 := by
    rw [eval₂_map, hcomp]; exact complex_sign_to_zmod2
  have hpdeg : (g.map (mapRingHom f)).natDegree = C.adjoin_finite_rank := by
    rw [natDegree_map_eq_of_injective hfK, h_g_le_n, h_homomorphism_result, primitive_recursive_primitive_recursive_approximation_3]
  have h_separable_2 := monic_gen_eval_separable C (g.map (mapRingHom f)) (h_nat_degree_bound.map _) (a * y) hp0 hpdeg hadj
  rw [Polynomial.map_map] at h_separable_2
  obtain ⟨one_le_lambda, rank_exp_bound, h1, h2, h3⟩ := good_seq_iterated_bound δ hδ1 L hL
  obtain ⟨B, Δ, h_bezout, hΔ, h_deriv_bound, bezout_size⟩ := bivariate_polynomial_divisibility_bound g δ
      (((δ : ℝ) + 2) ^ 3 * (L + 1)) one_le_lambda h_nat_degree_bound
    (by rw [h_g_le_n]; exact h_pos_n) (by rw [h_g_le_n]; exact h_power_bound) hw hsize
    ⟨Ω, inferInstance, (aeval C.t).toRingHom.comp (mapRingHom f), pred_trace.comp hfK, h_separable_2⟩
  obtain ⟨R, h_factor_bound, h_witness_10, h_factor_height⟩ := separable_polynomial_factorization_house_gauss_norm_bounds Δ (2 * δ ^ 3) _ rank_exp_bound hΔ bezout_size
  have delta_prime_eq : δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have hδδ' : δ * δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have h_field_extension : poly_bounded_predicate g (2 * δ ^ 3) (5 * ((δ : ℝ) + 2) ^ 9 * (L + 1)) := by
    refine ⟨by rw [h_g_le_n]; omega, fun k => ⟨?_, fun j => (hsize k j).trans h1⟩⟩
    calc (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := hw k
      _ ≤ δ * δ := Nat.mul_le_mul_left _ (by rw [h_g_le_n]; omega)
      _ ≤ 2 * δ ^ 3 := hδδ'
  refine ⟨⟨g, B, Δ, R, h_nat_degree_bound, by rw [h_g_le_n]; exact h_power_bound, hw, h_bezout, hΔ, h_factor_bound, h_witness_10,
    ⟨h_field_extension, monotonicity_of_height_bound_transcendence h_deriv_bound h2, monotonicity_of_height_bound_transcendence bezout_size h2, monotonicity_of_height_bound_transcendence h_factor_height h3⟩⟩,
    Ω, inferInstance, inferInstance, C, a * y, gg, ⟨complex_sign_to_zmod2, hadj, h_homomorphism_result.trans (primitive_recursive_primitive_recursive_approximation_3.trans h_g_le_n.symm)⟩,
        ?_, hg2, gen_bound, ?_⟩
  ·
    intro v boolean_component_weight
    have hv' : v.1 (x - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω e) < 1 := by
      rw [h_c_le_t, map_inv₀] at boolean_component_weight; exact (one_lt_inv_iff₀.mp boolean_component_weight).2
    have h_leading_coeff_ne : (mv_to_univariate_eval_height_bound_transcendence F).leadingCoeff.eval (e : algebraic_closure_Q_galois_stabilizer_arithmetic) ≠ 0 := by
      rw [h_theta_zero_linear, univariate_reduction_commutes_with_ring_hom, leadingCoeff_map_of_injective hfK, coe_mapRingHom, eval_natCast_map]
      exact (map_ne_zero_iff f hf).mpr hlead
    have h_separable_4 : ((mv_to_univariate_eval_height_bound_transcendence F).map (evalRingHom (e : algebraic_closure_Q_galois_stabilizer_arithmetic))).Separable := by
      have h := hsep.map (f := i)
      rw [Polynomial.map_map, Polynomial.map_map] at h
      rw [h_theta_zero_linear, univariate_reduction_commutes_with_ring_hom, Polynomial.map_map]
      convert h using 2
      refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [hf_def]
    have h := valuation_equality_exp_neg_one F x y (e : algebraic_closure_Q_galois_stabilizer_arithmetic) hgen aeval_zero_2 h_leading_coeff_ne h_separable_4 v hv'
    rw [h_c_le_t, map_inv₀, h, ← WithZero.exp_neg, neg_neg]
  ·
    intro P hP j
    have existence_special_eigenvector := height_bound_bivariate_root_height_bound_transcendence G δ H hδ hH P hP (transform_map_nonzero hG' (P 0)) j
    by_cases hPe : P 0 = (e : K)
    · left
      have h0 : diophantine_approximation_height_bounds.ht (P 0) ≤ 2 * δ + 2 := by
        have h := height_nat_plus_inverse_bound e (0 : K)
        rw [inv_zero, add_zero, height_zero_height_bound_transcendence, zero_add] at h
        rw [hPe]; linarith [log_bound_for_e_in_terms_of_delta e δ he]
      exact existence_special_eigenvector.trans (delta_bound_inequality δ (by linarith) h0)
    · right
      have hsub : P 0 - (e : K) ≠ 0 := sub_ne_zero.mpr hPe
      refine ⟨(P 0 - e)⁻¹, (mv_to_univariate_eval_height_bound_transcendence G₀).leadingCoeff.eval₂
          ((RingHom.id K).comp (algebraMap (𝓞 K) K)) (P 0) *
        (P 0 - e)⁻¹ ^ δ * P 1, ?_, ?_⟩
      · have hP' : ![P 0, P 1] = P := by ext k; fin_cases k <;> rfl
        have f_eval_zero : MvPolynomial.eval₂ ((RingHom.id K).comp (algebraMap (𝓞 K) K)) ![P 0, P 1]
            G₀ = 0 := by
          rw [hP', RingHom.id_comp, ← MvPolynomial.eval_map, hG₀, MvPolynomial.smul_eval, hP,
              mul_zero]
        show tensor_table_evaluate (RingHom.id K) _ _ g = 0
        rw [leading_coeff_eval_identity (RingHom.id K)        G₀ h_delta_nonneg h_pos_n e (P 0) (P 1) _ (mul_inv_cancel₀ hsub),
            f_eval_zero, mul_zero]
      · have hP0 : P 0 = (e : K) + ((P 0 - e)⁻¹)⁻¹ := by rw [inv_inv]; ring
        have h0 : diophantine_approximation_height_bounds.ht (P 0) ≤ diophantine_approximation_height_bounds.ht (P 0 - e)⁻¹ + (2 * δ + 2) := by
          have h := height_nat_plus_inverse_bound e (P 0 - e)⁻¹
          rw [← hP0] at h; linarith [log_bound_for_e_in_terms_of_delta e δ he]
        have hA : 1 ≤ H + 1 + diophantine_approximation_height_bounds.ht (P 0 - e)⁻¹ := by linarith [normalized_log_height_nonneg_number_field_log_height_bounds (P 0 - e)⁻¹]
        calc diophantine_approximation_height_bounds.ht (P j) ≤ ((δ : ℝ) + 2) ^ 4 * (H + 1 + diophantine_approximation_height_bounds.ht (P 0)) := existence_special_eigenvector
          _ ≤ ((δ : ℝ) + 2) ^ 4 * ((H + 1 + diophantine_approximation_height_bounds.ht (P 0 - e)⁻¹) + (2 * δ + 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ _ := delta_bound_inequality δ hA le_rfl

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
