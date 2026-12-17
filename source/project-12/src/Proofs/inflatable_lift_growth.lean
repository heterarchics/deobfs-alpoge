module
public import Proofs.teichmuller_lift_construction
public import Proofs.kappa_function_multiplicative

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.height_bound_assembly bounded_height_framework.V.graded_valuation_witt_vectors
  bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.kappa_filtration_witt
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame equation_index_type)

private theorem growth_function_lower_bound_b {G : ℕ → ℕ} (hG : valuation_structure_valuation_core_properties G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem lift_growth_bound_teichmuller_lift_construction_4 {G G' : ℕ → ℕ} (h : Lift G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  set b := g + n + t
  have hG := h.1
  have hb : n * t ≤ G b := by
    have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : n * t ≤ (b + 2) ^ 2 := by
      have : n ≤ b + 2 := by omega
      have : t ≤ b + 2 := by omega
      nlinarith
    exact h3.trans (h2.trans (hG.2 b))
  have h_sc_reaches : N ≤ G b := hN.trans (hG.1 (by omega))
  have hsq : G b * G b ≤ G^[2] b := by
    have h2 : (G b + 2) ^ 2 ≤ (G b + 2) ^ (G b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have : G b * G b ≤ (G b + 2) ^ 2 := by nlinarith
    simpa using this.trans (h2.trans (hG.2 (G b)))
  have is_match_at : G^[2] b ≤ G^[99] b :=
    Function.monotone_iterate_of_id_le (fun x => growth_function_lower_bound_b hG x) (by norm_num : 2 ≤ 99) b
  calc n * N * t = N * (n * t) := by ring
    _ ≤ G b * G b := Nat.mul_le_mul h_sc_reaches hb
    _ ≤ G' b := hsq.trans (is_match_at.trans (h.2 b))

theorem lift_preserves_derivative_membership_extension : iterate_growth_bound := by
  intro clear G G' hGG' witt_lift_plus_teichmuller γ Φ B _ _ _ s 𝓜 I g germ_weighted_count hcomp homogeneous_poly_eval_bound_galois_valuation_analytic_structure n t hn
  obtain ⟨N, three_n_le_gn, hN⟩ := witt_lift_plus_teichmuller γ Φ B s 𝓜 I g germ_weighted_count hcomp homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  refine ⟨n * N * t, lift_growth_bound_teichmuller_lift_construction_4 hGG' three_n_le_gn, fun p _ c hc κ l E k Q R hR hF J left_kernel_of_one_minus_eps => ?_⟩
  obtain ⟨ρ, hρ, h_ih_result_3⟩ := hN p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (t + 1) c hn hc
  have hG := coeff_power_eval_filtration_bound 𝓜 (κ := κ) hn (N : ℝ) ρ (fun f j hj J => (hρ f j hj).2 J) l E k R hR
  have hH : ∀ a, ((coeff_power_times_eval p 𝓜 κ n l E ρ R).coeff J).coeff a ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((N * t : ℕ) : ℝ) ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < weight_power_map p a →
        ((coeff_power_times_eval p 𝓜 κ n l E ρ R).coeff J).coeff a = 0) :=
    fun a => ⟨mem_closed_sublevel_iff.2 fun b hb => ((mem_closed_sublevel_iff.1 (hG J a).1) b hb).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps (Nat.cast_nonneg N)), (hG J a).2⟩
  obtain ⟨R', h_witt_eval, h_lift_2⟩ := exists_polynomial_witt_evaluation (𝓜 := 𝓜) (κ := κ) clear hn (N * t) k _ hH
  refine ⟨R', by rwa [← Nat.mul_assoc] at h_witt_eval, ?_⟩
  intro S _ _ T Θ v u c' h1 h2 h3
  have hc' : ∀ g, witt_vector_algebra_map_kappa_filtration_witt p S s n t (c' g) =
      WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (truncated_mv_polynomial_ring p S s n t)) (c g) := fun g => by
    ext j
    simp only [witt_vector_algebra_map_kappa_filtration_witt, c', WittVector.map_coeff]
    exact (IsScalarTower.algebraMap_apply (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S (truncated_mv_polynomial_ring p S s n t) _).symm
  have existence_special_eigenvector := ring_hom_preserves_condition 𝓜 (witt_vector_algebra_map_kappa_filtration_witt p S s n t) (c := c') ⟨h1, h2, h3⟩
  simp only [hc'] at existence_special_eigenvector
  have pullback_submodule_prop : ∀ J' : grid_index_type fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ dual_vector_sum_formula p 1 J' →
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (truncated_witt_vector p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
    rw [eval_quotient_eq_mk_map, map_monomial, map_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
  obtain ⟨tiling_type, v', h_witt_cond, hv'⟩ := h_ih_result_3 (truncated_mv_polynomial_ring p S s n t) (fun i => witt_vector_algebra_map_kappa_filtration_witt p S s n t (T i))
    (truncated_witt_vector p S s n t) (witt_vector_algebra_map_kappa_filtration_witt p S s n t Θ) (fun f => witt_vector_algebra_map_kappa_filtration_witt p S s n t (v f)) existence_special_eigenvector pullback_submodule_prop
  have group_convolution_form := hF (truncated_mv_polynomial_ring p S s n t)
    ((fun i => witt_vector_algebra_map_kappa_filtration_witt p S s n t (T i)) + truncated_witt_vector p S s n t) tiling_type v'
    (fun b => Units.map (witt_vector_algebra_map_kappa_filtration_witt p S s n t) (u b)) h_witt_cond.1 h_witt_cond.2.1 h_witt_cond.2.2
  have hv'' : ∀ f, equation_index_type n (v' f) (((fun f => witt_vector_algebra_map_kappa_filtration_witt p S s n t (v f)) *
      wit_def_one_plus_map_eval ρ (fun f => witt_vector_algebra_map_kappa_filtration_witt p S s n t (v f)) (truncated_witt_vector p S s n t)) f) := hv'
  have hg0 : (κ.defect_term 𝓜 l E v' (fun b => Units.map (witt_vector_algebra_map_kappa_filtration_witt p S s n t) (u b))).coeff 0 =
      algebraMap S _ ((κ.defect_term 𝓜 l E v u).coeff 0) *
        (κ.defect_term 𝓜 l E (wit_def_one_plus_map_eval ρ (fun f => witt_vector_algebra_map_kappa_filtration_witt p S s n t (v f))
          (truncated_witt_vector p S s n t)) 1).coeff 0 := by
    have e : (κ.defect_term 𝓜 l E v' (fun b => Units.map (witt_vector_algebra_map_kappa_filtration_witt p S s n t) (u b))).coeff 0 =
        (κ.defect_term 𝓜 l E ((fun f => witt_vector_algebra_map_kappa_filtration_witt p S s n t (v f)) *
          wit_def_one_plus_map_eval ρ (fun f => witt_vector_algebra_map_kappa_filtration_witt p S s n t (v f)) (truncated_witt_vector p S s n t))
          (fun b => Units.map (witt_vector_algebra_map_kappa_filtration_witt p S s n t) (u b))).coeff 0 := by
      rw [d_coeff_zero_formula, d_coeff_zero_formula, hv'' _ 0 hn, hv'' _ 0 hn]
    rw [e, kappa_truncated_multiplicative, d_map_commutes, WittVector.mul_coeff_zero, witt_vector_algebra_map_kappa_filtration_witt, WittVector.map_coeff]
  have h_fiber_product : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _
      (κ.sub_fin_succ 𝓜 v' (fun b => Units.map (witt_vector_algebra_map_kappa_filtration_witt p S s n t) (u b))) R =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun i => witt_vector_algebra_map_kappa_filtration_witt p S s n t (κ.sub_fin_succ 𝓜 v u i) *
        κ.sub_fin_succ 𝓜 (wit_def_one_plus_map_eval ρ (fun f => witt_vector_algebra_map_kappa_filtration_witt p S s n t (v f))
          (truncated_witt_vector p S s n t)) 1 i) R := by
    have h := ev_truncate_congruence (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : tower_data_probabilistic_independence_bounds Φ s => n)
      (fun i => truncate_congruence_kappa_filtration_witt 𝓜 κ n (fun b => Units.map (witt_vector_algebra_map_kappa_filtration_witt p S s n t) (u b))
        (fun g => variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 (hv'' g)) i)
    rw [h, kappa_multiplicative, show κ.sub_fin_succ 𝓜 (fun f => witt_vector_algebra_map_kappa_filtration_witt p S s n t (v f))
        (fun b => Units.map (witt_vector_algebra_map_kappa_filtration_witt p S s n t) (u b)) =
        fun i => witt_vector_algebra_map_kappa_filtration_witt p S s n t (κ.sub_fin_succ 𝓜 v u i) from funext (map_commutes_kappa_filtration_witt 𝓜 κ _ v u)]
    rfl
  have tower_trunc_eq : alg_hom_to_truncated_witt 𝓜 t κ v u (coeff_power_times_eval p 𝓜 κ n l E ρ R) =
      (κ.defect_term 𝓜 l E (wit_def_one_plus_map_eval ρ (fun f => witt_vector_algebra_map_kappa_filtration_witt p S s n t (v f))
          (truncated_witt_vector p S s n t)) 1).coeff 0 ^ p ^ (n - 1) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun i => witt_vector_algebra_map_kappa_filtration_witt p S s n t (κ.sub_fin_succ 𝓜 v u i) *
          κ.sub_fin_succ 𝓜 (wit_def_one_plus_map_eval ρ (fun f => witt_vector_algebra_map_kappa_filtration_witt p S s n t (v f))
            (truncated_witt_vector p S s n t)) 1 i) R := by
    have hw : (fun f => WittVector.map
        (alg_hom_to_truncated_witt (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n := n) 𝓜 t κ v u).toRingHom (witt_vector_lift_witt_vector_weighted_filtration p n ρ f)) =
        wit_def_one_plus_map_eval ρ (fun f => witt_vector_algebra_map_kappa_filtration_witt p S s n t (v f)) (truncated_witt_vector p S s n t) :=
      funext fun f => map_commutes_with_witt_def 𝓜 κ v u ρ f
    have h_first_component_6 : (fun b => Units.map
        (WittVector.map (p := p) (alg_hom_to_truncated_witt (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n := n) 𝓜 t κ v u).toRingHom :
          WittVector p (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) fun _ : tower_data_probabilistic_independence_bounds Φ s => n)
            fun _ : Fin s => n) →* WittVector p (truncated_mv_polynomial_ring p S s n t))
        ((1 : Bool → (WittVector p (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n)
          fun _ : tower_data_probabilistic_independence_bounds Φ s => n) fun _ : Fin s => n))ˣ) b)) = 1 := funext fun b => by simp
    have e1 : alg_hom_to_truncated_witt 𝓜 t κ v u ((κ.defect_term 𝓜 l E (witt_vector_lift_witt_vector_weighted_filtration p n ρ) 1).coeff 0) =
        (WittVector.map (alg_hom_to_truncated_witt (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n := n) 𝓜 t κ v u).toRingHom
          (κ.defect_term 𝓜 l E (witt_vector_lift_witt_vector_weighted_filtration p n ρ) 1)).coeff 0 :=
      (WittVector.map_coeff _ _ _).symm
    rw [coeff_power_times_eval, map_mul, map_pow, e1, ← d_map_commutes, hw, h_first_component_6, ev_map_commute]
    congr 1
    refine DFunLike.congr_fun
      (ev_truncate_congruence (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : tower_data_probabilistic_independence_bounds Φ s => n) fun i => ?_) R
    simp only [main_hypothesis_structure_valuation_geometric_conditions_2.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [wit_truncate_map_comm, ← map_commutes_kappa_filtration_witt 𝓜 κ
      (WittVector.map (alg_hom_to_truncated_witt (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n := n) 𝓜 t κ v u).toRingHom)
      (witt_vector_lift_witt_vector_weighted_filtration p n ρ) 1, hw, h_first_component_6]
  have hL : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ ((fun i => witt_vector_algebra_map_kappa_filtration_witt p S s n t (T i)) + truncated_witt_vector p S s n t) Q =
      Ideal.Quotient.mk _ (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (main_hypothesis_structure_valuation_geometric_conditions_2.map C T + teichm_ller_lift p _ S) Q) := by
    have e : (fun i => witt_vector_algebra_map_kappa_filtration_witt p S s n t (T i)) + truncated_witt_vector p S s n t =
        main_hypothesis_structure_valuation_geometric_conditions_2.map (Ideal.Quotient.mkₐ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (truncation_ideal_witt_vector_truncation_3 p S s n t) :
          (computable_with_exp_bound S fun _ : Fin s => n) →+* truncated_mv_polynomial_ring p S s n t) (main_hypothesis_structure_valuation_geometric_conditions_2.map C T + teichm_ller_lift p _ S) := by
      rw [main_hypothesis_structure_valuation_geometric_conditions_2.witt_map_add]
      congr 1
    rw [e, ← ev_map_commute, Ideal.Quotient.mkₐ_eq_mk]
  have length_le_diam : (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (main_hypothesis_structure_valuation_geometric_conditions_2.map C T + teichm_ller_lift p _ S) Q).coeff J =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (D p _ J Q) := by
    classical
    rw [truncated_binomial_matrix (main_hypothesis_structure_valuation_geometric_conditions_2.map C T) (teichm_ller_lift p _ S) Q (s := insert J (frobenius_composition p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Q).support)
      (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
    · rw [eval_of_map_C_eq_map, map_monomial, map_one, ev_map_C_commutes, coeff_C_mul, coeff_monomial, ite_eq_left rfl,
        mul_one]
    · intro I _ hI
      rw [eval_of_map_C_eq_map, map_monomial, map_one, ev_map_C_commutes, coeff_C_mul, coeff_monomial, ite_eq_right hI,
        mul_zero]
    · intro h
      exact absurd (Finset.mem_insert_self _ _) h
  have main_conjunction_third_group_holds : Ideal.Quotient.mk (truncation_ideal_witt_vector_truncation_3 p S s n t)
      (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (main_hypothesis_structure_valuation_geometric_conditions_2.map C T + teichm_ller_lift p _ S) Q) =
      Ideal.Quotient.mk _ (C ((κ.defect_term 𝓜 l E v u).coeff 0 ^ p ^ (n - 1)) *
        MvPolynomial.map (aeval_tower_composition_witt_vector_truncation_3 𝓜 n κ v u).toRingHom (coeff_power_times_eval p 𝓜 κ n l E ρ R)) := by
    rw [← hL, group_convolution_form, hg0, h_fiber_product, map_mul, quotient_mk_C_eq_algebra_map_kappa_filtration_witt, map_pow, mul_pow, mul_assoc]
    congr 1
    rw [← tower_trunc_eq]
    rfl
  have hcoeff : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (D p _ J Q) = (κ.defect_term 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
      aevalTower (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v) (fun x => (κ.sub_fin_succ 𝓜 v u x.1.1).coeff x.1.2)
        ((coeff_power_times_eval p 𝓜 κ n l E ρ R).coeff J) := by
    have := coeff_eq_below_truncation main_conjunction_third_group_holds left_kernel_of_one_minus_eps
    rw [length_le_diam, coeff_C_mul, coeff_map] at this
    exact this
  have hh := (germ_weighted_count (WittVector p S) c' T Θ v (ring_hom_preserves_vanishing _ hc) h1 h2 h3).2.1 κ.top
  have hinv : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
  have house_pow_le_pow_house : (v κ.top ^ (n * N * t)).coeff 0 = (v κ.top).coeff 0 ^ (n * N * t) := by
    simp only [← WittVector.constantCoeff_apply, map_pow]
  have hab : ((v κ.top).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
      ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
    rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow, hinv,
      one_pow]
  rw [hcoeff, h_lift_2 S v u, real_weighted_sum_add, WittVector.mul_coeff_zero, house_pow_le_pow_house]
  linear_combination (-((κ.defect_term 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
    aevalTower (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v) (fun x => (κ.sub_fin_succ 𝓜 v u x.1.1).coeff x.1.2)
      ((coeff_power_times_eval p 𝓜 κ n l E ρ R).coeff J))) * hab

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
