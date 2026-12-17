module
public import Proofs.sextic_lift_chain
public import Proofs.height_galois_invariance

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_log_height_conjectures

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem root_count_le_degree_algebraic_height_bounds_2 [DecidableEq F] {n : ℕ} {P : F[X]} (hP : P ≠ 0)
    {v : Fin n → F} (boolean_component_weight : Function.Injective v) :
    (Finset.univ.filter fun i ↦ P.eval (v i) = 0).card ≤ P.natDegree := by
  rw [← Finset.card_image_of_injective _ boolean_component_weight]
  refine card_le_degree_of_subset_roots fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_def.2 hx)
  exact (mem_roots hP).2 (Finset.mem_filter.1 hi).2

omit [NumberField F] in
private theorem exists_three_nonroots_low_degree {P : F[X]} (hP : P ≠ 0)
    (total_coeff_degree : P.natDegree ≤ 10) {v : Fin 20 → F} (boolean_component_weight : Function.Injective v) :
    ∃ e : Fin 3 ↪ Fin 20, ∀ k, P.eval (v (e k)) ≠ 0 := by
  classical
  have house_zero_eq_zero_house_function_and_theta_polynomials := root_count_le_degree_algebraic_height_bounds_2 hP boolean_component_weight
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 20))) fun i ↦ P.eval (v i) = 0
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have h_three_le_iterate : 3 ≤ (Finset.univ.filter fun i ↦ ¬P.eval (v i) = 0).card := by omega
  obtain ⟨t, height_one_spectrum_of_maximal, hcard⟩ := Finset.exists_subset_card_eq h_three_le_iterate
  refine ⟨(t.orderEmbOfFin hcard).toEmbedding, fun k ↦ ?_⟩
  exact (Finset.mem_filter.1 (height_one_spectrum_of_maximal (t.orderEmbOfFin_mem hcard k))).2

private theorem height_bound_from_root (bounded_integral_power_and_root : height_bound_from_minimal_polynomial) {P : F[X]} (hP : P ≠ 0)
    (total_coeff_degree : P.natDegree ≤ 10) {b : ℕ} (hb : poly_height_bounded_by b P) {w : F} (hw : P.eval w = 0) :
    ht w ≤ (2 * (10 + 1) * b + 1 : ℕ) := by
  have h := bounded_integral_power_and_root F F P 10 b w hP total_coeff_degree hb.2 (by rw [coe_aeval_eq_eval]; exact hw)
  exact_mod_cast h

omit [NumberField F] in
private theorem linear_poly_pair_resultant_coefficients {A B : F[X]} (hA : A.natDegree ≤ 1)
    (hB : B.natDegree ≤ 1) (z w : F) :
    bilinear_eval_form A B z w = bilinear_form_algebraic_height_bounds_2 (A.coeff 1) (A.coeff 0) (B.coeff 1) (B.coeff 0) z w := by
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hA, eq_X_add_C_of_natDegree_le_one hB]
  simp only [bilinear_eval_form, bilinear_form_algebraic_height_bounds_2, eval_add, eval_mul, eval_C, eval_X]
  ring

private theorem iterate_chain_bounds {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) :
    G^[2] g ≤ G^[5] g ∧ G^[4] g ≤ G^[5] g ∧ 2 * (10 + 1) * G^[3] g + 1 ≤ G^[5] g := by
  have h₃ : 1000 ≤ G^[3] g := h.up (h.thousand_le_double_iterate g) (by norm_num)
  have h₄ : 2 * (10 + 1) * G^[3] g ≤ G^[4] g := h.entropy_subadditive (by omega) le_rfl
  have h₁ : 1 ≤ G^[4] g := h.up (show 1 ≤ G^[3] g by omega) (by norm_num)
  exact ⟨h.lift_iterate_monotone (by norm_num) le_rfl, h.lift_iterate_monotone (by norm_num) le_rfl, h.c_plus_8_le_C h₄ h₁⟩

theorem lift_implies_bilinear_height_bound_algebraic_height_bounds_2_3 : lift_implies_bilinear_height_bound_algebraic_height_bounds_2_2 := by
  classical
  intro G G' hG bounded_integral_power_and_root hint h_separation_3 hquot log_height_division_bound h_product_bound g F _ _ τ T p hF hT hp hpT hpg
  have h_g_dominates : g ≤ G g := (hG.1.lower_tail_sup g).le
  have h_iso : G g ≤ G (G g) := (hG.1.lower_tail_sup _).le
  obtain ⟨hN₂, h_iterate_bound_23, term_pioyel⟩ := iterate_chain_bounds hG.1 g
  have tau_norm_pos : ∀ i, ht (τ (p i)) ≤ g := fun i ↦ by rw [height_galois_invariance_theorem F τ]; exact hpg i
  have h_coset_root : Function.Injective fun i ↦ τ (p i) := τ.injective.comp hp
  obtain ⟨A, B, hAB, normalized_cross_term, h_l1_norm_height, prod_in_weight_submodule, h_extra_bound_4, hL⟩ := hint g F p (fun i ↦ τ (p i)) hpg tau_norm_pos
  have hA : A ≠ 0 := by
    rintro rfl
    have hB := hAB.resolve_left (not_not.2 rfl)
    have h := root_count_le_degree_algebraic_height_bounds_2 hB h_coset_root
    rw [Finset.filter_true_of_mem fun i _ ↦ by simpa [bilinear_eval_form] using hL i,
      Finset.card_univ, Fintype.card_fin] at h
    omega
  obtain ⟨A', B', hAD, hBD, hunit⟩ := extract_gcd A B
  have h_sum_le_height : (gcd A B).Monic := by
    rw [← normalize_gcd]
    exact monic_normalize fun h ↦ hA ((gcd_eq_zero_iff A B).1 h).1
  have hcop : IsCoprime A' B' := (gcd_isUnit_iff_isRelPrime.1 hunit).isCoprime
  generalize gcd A B = D at hAD hBD h_sum_le_height
  subst hAD hBD
  obtain ⟨hD0, h_decode_nonzero⟩ := mul_ne_zero_iff.1 hA
  have h_deg_eq : D.natDegree + A'.natDegree ≤ 10 := by rw [← natDegree_mul hD0 h_decode_nonzero]; exact normalized_cross_term
  have h_param_power_bound : poly_height_bounded_by (G^[2] g) D := log_height_division_bound (G g) F _ D hA prod_in_weight_submodule h_sum_le_height (dvd_mul_right D A')
  have h_bounded_height_2 : poly_height_bounded_by (G^[3] g) A' := h_product_bound (G^[2] g) F D A' hD0 h_param_power_bound (prod_in_weight_submodule.mono h_iso)
  have h_poly_growth_bound : poly_height_bounded_by (G^[3] g) B' := h_product_bound (G^[2] g) F D B' hD0 h_param_power_bound (h_extra_bound_4.mono h_iso)
  have hfac : ∀ z w, bilinear_eval_form (D * A') (D * B') z w = D.eval w * bilinear_eval_form A' B' z w := by
    intro z w
    simp only [bilinear_eval_form, eval_mul]
    ring
  have hcast : ((G^[5] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hG.le le_rfl (by norm_num)
  have hoff : ∀ z ∈ T, bilinear_eval_form (D * A') (D * B') z (τ z) ≠ 0 → ht z ≤ G^[5] g := by
    intro z hz ps_eq_z
    refine (h_separation_3 (G g) F τ T p _ _ (hF.mono h_g_dominates) hT hp hpT
      (fun i ↦ (hpg i).trans (by exact_mod_cast h_g_dominates)) normalized_cross_term h_l1_norm_height prod_in_weight_submodule h_extra_bound_4 hL z hz ps_eq_z).trans ?_
    exact_mod_cast hN₂
  have h_growth_bound_19 : ∀ {P : F[X]} (z : F), P ≠ 0 → P.natDegree ≤ 10 → poly_height_bounded_by (G^[3] g) P →
      P.eval (τ z) = 0 → ht z ≤ G^[5] g := by
    intro P z hP total_coeff_degree hPb hz
    rw [← height_galois_invariance_theorem F τ z]
    exact (height_bound_from_root bounded_integral_power_and_root hP total_coeff_degree hPb hz).trans (by exact_mod_cast term_pioyel)
  have poly_growth_bound : poly_height_bounded_by (G^[3] g) D := h_param_power_bound.mono (hG.1.lower_tail_sup _).le
  by_cases total_coeff_degree : A'.natDegree ≤ 1 ∧ B'.natDegree ≤ 1
  · right
    refine ⟨A'.coeff 1, A'.coeff 0, B'.coeff 1, B'.coeff 0, ?_, ?_, fun z hz hc ↦ ?_⟩
    · by_contra h
      simp only [ne_eq, not_or, not_not] at h
      apply h_decode_nonzero
      rw [eq_X_add_C_of_natDegree_le_one total_coeff_degree.1, h.1, h.2.1]
      simp
    · obtain ⟨e, he⟩ := exists_three_nonroots_low_degree hD0 (by omega) h_coset_root
      refine ⟨e, fun k ↦ ?_⟩
      have h := hL (e k)
      rw [hfac, linear_poly_pair_resultant_coefficients total_coeff_degree.1 total_coeff_degree.2] at h
      exact (mul_eq_zero.1 h).resolve_left (he k)
    · refine le_trans ?_ hcast
      by_cases ps_eq_z : bilinear_eval_form (D * A') (D * B') z (τ z) = 0
      · rw [hfac, linear_poly_pair_resultant_coefficients total_coeff_degree.1 total_coeff_degree.2] at ps_eq_z
        exact h_growth_bound_19 z hD0 (by omega) poly_growth_bound ((mul_eq_zero.1 ps_eq_z).resolve_right hc)
      · exact hoff z hz ps_eq_z
  · left
    intro z hz
    refine le_trans ?_ hcast
    by_cases ps_eq_z : bilinear_eval_form (D * A') (D * B') z (τ z) = 0
    swap
    · exact hoff z hz ps_eq_z
    rw [hfac] at ps_eq_z
    by_cases hDz : D.eval (τ z) = 0
    · exact h_growth_bound_19 z hD0 (by omega) poly_growth_bound hDz
    by_cases h_det_eq : A'.eval (τ z) = 0
    · exact h_growth_bound_19 z h_decode_nonzero (by omega) h_bounded_height_2 h_det_eq
    have hL' := (mul_eq_zero.1 ps_eq_z).resolve_left hDz
    have hq := hquot (G^[3] g) F A' B' h_bounded_height_2 h_poly_growth_bound hcop (τ z) h_det_eq
    have h_witness_84 : B'.eval (τ z) / A'.eval (τ z) = -z := by
      rw [div_eq_iff h_det_eq]
      simp only [bilinear_eval_form] at hL'
      linear_combination hL'
    rw [h_witness_84, height_neg_eq_height_bound_algebraic_independence, height_galois_invariance_theorem F τ] at hq
    have h2 : 2 ≤ max A'.natDegree B'.natDegree :=
      (not_and_or.1 total_coeff_degree).elim (fun h ↦ le_max_of_le_left (by omega))
        fun h ↦ le_max_of_le_right (by omega)
    have h2' : (2 : ℝ) * ht z ≤ (max A'.natDegree B'.natDegree : ℕ) * ht z :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (height_elem_nonneg z)
    have h4 : ((G (G^[3] g) : ℕ) : ℝ) ≤ G^[5] g := by exact_mod_cast h_iterate_bound_23
    linarith

end valuation_height_bounds_4.algebraic_height_bounds
