import Proofs.matrix_height_bounds
import Proofs.stage_threshold_bounds

noncomputable section

namespace multivariate_polynomial_homogeneous.heights_valuations_kahler

open NumberField Polynomial Module entropy_decomposition_determinant bounded_height_framework bounded_height_framework.D entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

def degree_bound_formula_root_height_bounds_3_2 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (1 + 4 * (N * (a * (N - 1))) + 2 * (cr a N d * (N + 1)))

section

variable {F : Type} [Field F] [NumberField F]

private theorem homogeneous_support_card_bound_multivariate_polynomial_homogeneous {R : Type} [CommSemiring R]
    {P : MvPolynomial (Fin 2) R} {D : ℕ} (hP : P.IsHomogeneous D) : P.support.card ≤ D + 1 := by
  have total_coeff_degree : ∀ m ∈ P.support, m 0 + m 1 = D := fun m hm => by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      hP (MvPolynomial.mem_support_iff.1 hm)
  calc P.support.card ≤ (Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m 0) (fun m hm => ?_) fun m hm m' hm' h => ?_
        · simp only [Finset.coe_range, Set.mem_Iio]
          have := total_coeff_degree m hm
          omega
        · have h1 := total_coeff_degree m hm
          have h2 := total_coeff_degree m' hm'
          simp only at h
          ext i
          fin_cases i <;> simp <;> omega
    _ = D + 1 := Finset.card_range _

private theorem witte_vector_unit_nonvanishing {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (u : 𝓞 F) (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) :
    witt_constant_coeff_ring_hom (σ u) ≠ 0 := by
  intro h0
  obtain ⟨v, boolean_component_weight⟩ := x_dvd_algebra_norm u
  have h1 := congrArg (witt_constant_coeff_ring_hom.comp σ) boolean_component_weight
  simp only [RingHom.comp_apply, map_intCast, map_mul, h0, zero_mul] at h1
  exact hp ((CharP.intCast_eq_zero_iff (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p _).1 h1)

private theorem monic_preserved_under_ring_map {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : monic_homogeneous_coeff_structure a N G) (φ : R →+* S) :
    monic_homogeneous_coeff_structure a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  natDegree_eq := by rw [hG.monic.natDegree_map, hG.natDegree_eq]
  coeff_homogeneous i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.coeff_homogeneous i hi).map φ

private theorem coefficient_extraction_commutes_with_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (q : Fin 2) :
    pair_of_polynomials (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (pair_of_polynomials G m0
        q) := by
  fin_cases q
  · simp only [pair_of_polynomials, eval_rename_substitute_root_height_bound_homogenization, Fin.zero_eta, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    exact RingHom.ext fun u => (MvPolynomial.map_rename φ _ u).symm
  · simp [pair_of_polynomials]

private theorem house_bound_homogeneous_eval {P : MvPolynomial (Fin 2) (𝓞 F)} {D : ℕ} {B L : ℝ}
    (hP : P.IsHomogeneous D) (hB : ∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ B)
    (g : Fin 2 → 𝓞 F) (hg : ∀ i, Real.log (max 1 (house ((g i : 𝓞 F) : F))) ≤ L) :
    Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F))) ≤
      Real.log (D + 1) + B + D * L := by
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB 0)
  have l_pos : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans (hg 0)
  have log_height_bound : ∀ m ∈ P.support, house (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) ≤
      Real.exp B * Real.exp L ^ D := by
    intro m hm
    have total_coeff_degree : m 0 + m 1 = D := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
        hP (MvPolynomial.mem_support_iff.1 hm)
    have g_in_closure : ∀ i, house ((g i : 𝓞 F) : F) ≤ Real.exp L := fun i => log_max_one_le_exp_bound_multivariate_polynomial_homogeneous (hg i)
    have hcoe : (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) =
        ((P.coeff m : 𝓞 F) : F) * (((g 0 : 𝓞 F) : F) ^ m 0 * ((g 1 : 𝓞 F) : F) ^ m 1) := by
      simp [Fin.prod_univ_two]
    rw [hcoe, ← total_coeff_degree, pow_add]
    refine (house_mul_le _ _).trans (mul_le_mul (log_max_one_le_exp_bound_multivariate_polynomial_homogeneous (hB m))
      ((house_mul_le _ _).trans ?_) (house_nonneg _) (Real.exp_pos _).le)
    rw [house_pow, house_pow]
    exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (g_in_closure 0) _)
      (pow_le_pow_left₀ (house_nonneg _) (g_in_closure 1) _) (pow_nonneg (house_nonneg _) _) (by positivity)
  have hsum : house ((MvPolynomial.eval g P : 𝓞 F) : F) ≤
      (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    rw [MvPolynomial.eval_eq']
    refine (house_finset_sum_le_card_mul _ _ log_height_bound).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast homogeneous_support_card_bound_multivariate_polynomial_homogeneous hP)
      (by positivity)
  have hpos : (1 : ℝ) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) :=
    one_le_mul_of_one_le_of_one_le (by simp) (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp hB0) (one_le_pow₀ (Real.one_le_exp l_pos)))
  calc Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F)))
      ≤ Real.log ((D + 1) * (Real.exp B * Real.exp L ^ D)) :=
        Real.log_le_log (by positivity) (max_le hpos hsum)
    _ = Real.log (D + 1) + B + D * L := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_exp]
      ring

end

theorem main_witt_vector_diophantine_result :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (E₃ : ℤ) (Λ L : ℝ), 0 ≤ Λ
      → 0 ≤ L → E₃ ≠ 0 →
      monic_homogeneous_coeff_structure a N index_type_b_index_type_construction → (∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) :
          F))) ≤ Λ) →
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ L → Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
        L →
      m0 ≠ 0 → z 0 ≠ 0 →
      MvPolynomial.eval ![0, 1] (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction))) ≠ 0 →
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative
        (map_poly_to_base_field index_type_b_index_type_construction))) ≠ 0 →
      (∀ q, MvPolynomial.eval z (pair_of_polynomials index_type_b_index_type_construction m0 q) = 0) →
      ∃ E : ℤ, E ≠ 0 ∧ E₃ ∣ E ∧ bounded_height_framework.negation_vector E ≤ bounded_height_framework.negation_vector E₃ + (degree_bound_formula_root_height_bounds_3_2 degree_bound_formula_root_height_bound_homogenization_3) a N d * (1
          + Λ) + 2 *
        d * (a * N ^ 2 + 1) * L ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ¬ (p : ℤ) ∣ E →
          monic_homogeneous_coeff_structure a N (index_type_b_index_type_construction.map (MvPolynomial.map σ)) ∧
          MvPolynomial.eval ![0, 1] (project_x (map_poly_via_witt_vectors σ index_type_b_index_type_construction) (derivative (map_poly_via_witt_vectors σ index_type_b_index_type_construction))) ≠ 0 ∧
          MvPolynomial.eval ![witt_constant_coeff_ring_hom (σ (z 0)), witt_constant_coeff_ring_hom (σ (z 2))] (project_x (map_poly_via_witt_vectors σ index_type_b_index_type_construction)
              (derivative
            (map_poly_via_witt_vectors σ index_type_b_index_type_construction))) ≠ 0 ∧
          witt_constant_coeff_ring_hom (σ (z 0)) ≠ 0 ∧ witt_constant_coeff_ring_hom (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval
              (fun l => σ (z l)) (pair_of_polynomials (index_type_b_index_type_construction.map (MvPolynomial.map σ)) (σ m0) q) = 0
            := by
  intro a N d F _ _ hd index_type_b_index_type_construction m0 z E₃ Λ L hΛ hL lie_adj_intertwining h_ring_2 power_series_homogenized_eval preservation norm_nonneg_z hz2 hm0 hx0 height_zero_one_bound hxz hrel
  set D := N * (a * (N - 1)) with hD
  set R := bivariate_norm index_type_b_index_type_construction (derivative index_type_b_index_type_construction)
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have lift_zmod_deriv_eq_map : project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction)) =
      MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (norm_commutes_with_ring_map _ _ _ index_type_b_index_type_construction _ h_ring_2.monic).symm
  have hRh : R.IsHomogeneous D := .of_map hinj
    (lift_zmod_deriv_eq_map ▸ resultant_is_homogeneous_root_height_bound_homogenization (monic_condition_via_reduction h_ring_2))
  have hH : ∀ i m, Real.log (max 1 (house ((((derivative index_type_b_index_type_construction).coeff i).coeff m : 𝓞 F) : F))) ≤
      Λ + N := by
    intro i m
    rw [derivative_coeff_formula_root_height_bound_homogenization, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have epsilon_bound_v2 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      rw [show ((((i : 𝓞 F) + 1) * (index_type_b_index_type_construction.coeff (i + 1)).coeff m : 𝓞 F) : F) =
        (((i : 𝓞 F) + 1 : 𝓞 F) : F) * (((index_type_b_index_type_construction.coeff (i + 1)).coeff m : 𝓞 F) : F) by norm_cast]
      linarith [log_max_one_house_mul_le_add (((i : 𝓞            F) + 1 : 𝓞 F) : F)
        (((index_type_b_index_type_construction.coeff (i + 1)).coeff m : 𝓞 F) : F),
        log_house_bound_n_plus_one                             (F := F) i, power_series_homogenized_eval (i + 1) m]
    · have h0 : index_type_b_index_type_construction.coeff (i + 1) = 0 := coeff_eq_zero_of_natDegree_lt
        (by rw [h_ring_2.natDegree_eq]; omega)
      rw [h0, (by simp : (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff m = 0), mul_zero,
        log_max_one_house_of_zero_is_zero]
      positivity
  have h_deriv_total_deg : ∀ i, ((derivative index_type_b_index_type_construction).coeff i).totalDegree ≤ a * N := by
    intro i
    by_cases h0 : (derivative index_type_b_index_type_construction).coeff i = 0
    · simp [h0]
    · rw [(derivative_coeff_is_homogeneous_root_height_bound_homogenization h_ring_2 i).totalDegree h0]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤
      degree_bound_formula_root_height_bound_homogenization_3 a N d * (1 + (Λ + N)) :=
    house_bound_product_polys a N d F hd index_type_b_index_type_construction (derivative index_type_b_index_type_construction) (Λ + N) (by positivity) h_ring_2
      ((natDegree_derivative_le _).trans (by rw [h_ring_2.natDegree_eq]; omega)) h_deriv_total_deg
      (fun i m => (power_series_homogenized_eval i m).trans (by linarith)) hH
  set r1 := MvPolynomial.eval ![0, 1] R
  set r2 := MvPolynomial.eval ![z 0, z 2] R
  have h_intro_var_10 : ∀ g : Fin 2 → 𝓞 F, MvPolynomial.eval (algebraMap (𝓞 F) F ∘ g)
      (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction))) =
      algebraMap (𝓞 F) F (MvPolynomial.eval g R) := fun g => by rw [lift_zmod_deriv_eq_map, MvPolynomial.map_eval]
  have h_r1_ne_zero : r1 ≠ 0 := fun h => height_zero_one_bound <| by
    rw [show ![(0 : F), 1] = algebraMap (𝓞 F) F ∘ ![0, 1] by ext i; fin_cases i <;> simp, h_intro_var_10]
    exact (map_eq_zero_iff _ hinj).2 h
  have r2_ne_zero : r2 ≠ 0 := fun h => hxz <| by
    rw [show ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] = algebraMap (𝓞 F) F ∘ ![z 0, z 2] by
      ext i; fin_cases i <;> rfl, h_intro_var_10]
    exact (map_eq_zero_iff _ hinj).2 h
  set E := E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 *
    (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))) with hE
  refine ⟨E, ?_, dvd_mul_right _ _, ?_, ?_⟩
  · simp only [hE, mul_ne_zero_iff, Algebra.norm_ne_zero_iff]
    exact ⟨lie_adj_intertwining, hx0, hm0, h_r1_ne_zero, r2_ne_zero⟩
  ·
    have hnorm : ∀ u : 𝓞 F, bounded_height_framework.negation_vector (Algebra.norm ℤ u) ≤ d * Real.log (max 1 (house (u : F))) :=
      fun u => hd ▸ abs_norm_bounded_by_house_times_degree u
    have parametric_hypotheses_imply_cardinality_bound := house_bound_homogeneous_eval hRh hB ![0, 1] (L := 0) fun i => by
      fin_cases i <;> simp [house_zero_eq_zero_multivariate_polynomial_homogeneous, house_one_eq_one_multivariate_polynomial_homogeneous]
    have pair_four_eq_and := house_bound_homogeneous_eval hRh hB ![z 0, z 2] fun i => by fin_cases i <;> assumption
    have h_log_nonneg_12 : Real.log ((D : ℝ) + 1) ≤ D := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (D : ℝ) + 1 by positivity)]
    have h_obtain_mid : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        calc D ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hc0 : (0 : ℝ) ≤ degree_bound_formula_root_height_bound_homogenization_3 a N d := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hsplit : bounded_height_framework.negation_vector E ≤ bounded_height_framework.negation_vector E₃ + (bounded_height_framework.negation_vector (Algebra.norm ℤ (z 0)) + (bounded_height_framework.negation_vector (Algebra.norm
        ℤ m0) +
        (bounded_height_framework.negation_vector (Algebra.norm ℤ r1) + bounded_height_framework.negation_vector (Algebra.norm ℤ r2)))) := by
      linarith [abs_val_submultiplicative E₃ (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 *
        (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))), abs_val_submultiplicative (Algebra.norm ℤ (z 0))
        (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)),
        abs_val_submultiplicative (Algebra.norm ℤ m0) (Algebra.norm ℤ r1 * Algebra.norm ℤ r2),
        abs_val_submultiplicative (Algebra.norm ℤ r1) (Algebra.norm ℤ r2)]
    have h_applied_3 : ((degree_bound_formula_root_height_bounds_3_2 degree_bound_formula_root_height_bound_homogenization_3 a N d : ℕ) : ℝ) =
        d * (1 + 4 * D + 2 * (degree_bound_formula_root_height_bound_homogenization_3 a N d * (N + 1))) := by
      simp only [degree_bound_formula_root_height_bounds_3_2, hD]
      push_cast
      ring
    rw [h_applied_3]
    have g1 := mul_le_mul_of_nonneg_left norm_nonneg_z moller_character_formula
    have g2 := mul_le_mul_of_nonneg_left preservation moller_character_formula
    have eta2_over_eta3_cubed := mul_le_mul_of_nonneg_left parametric_hypotheses_imply_cardinality_bound moller_character_formula
    have analytic_zeta_polynomial_dependence_result := mul_le_mul_of_nonneg_left pair_four_eq_and moller_character_formula
    have s1 : (d : ℝ) * (D * L) ≤ d * (a * N ^ 2 * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_obtain_mid hL) moller_character_formula
    have s2 : (d : ℝ) * (degree_bound_formula_root_height_bound_homogenization_3 a N d * (1 + (Λ + N))) ≤
        d * (degree_bound_formula_root_height_bound_homogenization_3 a N d * ((N + 1) * (1 + Λ))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc0) moller_character_formula
      nlinarith
    have t1 : 0 ≤ (d : ℝ) * D * Λ := by positivity
    have t2 : (d : ℝ) * Real.log (D + 1) ≤ d * D := mul_le_mul_of_nonneg_left h_log_nonneg_12 moller_character_formula
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : 0 ≤ (d : ℝ) * L := by positivity
    have symplectic_action_implies_matrix_en : 0 ≤ (d : ℝ) * (a * N ^ 2 * L) := by positivity
    have height_decrease_and_nor_bound_conclusion : 0 ≤ (d : ℝ) * D := by positivity
    linarith [hnorm (z 0), hnorm m0, hnorm r1, hnorm r2]
  · intro p _ σ h_mul_ne_zero
    have hnd : ∀ u : 𝓞 F, Algebra.norm ℤ u ∣ E → witt_constant_coeff_ring_hom (σ u) ≠ 0 :=
      fun u hu => witte_vector_unit_nonvanishing σ u fun h => h_mul_ne_zero (h.trans hu)
    have h_main_bound_2 : ∀ g : Fin 2 → 𝓞 F, MvPolynomial.eval (witt_constant_coeff_ring_hom.comp σ ∘ g)
        (project_x (map_poly_via_witt_vectors σ index_type_b_index_type_construction) (derivative (map_poly_via_witt_vectors σ index_type_b_index_type_construction))) =
        witt_constant_coeff_ring_hom.comp σ (MvPolynomial.eval g R) := by
      intro g
      rw [witt_vector_map_composition_root_height_bound_homogenization, Polynomial.derivative_map]
      change MvPolynomial.eval _ (bivariate_norm _ _) = _
      rw [← norm_commutes_with_ring_map _ _ _ index_type_b_index_type_construction _ h_ring_2.monic, MvPolynomial.map_eval]
    have h_nonvanishing_div : Algebra.norm ℤ r1 ∣ E := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _) _
    have h_dvd_card : Algebra.norm ℤ r2 ∣ E := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _) _
    refine ⟨monic_preserved_under_ring_map h_ring_2 σ, ?_, ?_, hnd _ (dvd_mul_of_dvd_right (dvd_mul_right _ _) _),
      hnd _ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _), fun q => ?_⟩
    · rw [show ![(0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), 1] = witt_constant_coeff_ring_hom.comp σ ∘ ![0, 1]
        by ext i; fin_cases i <;> simp, h_main_bound_2]
      exact hnd r1 h_nonvanishing_div
    · rw [show ![witt_constant_coeff_ring_hom (σ (z 0)), witt_constant_coeff_ring_hom (σ (z 2))] = witt_constant_coeff_ring_hom.comp σ ∘ ![z 0, z
        2] by
        ext i; fin_cases i <;> rfl, h_main_bound_2]
      exact hnd r2 h_dvd_card
    · have h := MvPolynomial.map_eval σ z (pair_of_polynomials index_type_b_index_type_construction m0 q)
      rw [hrel q, map_zero] at h
      rw [coefficient_extraction_commutes_with_map]
      exact h.symm

end multivariate_polynomial_homogeneous.heights_valuations_kahler
