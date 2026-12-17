import Mathlib
import Proofs.mobius_height_dynamics
import Proofs.height_algebra_map

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.M
open NumberField Height Module Filter Topology

section Lift
variable {K L : Type} [Field K] [Field L]

theorem eval₂_comp (s : K →+* L) (F : MvPolynomial (Fin 2) K) (w : Fin 2 → K) :
    MvPolynomial.eval₂ s (fun i => s (w i)) F = s (MvPolynomial.eval w F) := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]
  rfl

theorem eval_commutes_with_ring_hom_map_diophantine_approximation_main_2 (s : K →+* L) (F : MvPolynomial (Fin 2) K) (w : Fin 2 → K) :
    MvPolynomial.eval (fun i => s (w i)) (F.map s) = s (MvPolynomial.eval w F) := by
  rw [MvPolynomial.eval_map, eval₂_comp]

theorem scales_under_ring_hom {de : ℕ} (s : K →+* L) (f : coprime_homogeneous_pair K de) (g : coprime_homogeneous_pair L de) (c : L)
    (hF : g.F = MvPolynomial.C c * f.F.map s) (hG : g.G = MvPolynomial.C c * f.G.map s)
    (w : Fin 2 → K) : g.base_tag_true (fun i => s (w i)) = c • fun i => s (f.base_tag_true w i) := by
  funext i
  fin_cases i <;> simp [coprime_homogeneous_pair.base_tag_true, hF, hG, eval₂_comp]

theorem iterate_scales_by_nonzero (omega1_relation : height_comparison_framework.compatible_valuation_family_structure.galois_analytic_division_framework) {de : ℕ} (s : K →+* L) (f : coprime_homogeneous_pair K de)
    (g : coprime_homogeneous_pair L de) (hl : height_comparison_framework.compatible_valuation_family_structure.kohnen_structure s f g) (v : Fin 2 → K) :
    ∀ n : ℕ, ∃ c : L, c ≠ 0 ∧ g.base_tag_true^[n] (fun i => s (v i)) = c • fun i => s (f.base_tag_true^[n] v i)
  | 0 => ⟨1, one_ne_zero, by simp⟩
  | n + 1 => by
    obtain ⟨c, hc, h⟩ := iterate_scales_by_nonzero omega1_relation s f g hl v n
    obtain ⟨a, ha, hF, hG⟩ := hl
    have hom := (omega1_relation L de g).2.2.2.2.2.2.2.2
    refine ⟨c ^ de * a, mul_ne_zero (pow_ne_zero _ hc) ha, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, hom,
      scales_under_ring_hom s f g a hF hG, smul_smul]

theorem commutes_with_map_diophantine_approximation_main_2 (s : K →+* L) (M : Matrix (Fin 2) (Fin 2) K) (j : Fin 2) :
    matrix_row_to_linear_form (M.map s) j = (matrix_row_to_linear_form M j).map s := by
  simp [matrix_row_to_linear_form, Matrix.map_apply]

theorem bind1_commutes_with_map_diophantine_approximation_main_2 (s : K →+* L) (M : Matrix (Fin 2) (Fin 2) K) (a : L)
    (F : MvPolynomial (Fin 2) K) :
    MvPolynomial.bind₁ (matrix_row_to_linear_form (M.map s)) (MvPolynomial.C a * F.map s) =
      MvPolynomial.C a * (MvPolynomial.bind₁ (matrix_row_to_linear_form M) F).map s := by
  have hA : matrix_row_to_linear_form (M.map s) = fun j => (matrix_row_to_linear_form M j).map s := funext (commutes_with_map_diophantine_approximation_main_2 s M)
  rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.map_bind₁, hA]

theorem commutes_with_gl_map (s : K →+* L) (u : GL (Fin 2) K) (a : L) (F G : MvPolynomial (Fin 2) K)
    (i : Fin 2) :
    linear_substitution_of_pair (Matrix.GeneralLinearGroup.map s u) (MvPolynomial.C a * F.map s)
        (MvPolynomial.C a * G.map s) i =
      MvPolynomial.C a * (linear_substitution_of_pair u F G i).map s := by
  have hinv : (((Matrix.GeneralLinearGroup.map s u)⁻¹ : GL (Fin 2) L) :
      Matrix (Fin 2) (Fin 2) L) = ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).map s := by
    rw [← map_inv]
    rfl
  simp only [linear_substitution_of_pair, hinv]
  rw [bind1_commutes_with_map_diophantine_approximation_main_2, bind1_commutes_with_map_diophantine_approximation_main_2]
  simp only [map_add, map_mul, MvPolynomial.map_C, Matrix.GeneralLinearGroup.map_apply]
  ring

section NF
variable [NumberField K] [NumberField L]

theorem scales_by_field_degree_ratio_diophantine_approximation_main_2_2 (s : K →+* L) (de : ℕ) (a : L) (ha : a ≠ 0)
    (P : Fin 2 → MvPolynomial (Fin 2) K) (Q : Fin 2 → MvPolynomial (Fin 2) L)
    (hQ : ∀ i, Q i = MvPolynomial.C a * (P i).map s) :
    (finrank ℚ K : ℝ) * log_height_of_coefficients de Q = finrank ℚ L * log_height_of_coefficients de P := by
  have hc : coefficient_matrix_height_comparison_framework de Q = a • fun p => s (coefficient_matrix_height_comparison_framework de P p) := by
    funext p
    simp [coefficient_matrix_height_comparison_framework, hQ, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  simp only [log_height_of_coefficients]
  rw [hc, logHeight_smul_eq_logHeight _ ha]
  exact make_polynomial_system_proof K L _ s _

theorem scales_by_field_degree_ratio_diophantine_approximation_main_2_3 {de : ℕ} (s : K →+* L) (f : coprime_homogeneous_pair K de) (g : coprime_homogeneous_pair L de) (a : L) (ha : a ≠ 0)
    (hF : g.F = MvPolynomial.C a * f.F.map s) (hG : g.G = MvPolynomial.C a * f.G.map s) :
    (finrank ℚ K : ℝ) * height_comparison_framework.compatible_valuation_family_structure.S_bound g = finrank ℚ L * height_comparison_framework.compatible_valuation_family_structure.S_bound f := by
  have h := scales_by_field_degree_ratio_diophantine_approximation_main_2_2 s de a ha ![f.F, f.G] ![g.F, g.G] (by
    intro i
    fin_cases i <;> simp [hF, hG])
  simp only [height_comparison_framework.compatible_valuation_family_structure.S_bound]
  rw [mul_add, mul_add, h]
  ring

theorem size_inequality_under_scalar_map {de : ℕ} (s : K →+* L) (f : coprime_homogeneous_pair K de) (g : coprime_homogeneous_pair L de) (a : L) (ha : a ≠ 0)
    (hF : g.F = MvPolynomial.C a * f.F.map s) (hG : g.G = MvPolynomial.C a * f.G.map s) :
    (finrank ℚ K : ℝ) * size g ≤ finrank ℚ L * size f := by
  have kaehler_d : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have lie_algebra_map_abbrev : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hu : ∀ u : GL (Fin 2) K, (finrank ℚ K : ℝ) *
      log_height_of_coefficients de (linear_substitution_of_pair (Matrix.GeneralLinearGroup.map s u) g.F g.G) =
        finrank ℚ L * log_height_of_coefficients de (linear_substitution_of_pair u f.F f.G) := by
    intro u
    refine scales_by_field_degree_ratio_diophantine_approximation_main_2_2 s de a ha _ _ fun i => ?_
    rw [hF, hG, commutes_with_gl_map]
  have hbdd : BddBelow (Set.range fun u : GL (Fin 2) L => log_height_of_coefficients de (linear_substitution_of_pair u g.F g.G)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact logHeight_nonneg _
  have hinf : (finrank ℚ K : ℝ) * (⨅ u : GL (Fin 2) L, log_height_of_coefficients de (linear_substitution_of_pair u g.F g.G)) /
      finrank ℚ L ≤ ⨅ u : GL (Fin 2) K, log_height_of_coefficients de (linear_substitution_of_pair u f.F f.G) := by
    refine le_ciInf fun u => ?_
    rw [div_le_iff₀ lie_algebra_map_abbrev]
    calc (finrank ℚ K : ℝ) * (⨅ u : GL (Fin 2) L, log_height_of_coefficients de (linear_substitution_of_pair u g.F g.G))
        ≤ finrank ℚ K * log_height_of_coefficients de (linear_substitution_of_pair (Matrix.GeneralLinearGroup.map s u) g.F g.G) :=
          mul_le_mul_of_nonneg_left (ciInf_le hbdd _) kaehler_d.le
      _ = finrank ℚ L * log_height_of_coefficients de (linear_substitution_of_pair u f.F f.G) := hu u
      _ = log_height_of_coefficients de (linear_substitution_of_pair u f.F f.G) * finrank ℚ L := mul_comm _ _
  rw [div_le_iff₀ lie_algebra_map_abbrev] at hinf
  simp only [size]
  rw [mul_add, mul_add]
  nlinarith [hinf]

theorem scales_by_field_degree_ratio_diophantine_approximation_main_2_4 (omega1_relation : height_comparison_framework.compatible_valuation_family_structure.galois_analytic_division_framework) (hM3 : height_comparison_framework.compatible_valuation_family_structure.limit_height_properties) {de : ℕ} (hde : 2 ≤ de) (s : K →+* L)
    (f : coprime_homogeneous_pair K de) (g : coprime_homogeneous_pair L de) (hl : height_comparison_framework.compatible_valuation_family_structure.kohnen_structure s f g) (v : Fin 2 → K)
    (cons_le_sum_pairs : v ≠ 0) :
    (finrank ℚ K : ℝ) * height_comparison_framework.compatible_valuation_family_structure.fatou_component g (fun i => s (v i)) = finrank ℚ L * height_comparison_framework.compatible_valuation_family_structure.fatou_component f v := by
  obtain ⟨C, -, hC⟩ := hM3 de hde
  have integrality_under_hasse_derivative_property : (fun i => s (v i)) ≠ 0 := by
    intro h
    apply cons_le_sum_pairs
    funext i
    have hi := congrFun h i
    simp only [Pi.zero_apply] at hi
    exact s.injective (by rw [hi]; simp)
  have h_convex_comb_3 := ((hC L g _ integrality_under_hasse_derivative_property).1).const_mul (finrank ℚ K : ℝ)
  have gamma_def := ((hC K f v cons_le_sum_pairs).1).const_mul (finrank ℚ L : ℝ)
  have hseq : (fun n : ℕ => (finrank ℚ K : ℝ) *
      (logHeight (g.base_tag_true^[n] (fun i => s (v i))) / (de : ℝ) ^ n)) =
      fun n : ℕ => (finrank ℚ L : ℝ) * (logHeight (f.base_tag_true^[n] v) / (de : ℝ) ^ n) := by
    funext n
    obtain ⟨c, hc, h⟩ := iterate_scales_by_nonzero omega1_relation s f g hl v n
    rw [h, logHeight_smul_eq_logHeight _ hc, mul_div_assoc', mul_div_assoc',
      make_polynomial_system_proof K L (Fin 2) s _]
  rw [hseq] at h_convex_comb_3
  exact tendsto_nhds_unique h_convex_comb_3 gamma_def

end NF

end Lift

theorem main_result_under_hypotheses_diophantine_approximation_main_2 (omega1_relation : height_comparison_framework.compatible_valuation_family_structure.galois_analytic_division_framework) (h_good_points : height_comparison_framework.compatible_valuation_family_structure.exp_half_product) (hM3 : height_comparison_framework.compatible_valuation_family_structure.limit_height_properties) : height_comparison_framework.compatible_valuation_family_structure.base_change_height_measure_relations := by
  intro de hde K L _ _ _ _ s f g hl
  obtain ⟨a, ha, hF, hG⟩ := hl
  exact ⟨scales_by_field_degree_ratio_diophantine_approximation_main_2_3 s f g a ha hF hG, size_inequality_under_scalar_map s f g a ha hF hG, fun v cons_le_sum_pairs =>
    ⟨scales_by_field_degree_ratio_diophantine_approximation_main_2_4 omega1_relation hM3 hde s f g ⟨a, ha, hF, hG⟩ v cons_le_sum_pairs, iterate_scales_by_nonzero omega1_relation s f g ⟨a, ha, hF, hG⟩ v⟩⟩

end height_comparison_framework.M
