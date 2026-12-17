import Proofs.scaled_poly_house_bound
import Proofs.infinite_place_shift_bound

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Polynomial bounded_height_framework.D bounded_height_framework.D.matrix_proportionality bounded_height_framework.D.approximation_condition_weighted_triple_approximation

variable {F : Type} [Field F] [NumberField F]

theorem coefficient_bound_via_lift {a N : ℕ} {G : (analytic_growth_bounds F)[X]} {α β : F} {lam : analytic_growth_bounds F} (hD : atlas_data_structure a N G α β lam)
    {m : 𝓞 F} (hm0 : m ≠ 0) {B ℓ : ℝ} (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ) (h_abs_m_bound : bounded_height_framework.height_bound_monomial_system.log_house m ≤ B)
    (h_g_exists : ∀ i e, ∃ y : 𝓞 F, (y : F) = m * (G.coeff i).coeff e ∧ bounded_height_framework.height_bound_monomial_system.log_house y ≤ B)
    (bounded_log_height : ∀ e, ∃ y : 𝓞 F, (y : F) = m * lam.coeff e ∧ bounded_height_framework.height_bound_monomial_system.log_house y ≤ B)
    (alpha_y_coord_eq : ∃ y : 𝓞 F, (y : F) = m * α ∧ bounded_height_framework.height_bound_monomial_system.log_house y ≤ B)
    (h_beta_y_coord_eq : ∃ y : 𝓞 F, (y : F) = m * β ∧ bounded_height_framework.height_bound_monomial_system.log_house y ≤ B)
    (j : ℕ) (hj : Real.log (1 + j) ≤ ℓ) :
    ∃ (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_aux_3 : MvPolynomial (Fin 2) (𝓞 F)),
      lift_to_field index_type_b_index_type_construction = G.map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F) : analytic_growth_bounds F →+* analytic_growth_bounds F) ∧
      monic_homogeneous_degree_structure a N index_type_b_index_type_construction ∧ atlas_data_structure a N (lift_to_field index_type_b_index_type_construction) (α₁ : F) (β₁ : F) (h_aux_3.map (algebraMap (𝓞 F) F)) ∧
      (∀ i e, bounded_height_framework.height_bound_monomial_system.log_house ((index_type_b_index_type_construction.coeff i).coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ)) ∧
      (∀ i e, bounded_height_framework.height_bound_monomial_system.log_house (((derivative index_type_b_index_type_construction).coeff i).coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ) + N) ∧
      bounded_height_framework.height_bound_monomial_system.log_house α₁ ≤ (a + 1) * (N + 1) * (1 + B + ℓ) ∧ bounded_height_framework.height_bound_monomial_system.log_house β₁ ≤ (a + 1) * (N + 1) * (1 + B + ℓ) ∧
      ∀ e, bounded_height_framework.height_bound_monomial_system.log_house (h_aux_3.coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ) := by
  classical
  set R := (algebraMap (𝓞 F) F).range with r_def
  set M : ℝ := (a + 1) * (N + 1) * (1 + B + ℓ) with matrix_def_proof
  have ha := hD.a1
  have hN := hD.N2
  have isderm_implies_homogeneity : (m : F) ≠ 0 := by exact_mod_cast hm0
  have log_house_bound_17 : Real.log (max 1 (house (m : F))) ≤ B := h_abs_m_bound
  have has_deriv_g : ∀ i e, Real.log (max 1 (house ((m : F) * (G.coeff i).coeff e))) ≤ B := fun i e => by
    obtain ⟨y, hy, hl⟩ := h_g_exists i e
    rw [← hy]
    exact hl
  have h_log_house_bound_23 : ∀ e, Real.log (max 1 (house ((m : F) * lam.coeff e))) ≤ B := fun e => by
    obtain ⟨y, hy, hl⟩ := bounded_log_height e
    rw [← hy]
    exact hl
  have h_integrable_on_2 : ∀ i e, (m : F) * (G.coeff i).coeff e ∈ R := fun i e => by
    obtain ⟨y, hy, -⟩ := h_g_exists i e
    exact ⟨y, hy⟩
  have coeff_in_ring : ∀ e, (m : F) * lam.coeff e ∈ R := fun e => by
    obtain ⟨y, hy, -⟩ := bounded_log_height e
    exact ⟨y, hy⟩
  obtain ⟨h_witness_1, h_integral_3, h_log_height_bound_5⟩ := alpha_y_coord_eq
  obtain ⟨h_e_exists_2, hy_applied, h_bound_20⟩ := h_beta_y_coord_eq
  have hR1 : (1 : ℝ) ≤ (a + 1) * (N + 1) := by nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a),
    (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have b_mul_m_eq_one : 1 + B + ℓ ≤ M := by rw [matrix_def_proof]; nlinarith
  have omega1_relation : 0 ≤ M := by linarith
  have hcz : ∀ e, (0 : analytic_growth_bounds F).coeff e = 0 := fun e => by simp
  have h_cz : ∀ e, (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff e = 0 := fun e => by simp
  have g_le_n : G.coeff N = 1 := by
    have := hD.form.monic.coeff_natDegree
    rwa [hD.form.deg] at this
  have h_log_height_7 : ∀ i, (G.map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F) : analytic_growth_bounds F →+* analytic_growth_bounds F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    intro i
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | hi | hi
    · have h := scaled_poly_in_integral_range (G.coeff i) m j 0 (fun e _ => h_integrable_on_2 i e) (fun e he => by
        have hw := hD.form.hom i hi.le (MvPolynomial.mem_support_iff.1 he)
        rw [finsupp_weight_fin_two] at hw
        have hk : 1 ≤ e 0 + e 1 := by
          rw [hw]
          exact Nat.mul_pos (by omega) (by omega)
        omega)
      rwa [pow_zero, map_one, one_mul] at h
    · rw [hi, g_le_n, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero]
      exact Subring.zero_mem _
  obtain ⟨index_type_b_index_type_construction, coeff_zero_ne⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (h_log_height_7 i))
  have h_lift_to_field : lift_to_field index_type_b_index_type_construction = G.map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F) : analytic_growth_bounds F →+* analytic_growth_bounds F) := coeff_zero_ne
  obtain ⟨h_aux_3, h_log_pow_bound⟩ := RingHom.mem_range.1
    (scaled_poly_in_integral_range lam m j 2 (fun e _ => coeff_in_ring e) (fun e _ => by omega))
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem ⟨h_witness_1, h_integral_3⟩ (R.mul_mem (natCast_mem R j) ⟨h_e_exists_2, hy_applied⟩))
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have matrix_step_data : atlas_data_structure a N (lift_to_field index_type_b_index_type_construction) (α₁ : F) (h_e_exists_2 : F) (h_aux_3.map (algebraMap (𝓞 F) F)) := by
    rw [h_lift_to_field, h_log_pow_bound, hα₁', hy_applied]
    exact preserved_under_map_linear_substitution_homogeneous_polynomials hD isderm_implies_homogeneity (j : F)
  have h_ring : monic_homogeneous_degree_structure a N index_type_b_index_type_construction := preserved_under_injective_map_linear_substitution_homogeneous_polynomials RingOfIntegers.coe_injective (monic_homogeneous_degree_condition.implies_linear_substitution_homogeneous_polynomials matrix_step_data.form)
  have h_coeff_eq_2 : ∀ i e, (((index_type_b_index_type_construction.coeff i).coeff e : 𝓞 F) : F) =
      ((G.map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F) : analytic_growth_bounds F →+* analytic_growth_bounds F)).coeff i).coeff e := by
    intro i e
    rw [← h_lift_to_field, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have approx_comap_prop : ∀ i e, bounded_height_framework.height_bound_monomial_system.log_house ((index_type_b_index_type_construction.coeff i).coeff e) ≤ M := by
    intro i e
    unfold bounded_height_framework.height_bound_monomial_system.log_house
    rw [h_coeff_eq_2, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have hn1 : 1 ≤ a * (N - i) + 0 := by
        have h1 : 1 ≤ N - i := by omega
        have h2 := Nat.mul_le_mul ha h1
        omega
      have h := log_house_bound_homogeneous (hD.form.hom i hi.le) (m : F) j 0 hn1 hB hℓ log_house_bound_17
        (has_deriv_g i) hj e
      rw [pow_zero, map_one, one_mul] at h
      refine h.trans ?_
      have hn : ((a * (N - i) : ℕ) : ℝ) ≤ (a + 1) * (N + 1) := by
        have : a * (N - i) ≤ (a + 1) * (N + 1) :=
          Nat.mul_le_mul (Nat.le_succ a) ((Nat.sub_le N i).trans (Nat.le_succ N))
        exact_mod_cast this
      have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ ((a * (N - i) : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at hn quadratic_form_real_part_nonnegativity ⊢
      rw [matrix_def_proof]
      nlinarith
    · have hle : house (((linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F)) (G.coeff i)).coeff e) ≤ 1 := by
        rcases hi.lt_or_eq with hi | hi
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero, hcz,
            house_zero_height_and_house_sum_bounds]
          exact zero_le_one
        · rw [← hi, g_le_n, map_one, MvPolynomial.coeff_one]
          split_ifs
          · rw [house_one_height_and_house_sum_bounds]
          · rw [house_zero_height_and_house_sum_bounds]
            exact zero_le_one
      rw [log_house_le_one hle]
      exact omega1_relation
  have h_log_house_bound_12 : ∀ e, bounded_height_framework.height_bound_monomial_system.log_house (h_aux_3.coeff e) ≤ M := by
    intro e
    unfold bounded_height_framework.height_bound_monomial_system.log_house
    have hce : ((h_aux_3.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F) lam).coeff e := by
      rw [← h_log_pow_bound, MvPolynomial.coeff_map]
    rw [hce]
    have h := log_house_bound_homogeneous hD.is_homogeneous_2 (m : F) j 2 (by omega) hB hℓ log_house_bound_17 h_log_house_bound_23 hj e
    refine h.trans ?_
    have e1 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub ha]; simp
    rw [e1]
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have h2 : (a : ℝ) - 1 + (a - 1 + 2) * B + (a - 1) * ℓ ≤ (a + 1) * (1 + B + ℓ) := by nlinarith
    have h3 : (a + 1 : ℝ) * (1 + B + ℓ) ≤ M := by
      rw [matrix_def_proof]
      have : (0 : ℝ) ≤ (a + 1) * N * (1 + B + ℓ) := by positivity
      nlinarith
    push_cast
    linarith
  have h_log_bound_11 : bounded_height_framework.height_bound_monomial_system.log_house α₁ ≤ M := by
    unfold bounded_height_framework.height_bound_monomial_system.log_house
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (ℓ + B) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring, ← h_integral_3, ← hy_applied]
      calc house ((h_witness_1 : F) + (j : F) * (h_e_exists_2 : F)) ≤ house (h_witness_1 : F) + house (j : F) * house (h_e_exists_2 : F) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ Real.exp B + j * Real.exp B := by
            rw [house_coe_nat_eq_self]
            exact add_le_add (house_bound_by_exp h_log_height_bound_5) (mul_le_mul_of_nonneg_left (house_bound_by_exp h_bound_20)
              (Nat.cast_nonneg _))
        _ = (1 + j) * Real.exp B := by ring
        _ ≤ Real.exp ℓ * Real.exp B :=
            mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp (by positivity)).1 hj) (Real.exp_pos _).le
        _ = Real.exp (ℓ + B) := (Real.exp_add _ _).symm
    refine (house_exp_implies_log_bound (by positivity) h).trans ?_
    linarith
  have h_bounded_height_3 : bounded_height_framework.height_bound_monomial_system.log_house h_e_exists_2 ≤ M := by linarith
  have h_param_power_bound : ∀ i e, bounded_height_framework.height_bound_monomial_system.log_house (((derivative index_type_b_index_type_construction).coeff i).coeff e) ≤ M + N := by
    intro i e
    unfold bounded_height_framework.height_bound_monomial_system.log_house
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    rw [derivative_coeff_formula_root_height_bounds_3, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have h1 : house (((((i : 𝓞 F) + 1) * (index_type_b_index_type_construction.coeff (i + 1)).coeff e : 𝓞 F) : F)) ≤ Real.exp (M + N) := by
        have e1 : ((((i : 𝓞 F) + 1) * (index_type_b_index_type_construction.coeff (i + 1)).coeff e : 𝓞 F) : F) =
            ((i + 1 : ℕ) : F) * (((index_type_b_index_type_construction.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
          push_cast
          ring
        rw [e1]
        refine (house_mul_le _ _).trans ?_
        rw [house_coe_nat_eq_self, Real.exp_add, mul_comm (Real.exp M)]
        refine mul_le_mul ?_ (house_bound_by_exp (approx_comap_prop (i + 1) e)) (house_nonneg _) (Real.exp_pos _).le
        calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
          _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
      exact house_exp_implies_log_bound (by positivity) h1
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [h_ring.deg]; omega), h_cz, mul_zero]
      have h0 : house (((0 : 𝓞 F) : F)) = 0 := by
        rw [show ((0 : 𝓞 F) : F) = 0 by norm_cast, house_zero_height_and_house_sum_bounds]
      rw [h0, max_eq_left zero_le_one, Real.log_one]
      positivity
  exact ⟨index_type_b_index_type_construction, α₁, h_e_exists_2, h_aux_3, h_lift_to_field, h_ring, matrix_step_data, approx_comap_prop, h_param_power_bound, h_log_bound_11, h_bounded_height_3, h_log_house_bound_12⟩

end bounded_height_framework.algebraic_number_theory_minkowski
