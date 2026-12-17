import Proofs.hahn_series_algebra_map
import Proofs.laurent_pole_approximation

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace main_implication_a_to_c

variable {X : Type} {g : ℕ}

theorem sum_norm_pow_eq_reindexed (C : X → step_function_structure_matrix_step_filtration_foundations ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (x : X) :
    bounded_height_framework.height_bound_conjectures_2.max_abs_value (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) x =
      bounded_height_framework.height_bound_conjectures_2.max_abs_value (fun (i : Fin P.card) x => (C x).c (P.equivFin.symm i).1.1
        (P.equivFin.symm i).1.2 ^ (W / (P.equivFin.symm i).1.2)) x := by
  simp only [bounded_height_framework.height_bound_conjectures_2.max_abs_value, squared_norm_sum_main_multivariable_approximation]
  exact (Equiv.sum_comp P.equivFin.symm
    (fun p : P => ‖(C x).c p.1.1 p.1.2 ^ (W / p.1.2)‖ ^ 2)).symm

theorem power_of_bounded_function_is_bounded [TopologicalSpace X] {m : ℕ} (R : structure_with_polynomial_data X m) (hm : covering_algebraic_closure_properties)
    (hR : R.valid_branch_chart) (f : X → ℂ) (hf : R.polynomial_growth_holomorphic f) (k : ℕ) : R.polynomial_growth_holomorphic fun x => f x ^ k := by
  obtain ⟨h1, h2, h3, -⟩ := hm m X R hR
  induction k with
  | zero => exact h3 _ _ (h1 1) (fun x _ => by simp)
  | succ k ih => exact h3 _ _ (h2 _ _ ih hf).2 (fun x _ => by simp [pow_succ])

theorem log_sum_norm_pow_is_bounded [TopologicalSpace X] {m : ℕ} (R : structure_with_polynomial_data X m) (hm : covering_algebraic_closure_properties)
    (hR : R.valid_branch_chart) (C : X → step_function_structure_matrix_step_filtration_foundations ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ)
    (hc : ∀ j (w : ℤ), R.polynomial_growth_holomorphic fun x => (C x).c j w)
    (hz : ∀ x ∈ R.Ω, ∃ p ∈ P, (C x).c p.1 p.2 ≠ 0) : R.admissible_data_condition_linear_recurrence_and_polynomial_bounds (log_weighted_sum C P W) := by
  refine ⟨P.card, fun i x => (C x).c (P.equivFin.symm i).1.1 (P.equivFin.symm i).1.2 ^
    (W / (P.equivFin.symm i).1.2), fun i => power_of_bounded_function_is_bounded R hm hR _ (hc _ _) _, fun x hx => ?_⟩
  refine ⟨?_, by simp only [log_weighted_sum]; rw [sum_norm_pow_eq_reindexed]⟩
  rw [← sum_norm_pow_eq_reindexed]
  obtain ⟨p, hp, kernel_nonzero⟩ := hz x hx
  simp only [bounded_height_framework.height_bound_conjectures_2.max_abs_value, squared_norm_sum_main_multivariable_approximation]
  exact Finset.sum_pos' (fun i _ => by positivity)
    ⟨⟨p, hp⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (pow_ne_zero _ kernel_nonzero)) 2⟩

theorem approx_sub_valuation_power_properties {σ : ℂ → X} {φ χ : X → ℝ} {a b : ℝ} (t : ℝ) (hφ : log_growth_condition_height_bound_conjectures_3 σ φ a)
    (hχ : log_growth_condition_height_bound_conjectures_3 σ χ b) : log_growth_condition_height_bound_conjectures_3 σ (t • φ - χ) (t * a - b) := by
  obtain ⟨c1, h1⟩ := hφ
  obtain ⟨c2, h2⟩ := hχ
  refine ⟨|t| * c1 + c2, (h1.and h2).mono fun s hs => ?_⟩
  obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := hs
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have e : t * φ (σ s) - χ (σ s) - (t * a - b) * Real.log (‖s‖ ^ 2) =
      t * (φ (σ s) - a * Real.log (‖s‖ ^ 2)) - (χ (σ s) - b * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  have ceiling_quotient_formula : |t * (φ (σ s) - a * Real.log (‖s‖ ^ 2))| ≤ |t| * c1 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs1 (abs_nonneg t)
  obtain ⟨degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := abs_le.mp ceiling_quotient_formula
  obtain ⟨pair_four_eq_neg_2, pair_five_eq_inv⟩ := abs_le.mp pfaffian_as_determinant_of_submatrix
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem signed_prod_degree_bounds (c s : ℂ) (hs : 0 < ‖s‖) (w W : ℕ) (hdvd : w ∣ W) (tower_function_growth_tower_construction M : ℝ)
    (h : ‖c‖ * ‖s‖ ^ ((w : ℝ) * tower_function_growth_tower_construction) ≤ M) :
    ‖c ^ (W / w)‖ ^ 2 ≤ (max M 0) ^ (2 * (W / w)) * ‖s‖ ^ (-(2 * (W : ℝ) * tower_function_growth_tower_construction)) := by
  have h_wm_formula : (w : ℝ) * ((W / w : ℕ) : ℝ) = W := by exact_mod_cast Nat.mul_div_cancel' hdvd
  have ht : 0 < ‖s‖ ^ ((w : ℝ) * tower_function_growth_tower_construction) := Real.rpow_pos_of_pos hs _
  have h1 : ‖c‖ ≤ max M 0 * ‖s‖ ^ (-((w : ℝ) * tower_function_growth_tower_construction)) := by
    rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, le_div_iff₀ ht]
    exact h.trans (le_max_left _ _)
  calc ‖c ^ (W / w)‖ ^ 2 = ‖c‖ ^ (2 * (W / w)) := by rw [norm_pow, ← pow_mul, mul_comm]
    _ ≤ (max M 0 * ‖s‖ ^ (-((w : ℝ) * tower_function_growth_tower_construction))) ^ (2 * (W / w)) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (‖s‖ ^ _), ← Real.rpow_mul hs.le]
      congr 2
      push_cast
      linear_combination (-2 * tower_function_growth_tower_construction) * h_wm_formula

theorem size_lower_bound_norm_growth_bounds (σ : ℂ → X) (C : X → step_function_structure_matrix_step_filtration_foundations ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (tower_function_growth_tower_construction a : ℝ)
    (hP : ∀ p ∈ P, p.2 ∣ W)
    (opaque_X_property_from_group_data : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∃ p ∈ P, (C (σ s)).c p.1 p.2 ≠ 0)
    (hb : ∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C (σ s)).c j w‖ * ‖s‖ ^ ((w : ℝ) * tower_function_growth_tower_construction) ≤ M)
    (ha : log_growth_condition_height_bound_conjectures_3 σ (log_weighted_sum C P W) a) : -((W : ℝ) * tower_function_growth_tower_construction) ≤ a := by
  choose M hM using hb
  obtain ⟨c0, hc0⟩ := ha
  have hK0 : 0 < 1 + ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun p _ => pow_nonneg (le_max_right _ _) _)
  set K := 1 + ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) with hK
  have cubic_diophantine_bound_for_helper_fn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ p : P,
      ‖(C (σ s)).c p.1.1 p.1.2‖ * ‖s‖ ^ ((p.1.2 : ℝ) * tower_function_growth_tower_construction) ≤ M p.1.1 p.1.2 :=
    Filter.eventually_all.mpr fun p => hM _ _
  have log_bound_2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 2 * (a + W * tower_function_growth_tower_construction) * Real.log ‖s‖ ≤ Real.log K + c0 := by
    filter_upwards [cubic_diophantine_bound_for_helper_fn, opaque_X_property_from_group_data, hc0, eventually_mem_nhdsWithin] with s hs s_in_open_unit_ball eval2_homogeneous_scaling_compatible_embedding_lifting hs0
    have h_derivation_7 : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have bound_monotone_exponent : bounded_height_framework.height_bound_conjectures_2.max_abs_value (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) (σ s) ≤
        K * ‖s‖ ^ (-(2 * (W : ℝ) * tower_function_growth_tower_construction)) := by
      simp only [bounded_height_framework.height_bound_conjectures_2.max_abs_value, squared_norm_sum_main_multivariable_approximation]
      calc ∑ p : P, ‖(C (σ s)).c p.1.1 p.1.2 ^ (W / p.1.2)‖ ^ 2
          ≤ ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) * ‖s‖ ^ (-(2 * (W : ℝ) * tower_function_growth_tower_construction)) :=
            Finset.sum_le_sum fun p _ => signed_prod_degree_bounds _ s h_derivation_7 p.1.2 W (hP _ p.2) tower_function_growth_tower_construction _ (hs p)
        _ ≤ K * ‖s‖ ^ (-(2 * (W : ℝ) * tower_function_growth_tower_construction)) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (by rw [hK]; linarith)
              (Real.rpow_nonneg h_derivation_7.le _)
    have hpos :
        0 < bounded_height_framework.height_bound_conjectures_2.max_abs_value (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) (σ s) := by
      obtain ⟨p, hp, kernel_nonzero⟩ := s_in_open_unit_ball
      simp only [bounded_height_framework.height_bound_conjectures_2.max_abs_value, squared_norm_sum_main_multivariable_approximation]
      exact Finset.sum_pos' (fun i _ => by positivity)
        ⟨⟨p, hp⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (pow_ne_zero _ kernel_nonzero)) 2⟩
    have nonvanishing_log_representation := Real.log_le_log hpos bound_monotone_exponent
    rw [Real.log_mul hK0.ne' (Real.rpow_pos_of_pos h_derivation_7 _).ne', Real.log_rpow h_derivation_7] at nonvanishing_log_representation
    have hc := (abs_le.mp eval2_homogeneous_scaling_compatible_embedding_lifting).1
    simp only [log_weighted_sum] at hc
    rw [Real.log_pow] at hc
    push_cast at hc
    nlinarith
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hd : a + W * tower_function_growth_tower_construction < 0 := by linarith
  have hlim : Tendsto (fun s : ℂ => Real.log ‖s‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  have homogeneous_form_eval_diophantine_approximation_main_2 := hlim.eventually (eventually_le_atBot ((Real.log K + c0) / (2 * (a + W * tower_function_growth_tower_construction)) - 1))
  obtain ⟨s, h1, h2⟩ := (log_bound_2.and homogeneous_form_eval_diophantine_approximation_main_2).exists
  have h3 : 2 * (a + W * tower_function_growth_tower_construction) * ((Real.log K + c0) / (2 * (a + W * tower_function_growth_tower_construction)) - 1) ≤
      2 * (a + W * tower_function_growth_tower_construction) * Real.log ‖s‖ := mul_le_mul_of_nonpos_left h2 (by linarith)
  have hx : 2 * (a + W * tower_function_growth_tower_construction) * ((Real.log K + c0) / (2 * (a + W * tower_function_growth_tower_construction))) = Real.log K + c0 := by
    have kernel_nonzero : a + W * tower_function_growth_tower_construction ≠ 0 := hd.ne
    field_simp
  rw [mul_sub, hx] at h3
  linarith

theorem neighborhood_membership_in_set {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ punctured_disk e r := by
  have h0 : (fun s : ℂ => ‖s‖ ^ e) 0 < r := by simpa [zero_pow he.ne'] using hr
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r :=
    (continuous_norm.pow e).continuousAt (Iio_mem_nhds h0)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs hs0
  exact ⟨hs0, hs⟩

theorem nonneg_integral_of_scaled_bound [TopologicalSpace X] (hL : entropy_admissibility) (hE : core_hypotheses_bundle) (hX : growth_exponent_bound) {n W : ℕ}
    (U : structure_with_polynomial_data X (n + 1)) (C : X → step_function_structure_matrix_step_filtration_foundations ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.connected_branch_chart) (hN : good_covering_structure U C G ψ) (hW : covering_pair_condition_integral_covering_and_lifting U C P W)
    (height_function_structure_valuation_module_main_theorems : structure_with_polynomial_data X 1) (h_span_ideal : height_function_structure_valuation_module_main_theorems.valid_branch_chart) (hsub : height_function_structure_valuation_module_main_theorems.Ω ⊆ U.Ω)
    (hp : ∀ i, height_function_structure_valuation_module_main_theorems.polynomial_growth_holomorphic fun y => U.p y i) :
    0 ≤ height_function_structure_valuation_module_main_theorems.frame_degree (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - log_weighted_sum C P W) := by
  obtain ⟨h_min_bound_2, hMod, -, h_main_6⟩ := (hE.curve_decomposition_on_zero_set (n + 1) X U hU.1).2 1 X height_function_structure_valuation_module_main_theorems id h_span_ideal continuousOn_id
    (fun x hx => hsub hx) hp
  have hc : ∀ j (w : ℤ), height_function_structure_valuation_module_main_theorems.polynomial_growth_holomorphic fun x => (C x).c j w := fun j w => hMod _ (hN.weakly_differentiable_of_norm_bounded j w)
  have hψ : height_function_structure_valuation_module_main_theorems.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ := h_main_6 ψ hN.chain_from_atTop_convergence
  have log_abs_ideal_bound : good_covering_structure height_function_structure_valuation_module_main_theorems C G ψ :=
    ⟨hN.pos, hN.fibre, hc, hψ, fun σ hσ => hN.model σ (h_min_bound_2 σ hσ)⟩
  have h_generic : height_function_structure_valuation_module_main_theorems.admissible_data_condition_linear_recurrence_and_polynomial_bounds (log_weighted_sum C P W) :=
    log_sum_norm_pow_is_bounded height_function_structure_valuation_module_main_theorems hL.weakly_differentiable_of_norm_bounded h_span_ideal C P W hc (fun x hx => hW.2.2 x (hsub hx))
  have hβ : height_function_structure_valuation_module_main_theorems.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - log_weighted_sum C P W) := by
    unfold structure_with_polynomial_data.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation at hψ ⊢
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.subset_span h_generic)
  obtain ⟨k, h_k, e, σ, r, h_log_bound_14⟩ := hL.two_element_finset X height_function_structure_valuation_module_main_theorems h_span_ideal
  obtain ⟨b, v, hsum, hbv⟩ := hX g X height_function_structure_valuation_module_main_theorems C G ψ k h_k e σ r h_span_ideal h_log_bound_14 log_abs_ideal_bound
  obtain ⟨-, -, -, eval_one_plus_three_sum_twelve, eval_zero_neg_poly_eq_t_minus_three_sq, -, -⟩ := hL.one_dim_chart_analytic X height_function_structure_valuation_module_main_theorems k h_k e σ r h_span_ideal h_log_bound_14
  choose a ha using fun i => eval_one_plus_three_sum_twelve (log_weighted_sum C P W) i (Submodule.subset_span h_generic)
  have hP : ∀ p ∈ P, p.2 ∣ W := hW.2.1
  have independent_on_Z : ∀ i, -((W : ℝ) * (b i + v i)) ≤ a i := by
    intro i
    obtain ⟨he, -, -, hmem⟩ := h_log_bound_14.2.2.1 i
    refine size_lower_bound_norm_growth_bounds (σ i) C P W (b i + v i) (a i) hP ?_ (hbv i).2.2 (ha i)
    filter_upwards [neighborhood_membership_in_set he h_log_bound_14.1] with s hs
    exact hW.2.2 _ (hsub (hmem s hs).1)
  have hcont := ((hL.weakly_differentiable_of_norm_bounded 1 X height_function_structure_valuation_module_main_theorems h_span_ideal).2.2.2.2.2.2.2.2 _ hβ).1
  have total_coeff_degree := eval_zero_neg_poly_eq_t_minus_three_sq _ (fun i => (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * (-b i) - a i) hcont
    (fun i => approx_sub_valuation_power_properties _ (hbv i).2.1 (ha i))
  rw [(hL.degree X height_function_structure_valuation_module_main_theorems h_span_ideal).1 _ _ total_coeff_degree]
  have h1 : ∑ i, (-((W : ℝ) * (b i + v i))) ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => independent_on_Z i
  have e1 : ∑ i, ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * (-b i) - a i) =
      -((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * ∑ i, b i) - ∑ i, a i := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]; simp [mul_neg]
  have e2 : ∑ i, (-((W : ℝ) * (b i + v i))) = -((W : ℝ) * ∑ i, b i) - W * ∑ i, v i := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
  have h_tendsto_3 : (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) = W * (1 + ((∑ i ∈ G, i : ℕ) : ℝ)) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h_w_nonneg : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hsum h_w_nonneg
  rw [e1, h_tendsto_3]
  rw [e2] at h1
  nlinarith

theorem nonneg_integral_via_subharmonic [TopologicalSpace X] (hL : entropy_admissibility) (hE : core_hypotheses_bundle) (hX : growth_exponent_bound) {n W : ℕ}
    (U : structure_with_polynomial_data X (n + 1)) (C : X → step_function_structure_matrix_step_filtration_foundations ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.connected_branch_chart) (hN : good_covering_structure U C G ψ) (hW : covering_pair_condition_integral_covering_and_lifting U C P W)
    (V : structure_with_polynomial_data X (n + 1)) (J : X → ℂ) (hV : U.graded_automorphism V J) :
    0 ≤ V.limit_valuation (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - log_weighted_sum C P W) := by
  unfold structure_with_polynomial_data.limit_valuation
  apply Real.sSup_nonneg
  intro b hb
  have hb' : ∀ᶠ L in integer_real_part_set n,
      (V.line_chart L).frame_degree ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - log_weighted_sum C P W) = b := hb
  obtain ⟨hVs, -, ⟨h, -, sym_implies, -⟩, hv_witness, -⟩ := hV
  have has_deriv_at_smul_single := (hL.line n).2.2.2.2.2 X V hVs
  have := (hL.line n).1
  obtain ⟨L, h_good_structure_bound, h_decomposition, -, -, h_support_finite_6, -⟩ := (hb'.and has_deriv_at_smul_single).exists
  rw [← h_good_structure_bound]
  have h_chi_mul : ∀ i, U.polynomial_growth_holomorphic fun x => U.p x i := fun i => by
    simpa using (hL.weakly_differentiable_of_norm_bounded (n + 1) X U hU.1).1 (MvPolynomial.X i)
  refine nonneg_integral_of_scaled_bound hL hE hX U C G ψ P hU hN hW (V.line_chart L) h_decomposition ?_ ?_
  · intro x hx
    have hx' : x ∈ V.Ω := hx.1
    rw [sym_implies] at hx'
    exact hx'.1
  · intro i
    exact h_support_finite_6 _ (hv_witness _ (h_chi_mul i))

theorem chain_from_atTop_convergence [TopologicalSpace X] (hL : entropy_admissibility) {n W : ℕ}
    (U : structure_with_polynomial_data X (n + 1)) (C : X → step_function_structure_matrix_step_filtration_foundations ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.connected_branch_chart) (hN : good_covering_structure U C G ψ) (hW : covering_pair_condition_integral_covering_and_lifting U C P W) :
    U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - log_weighted_sum C P W) := by
  have h_generic := log_sum_norm_pow_is_bounded U hL.weakly_differentiable_of_norm_bounded hU.1 C P W hN.weakly_differentiable_of_norm_bounded hW.2.2
  have hψ := hN.chain_from_atTop_convergence
  unfold structure_with_polynomial_data.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation at hψ ⊢
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.subset_span h_generic)

end main_implication_a_to_c

theorem main_implication_a_to_c : box_twist_to_main_approximation_via_hypotheses := by
  intro hL hE hX n g W X _ U C G ψ P hU hN hW ε hε
  exact hE.dual n X U _ hU (main_implication_a_to_c.chain_from_atTop_convergence hL U C G ψ P hU hN hW)
    (Or.inr fun V J hV => main_implication_a_to_c.nonneg_integral_via_subharmonic hL hE hX U C G ψ P hU hN hW V J hV) ε hε

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
