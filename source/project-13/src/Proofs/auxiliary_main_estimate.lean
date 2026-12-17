import Proofs.elimination_polynomial

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.birational_geometry_bundle_main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.height_bound_implications.shift_invariance_bounds height_bound_monomial_system
open bounded_height_framework.V.number_field_p_adic_transfer (specialize submodule_approximation_condition_number_field_p_adic_transfer_3 homogeneous_polynomial_vanishing_number_field_p_adic_transfer height_function_axioms_number_field_p_adic_transfer_3)
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent good_function_structure_probabilistic_independence_bounds)
open bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data (specialization_degree_bound_teichmuller_lift_construction)
open bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.finsupp_degree_bounds (finsupp_degree_eq)
open bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_estimates_and_descent (bounded_linear_independence_of_monomials_diophantine_approximation_main_4_2 eval_specialize_eq_map_eval_trivial witt_vector_nonvanishing_denominator)
open bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_estimates_and_descent.valuation_coefficient_bounds_3 (valuation_one_valuation_coefficient_bounds_2 valuation_nat_cast integral_height_pow_le_mul valuation_finsupp_prod_bound
  det_bound_by_entry_max)
open Fintype (card)
open bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds.number_field_house_bounds (valuation_mul_number_field_house_bounds norm_le_sup_norm)
open bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main.polynomial_specialization_ball (construct_specialized_polynomials specialize_commutes_with_elimination elimination_polynomial_degree_bound
  specialize_commutes_with_ring_map log_abs_norm_of_integer_equals_real_log unit_constant_coeff_nonzero)
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
  bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main.bezout_approximation_main

set_option maxHeartbeats 1600000 in
theorem auxiliary_main_estimate (f_is_additive : height_bound_monotonicity_number_field_height_approximation) (cancel : inverse_approximation_element) {G : ℕ → ℕ}
    (hG : ∀ b, b ≤ G b) {B₀ : ℕ}
    (bound : specialization_degree_bound_teichmuller_lift_construction G) (short : matrix_nonsingularity_with_height_control G)
    {γ α β σ : Type} [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g c₀ W Γ k' B : ℕ)
    (r₀ ρ ρ' : ℝ)
    [DecidableEq (finsupp_degree_eq σ κ)] (hn : 0 < n) (hg : 1 ≤ g) (hden : main_estimates_and_descent g den)
    (hnum : ∀ l, main_estimates_and_descent g (num l)) (hE : E ≤ g) (hκ : κ ≤ g) (hc₀ : asymptotic_vanishing_condition G g n k a a' κ E c₀)
    (hW : W = κ * k + G (card (finsupp_degree_eq σ κ)) + 2)
    (hΓ : Γ = 2 * g * (c₀ * k + a' * (W + 1) + 1))
    (hk' : G (g + n + k + a + a' + κ + E + Γ) + (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W +
      G (card (finsupp_degree_eq σ κ)) + k + G g * (k + 1) +
      card (finsupp_degree_eq σ κ) * (W + G (card (finsupp_degree_eq σ κ))) +
          (card (finsupp_degree_eq σ κ)).factorial +
      (g * g + g + 4)) ≤ k')
    (h_one_le_rho : prime_extraction_property_bezout_approximation_main (fun _ => B₀) (variable_index_type_number_field_p_adic_transfer α β (finsupp_degree_eq σ κ))
        (β ⊕ Unit ⊕ finsupp_degree_eq σ κ × finsupp_degree_eq σ κ)
      n 3 k' ρ')
    (hB1 : 1 ≤ B) (h_growth_conditions : B₀ ≤ B)
    (hρ : 0 < ρ) (rho_cont_diff : ρ ≤ 1) (h_rho_bound_2 : ρ * (2 * g * (G (card (finsupp_degree_eq σ κ)) + 1)) ≤ 1)
    (h_main_hyp : ρ * G (g * g + g + 4) ≤ ρ') (rho_le_rho_prime : ρ ≤ ρ') (hr₀ : r₀ * g = 1) :
    ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      solution_structure_number_field_height_approximation den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * normalized_norm (z (.inl u)) →
      (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_over_Zp p), k < p → IsUnit (s M) →
        denominator_power_element p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
        submodule_approximation_condition_number_field_p_adic_transfer_3 p _ n (specialize (s ∘ c) den)
            (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
      homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ (r₀ * J) fun i => z (.inl (e i)) := by
  intro F _ _ J γ' c z τ M hP hγ' h_det_norm_lower_bound h_forall_b_y
  by_contra hno
  set μ := finsupp_degree_eq σ κ with hμ
  set cs := G (card μ) with hcs
  set m := card μ with hm
  have hl := height_function_axioms_number_field_p_adic_transfer_3 F
  obtain ⟨hfE, sl_condition⟩ := f_is_additive F
  have h_height_bound_6 : 1 ≤ height_offset F := hfE ▸ (sl_condition 1).1
  have height_bound_le_product : height_offset F ≤ ρ * J := by rw [← hfE]; exact ((sl_condition 1).2.2 B hB1).trans hP.lift_scale_factor
  have j_squared_eq_neg_one : 0 < J := pos_of_mul_pos_right (by linarith) hρ.le
  have rho_j_le_j : ρ * J ≤ J := mul_le_of_le_one_left j_squared_eq_neg_one.le rho_cont_diff
  have h_second_component_4 : 1 ≤ ρ * J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have height_bound_le_j : height_offset F ≤ J := by linarith
  have r0_eq_inv : r₀ = 1 / g := (eq_div_iff (by positivity)).2 hr₀
  have h_r0_pos : 0 < r₀ := by rw [r0_eq_inv]; positivity
  have h_r0_le_one : r₀ ≤ 1 := by rw [r0_eq_inv, div_le_one (by positivity)]; exact_mod_cast hg
  have h_log_bound_2 : ∀ x : 𝓞 F, 0 ≤ log_house x := fun x => (hl.2 x 0).2.2.2.1
  have hz : ∀ l, log_house (z l) ≤ k * J := fun l =>
    (hP.size l).1.trans (mul_le_mul_of_nonneg_right (hP.size l).2 j_squared_eq_neg_one.le)
  have g_nonzero_tau : ∀ l, 0 ≤ τ l := fun l => (mul_nonneg_iff_of_pos_right j_squared_eq_neg_one).1
      ((h_log_bound_2 _).trans (hP.size l).1)
  have approx_comap_prop := hG (g + n + k + a + a' + κ + E + Γ)
  have hkk' : k ≤ k' := by omega
  have h_a_le_k : a ≤ k' := by omega
  have gamma_le_k : Γ ≤ k' := by omega
  have h_k_bound_2 : g * g + g + 4 ≤ k' := by omega
  have hK1 : ((c₀ * k + 4 + E * (G g * (k + 1)) : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast (show _ ≤ k' by omega)
  have hK2 : ((2 * W + cs : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show _ ≤ k' by omega)
  have residue_ring_hom : ((k + G g * (k + 1) + m * (W + cs) + m.factorial : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast (show _ ≤ k' by omega)
  push_cast at hK1 hK2 residue_ring_hom
  have h_k_ge_one : (1 : ℝ) ≤ k' := by exact_mod_cast (show 1 ≤ k' by omega)
  have hinv : 1 / (k' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h_k_ge_one
  have noetherian_implies_local_constancy : (W : ℝ) = κ * k + cs + 2 := by rw [hW]; push_cast; ring
  have gamma_eq : (Γ : ℝ) = 2 * g * (c₀ * k + a' * (W + 1) + 1) := by rw [hΓ]; push_cast; ring
  set y : μ → 𝓞 F := fun i => (i.1).prod fun j m => z (.inl (e j)) ^ m with h_y_def_2
  have hy : ∀ i, log_house (y i) ≤ κ * k * J := fun i => by
    have h := valuation_finsupp_prod_bound height_function_axioms_number_field_p_adic_transfer_3 i.1 (fun j => z (.inl (e j))) (B := k * J) fun j => hz _
    rw [i.2, ← mul_assoc] at h
    exact h
  have hrel : ∀ cc : μ → 𝓞 F, (∀ i, log_house (cc i) ≤ r₀ * J) → ∑ i, cc i * y i = 0 → cc = 0 := by
    intro cc hcc hsum
    by_contra kernel_nonzero
    exact hno (bounded_linear_independence_of_monomials_diophantine_approximation_main_4_2 σ μ κ Subtype.val Subtype.val_injective (fun b => b.2) F
        (fun j => z (.inl (e j)))
      (r₀ * J) cc (by positivity) hcc kernel_nonzero hsum)
  obtain ⟨C, h_extend_scalars, hC⟩ := short μ
  have decomp_vanishing : (0 : ℝ) ≤ cs := Nat.cast_nonneg _
  have h_height_nonneg : 0 ≤ height_offset F := by linarith
  have c_height_le_cs_height : C * height_offset F ≤ cs * height_offset F := mul_le_mul_of_nonneg_right h_extend_scalars h_height_nonneg
  have cs_rho_bound : (cs : ℝ) * ρ ≤ r₀ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left h_rho_bound_2 h_r0_pos.le
    have h2 : r₀ * (ρ * (2 * g * ((cs : ℝ) + 1))) = 2 * ((cs : ℝ) * ρ) + 2 * ρ := by
      linear_combination (2 * ρ * (cs + 1)) * hr₀
    linarith only [h1, h2, hρ]
  have h_height_bound_10 : (cs : ℝ) * height_offset F ≤ r₀ * J / 2 := by
    have h1 := mul_le_mul_of_nonneg_left height_bound_le_product decomp_vanishing
    have h2 := mul_le_mul_of_nonneg_right cs_rho_bound j_squared_eq_neg_one.le
    have h3 : (cs : ℝ) * (ρ * J) = cs * ρ * J := by ring
    have h4 : r₀ / 2 * J = r₀ * J / 2 := by ring
    linarith only [h1, h2, h3, h4]
  have h_r0_j_nonneg : 0 ≤ r₀ * J := by positivity
  set total_bound_3 : ℝ := r₀ * J + κ * k * J + cs * height_offset F with h_span_bound
  have h_nonneg_8 : 0 ≤ total_bound_3 := by
    have : (0 : ℝ) ≤ κ * k * J := by positivity
    have : 0 ≤ (cs : ℝ) * height_offset F := mul_nonneg decomp_vanishing h_height_nonneg
    linarith
  set w : ℕ := ⌈Real.exp total_bound_3⌉₊ with h_w_def
  have h_poly_ineq_2 : 1 ≤ Real.exp total_bound_3 := Real.one_le_exp h_nonneg_8
  have h_exp_le_w : Real.exp total_bound_3 ≤ w := Nat.le_ceil _
  have hw1 : 1 ≤ w := by exact_mod_cast h_poly_ineq_2.trans h_exp_le_w
  have h_ne_zero_x : (0 : ℝ) < w := by exact_mod_cast hw1
  have h_log_bound_3 : total_bound_3 ≤ Real.log w := (Real.log_exp total_bound_3).symm.le.trans
      (Real.log_le_log (Real.exp_pos _) h_exp_le_w)
  have h_log_bound_17 : Real.log w ≤ total_bound_3 + 1 := by
    have h_w_lt_ceil_add_one : (w : ℝ) < Real.exp total_bound_3 + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (w : ℝ) ≤ Real.exp (total_bound_3 + 1) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos total_bound_3).le
      linarith
    exact (Real.log_le_log h_ne_zero_x h2).trans (Real.log_exp _).le
  have h_scaled_bound_9 : (cs : ℝ) * height_offset F ≤ cs * J := mul_le_mul_of_nonneg_left height_bound_le_j decomp_vanishing
  have r0_mul_j_le_j : r₀ * J ≤ J := mul_le_of_le_one_left j_squared_eq_neg_one.le h_r0_le_one
  have h_log_bound_4 : Real.log w ≤ W * J := by
    have h : (W : ℝ) * J = κ * k * J + cs * J + 2 * J := by rw [noetherian_implies_local_constancy]; ring
    linarith only [h_log_bound_17, h_span_bound, r0_mul_j_le_j, h_scaled_bound_9, hJ1, h]
  have log_eq_real : log_house (w : 𝓞 F) = Real.log w := by
    have h := valuation_nat_cast (F := F) height_function_axioms_number_field_p_adic_transfer_3 w
    rw [h]
    unfold bounded_height_framework.negation_vector
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hw1)]
  obtain ⟨t, v, det_bound_divisibility, hb⟩ := hC F y w (r₀ * J) (κ * k * J) h_r0_j_nonneg hy (by linarith) hrel
  set mm : μ → μ → 𝓞 F := fun b i => t b * y i + (w : 𝓞 F) * v b i with h_mm_def
  have hmm : ∀ b i, log_house (mm b i) ≤ Real.log w - r₀ * J + cs * height_offset F := fun b i => by
    linarith [(hb b i).1]
  have h_log_house_bound_6 : ∀ b i, log_house (mm b i) ≤ (W + cs) * J := fun b i => by
    have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
    linarith only [hmm b i, h_log_bound_4, h_scaled_bound_9, h_r0_j_nonneg, h]
  have h_local_bound_2 : ∀ b, log_house (t b) ≤ 2 * W * J := fun b => by linarith [(hb b b).2.1]
  have h_t_sub : ∀ b i, log_house (v b i) ≤ 2 * W * J := fun b i => by linarith [(hb b i).2.2]
  set D := eval_split_vars_hom c (z ∘ Sum.inl) den with hd_def
  have h_kj_nonneg : (0 : ℝ) ≤ k * J := by positivity
  have h_left_kernel_4 : J ≤ (k + 1) * J := by linarith only [h_kj_nonneg, show ((k : ℝ) + 1) * J = k * J + J by ring]
  have h_inv_k_le_h_j : (1 : ℝ) ≤ (k + 1) * J := hJ1.trans h_left_kernel_4
  have h_obtain_mid : log_house D ≤ G g * ((k + 1) * J) :=
    ((bound γ α den g hden).2 F c ((k + 1) * J) h_inv_k_le_h_j
        (fun j => (hP.small j).trans (rho_j_le_j.trans h_left_kernel_4))).2
      (z ∘ Sum.inl) fun l => (hz (.inl l)).trans
          (by linarith only [j_squared_eq_neg_one, show ((k : ℝ) + 1) * J = k * J + J by ring])
  have h_c0_k_j_nonneg : (0 : ℝ) ≤ c₀ * k * J := by positivity
  have hXe : ((c₀ : ℝ) * k + 2) * J = c₀ * k * J + 2 * J := by ring
  have h_e_eq_zero : 2 * height_offset F ≤ (c₀ * k + 2) * J := by linarith only [height_bound_le_j, h_c0_k_j_nonneg, hXe]
  obtain ⟨a0, ha0, hU⟩ := cancel F (D ^ E) ((c₀ * k + 2) * J) (pow_ne_zero E hP.positive_det_nonzero_entry) h_e_eq_zero
  set U := 1 + a0 * D ^ E with submatrix_def
  have hUle : log_house U ≤ (c₀ * k + 4 + E * (G g * (k + 1))) * J := by
    have h1 := (hl.2 1 (a0 * D ^ E)).2.1
    rw [valuation_one_valuation_coefficient_bounds_2 height_function_axioms_number_field_p_adic_transfer_3, max_eq_right (h_log_bound_2 _)] at h1
    have h2 := (hl.2 a0 (D ^ E)).1
    have h3 := (integral_height_pow_le_mul height_function_axioms_number_field_p_adic_transfer_3 D E).trans (mul_le_mul_of_nonneg_left h_obtain_mid (Nat.cast_nonneg E))
    have h4 : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
        c₀ * k * J + 2 * J + E * (G g * ((k + 1) * J)) + 2 * J := by ring
    linarith only [h1, h2, h3, h4, ha0, hJ1, hXe]
  have h_a0_bound : (c₀ * k + 1) * J ≤ normalized_norm U := by
    have h : ((c₀ : ℝ) * k + 1) * J = c₀ * k * J + J := by ring
    linarith only [hU, hXe, h, hJ1]
  set x : variable_index_type_number_field_p_adic_transfer α β μ → 𝓞 F := Sum.elim z (Sum.elim ![a0, U, (w : 𝓞 F)]
    (Sum.elim t fun q => if q.2.2 then mm q.1 q.2.1 else v q.1 q.2.1)) with h_x_def
  have h_weighted_bound_2 : (W : ℝ) * J ≤ 2 * W * J := by
    have : (0 : ℝ) ≤ W * J := by positivity
    linarith
  have h_mul_le_right := mul_le_mul_of_nonneg_right hK2 j_squared_eq_neg_one.le
  have valuation_ring_hom_prop : ∀ l, log_house (x (.inr l)) ≤ k' * J := by
    have h_mul_ineq := mul_le_mul_of_nonneg_right hK1 j_squared_eq_neg_one.le
    have distributivity_eq : (2 * (W : ℝ) + cs) * J = 2 * W * J + cs * J := by ring
    have h_nonneg_cs_j : (0 : ℝ) ≤ cs * J := by positivity
    rintro (i | b | ⟨b, i, _ | _⟩)
    · fin_cases i
      · show log_house a0 ≤ k' * J
        have h : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
            c₀ * k * J + 2 * J + (2 * J + E * (G g * (k + 1)) * J) := by ring
        have : (0 : ℝ) ≤ E * (G g * (k + 1)) * J := by positivity
        linarith only [ha0, hXe, h, h_mul_ineq, hJ1, this]
      · exact hUle.trans h_mul_ineq
      · show log_house (w : 𝓞 F) ≤ k' * J
        rw [log_eq_real]
        linarith only [h_log_bound_4, h_weighted_bound_2, h_mul_le_right, distributivity_eq, h_nonneg_cs_j]
    · show log_house (t b) ≤ k' * J
      linarith only [h_local_bound_2 b, h_mul_le_right, distributivity_eq, h_nonneg_cs_j]
    · show log_house (v b i) ≤ k' * J
      linarith only [h_t_sub b i, h_mul_le_right, distributivity_eq, h_nonneg_cs_j]
    · show log_house (mm b i) ≤ k' * J
      have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
      linarith only [h_log_house_bound_6 b i, h_mul_le_right, distributivity_eq, h, h_weighted_bound_2]
  set h_index_construction : variable_index_type_number_field_p_adic_transfer α β μ → ℝ := Sum.elim τ fun l => log_house (x (.inr l)) / J with def_log_house_ratio
  have h_log_house_bound_2 : ∀ l, log_house (x l) ≤ h_index_construction l * J ∧ h_index_construction l ≤ k' := by
    rintro (l | l)
    · exact ⟨(hP.size l).1, (hP.size l).2.trans (by exact_mod_cast hkk')⟩
    · exact ⟨(div_mul_cancel₀ _ j_squared_eq_neg_one.ne').symm.le, (div_le_iff₀ j_squared_eq_neg_one).2 (valuation_ring_hom_prop l)⟩
  set rels : β ⊕ Unit ⊕ μ × μ → MvPolynomial (variable_index_type_number_field_p_adic_transfer α β μ) (𝓞 F) :=
    fun q => specialize c (construct_specialized_polynomials den num e E (Subtype.val : μ → σ →₀ ℕ) q) with gen_sys_specialized
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ f, eval (z ∘ Sum.inl) (specialize c f) = eval_split_vars_hom c (z ∘ Sum.inl) f := fun f =>
    eval_specialize_eq_map_eval_trivial γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) f
  have h_rels_degree_house_eval : ∀ q, (rels q).totalDegree ≤ k' ∧ (∀ a, log_house ((rels q).coeff a) ≤ ρ' * J) ∧
      eval x (rels q) = 0 := by
    intro q
    have hbq := bound γ (variable_index_type_number_field_p_adic_transfer α β μ) (construct_specialized_polynomials den num e E Subtype.val q) (g * g + g + 4)
      (elimination_polynomial_degree_bound den num e E Subtype.val hg hden hnum hE (fun i => i.2.trans_le hκ) q)
    refine ⟨(hbq.1 _ c).trans h_k_bound_2, fun a => ((hbq.2 F c (ρ * J) h_second_component_4 hP.small).1 a).trans ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right h_main_hyp j_squared_eq_neg_one.le
      have h2 : ((G (g * g + g + 4) : ℕ) : ℝ) * (ρ * J) = ρ * G (g * g + g + 4) * J := by ring
      linarith only [h1, h2]
    · show eval x (specialize c (construct_specialized_polynomials den num e E Subtype.val q)) = 0
      rw [specialize_commutes_with_elimination]
      rcases q with l | _ | ⟨b, i⟩
      · show eval x (rename (Sum.inl ∘ Sum.inl) (specialize c den) * X (Sum.inl (Sum.inr l)) -
          rename (Sum.inl ∘ Sum.inl) (specialize c (num l))) = 0
        rw [map_sub, map_mul, eval_rename, eval_rename, eval_X]
        show eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) - eval (z ∘ Sum.inl)
            (specialize c (num l)) = 0
        rw [homogeneous_form_eval_diophantine_approximation_main_2, homogeneous_form_eval_diophantine_approximation_main_2, hP.rel l, sub_self]
      · show eval x (X (Sum.inr (Sum.inl 1)) - (1 + X (Sum.inr (Sum.inl 0)) *
          rename (Sum.inl ∘ Sum.inl) (specialize c den) ^ E)) = 0
        rw [map_sub, map_add, map_one, map_mul, map_pow, eval_X, eval_X, eval_rename]
        show U - (1 + a0 * eval (z ∘ Sum.inl) (specialize c den) ^ E) = 0
        rw [homogeneous_form_eval_diophantine_approximation_main_2]
        exact sub_self _
      · show eval x (X (Sum.inr (Sum.inr (Sum.inr (b, i, true)))) - (X
            (Sum.inr (Sum.inr (Sum.inl b))) *
          rename (Sum.inl ∘ Sum.inl ∘ e) (monomial (Subtype.val i) 1) + X (Sum.inr (Sum.inl 2)) *
            X (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))) = 0
        rw [map_sub, map_add, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X, eval_rename,
            eval_monomial, one_mul]
        exact sub_self (mm b i)
  set char_coeff_map_range : ℝ := (Real.log w - r₀ * J + cs * height_offset F) / J with char_coeff_def
  have char_coeff_nonneg : 0 ≤ char_coeff_map_range := by
    have h1 : (0 : ℝ) ≤ κ * k * J := by positivity
    have h2 : 0 ≤ (cs : ℝ) * height_offset F := mul_nonneg decomp_vanishing h_height_nonneg
    exact div_nonneg (by linarith only [h_log_bound_3, h_span_bound, h1, h2]) j_squared_eq_neg_one.le
  have coeff_map_range_le : char_coeff_map_range ≤ W := by
    rw [char_coeff_def, div_le_iff₀ j_squared_eq_neg_one]
    linarith only [h_log_bound_4, h_height_bound_10, h_r0_j_nonneg]
  set witness_x : ℕ → ℝ := fun j => match j with
    | 0 => c₀ * k
    | 1 => γ'
    | _ => c₀ * k + (a' + Γ) * char_coeff_map_range with indicator_def
  have h_gap_ineq : ∀ j < 3, coefficient_sequence a Γ j ≤ k' ∧ 0 ≤ witness_x j ∧
      witness_x j + 1 / k' ≤ coefficient_sequence a Γ j * (normalized_norm (x (variable_selection_map u j)) / J) := by
    intro j hj
    interval_cases j
    · refine ⟨show 1 ≤ k' by omega, show (0 : ℝ) ≤ c₀ * k by positivity, ?_⟩
      show (c₀ * k : ℝ) + 1 / k' ≤ ((1 : ℕ) : ℝ) * (normalized_norm U / J)
      rw [Nat.cast_one, one_mul, le_div_iff₀ j_squared_eq_neg_one]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv ((c₀ : ℝ) * k)) j_squared_eq_neg_one.le
      linarith only [this, h_a0_bound]
    · refine ⟨h_a_le_k, hγ', ?_⟩
      show γ' + 1 / k' ≤ (a : ℝ) * (normalized_norm (z (.inl u)) / J)
      rw [← mul_div_assoc, le_div_iff₀ j_squared_eq_neg_one]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv γ') j_squared_eq_neg_one.le
      linarith only [this, h_det_norm_lower_bound]
    · refine ⟨gamma_le_k, show (0 : ℝ) ≤ c₀ * k + (a' + Γ) * char_coeff_map_range by positivity, ?_⟩
      show (c₀ * k : ℝ) + (a' + Γ) * char_coeff_map_range + 1 / k' ≤ (Γ : ℝ) * (normalized_norm (w : 𝓞 F) / J)
      rw [log_abs_norm_of_integer_equals_real_log w hw1]
      exact linear_bound_with_gamma j_squared_eq_neg_one char_coeff_def h_height_bound_10 coeff_map_range_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) gamma_eq hr₀ hinv
  have omega1_relation : M * D * (Matrix.of mm).det ≠ 0 := mul_ne_zero (mul_ne_zero hP.modulus.1 hP.positive_det_nonzero_entry) det_bound_divisibility
  have place_log_norm_bound : normalized_norm (M * D * (Matrix.of mm).det) ≤ k' * J := by
    rw [valuation_mul_number_field_house_bounds (mul_ne_zero hP.modulus.1 hP.positive_det_nonzero_entry) det_bound_divisibility, valuation_mul_number_field_house_bounds hP.modulus.1 hP.positive_det_nonzero_entry]
    have h1 := hP.modulus.2
    have h2 := (norm_le_sup_norm D).trans h_obtain_mid
    have h3 := (norm_le_sup_norm _).trans (det_bound_by_entry_max height_function_axioms_number_field_p_adic_transfer_3 (Matrix.of mm) (B := (W + cs) * J)
        (by positivity)
      fun b j => h_log_house_bound_6 b j)
    have h4 : (m.factorial : ℝ) ≤ m.factorial * J := le_mul_of_one_le_right (by positivity) hJ1
    have h5 := mul_le_mul_of_nonneg_right residue_ring_hom j_squared_eq_neg_one.le
    have reduction_coordinate_height_dichotomy : ((k : ℝ) + G g * (k + 1) + m * (W + cs) + m.factorial) * J =
        k * J + G g * ((k + 1) * J) + m * ((W + cs) * J) + m.factorial * J := by ring
    linarith only [h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy]
  have h_sq_bound_2 : height_bound_function_number_field_height_approximation B₀ F ≤ ρ' * J :=
    ((sl_condition _).2.2 B h_growth_conditions).trans (hP.lift_scale_factor.trans (mul_le_mul_of_nonneg_right rho_le_rho_prime j_squared_eq_neg_one.le))
  obtain ⟨p, hp, σ', hunit, hkp, obtain_witness_3⟩ := h_one_le_rho F J x rels (variable_selection_map u) (coefficient_sequence a Γ) h_index_construction witness_x
    (M * D * (Matrix.of mm).det) h_sq_bound_2 h_log_house_bound_2 h_rels_degree_house_eval h_gap_ineq omega1_relation place_log_norm_bound
  have h_norm_bound_4 : IsUnit (σ' (D * (Matrix.of mm).det)) :=
      isUnit_of_dvd_unit (map_dvd σ' ⟨M, by ring⟩) hunit
  have h_dual_deriv : IsUnit (σ' D) := isUnit_of_dvd_unit (map_dvd σ' (dvd_mul_right D _)) h_norm_bound_4
  have h_mul_vec_zero : IsUnit (σ' M) := isUnit_of_dvd_unit
      (map_dvd σ' ⟨D * (Matrix.of mm).det, by ring⟩) hunit
  have h_eval_specialize_eq : eval (σ' ∘ (z ∘ Sum.inl)) (specialize (σ' ∘ c) den) = σ' D :=
    eval_specialize_eq_map_eval_trivial γ α _ _ σ' c (z ∘ Sum.inl) den
  have witt_vector_nonvanish := witt_vector_nonvanishing_denominator p _ n α β (specialize (σ' ∘ c) den) (σ' ∘ (z ∘ Sum.inl)) hn
    (by rw [h_eval_specialize_eq]; exact unit_constant_coeff_nonzero h_dual_deriv)
  have hK := h_forall_b_y p σ' (lt_of_le_of_lt hkk' hkp) h_mul_vec_zero witt_vector_nonvanish
  have map_specialize_eq : (fun q => MvPolynomial.map σ' (rels q)) =
      denominator_constraints (specialize (σ' ∘ c) den)
          (fun l => specialize (σ' ∘ c) (num l)) e E Subtype.val :=
    funext fun q => by
      show MvPolynomial.map σ' (specialize c (construct_specialized_polynomials den num e E Subtype.val q)) = _
      rw [specialize_commutes_with_ring_map, specialize_commutes_with_elimination]
  rw [map_specialize_eq] at obtain_witness_3
  have h_nonneg_2 : ∀ l, 0 ≤ h_index_construction l := by
    rintro (l | l)
    · exact g_nonzero_tau l
    · exact div_nonneg (h_log_bound_2 _) j_squared_eq_neg_one.le
  have result_component : ∀ b i, h_index_construction (.inr (.inr (.inr (b, i, true)))) ≤ char_coeff_map_range := fun b i =>
    div_le_div_of_nonneg_right (hmm b i) j_squared_eq_neg_one.le
  have house_zero_eq_zero_house_function_and_theta_polynomials := hc₀ Γ k' (by omega) p α β σ μ (specialize (σ' ∘ c) den)
      (fun l => specialize (σ' ∘ c) (num l))
    e u Subtype.val h_index_construction γ' k char_coeff_map_range witness_x ((bound γ α den g hden).1 _ _) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) h_nonneg_2 (fun l => (hP.size l).2) result_component hK le_rfl le_rfl le_rfl
        (fun l => σ' (x l)) obtain_witness_3
  have h_det_eq_3 : (Matrix.of fun b j => σ' (x (.inr (.inr (.inr (b, j, true)))))).det =
      σ' (Matrix.of mm).det := by
    rw [RingHom.map_det]
    rfl
  have eval_sigma_eq : eval (fun l => σ' (x (.inl (.inl l)))) (specialize (σ' ∘ c) den) = σ' D := h_eval_specialize_eq
  rw [eval_sigma_eq, h_det_eq_3, ← map_mul] at house_zero_eq_zero_house_function_and_theta_polynomials
  exact unit_constant_coeff_nonzero h_norm_bound_4 house_zero_eq_zero_house_function_and_theta_polynomials

end bounded_height_framework.field_jacobian_criterion_main.birational_geometry_bundle_main_estimates_and_descent
