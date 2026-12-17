module
public import Proofs.height_bound_assembly

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions NumberField Module diophantine_approximation_height_bounds Height
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)

theorem gate_condition_prop_holds : gate_condition_prop := by
  intro h_intro_11 h_gamma_2 h_param_25 term_ebuhix γ Φ B _ _ _ s 𝓜 I hs h_c_param h_param_22 δ hδ C
  obtain ⟨D, c₀, hdc_2⟩ := h_intro_11 γ Φ B s 𝓜 hs
  obtain ⟨l, hl⟩ : ∃ l : ℕ, ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ :=
    ⟨⌈(((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2) / δ⌉₊, by rw [← div_le_iff₀ hδ]; exact Nat.le_ceil _⟩
  obtain ⟨n, W, k, hn, h_witness_13⟩ := hdc_2 l
  obtain ⟨e, he⟩ := h_gamma_2 γ Φ B s 𝓜 I h_c_param h_param_22 n k hn C
  refine ⟨e, fun d _ r hr => ?_⟩
  obtain ⟨ρ', h_one_le_rho, h_rho_valid⟩ := he {κ | κ.pos_def_separated_adjoint_bounded l c₀ W (W * d + 1)} l D (max k (W * d + 1)) d
    (2 * Fintype.card Φ * d * max C 0 + 1) (h_param_25 Φ B s l c₀ W (W * d + 1)) (h_witness_13 (W * d + 1) I h_c_param) r hr
  have h_num_ne_zero : (0 : ℝ) < ((W * d + 1 : ℕ) : ℝ) := by positivity
  refine ⟨min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)), lt_min h_one_le_rho (by positivity), ?_⟩
  intro F _ _ hd J c t ϑ v h_extra_83 h_hypothesis_6 hc h_threshold_pos frame_derivative_formula h_analytic_5 hW h_applied_3 a b h_intro_16
  have gaussian_theta_chain : IsUnit (ring_hom_from_pq c t 𝓜.dl) := isUnit_iff_ne_zero.2 h_analytic_5
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (h_c_param F c t ϑ v h_hypothesis_6 gaussian_theta_chain hW h_applied_3).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', witness_exists_3⟩ :=
    term_ebuhix γ Φ B s 𝓜 l D c₀ W (W * d + 1) (Nat.succ_pos _) F v a b hInv
  rw [hd] at witness_exists_3
  have moller_column_decomposition : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have hm0 : 0 < min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) := lt_min h_one_le_rho (by positivity)
  have monomial_in_a : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) ≤ 1 / ((W * d + 1 : ℕ) : ℝ) := min_le_right _ _
  have hA1 : 1 / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one h_num_ne_zero]; exact_mod_cast Nat.succ_pos _
  have cardinality_bound_4 : 1 ≤ min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J := by linarith
  have left_kernel_of_one_minus_eps : 1 ≤ J := by
    by_contra h
    have h := not_le.mp h
    nlinarith [mul_pos hm0 (sub_pos.2 h)]
  have one_le_h : ∀ f, logHeight₁ (v f) ≤ d * max C 0 * J := by
    intro f
    have h := frame_derivative_formula f
    simp only [diophantine_approximation_height_bounds.ht, hd] at h
    have moller_character_formula : (0 : ℝ) < d := by linarith
    rw [div_le_iff₀ moller_character_formula] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_nonneg (by linarith : (0 : ℝ) ≤ J) moller_character_formula.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * d * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * max C 0 * J := Finset.sum_le_sum fun f _ => one_le_h f
      _ = Fintype.card Φ * d * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_log_height_nonneg_4 : (0 : ℝ) ≤ Fintype.card Φ * d * max C 0 * J := by
    have := le_max_right C 0; positivity
  have zero_character_bounded_denominator : (0 : ℝ) ≤ (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) := by positivity
  have integral_valued_implies_bounded_denominator : (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one h_num_ne_zero]; push_cast; linarith
  have analytic_approx : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) ≤
      3 * (Fintype.card Φ * d * max C 0 * J) := by
    have e1 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) := by ring
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_right hH zero_character_bounded_denominator]
  have iterated_tower_bounds_2 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    have zero_le_w_mul_d : (0 : ℝ) ≤ W * d := by positivity
    have h1 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤
        W * d * (min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J) := mul_le_mul_of_nonneg_left h_extra_83 zero_le_w_mul_d
    have h2 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J ≤ 1 / ((W * d + 1 : ℕ) : ℝ) * J :=
      mul_le_mul_of_nonneg_right monomial_in_a (by linarith)
    have h3 : (W : ℝ) * d * (1 / ((W * d + 1 : ℕ) : ℝ) * J) =
        (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) * J := by ring
    nlinarith [mul_le_mul_of_nonneg_left h2 zero_le_w_mul_d, mul_le_mul_of_nonneg_right integral_valued_implies_bounded_denominator (by linarith : (0 : ℝ) ≤ J)]
  have nonneg_product_2 : (0 : ℝ) ≤ d * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left h_intro_16 (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl nonneg_product_2
  have det_diophantine := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine h_rho_valid F hd J c t ϑ v u a' b' (h_extra_83.trans ?_) h_hypothesis_6 (fun g => (hc g).trans ?_) h_threshold_pos frame_derivative_formula ?_ h_analytic_5 hW h_applied_3
    (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · intro j
    refine (hu j).trans ?_
    linarith
  · have hsplit : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ) +
        (1 + Real.log |(discr F : ℝ)|)) = (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) +
        (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) := by ring
    rw [hsplit] at witness_exists_3
    have j_le_dj : J ≤ d * J := by nlinarith
    linarith

end bounded_height_framework.V.height_bound_assembly
