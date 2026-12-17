import Proofs.valuation_log_winding
import Proofs.padic_valuation_approx

noncomputable section
namespace bounded_height_framework.valuation_derivation_framework
open bounded_height_framework.derivation_valuation_complex Classical
namespace valuation_approximation_graph

section section_context_3
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : full_covering_structure l D} {j : A.I}
  {a ρ : PadicAlgCl p} {o : Bool} {w : Valuation F Γ}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem valuation_condition_def_valuation_approximation_graph.of_target {c : K} (h : valuation_condition_def_valuation_approximation_graph c a ρ o) {x y : ℝ} (hx : x < ‖ρ‖) (hy : ‖ρ‖ < y) : ∃ r > 0, x ≤ r ∧ r ≤ y ∧
    (if o then ‖ρ‖ < r else r < ‖ρ‖) ∧ ∀ τ : K, min r ‖ρ‖ < ‖τ‖ → ‖τ‖ < max r ‖ρ‖ → good_sequence_properties c a τ ∧
      if o then ‖ρ‖ < ‖τ‖ ∧ ‖τ‖ < y else x < ‖τ‖ ∧ ‖τ‖ < ‖ρ‖ := by
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have d := h.2.2
  cases o
  · rw [if_neg Bool.false_ne_true] at d
    have hc : (if ‖c‖ < ‖a‖ then ‖ρ‖ / 2 else max ‖c‖ (‖ρ‖ / 2)) < ‖ρ‖ := by
      split_ifs with h'
      exacts [half_lt_self p0, max_lt ((lt_max_iff.1 d.2).resolve_left h') (half_lt_self p0)]
    have h0 : 0 < (if ‖c‖ < ‖a‖ then ‖ρ‖ / 2 else max ‖c‖ (‖ρ‖ / 2)) := by
      split_ifs
      exacts [half_pos p0, lt_max_of_lt_right (half_pos p0)]
    have hm := max_lt hx hc
    refine ⟨_, lt_max_of_lt_right h0, le_max_left x _, (hm.trans hy).le, hm, fun τ t t' => ?_⟩
    rw [min_eq_left hm.le, max_lt_iff] at t
    rw [max_eq_right hm.le] at t'
    refine ⟨⟨h.1, norm_pos_iff.1 (h0.trans t.2), t'.trans_le d.1, ?_⟩, t.1, t'⟩
    have := t.2
    split_ifs at this with h'
    exacts [lt_max_of_lt_left h', lt_max_of_lt_right ((le_max_left _ _).trans_lt this)]
  · rw [if_pos rfl] at d
    have hm := lt_min hy d.1
    refine ⟨_, p0.trans hm, (hx.trans hm).le, min_le_left _ _, hm, fun τ t t' => ?_⟩
    rw [min_eq_right hm.le] at t
    rw [max_eq_left hm.le, lt_min_iff] at t'
    exact ⟨h.sc_filter t t'.2, t, t'.1⟩

variable (A j) in
theorem dirichlet_like_property (hc : A.c j ≠ 0) (h : good_sequence_properties (A.c j) 0 ρ) (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir)
    (h0 : S.base_valuation = (A.H j).v 0 ρ) (hw : log_valuation_approximation A j 0 ρ o (S.w d)) : approximation_data_structure_inner_product_convergence S d := by
  obtain ⟨kappa_witness, h_nonneg_expression, hst⟩ := A.nondegeneracy_valuation j
  simp only [if_neg hc] at hst
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have hd : valuation_condition_def_valuation_approximation_graph (A.c j) 0 ρ o := ⟨h.1, h.2.1, by
    split_ifs
    exacts [⟨h.2.2.1, h.2.2.2.le⟩, ⟨h.2.2.1.le, h.2.2.2⟩]⟩
  have hconst : ∀ t : K, t ≠ 0 → log_cubed_bound (S.w d (ι t)) = Real.log ‖t‖ := fun t _ => by rw [S.size, h0, (A.H j).norm]
  have hbound : ∀ g : F, g ≠ 0 → ∀ τ : K, ‖((valuation_int_part (S.w d g) : ℤ) : K)‖ ≠ ‖τ‖ → D g / g - ι (kappa_witness * τ) ≠ 0 ∧
      Real.log (‖kappa_witness‖ * max ‖((valuation_int_part (S.w d g) : ℤ) : K)‖ ‖τ‖) ≤ log_cubed_bound (S.w d (D g / g - ι (kappa_witness * τ))) := by
    intro g hg τ hτ
    obtain ⟨P, Q, hs, -⟩ := (A.H j).split g hg
    obtain ⟨n1, norm_of_two_eq_half⟩ := derivation_structure_something.aeval_ratio_close_to_one_nonzero _ _ g P Q (hs 0 ρ h)
    obtain ⟨ε, e, -, product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, a1, a2⟩ := derivation_structure_something.weighted_degree_locally_constant P (fun e => n1 (by simp [e])) _ p0
    obtain ⟨ε', e', -, k1', action_intertwines_real, g23_has_valuation_one, product_le_exponential⟩ := derivation_structure_something.weighted_degree_locally_constant Q (fun e => norm_of_two_eq_half (by simp [e])) _ p0
    have m0 := lt_min e e'
    obtain ⟨k, k', dom⟩ : ∃ k k', ∀ t : ℝ, (if o then ‖ρ‖ < t ∧ t < ‖ρ‖ + min ε ε' else ‖ρ‖ - min ε ε' < t ∧ t < ‖ρ‖) →
        derivation_structure_something.strict_dominant_coeff_at_k P t k ∧ derivation_structure_something.strict_dominant_coeff_at_k Q t k' := by
      have l1 := min_le_left ε ε'
      have height_2_decomposition := min_le_right ε ε'
      cases o
      · exact ⟨product_le_c_m_sq_one_le_cm, action_intertwines_real, fun t ⟨t1, t2⟩ => ⟨a2 t (by linarith) t2, product_le_exponential t (by linarith) t2⟩⟩
      · exact ⟨product_le_c_m_sq_both_le_m, k1', fun t ⟨t1, t2⟩ => ⟨a1 t t1 (by linarith), g23_has_valuation_one t t1 (by linarith)⟩⟩
    obtain ⟨r, sum_three_permuted_u_equals_one, -, -, r1, r2⟩ := hd.of_target (sub_lt_self _ m0) (lt_add_of_pos_right _ m0)
    have e1 := (hw.mv_to_adjoin h.2.1 hg (n := (k : ℤ) - k') sum_three_permuted_u_equals_one r1 fun σ t1 t2 => ⟨(r2 σ t1 t2).1,
      (derivation_structure_something.germ_val_of_ratio_polynomials (A.H j).tovaluation_family_structure σ (r2 σ t1 t2).1 g P Q (hs 0 σ (r2 σ t1 t2).1) k k'
        (dom _ (r2 σ t1 t2).2).1 (dom _ (r2 σ t1 t2).2).2).trans (by push_cast; rfl)⟩).2
    have hn : ‖((valuation_int_part (S.w d g) : ℤ) : K)‖ = ‖(((k : ℤ) - k' : ℤ) : K)‖ := by
      rw [e1]
      split_ifs
      exacts [by rw [Int.cast_neg, norm_neg], rfl]
    rw [hn] at hτ ⊢
    have ev : set_indicator_representation (A.c j) 0 ρ o fun σ => D g / g - ι (kappa_witness * τ) ≠ 0 ∧
        Real.log (‖kappa_witness‖ * max ‖(((k : ℤ) - k' : ℤ) : K)‖ ‖τ‖) ≤ log_cubed_bound ((A.H j).v 0 σ (D g / g - ι (kappa_witness * τ))) := by
      refine ⟨|Real.log r - Real.log ‖ρ‖|, abs_pos.2 (sub_ne_zero.2 fun e => ?_), fun σ s t1 t2 => ?_⟩
      · rw [Real.log_injOn_pos sum_three_permuted_u_equals_one p0 e] at r1
        simp at r1
      have s0 : 0 < ‖σ‖ := norm_pos_iff.2 s.2.1
      have : min r ‖ρ‖ < ‖σ‖ ∧ ‖σ‖ < max r ‖ρ‖ := by
        cases o
        · rw [abs_of_neg (sub_neg.2 (Real.log_lt_log sum_three_permuted_u_equals_one r1)), abs_lt] at t2
          exact ⟨min_lt_of_left_lt ((Real.log_lt_log_iff sum_three_permuted_u_equals_one s0).1 (by linarith [t2.1])), lt_max_of_lt_right t1⟩
        · rw [abs_of_pos (sub_pos.2 (Real.log_lt_log p0 r1)), abs_lt] at t2
          exact ⟨min_lt_of_right_lt t1, lt_max_of_lt_left ((Real.log_lt_log_iff s0 sum_three_permuted_u_equals_one).1 (by linarith [t2.2]))⟩
      have half_rank := dom _ (r2 σ this.1 this.2).2
      exact derivation_structure_something.derivation_log_bound (A.H j).tovaluation_family_structure kappa_witness h_nonneg_expression hst σ s g hg P Q (hs 0 σ s) k k' half_rank.1 half_rank.2 τ hτ
    obtain ⟨-, -, -, x0, -⟩ := ev.eventually_near_rho_witness h
    refine ⟨x0, not_lt.1 fun hlt => ?_⟩
    generalize D g / g - ι (kappa_witness * τ) = x at *
    generalize Real.log (‖kappa_witness‖ * max ‖(((k : ℤ) - k' : ℤ) : K)‖ ‖τ‖) = L at *
    have char_coeff_map_range : set_indicator_representation (A.c j) 0 ρ o fun σ =>
        |Real.log ‖σ‖ - Real.log ‖ρ‖| < (L - log_cubed_bound (S.w d x)) / (|(valuation_int_part (S.w d x) : ℝ)| + 1) :=
      ⟨_, by have := sub_pos.2 hlt; positivity, fun _ _ _ t => t⟩
    obtain ⟨σ, -, t, ⟨c1, c2⟩, matrix_divisibility_implies_subspace_preservation⟩ := ((ev.ramsey_and char_coeff_map_range).ramsey_and (hw x x0)).eventually_near_rho_witness h
    have four_element_fin_vector := (lt_div_iff₀ (by positivity)).1 c2
    have shifted_cl_index := c1.2
    rw [matrix_divisibility_implies_subspace_preservation] at shifted_cl_index
    nlinarith [neg_abs_le (valuation_int_part (S.w d x) : ℝ)]
  refine ⟨kappa_witness, h_nonneg_expression, fun g hg => ⟨?_, ?_⟩⟩
  · by_cases hm : valuation_int_part (S.w d g) = 0
    · rw [hm]
      simp
    have minpoly_nat_degree_ne_zero : ((valuation_int_part (S.w d g) : ℤ) : PadicAlgCl p) ≠ 0 := Int.cast_ne_zero.2 hm
    have h0 : ‖((valuation_int_part (S.w d g) : ℤ) : PadicAlgCl p)‖ ≠ ‖(0 : PadicAlgCl p)‖ := by
      rw [norm_zero]
      exact norm_ne_zero_iff.2 minpoly_nat_degree_ne_zero
    obtain ⟨kernel_nonzero_3, hle⟩ := hbound g hg 0 h0
    simp only [mul_zero, map_zero, sub_zero, norm_zero] at kernel_nonzero_3 hle
    have e1 : ((valuation_int_part (S.w d g) : ℤ) : F) * algebraMap (PadicAlgCl p) F kappa_witness =
        algebraMap (PadicAlgCl p) F (((valuation_int_part (S.w d g) : ℤ) : PadicAlgCl p) * kappa_witness) := by
      rw [map_mul, map_intCast]
    have main_conjunction_third_group_holds : ((valuation_int_part (S.w d g) : ℤ) : PadicAlgCl p) * kappa_witness ≠ 0 := mul_ne_zero minpoly_nat_degree_ne_zero h_nonneg_expression
    rw [e1, derivation_structure_something.derivation_val_le_iff_unit_le S d
      ((_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).2 main_conjunction_third_group_holds) kernel_nonzero_3, hconst _ main_conjunction_third_group_holds, norm_mul]
    rw [max_eq_left (norm_nonneg _)] at hle
    rwa [mul_comm]
  · intro κ hκ
    have hκ' : κ ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.map_zero] at hκ
      exact absurd hκ (not_lt.2 zero_le)
    have comp_algebra_map : algebraMap (PadicAlgCl p) F κ ≠ 0 := (_root_.map_ne_zero _).2 hκ'
    have h_forall_z : ‖((valuation_int_part (S.w d g) : ℤ) : PadicAlgCl p)‖ = ‖κ / kappa_witness‖ := by
      by_contra kernel_nonzero_3
      obtain ⟨hx, hle⟩ := hbound g hg (κ / kappa_witness) kernel_nonzero_3
      rw [mul_div_cancel₀ _ h_nonneg_expression] at hx hle
      have hle' : S.base_valuation (algebraMap (PadicAlgCl p) F κ) ≤
          S.base_valuation (D g / g - algebraMap (PadicAlgCl p) F κ) := by
        rw [derivation_structure_something.derivation_val_le_iff_unit_le S d comp_algebra_map hx, hconst κ hκ']
        refine le_trans ?_ hle
        apply Real.log_le_log (norm_pos_iff.2 hκ')
        have h2 : ‖κ‖ = ‖kappa_witness‖ * ‖κ / kappa_witness‖ := by
          rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 h_nonneg_expression)]
        rw [h2]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
      exact absurd hκ (not_lt.2 hle')
    have minpoly_nat_degree_ne_zero : ((valuation_int_part (S.w d g) : ℤ) : PadicAlgCl p) ≠ 0 := by
      intro h
      rw [h, norm_zero, eq_comm, norm_eq_zero] at h_forall_z
      exact div_ne_zero hκ' h_nonneg_expression h_forall_z
    have main_conjunction_third_group_holds : ((valuation_int_part (S.w d g) : ℤ) : PadicAlgCl p) * kappa_witness ≠ 0 := mul_ne_zero minpoly_nat_degree_ne_zero h_nonneg_expression
    have hnorm : ‖((valuation_int_part (S.w d g) : ℤ) : PadicAlgCl p) * kappa_witness‖ = ‖κ‖ := by
      rw [norm_mul, h_forall_z, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 h_nonneg_expression)]
    have e1 : ((valuation_int_part (S.w d g) : ℤ) : F) * algebraMap (PadicAlgCl p) F kappa_witness =
        algebraMap (PadicAlgCl p) F (((valuation_int_part (S.w d g) : ℤ) : PadicAlgCl p) * kappa_witness) := by
      rw [map_mul, map_intCast]
    have hm0 : algebraMap (PadicAlgCl p) F (((valuation_int_part (S.w d g) : ℤ) : PadicAlgCl p) * kappa_witness)
        ≠ 0 := (_root_.map_ne_zero _).2 main_conjunction_third_group_holds
    rw [e1]
    apply le_antisymm
    · rw [derivation_structure_something.derivation_val_le_iff_unit_le S d hm0 comp_algebra_map, hconst _ main_conjunction_third_group_holds, hconst _ hκ', hnorm]
    · rw [derivation_structure_something.derivation_val_le_iff_unit_le S d comp_algebra_map hm0, hconst _ main_conjunction_third_group_holds, hconst _ hκ', hnorm]
end section_context_3

end valuation_approximation_graph

end bounded_height_framework.valuation_derivation_framework
