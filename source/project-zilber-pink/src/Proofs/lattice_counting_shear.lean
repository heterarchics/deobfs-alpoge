module
public import Proofs.matrix_sieve_construction
public import Proofs.cone_module_symmetry
public import Proofs.fiber_counting_variance
public import Proofs.additive_combinatorics_sieve_15
public import Proofs.rational_approx_sum_existence
public import Proofs.noncollision_extension_bounds
public import Proofs.submodule_coloring_predicate

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
namespace galois_sieve_regularity

theorem threshold_monotone {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {τ τ' : ℝ} {E : σ → saturation_set → ZMod m}
    {V : σ → saturation_set → ℤ} (h : valid_modular_assignment τ E V) (hτ : τ ≤ τ') : valid_modular_assignment τ' E V :=
  ⟨h.1, fun α => (h.2 α).trans hτ⟩

theorem fin2_eq_vec_cons {X : Type} (F : Fin 2 → X) : F = ![F 0, F 1] := by
  funext α
  fin_cases α <;> rfl

def shear_equiv_lower {m : ℕ} (β : (ZMod m)ˣ) : (Fin 2 → ZMod m) ≃ (Fin 2 → ZMod m) where
  toFun x := ![(β : ZMod m) * x 1 + 1 * x 0, -x 1]
  invFun y := ![y 0 + (β : ZMod m) * y 1, -y 1]
  left_inv x := by
    funext α
    fin_cases α <;> simp <;> ring
  right_inv y := by
    funext α
    fin_cases α <;> simp <;> ring

def shear_equiv_upper {m : ℕ} (β : (ZMod m)ˣ) : (Fin 2 → ZMod m) ≃ (Fin 2 → ZMod m) where
  toFun x := ![x 0, (β : ZMod m) * x 1 + 1 * x 0]
  invFun y := ![y 0, ((β⁻¹ : (ZMod m)ˣ) : ZMod m) * (y 1 - y 0)]
  left_inv x := by
    funext α
    fin_cases α <;> simp [← mul_assoc]
  right_inv y := by
    funext α
    fin_cases α <;> simp [← mul_assoc]


theorem existence_of_good_bound_galois_sieve_regularity (w : main_construction_data_additive_combinatorics_sieve) {ω : prime_weight_structure} {S G : ℝ} (hreg : ultrafilter_growth_data ω S G) {n : ℕ} {V : Fin 2 → saturation_set → ℤ}
    {q lattice_reindexing_linear_maps : ℕ} [NeZero q] (hR : field_condition_prop ω S n V q lattice_reindexing_linear_maps) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    averaging_step w ω S G n V := by
  obtain ⟨⟨U, hU, hV0⟩, ⟨g, hg0, hg1⟩, h_t_2⟩ := hR
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hS, h_s_upper_bound, h_log_nonneg_28, hΛ⟩ := id hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_zero_locus_nonzero : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans h_s_upper_bound
  have hG : (100 : ℝ) ≤ G := hS.trans h_zero_locus_nonzero
  have h_min_spec : (0 : ℝ) < G := by linarith
  have kernel_nonzero : ω.S.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have h1 := ω.gaussian_sum_one_dim_bound
    rw [hem, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P₀, hP₀⟩ := kernel_nonzero
  have h_sum_nonneg_8 : lattice_reindexing_linear_maps ≠ 0 := by
    rintro rfl
    exact (h_t_2 P₀ hP₀).1 (dvd_zero _)
  have h_loc_zero : Loc (V 0) := by
    rw [hV0]
    exact hU.1.comp fun x => (x.val : ℤ)
  have loc_v_one : Loc (V 1) := by
    have hL := ((h_loc_zero.loc_action g).pair_height_add h_loc_zero).comp fun p : ℤ × ℤ => (p.1 - p.2) / (lattice_reindexing_linear_maps : ℤ)
    convert hL using 1
    funext o
    have h1 := congrFun hg0 o
    simp only [Function.comp_apply, pair_height_add] at h1 ⊢
    rw [h1, add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by exact_mod_cast h_sum_nonneg_8)]
  have hloc : ∀ α, Loc (V α) := by
    intro α
    fin_cases α
    · exact h_loc_zero
    · exact loc_v_one
  have hab : ∀ α, decreasing_truncated_sequence_prop n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ α m μ, ((![a, c] α m μ : ℝ≥0) : ℝ) ≤ S := by
    intro α m μ
    fin_cases α
    · exact haS m μ
    · exact (NNReal.coe_le_coe.2 (hca m μ)).trans (haS m μ)
  have hcard : ((Fintype.card (Fin 2) : ℕ) : ℝ) ≤ S := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (fun _ => ![a, c]) := ⟨fun P _ => ⟨hab, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩, hcard, hn⟩
  have h_poly_comb_prop : ∀ P ∈ ω.S, ∃ E : Fin 2 → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment (delta_i S) E V := by
    intro P hP
    obtain ⟨E, hE, -⟩ := (h_t_2 P hP).2
    exact ⟨E, hE⟩
  choose! E hE using h_poly_comb_prop
  have homogeneous_component_preserved_under_move := main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.move hst hloc h g
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, hfe, hfy⟩ := h
  obtain ⟨y₂, f₂, hy₂, term_mulyca, h_component_4, h_homogeneous_5⟩ := homogeneous_component_preserved_under_move
  have half_r_s_eq : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hyh := hy.smul w.f_prime_additive (1 / 2 : ℝ≥0)
  have half_smul := hy₂.smul w.f_prime_additive (1 / 2 : ℝ≥0)
  rw [half_r_s_eq] at hyh half_smul
  have det_diophantine : S ^ 3 + 1 ≤ S ^ 4 := by
    have h3 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ hS1
    nlinarith [show S ^ 4 = S * S ^ 3 by ring]
  have cube_le_g : S ^ 3 ≤ G := (pow_le_pow_right₀ hS1 (by norm_num : 3 ≤ 50)).trans h_s_upper_bound
  have h_lambda_nonneg_3 : G ^ 10 ≤ ω.Λ := (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ G) (by norm_num : 10 ≤ 1000)).trans hΛ
  obtain ⟨z, hz, -, obtain_decomp⟩ := rational_approximation_sum_existence w.f_prime_additive ω (S := G) (δ := G⁻¹) hG (by rw [one_div])
    (inv_le_one_of_one_le₀ (by linarith)) (by linarith : 1 / 2 * S ^ 3 ≤ G) (by linarith : 1 / 2 * S ^ 3 ≤ G)
    (by linarith : 1 / 2 * B ≤ G) (by linarith : 1 / 2 * B ≤ G) h_lambda_nonneg_3 hyh half_smul
  have hb : decreasing_truncated_sequence_prop n (average_of_sequences a c) := average_preserves_property ha hc
  have h_lin_indep_5 : ∀ m μ, ((average_of_sequences a c m μ : ℝ≥0) : ℝ) ≤ S := by
    intro m μ
    have h1 := haS m μ
    have h2 : ((c m μ : ℝ≥0) : ℝ) ≤ S := (NNReal.coe_le_coe.2 (hca m μ)).trans h1
    simp only [average_of_sequences, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
    linarith
  have h_cong_lift : chain_and_tails_property ω S n (fun _ => ![average_of_sequences a c, average_of_sequences a c]) V := by
    refine ⟨hloc, hcard, fun P hP => ⟨?_, ?_, hn P hP, E P, hE P hP⟩⟩
    · intro α
      fin_cases α <;> exact hb
    · intro α m μ
      fin_cases α <;> exact h_lin_indep_5 m μ
  have g_nonzero_tau : 0 ≤ delta_i S := by unfold delta_i; positivity
  have hτ1 : 3 * delta_i S ≤ 1 := by
    have : delta_i S ≤ 1 / 100 := by
      unfold delta_i
      have hi : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
      calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
        _ ≤ 1 / 100 := by simpa using hi
    linarith
  have hx0 : (0 : ℝ) ≤ S⁻¹ := by positivity
  have hx1 : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
  have filtered_filtration : G⁻¹ ≤ S⁻¹ ^ 9 := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num : 9 ≤ 50)).trans h_s_upper_bound)
  have h_j_bound_2 : S⁻¹ ^ 9 + 1 / 2 * S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 := by
    have pow_eq_3 : S⁻¹ ^ 9 ≤ S⁻¹ ^ 4 := pow_le_pow_of_le_one hx0 (by linarith) (by norm_num)
    have h42 : S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 * (1 / 100) ^ 2 := by
      rw [show S⁻¹ ^ 4 = S⁻¹ ^ 2 * S⁻¹ ^ 2 by ring]
      gcongr
    nlinarith [pow_nonneg hx0 2]
  have key : ∀ P ∈ ω.S,
      dist (w.A.field_map P z) (w.A.field_map P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.A.field_map P ((1 / 2 : ℝ≥0) • y₂)) ≤ G⁻¹ →
      dist (w.A.field_map P z) (w.cone_module_from_family P n ![average_of_sequences a c, average_of_sequences a c] (E P)) ≤ (f P + f₂ P) / 2 + S⁻¹ ^ 2 := by
    intro P hP element_in_b
    have h_card_bound_6 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P hP
    have h_conjugation := hE P hP
    set E₀ := E P 0 with h_disjoint_surj_3
    set E₁ := E P 1 with h_approx_condition
    have ep_eq_vec_cons : E P = ![E₀, E₁] := fin2_eq_vec_cons _
    have trunc_error_bound_2 : proper_analytic_action_data fun o α => ![E₀, E₁] α o := by rw [← ep_eq_vec_cons]; exact h_conjugation.1
    have hunit : IsUnit ((lattice_reindexing_linear_maps : ℕ) : ZMod ((P : ℕ) ^ n)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd P.2).2 (h_t_2 P hP).1).symm
    set β := hunit.unit with h_degree_bound_31
    have hβ : (β : ZMod ((P : ℕ) ^ n)) = (lattice_reindexing_linear_maps : ZMod ((P : ℕ) ^ n)) := hunit.unit_spec
    set w_target : saturation_set → ZMod ((P : ℕ) ^ n) := fun o => (β : ZMod ((P : ℕ) ^ n)) * E₁ o + 1 * E₀ o with det_w_nonzero
    have d1 : dist (w.A.field_map P y) (w.cone_module_from_family P n ![a, c] ![E₀, w_target]) ≤ f P := by
      rw [invariant_under_affine_substitution w h_card_bound_6 ha hc (fun m μ => hca m μ) trunc_error_bound_2 β 1, ← ep_eq_vec_cons]
      exact hfy P hP (E P) h_conjugation
    set G' : Fin 2 → saturation_set → ZMod ((P : ℕ) ^ n) := fun α => loc_action g (E P α) with hG'
    have h_exists_subgroup : valid_modular_assignment (delta_i S) G' (fun α => loc_action g (V α)) := property_preserved_under_map_cone_module_symmetry_and_averaging h_conjugation hloc g
    have apply_main_result := h_homogeneous_5 P hP G' h_exists_subgroup
    set F' : Fin 2 → saturation_set → ZMod ((P : ℕ) ^ n) := ![w_target, fun o => -E₁ o] with hF'
    have h_proper_analytic_16 : proper_analytic_action_data fun o α => F' α o := by
      have h1 := trunc_error_bound_2.comp (equiv_is_measurable (shear_equiv_lower β))
      convert h1 using 1
      funext o α
      fin_cases α <;> rfl
    have hvm : ∀ o, loc_action g (V 0) o = V 0 o + (lattice_reindexing_linear_maps : ℤ) * V 1 o := fun o => congrFun hg0 o
    have h_reindexed_neg : ∀ o, loc_action g (V 1) o = -V 1 o := fun o => congrFun hg1 o
    have hpr : ∀ α, probability_x (fun o => G' α o ≠ F' α o) ≤ 3 * delta_i S := by
      have cons_le_sum_pairs := h_exists_subgroup.2 0
      have hv1 := h_exists_subgroup.2 1
      have he0 := h_conjugation.2 0
      have he1 := h_conjugation.2 1
      intro α
      fin_cases α
      · have hsub := (weight_data_structure_analytic_structural_axioms.measure_subadditivity_union (A := fun o => G' 0 o ≠ F' 0 o)
          (B := fun o => G' 0 o ≠ real_span_lie _ (loc_action g (V 0)) o)
          (C := fun o => E P 0 o ≠ real_span_lie _ (V 0) o ∨ E P 1 o ≠ real_span_lie _ (V 1) o) fun o ho => by
            by_contra hno
            simp only [not_or, not_not] at hno
            obtain ⟨h1, h2, h3⟩ := hno
            apply ho
            rw [h1]
            simp only [real_span_lie, hvm, hF', det_w_nonzero, Matrix.cons_val_zero] at h2 h3 ⊢
            rw [show E₀ o = _ from h2, show E₁ o = _ from h3, hβ]
            push_cast
            ring).trans (add_le_add le_rfl (weight_data_structure_analytic_structural_axioms.measure_subadditivity_union fun o ho => ho))
        simp only [Fin.zero_eta, Fin.isValue] at hsub ⊢
        linarith
      · have hsub := (weight_data_structure_analytic_structural_axioms.measure_subadditivity_union (A := fun o => G' 1 o ≠ F' 1 o)
          (B := fun o => G' 1 o ≠ real_span_lie _ (loc_action g (V 1)) o)
          (C := fun o => E P 1 o ≠ real_span_lie _ (V 1) o) fun o ho => by
            by_contra hno
            simp only [not_or, not_not] at hno
            obtain ⟨h1, h3⟩ := hno
            apply ho
            rw [h1]
            simp only [real_span_lie, h_reindexed_neg, hF', Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] at h3 ⊢
            rw [show E₁ o = _ from h3]
            push_cast
            ring)
        simp only [Fin.mk_one, Fin.isValue] at hsub ⊢
        linarith
    have h_dist_le_bound : dist (w.cone_module_from_family P n ![a, c] G') (w.cone_module_from_family P n ![a, c] F') ≤ S⁻¹ ^ 4 := by
      have log_witness_bound : 0 ≤ (n : ℝ) * Real.log P :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
      have hM := w.distance_bound_via_agreement P hab homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_exists_subgroup.1 h_proper_analytic_16 (τ' := 3 * delta_i S) (by linarith) hτ1 hpr
      have hk := cubic_quartic_inequality (τ' := 3 * delta_i S) (h := (n : ℝ) * Real.log P) hS (by linarith)
        (by linarith) log_witness_bound (hn P hP)
      have hκ : 0 ≤ sqrt_three_tau_power_plus_tau_h (3 * delta_i S) (n * Real.log P) := Real.sqrt_nonneg _
      have hmul : 4 * S * ((Fintype.card (Fin 2) : ℕ) : ℝ) * sqrt_three_tau_power_plus_tau_h (3 * delta_i S) (n * Real.log P) ≤
          4 * S * S * sqrt_three_tau_power_plus_tau_h (3 * delta_i S) (n * Real.log P) := by
        have h0 : 0 ≤ 4 * S * sqrt_three_tau_power_plus_tau_h (3 * delta_i S) (n * Real.log P) := mul_nonneg (by linarith) hκ
        have h_iter_le : ((Fintype.card (Fin 2) : ℕ) : ℝ) ≤ S := by simp; linarith
        nlinarith
      exact hM.trans (hmul.trans hk)
    have cone_module_swap : w.cone_module_from_family P n ![a, c] F' = w.cone_module_from_family P n ![c, a] ![E₀, w_target] := by
      have hs := invariant_under_affine_substitution w h_card_bound_6 ha hc (fun m μ => hca m μ) h_proper_analytic_16 β 1
      have h_sum_elim_eq : (fun o => (β : ZMod ((P : ℕ) ^ n)) * (fun o => -E₁ o) o + 1 * w_target o) = E₀ := by
        funext o
        simp only [det_w_nonzero]
        ring
      rw [h_sum_elim_eq] at hs
      rw [hF', ← hs, symmetric_in_swap w h_card_bound_6]
    have d2 : dist (w.A.field_map P y₂) (w.cone_module_from_family P n ![c, a] ![E₀, w_target]) ≤ f₂ P + S⁻¹ ^ 4 := by
      rw [← cone_module_swap]
      exact (dist_triangle _ _ _).trans (add_le_add apply_main_result h_dist_le_bound)
    have h_transfer_witness : proper_analytic_action_data fun o α => ![E₀, w_target] α o := by
      have h1 := trunc_error_bound_2.comp (equiv_is_measurable (shear_equiv_upper β))
      convert h1 using 1
      funext o α
      fin_cases α <;> rfl
    have h_sieve_weight_2 := half_scaled_average_identity w h_card_bound_6 ha hc h_transfer_witness
    have hT : w.cone_module_from_family P n ![average_of_sequences a c, average_of_sequences a c] (E P) =
        w.cone_module_from_family P n ![average_of_sequences a c, average_of_sequences a c] ![E₀, w_target] := by
      rw [ep_eq_vec_cons, invariant_under_affine_substitution w h_card_bound_6 hb hb (fun _ _ => le_rfl) trunc_error_bound_2 β 1]
    rw [hT, ← h_sieve_weight_2]
    calc dist (w.A.field_map P z) ((1 / 2 : ℝ≥0) • w.cone_module_from_family P n ![a, c] ![E₀, w_target] ⊞₂
          (1 / 2 : ℝ≥0) • w.cone_module_from_family P n ![c, a] ![E₀, w_target])
        ≤ dist (w.A.field_map P z) (w.A.field_map P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.A.field_map P ((1 / 2 : ℝ≥0) • y₂)) +
          dist (w.A.field_map P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.A.field_map P ((1 / 2 : ℝ≥0) • y₂))
            ((1 / 2 : ℝ≥0) • w.cone_module_from_family P n ![a, c] ![E₀, w_target] ⊞₂ (1 / 2 : ℝ≥0) • w.cone_module_from_family P n ![c, a] ![E₀, w_target]) :=
          dist_triangle _ _ _
      _ ≤ G⁻¹ + (dist (w.A.field_map P ((1 / 2 : ℝ≥0) • y)) ((1 / 2 : ℝ≥0) • w.cone_module_from_family P n ![a, c] ![E₀, w_target]) +
          dist (w.A.field_map P ((1 / 2 : ℝ≥0) • y₂)) ((1 / 2 : ℝ≥0) • w.cone_module_from_family P n ![c, a] ![E₀, w_target])) :=
          add_le_add element_in_b (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _)
      _ = G⁻¹ + (1 / 2 * dist (w.A.field_map P y) (w.cone_module_from_family P n ![a, c] ![E₀, w_target]) +
          1 / 2 * dist (w.A.field_map P y₂) (w.cone_module_from_family P n ![c, a] ![E₀, w_target])) := by
          rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, normed_smul_metric_space.dist_smul_nnreal, normed_smul_metric_space.dist_smul_nnreal, half_r_s_eq]
      _ ≤ G⁻¹ + (1 / 2 * f P + 1 / 2 * (f₂ P + S⁻¹ ^ 4)) := by gcongr
      _ ≤ (f P + f₂ P) / 2 + S⁻¹ ^ 2 := by linarith
  have h_g_nonneg : ∀ P, 0 ≤ (f P + f₂ P) / 2 := fun P => by
    have := rational_in_zmultiples_implies_zero P
    have := term_mulyca P
    positivity
  have independent_on_Z : ∑ P ∈ ω.S, ω.w P * ((f P + f₂ P) / 2) ≤ e := by
    have h1 : ∑ P ∈ ω.S, ω.w P * ((f P + f₂ P) / 2) =
        (∑ P ∈ ω.S, ω.w P * f P + ∑ P ∈ ω.S, ω.w P * f₂ P) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [h1]
    linarith
  have h_witness_20 : 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + G⁻¹ ≤ S ^ 7 := by
    have h1 : G⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h2 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have h_approx_bound_6 : ω.weight_exception_sum_bound (S⁻¹ ^ 9) fun P =>
      dist (w.A.field_map P z) (w.cone_module_from_family P n ((fun _ => ![average_of_sequences a c, average_of_sequences a c]) P) (E P)) ≤
        (f P + f₂ P) / 2 + S⁻¹ ^ 2 :=
    prime_weight_structure.weight_exception_sum_bound.mono ω obtain_decomp filtered_filtration fun P hP element_in_b => key P hP element_in_b.1
  have sieve_main_bound : ∀ P ∈ ω.S, valid_modular_assignment (4 * delta_i S) (E P) V := fun P hP => threshold_monotone (hE P hP) (by linarith)
  have hfin := w.main_counting_simplified hreg h_cong_lift hz h_witness_20 E sieve_main_bound h_g_nonneg (by linarith) independent_on_Z h_approx_bound_6
  refine hfin.mono ?_ ?_
  · have h_log_nonneg_29 : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
    have h1 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
    have h2 : (10 : ℝ) ^ 4 * (1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G ≤ S ^ 2 * S ^ 4 * S := by
      have h3 : 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1 ≤ S ^ 4 := by linarith
      gcongr
    have h4 : S ^ 2 * S ^ 4 * S ≤ S ^ 30 := by
      rw [show S ^ 2 * S ^ 4 * S = S ^ 7 by ring]
      exact pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  · have h1 : 0 ≤ 1 / S := by positivity
    have h2 : (2 : ℝ) / S = 2 * (1 / S) := by ring
    linarith


end galois_sieve_regularity
end additive_combinatorics_sieve
