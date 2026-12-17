module
public import Proofs.schwarz_lemma_wronskian_bound
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.adjugate_derivation_axiom_system
open NumberField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open Fintype (card)

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩

private theorem interpolation_degree_monotone {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : valuation_data_diophantine_approximation_framework_2 K F} {e e' : ℕ}
    (h : e ≤ e') (hz : exponent_bound_membership e' y z) : exponent_bound_membership e y z := fun f hf => hz f (approximation_monotone_in_degree_approximation_ring_operations h hf)

private theorem val_agrees_with_phi_valuation_filtration_derivatives {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by
  simp [valuation_data_diophantine_approximation_framework_2.val, hx]

private theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 0 = 0 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (zero_mem _)]; exact map_zero z.φ

private theorem valuation_nonzero_implies_nonzero_adjugate_derivation_axiom_system {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {x : K}
    (h : z.val x ≠ 0) : x ≠ 0 := by
  rintro rfl; exact h (valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations z)

private theorem rel_inv_eq_inv_val {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {x : K} (hx : x ∈ z.A)
    (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, inv_zero]
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [val_agrees_with_phi_valuation_filtration_derivatives z hx, val_agrees_with_phi_valuation_filtration_derivatives z hx', ← map_mul]
    have h1 : (⟨x, hx⟩ * ⟨x⁻¹, hx'⟩ : z.A) = 1 := Subtype.ext (mul_inv_cancel₀ h0)
    rw [h1, map_one]

private theorem nonarchimedean_factorial_implies_natural_value {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    {M N : ℕ} (hM : w (M.factorial : F) = 1) (hN : 0 < N) (hNM : N ≤ M) : w (N : F) = 1 := by
  have hle : ∀ n : ℕ, w (n : F) ≤ 1 := fun n =>
    IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hw
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hN hNM
  have hmul : w (N : F) * w (k : F) = 1 := by rw [← map_mul, ← Nat.cast_mul, ← hk, hM]
  refine le_antisymm (hle N) ?_
  nlinarith [hle k, w.nonneg (k : F), w.nonneg (N : F)]

private theorem abs_val_nonneg {F : Type} [Field F] (w : AbsoluteValue F ℝ) (n : ℕ) : 0 ≤ defect_quantity w n := by
  unfold defect_quantity; split_ifs <;> positivity

private theorem auxiliary_seq_monotone {F : Type} [Field F] (w : AbsoluteValue F ℝ) {m n : ℕ} (h : m ≤ n) :
    defect_quantity w m ≤ defect_quantity w n := by
  unfold defect_quantity; split_ifs
  · exact le_rfl
  · exact_mod_cast h

private theorem derivation_element_height_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) (left_kernel_of_one_minus_eps : wronskian_height_bound G^[4]) {E : alg_indep_data_algebraic_independence_bounding}
    {g s : ℕ} {D : Fin s → Derivation ℚ E.K E.K} {τ : Fin s → E.K} (b : Fin s) {f : E.K} (e_le_tau_pow : card E.τ ≤ g)
    (hs : s ≤ g) (hD : ∀ a i, bounded_dependence_with_constant g E.y (D a (E.y i))) (hτ : ∀ a, bounded_dependence_with_constant (G g) E.y (τ a))
    (hf : bounded_dependence_with_constant (G g) E.y f) :
    bounded_dependence_with_constant (G^[6] g) E.y (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b f) ∧ bounded_dependence_with_constant (G^[7] g) E.y (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b f)⁻¹ := by
  have hg : g ≤ G g := (hG.lower_tail_sup g).le
  have det_ratio_eq : ∀ u : Fin s → E.K, (∀ a, bounded_dependence_with_constant (G g) E.y (u a)) →
      bounded_dependence_with_constant (G^[5] g) E.y (wronskian_determinant_diophantine_approximation_framework_2_2 D u) ∧ bounded_dependence_with_constant (G^[5] g) E.y (wronskian_determinant_diophantine_approximation_framework_2_2 D u)⁻¹ := fun u hu =>
    left_kernel_of_one_minus_eps E (G g) s D u (e_le_tau_pow.trans hg) (hs.trans hg) (fun a i => approximation_monotone_in_degree_approximation_ring_operations hg (hD a i)) hu
  have bound_monotone_exponent : ∀ a, bounded_dependence_with_constant (G g) E.y (Function.update τ b f a) := by
    intro a
    rcases eq_or_ne a b with rfl | h
    · rwa [Function.update_self]
    · rw [Function.update_of_ne h]; exact hτ a
  have nonzero_weight_existence_main_implication_chains_2 : G^[6] g = G (G^[5] g) := Function.iterate_succ_apply' G 5 g
  have h_weight_2 : G^[7] g = G (G^[6] g) := Function.iterate_succ_apply' G 6 g
  have hρ : bounded_dependence_with_constant (G^[6] g) E.y (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b f) := by
    rw [derivation_wronskian_ratio_adjugate_derivation_axiom_system, div_eq_mul_inv, nonzero_weight_existence_main_implication_chains_2]
    exact (hL.1 E (G^[5] g) _ _ (det_ratio_eq _ bound_monotone_exponent).1 (det_ratio_eq τ hτ).2).2.1
  exact ⟨hρ, by rw [h_weight_2]; exact (hL.1 E _ _ _ hρ hρ).2.2.2.1⟩

theorem main_result_17 : axiom_e_twelfth_power_schwarz_variant := by
  intro G hG hL hC mem_v main_result_ref left_kernel_of_one_minus_eps E g s γ _ c D τ b hc hs hD hτ h_analytic_transcendence F _ _ z w hz hzJ h_w_lt_one x gen_is_alg hx
  have hg : g ≤ G g := (hG.lower_tail_sup g).le
  have hA : ∀ {i : ℕ} {f : E.K}, i ≤ 12 → bounded_dependence_with_constant (G^[i] g) E.y f → f ∈ z.A := fun hi hf =>
    hz _ (approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_monotone_in_exponent_height_bounds_transfer hi le_rfl) hf)
  have hsize := fun f (hf : bounded_dependence_with_constant (G g) E.y f) =>
    derivation_element_height_bound hG hL left_kernel_of_one_minus_eps b hc.1 hs hD (fun a => (hτ a).2) hf
  obtain ⟨hρ, h_roots_3⟩ := hsize x (approximation_monotone_in_degree_approximation_ring_operations hg hx)
  have h_rho_eval_nonzero : derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b x ∈ z.A := hA (by norm_num) hρ
  have h_inv_in_z_a : (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b x)⁻¹ ∈ z.A := hA (by norm_num) h_roots_3
  let S : Set E.K := {f | f ∈ gen c ∧ bounded_dependence_with_constant (G g) E.y f}
  have hS : ∀ f : S, f.1 ∈ gen c ∧ bounded_dependence_with_constant (G g) E.y f.1 := fun f => f.2
  have h_extra_hypothesis := hC E (G g) (hc.1.trans hg)
  have h_finite_2 : S.Finite := h_extra_hypothesis.1.subset fun f hf => hf.2
  let _ : Fintype S := h_finite_2.fintype
  have h_encard_le_card : card S ≤ G^[2] g := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard (fun f hf => hf.2) h_extra_hypothesis.1).trans h_extra_hypothesis.2
  have h7 : ∀ {i : ℕ}, i ≤ 7 → G^[i] g ≤ G^[7] g := fun hi => hG.iterate_monotone_in_exponent_height_bounds_transfer hi le_rfl
  have e_le_tau_pow : card E.τ ≤ G^[7] g := hc.1.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 7 g)
  have h_ratio_in_oval : ∀ f : S, bounded_dependence_with_constant (G^[7] g) E.y (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b f) := fun f =>
    approximation_monotone_in_degree_approximation_ring_operations (h7 (by norm_num)) (hsize f.1 (hS f).2).1
  have opaque_ten_hypothesis_implication_chain : G^[8] g = G (G^[7] g) := Function.iterate_succ_apply' G 7 g
  have hgen : exponent_bound_membership (G (G^[7] g)) E.y z := by
    rw [← opaque_ten_hypothesis_implication_chain]; exact interpolation_degree_monotone (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl) hz
  have h_factorial_bound_3 : ∀ {N : ℕ}, N ≤ G (G^[7] g) → N ≤ G^[12] g := fun h =>
    h.trans (by rw [← opaque_ten_hypothesis_implication_chain]; exact hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl)
  have complex_sign_to_zmod2 : ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
      ∀ strict : Prop, (∀ f : S, valuation_integrality_condition_adjugate_derivation_axiom_system O strict (algebraMap E.K _ (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b f)) (algebraMap E.K _ f)) →
        valuation_integrality_condition_adjugate_derivation_axiom_system O strict (algebraMap E.K _ (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b x)) (algebraMap E.K _ x) :=
    fun O hO strict h => main_result_ref E g s γ c D τ b hc h_analytic_transcendence O hO strict
      (fun f hf bilinear_form_sub_left => h ⟨f, (⟨hf, bilinear_form_sub_left⟩ : f ∈ gen c ∧ bounded_dependence_with_constant (G g) E.y f)⟩) x gen_is_alg hx
  have gen_frame_properties : ∃ N : ℕ, 0 < N ∧ N ≤ G^[12] g ∧
      w (N : F) * w (z.val (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b x)) ≤ defect_quantity w (G^[12] g) := by
    by_cases h0 : z.val (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b x) = 0
    · refine ⟨1, one_pos, by have := hG.sum_le_iterate_bound 12 g; omega, ?_⟩
      rw [h0, map_zero, mul_zero]; exact abs_val_nonneg w _
    have kernel_nonzero : derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b x ≠ 0 := valuation_nonzero_implies_nonzero_adjugate_derivation_axiom_system z h0
    have hr0 : algebraMap E.K (AlgebraicClosure E.K) (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b x) ≠ 0 := (map_ne_zero _).2 kernel_nonzero
    obtain ⟨N, hN, valuation_bound_submodule_2, k, hk⟩ := mem_v E (G^[7] g) S Unit (fun f => derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b f)
      (fun _ => (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b x)⁻¹)
      ⟨e_le_tau_pow, h_encard_le_card.trans (h7 (by norm_num)), h_ratio_in_oval⟩
      ⟨e_le_tau_pow, by rw [Fintype.card_unit]; have := hG.sum_le_iterate_bound 7 g; omega, fun _ => h_roots_3⟩
      (fun O hO ha => ⟨(), by
        have hr := (complex_sign_to_zmod2 O hO False fun f => ⟨(O.valuation_le_one_iff _).2 (ha f), fun h => h.elim⟩).1
        rw [map_inv₀]
        exact (O.valuation.one_le_val_iff (inv_ne_zero hr0)).2 (by rwa [inv_inv])⟩)
      F z w hgen (fun f => (h_w_lt_one f.1 (hS f).1 (hS f).2).1)
    rw [rel_inv_eq_inv_val z h_rho_eval_nonzero h_inv_in_z_a, map_inv₀] at hk
    have hpos : 0 < w (z.val (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b x)) := w.pos h0
    refine ⟨N, valuation_bound_submodule_2, h_factorial_bound_3 hN, ?_⟩
    calc w (N : F) * w (z.val (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b x))
        ≤ defect_quantity w (G (G^[7] g)) * (w (z.val (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b x)))⁻¹ * w (z.val (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b x)) :=
          mul_le_mul_of_nonneg_right hk hpos.le
      _ = defect_quantity w (G (G^[7] g)) := inv_mul_cancel_right₀ hpos.ne' _
      _ ≤ defect_quantity w (G^[12] g) := auxiliary_seq_monotone w (h_factorial_bound_3 le_rfl)
  refine ⟨gen_frame_properties, fun hna hfac hx1 hτ1 => ?_⟩
  have hs1 : ∀ n : ℝ, defect_quantity w n = 1 := fun n => by simp [defect_quantity, hna]
  obtain ⟨N, valuation_bound_submodule_2, hNM, h_beta_nat_multiple⟩ := gen_frame_properties
  rw [hs1, nonarchimedean_factorial_implies_natural_value w hna hfac valuation_bound_submodule_2 hNM, one_mul] at h_beta_nat_multiple
  refine lt_of_le_of_ne h_beta_nat_multiple fun rho_cont_diff => ?_
  have kernel_nonzero : derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b x ≠ 0 :=
    valuation_nonzero_implies_nonzero_adjugate_derivation_axiom_system z fun h => by rw [h, map_zero] at rho_cont_diff; exact zero_ne_one rho_cont_diff
  have coord_ne_zero : x ≠ 0 := valuation_nonzero_implies_nonzero_adjugate_derivation_axiom_system z fun h => by rw [h, map_zero] at hx1; exact zero_ne_one hx1
  have hxA : x ∈ z.A := hA (i := 0) (by norm_num) hx
  have hxi : bounded_dependence_with_constant (G g) E.y x⁻¹ := (hL.1 E g x x hx hx).2.2.2.1
  have inv_x_in_z_a : x⁻¹ ∈ z.A := hA (i := 1) (by norm_num) hxi
  have hfi : ∀ f : S, bounded_dependence_with_constant (G^[2] g) E.y (f : E.K)⁻¹ := fun f =>
    (hL.1 E (G g) f f (hS f).2 (hS f).2).2.2.2.1
  let a : S ⊕ Unit ⊕ Unit ⊕ Unit → E.K := Sum.elim (fun f => derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b f)
    (Sum.elim (fun _ => x) (Sum.elim (fun _ => x⁻¹) fun _ => (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b x)⁻¹))
  let small : S → E.K := fun f =>
    if w (z.val f) = 1 then derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹
  have hFa : E.good_tuple_structure_truncated_gauge_approximation (G^[7] g) a := by
    refine ⟨e_le_tau_pow, ?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_unit]
      have h3 := hG.sum_le_iterate_bound 3 g
      have := hG.c_plus_8_le_C (i := 3) (x := card S) (y := 3) (h_encard_le_card.trans (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl))
        (by omega)
      have h4 : G^[3 + 1] g ≤ G^[7] g := h7 (by norm_num)
      omega
    · rintro (f | _ | _ | _)
      · exact h_ratio_in_oval f
      · exact approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 7 g) hx
      · exact approximation_monotone_in_degree_approximation_ring_operations (h7 (i := 1) (by norm_num)) hxi
      · exact h_roots_3
  have h_norm_bound : E.good_tuple_structure_truncated_gauge_approximation (G^[7] g) small := by
    refine ⟨e_le_tau_pow, h_encard_le_card.trans (h7 (by norm_num)), fun f => ?_⟩
    show bounded_dependence_with_constant (G^[7] g) E.y
      (if w (z.val f) = 1 then derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹)
    split_ifs
    · exact h_ratio_in_oval f
    · exact approximation_monotone_in_degree_approximation_ring_operations (h7 (i := 1) (by norm_num)) (hS f).2
    · exact approximation_monotone_in_degree_approximation_ring_operations (h7 (by norm_num)) (hfi f)
  have h_val_subring_prop : ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
      (∀ i, algebraMap E.K _ (a i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E.K _ (small k)) := by
    intro O hO ha
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    have hmem : ∀ i, O.valuation (algebraMap E.K _ (a i)) ≤ 1 := fun i => (O.valuation_le_one_iff _).2 (ha i)
    have hxv : O.valuation (algebraMap E.K _ x) = 1 := by
      refine le_antisymm (hmem (.inr (.inl ()))) ((O.valuation.one_le_val_iff ((map_ne_zero _).2 coord_ne_zero)).2 ?_)
      rw [← map_inv₀]; exact hmem (.inr (.inr (.inl ())))
    have h_scaled_variance : 1 ≤ O.valuation (algebraMap E.K _ (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b x)) := by
      refine (O.valuation.one_le_val_iff ((map_ne_zero _).2 kernel_nonzero)).2 ?_
      rw [← map_inv₀]; exact hmem (.inr (.inr (.inr ())))
    have hunit : ∀ f : S, valuation_integrality_condition_adjugate_derivation_axiom_system O True (algebraMap E.K _ (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b f)) (algebraMap E.K _ f) := by
      intro f
      refine ⟨hmem (.inl f), fun _ hf1 => ?_⟩
      have hk : O.valuation (algebraMap E.K _
          (if w (z.val f) = 1 then derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹)) < 1 :=
        cubic_diophantine_bound_for_helper_fn f
      split_ifs at hk
      · exact hk
      · exact absurd hf1 hk.ne
      · rw [map_inv₀, map_inv₀, hf1, inv_one] at hk; exact absurd hk (lt_irrefl 1)
    exact absurd h_scaled_variance (not_le.2 ((complex_sign_to_zmod2 O hO True hunit).2 trivial hxv))
  have hwa : ∀ i, w (z.val (a i)) ≤ 1 := by
    rintro (f | _ | _ | _)
    · exact (h_w_lt_one f.1 (hS f).1 (hS f).2).1
    · exact hx1.le
    · show w (z.val x⁻¹) ≤ 1
      rw [rel_inv_eq_inv_val z hxA inv_x_in_z_a, map_inv₀, hx1, inv_one]
    · show w (z.val (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b x)⁻¹) ≤ 1
      rw [rel_inv_eq_inv_val z h_rho_eval_nonzero h_inv_in_z_a, map_inv₀, rho_cont_diff, inv_one]
  obtain ⟨N', hN', nat_between_bounds, k, hk⟩ := mem_v E (G^[7] g) _ S a small hFa h_norm_bound h_val_subring_prop F z w hgen hwa
  rw [hs1, nonarchimedean_factorial_implies_natural_value w hna hfac nat_between_bounds (h_factorial_bound_3 hN'), one_mul] at hk
  have hlt : w (z.val (small k)) < 1 := by
    show w (z.val
      (if w (z.val k) = 1 then derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b k else if w (z.val k) < 1 then k else (k : E.K)⁻¹)) < 1
    split_ifs with h1 h2
    · exact (h_w_lt_one k.1 (hS k).1 (hS k).2).2 h1 hτ1
    · exact h2
    · rw [rel_inv_eq_inv_val z (hA (i := 1) (by norm_num) (hS k).2) (hA (by norm_num) (hfi k)), map_inv₀]
      exact inv_lt_one_of_one_lt₀ (lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1))
  exact absurd hk (not_le.2 hlt)

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.adjugate_derivation_axiom_system
