import Proofs.spectral_sl2_analytic_2

noncomputable section
open Complex Polynomial
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace derivation_commutator_bounds
section
variable {A : Type} [Ring A] [Algebra ℂ A] {x y z : A}
def height_growth_analytic (x y : A) : Prop := x * y + y * x = 0
omit [Algebra ℂ A] in
theorem height_growth_analytic.symm (h : height_growth_analytic x y) : height_growth_analytic y x := (add_comm _ _).trans h
theorem height_growth_analytic.linear_combination_polynomials (h : height_growth_analytic x z) (k : height_growth_analytic y z) (c d : ℂ) : height_growth_analytic (c • (x + d • y)) z ∧ height_growth_analytic (c • (x - d • y)) z := by
  unfold height_growth_analytic at *
  constructor <;> simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, eq_neg_of_add_eq_zero_left h, eq_neg_of_add_eq_zero_left k] <;> module
omit [Algebra ℂ A] in
theorem height_growth_analytic.double_commutator_map (h : height_growth_analytic x z) (k : height_growth_analytic y z) : Commute (x * y) z := by
  rw [Commute, SemiconjBy, mul_assoc, eq_neg_of_add_eq_zero_left k, mul_neg, ← mul_assoc, eq_neg_of_add_eq_zero_left h, neg_mul, neg_neg, mul_assoc]
theorem height_growth_analytic.c_smul_formula (h : height_growth_analytic x x) : x * x = 0 := (smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).1 ((two_smul ℂ _).trans h)
end
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} {u : V} {v : ℕ → ℂ}
theorem height_growth_analytic.term_app {x y : V →L[ℂ] V} (h : height_growth_analytic x y) (u : V) : x (y u) = -y (x u) := eq_neg_of_add_eq_zero_left (DFunLike.congr_fun h u)
theorem ring_hom_commutes_with_aeval_auxiliary_constructions {T : V →L[ℂ] V} {μ : ℂ} (h : T u = μ • u) (p : ℂ[X]) : aeval T p u = p.eval μ • u := by
  induction p using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q a b => simp [a, b, add_smul]
  | monomial k a e => rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_apply_eq_comp, h, map_smul, e, eval_mul (q := X), eval_X, smul_smul, mul_comm]
theorem holds_operator_norm_indicator_properties (ratio_le_sum_cross : ∀ j, v j = n - 2 * j) {T : V →L[ℂ] V} {k : ℕ} (l : k ≤ n) (h : T u = v k • u) : aeval T (Lagrange.basis (Finset.range (n + 1)) v k) u = u := by
  rw [ring_hom_commutes_with_aeval_auxiliary_constructions h, Lagrange.eval_basis_self (fun a _ b _ e => by simpa [ratio_le_sum_cross] using e) (Finset.mem_range_succ_iff.2 l), one_smul]
theorem decode_list_nat {P : Fin n → V →L[ℂ] V} (i : ∀ j, P j * P j = P j) (c : ∀ j k, Commute (P j) (P k)) {F : V →L[ℂ] V} (h : ∀ u, (∀ j, P j u = u ∨ P j u = 0) → F u = 0) : F = 0 := by
  have a : ∀ (s : Finset (Fin n)) u, (∀ j ∉ s, P j u = u ∨ P j u = 0) → F u = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun u q => h u fun j => q j (by simp)
    | insert a s _ ih =>
      intro u q
      have e : ∀ j, P j (P a u) = P a (P j u) := fun j => DFunLike.congr_fun (c j a) u
      have f : P a (P a u) = P a u := DFunLike.congr_fun (i a) u
      rw [← add_sub_cancel (P a u) u, map_add, ih, ih, add_zero] <;> intro j m <;> rcases eq_or_ne j a with rfl | t
      · simp [f]
      · rcases q j (by simp [m, t]) with w | w <;> simp [e, w]
      · simp [f]
      · rcases q j (by simp [m, t]) with w | w <;> simp [e, w]
  exact ContinuousLinearMap.ext fun u => a Finset.univ u (by simp)
theorem eval_shift_hom (ratio_le_sum_cross : ∀ j, v j = n - 2 * j) {c d : Fin n → V →L[ℂ] V} (cc : ∀ j k, height_growth_analytic (c j) (c k)) (exponent_phase : ∀ j k, height_growth_analytic (d j) (d k)) (cd : ∀ j k, j ≠ k → height_growth_analytic (c j) (d k)) (one : ∀ j, c j * d j + d j * c j = 1)
    {T : V →L[ℂ] V} (hT : ∀ u, T u = (n : ℂ) • u - (2 : ℂ) • ∑ j, c j (d j u)) :
    aeval T (Lagrange.nodal (Finset.range (n + 1)) v) = 0 ∧ ∀ u, aeval T (Lagrange.basis (Finset.range (n + 1)) v 0) u = u ↔ ∀ j, d j u = 0 := by
  classical
  have e : ∀ j, d j * (c j * d j) = d j := fun j => by rw [← mul_assoc, eq_sub_of_add_eq' (one j), sub_mul, one_mul, mul_assoc, (exponent_phase j j).c_smul_formula, mul_zero, sub_zero]
  have k := fun F => decode_list_nat (F := F) (P := fun j => c j * d j) (fun j => by rw [mul_assoc, e]) fun j k => (eq_or_ne j k).elim (fun e => e ▸ .refl _) fun t =>
    ((cc j k).double_commutator_map (cd k j t.symm).symm).mul_right ((cd j k t).double_commutator_map (exponent_phase j k))
  have g : ∀ u, (∀ j, c j (d j u) = u ∨ c j (d j u) = 0) → ∃ m ≤ n, T u = v m • u ∧ (m = 0 → ∀ j, d j u = 0) := fun u q =>
    ⟨(Finset.univ.filter fun j => c j (d j u) ≠ 0).card, (Finset.card_filter_le _ _).trans (by simp), by
      rw [hT, ← Finset.sum_filter_ne_zero, Finset.sum_congr rfl fun j m => (q j).resolve_right (Finset.mem_filter.1 m).2, Finset.sum_const, ratio_le_sum_cross, sub_smul, mul_smul,
        Nat.cast_smul_eq_nsmul ℂ (Finset.card _)], fun z j => (DFunLike.congr_fun (e j) u).symm.trans (by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, not_not.1 (Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 z) (Finset.mem_univ j)), map_zero])⟩
  refine ⟨k _ fun u q => ?_, fun u => ⟨fun h j => ?_, fun h => holds_operator_norm_indicator_properties ratio_le_sum_cross n.zero_le (by simp [hT, h, ratio_le_sum_cross])⟩⟩
  · obtain ⟨m, l, a, -⟩ := g u q
    rw [ring_hom_commutes_with_aeval_auxiliary_constructions a, Lagrange.eval_nodal_at_node (Finset.mem_range_succ_iff.2 l), zero_smul]
  rw [← h]
  refine DFunLike.congr_fun (k (d j * aeval T (Lagrange.basis (Finset.range (n + 1)) v 0)) fun u q => ?_) u
  obtain ⟨m, l, a, b⟩ := g u q
  rw [mul_apply_eq_comp, ring_hom_commutes_with_aeval_auxiliary_constructions a, map_smul]
  rcases eq_or_ne 0 m with z | z
  · rw [b z.symm, smul_zero]
  · rw [Lagrange.eval_basis_of_ne z (Finset.mem_range_succ_iff.2 l), zero_smul]
theorem wt {T Y : V →L[ℂ] V} {c : ℂ} (h : T * Y - Y * T = c • Y) (u : V) : T (Y u) = Y (T u) + c • Y u := eq_add_of_sub_eq' (DFunLike.congr_fun h u)
theorem basis_repr_decomposition {Y : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} (h : ∀ k, Y (Pi.single k 1) = 0 ∧ Y (I • Pi.single k 1) = 0) : Y = 0 := ContinuousLinearMap.ext fun w => by
  have e : w = ∑ k, ((w k).re • (Pi.single k 1 : (Fin n → ℂ)) + (w k).im • I • (Pi.single k 1 : (Fin n → ℂ))) := funext fun j => by simp [Pi.single_apply, Finset.sum_add_distrib]
  rw [e]
  simp only [map_sum, map_add, map_smul, h, smul_zero, add_zero, Finset.sum_const_zero, zero_apply]
end derivation_commutator_bounds
theorem derivation_commutator_bounds.anti_complex_linear {n : ℕ} (Y : E n →L[ℝ] E n) (w : E n) : P_monotone_decreasing Y (I • w) = -I • P_monotone_decreasing Y w := by
  ext j
  simp [P_monotone_decreasing, complex_structure_I, smul_smul]
  linear_combination (2⁻¹ * Y (I • w) j) * I_mul_I
open derivation_commutator_bounds

theorem implication_chain_from_axioms : spectral_decomposition_axioms → clifford_module_axioms → eigenspace_decomposition_axioms := by
  intro pl dl n V _ _ _ G
  obtain ⟨d1, d2, -, -, -, derivation_six_is_zero, h_derivation_bound_2, -, h_derivation_result, h_derivation_bound, h_last_cond_5, measurable_pair_projections, h_measurable_proj⟩ := dl n V G
  have ii : ∀ w w', height_growth_analytic (G.term_inv w) (G.term_inv w') ∧ height_growth_analytic (G.i_component_plus w) (G.term_inv w') ∧ height_growth_analytic (G.i_component_plus w) (G.i_component_plus w') := fun w w' =>
    have p := fun X => height_growth_analytic.linear_combination_polynomials (G.ii w' X) (G.ii (I • w') X) (1 / 2) I
    ⟨(height_growth_analytic.linear_combination_polynomials (p w).2.symm (p _).2.symm _ _).2, (height_growth_analytic.linear_combination_polynomials (p w).2.symm (p _).2.symm _ _).1, (height_growth_analytic.linear_combination_polynomials (p w).1.symm (p _).1.symm _ _).1⟩
  have enumerate_c_and_d : ∀ j w, G.a j * G.term_inv w + G.term_inv w * G.a j = w j • 1 := fun j w => (d1 _ w).1.trans (congrArg (· • 1) (by
    show 1 / 2 * (w j - I * (I * w j)) = w j
    linear_combination (-1 / 2 * w j) * I_mul_I))
  have local_pairing_log : ∀ j k, G.b j * G.b' k + G.b' k * G.b j = (Pi.single k 1 : E n) j • 1 := fun j k => (d1 _ _).2.1.trans (congrArg (· • 1) (by
    by_cases e : j = k <;> simp [conjugate_clm, eval_composed_with_w_is_zero, e]
    norm_num))
  have a_anticommutes_with_b : ∀ j k, height_growth_analytic (G.a j) (G.b' k) := fun j k => (d1 _ _).2.1.trans (by
    by_cases e : j = k <;> simp [eval_composed_with_w_is_zero, e])
  have a1 : ∀ j, G.a' j * G.a j + G.a j * G.a' j = 1 := fun j => (add_comm _ _).trans ((enumerate_c_and_d j _).trans (by simp))
  have t2 : ∀ u, (G.N + G.h) u = (n : ℂ) • u - (2 : ℂ) • ∑ j, G.a' j (G.a j u) := fun u => by
    simp [clifford_module_structure.N, clifford_module_structure.h, eq_sub_of_add_eq' (a1 _), Finset.sum_add_distrib, Nat.cast_smul_eq_nsmul, two_smul]
    abel
  obtain ⟨g1, eta2_over_eta3_cubed⟩ := eval_shift_hom (v := pair_index_to_nat n) (fun _ => rfl) (c := G.b) (d := G.b') (T := G.N - G.h) (fun _ _ => G.e_anticommutation _ _) (fun _ _ => (ii _ _).2.2) (fun j k t => (local_pairing_log j k).trans (by simp [t]))
    (fun j => (local_pairing_log j j).trans (by simp)) fun u => by
      simp [clifford_module_structure.N, clifford_module_structure.h, Finset.sum_add_distrib, Nat.cast_smul_eq_nsmul, two_smul]
      abel
  obtain ⟨g2, analytic_zeta_polynomial_dependence_result⟩ := eval_shift_hom (v := pair_index_to_nat n) (fun _ => rfl) (c := G.a') (d := G.a) (fun _ _ => (ii _ _).1) (fun _ _ => G.e_anticommutation _ _) (fun j k t => height_growth_analytic.symm ((enumerate_c_and_d k _).trans (by simp [t.symm]))) a1 t2
  have vanishing_of_t_entries : G.q G.top G.top = 1 := G.q_top_top_eq_one
  have auxiliary_lie_divisor_coefficient_bound : ∀ w j, G.a j (G.term_inv w G.top) = w j • G.top := fun w j => by simpa [(h_last_cond_5 j).1] using DFunLike.congr_fun (enumerate_c_and_d j w) G.top
  refine ⟨g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, fun u h p => ?_, fun w j => ⟨auxiliary_lie_divisor_coefficient_bound w j, ((ii _ w).2.1.term_app _).trans (by rw [show G.i_component_plus _ G.top = 0 from (h_last_cond_5 j).2, map_zero, neg_zero])⟩, fun Y => ?_, fun g w => ?_⟩
  · obtain ⟨-, -, -, primrec2_pair_fst, -, -, -, power_eight_le_two_pow, -⟩ := (pl _ n _).2.2.1 g2
    have s : (G.N + G.h) (probability_x n 1 (G.N + G.h) u) = pair_index_to_nat n 1 • probability_x n 1 (G.N + G.h) u := DFunLike.congr_fun (primrec2_pair_fst 1) u
    rw [p, t2, pair_index_to_nat, sub_smul, Nat.cast_one, mul_one, sub_right_inj, smul_right_inj two_ne_zero] at s
    rw [(d1 0 _).2.2.2, sum_apply]
    refine s.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    have w : weight_data (G.N + G.h) (G.a j) 2 := by
      rw [weight_data, add_mul, mul_add, add_sub_add_comm, (h_derivation_bound_2 j).1, (h_derivation_bound_2 j).2.2.2.2.1, ← add_smul, one_add_one_eq_two]
    have f : G.a j (probability_x n 1 (G.N + G.h) u) = probability_x n 0 (G.N + G.h) (G.a j u) := DFunLike.congr_fun ((power_eight_le_two_pow _ w).2.1 0) u
    rw [p] at f
    obtain ⟨c, e⟩ := measurable_pair_projections (G.a j u) fun k => ⟨(analytic_zeta_polynomial_dependence_result _).1 f.symm k, by rw [(a_anticommutes_with_b j k).symm.term_app, h, map_zero, neg_zero]⟩
    simp [e, vanishing_of_t_entries]
  · have k : G.a_component Y G.top = ∑ j, G.e (eval_composed_with_w_is_zero j ∘L P_monotone_decreasing Y) (G.a' j G.top) := sum_apply _ _ _
    have holds_quadratic_form_packing_bounds : ∀ ξ, weight_data G.h (G.e ξ) 1 := fun ξ => by
      rw [weight_data, derivation_six_is_zero, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_sub_sub_cancel_right, d2, one_smul, ContinuousLinearMap.comp_id]
    have h0 : G.h (G.a_component Y G.top) = 0 := by
      rw [k, map_sum]
      exact Finset.sum_eq_zero fun j _ => by simp [wt (holds_quadratic_form_packing_bounds _), wt (h_derivation_bound_2 j).2.2.2.2.2.2.1, h_derivation_bound]
    have n1 : G.N (G.a_component Y G.top) = pair_index_to_nat n 1 • G.a_component Y G.top := by rw [wt (h_measurable_proj Y).1, h_derivation_result, map_smul, ← add_smul, pair_index_to_nat, Nat.cast_one, mul_one, sub_eq_add_neg]
    refine and_assoc.1 ⟨?_, fun z => basis_repr_decomposition fun l => ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | n0
      · simp [k]
      · exact ⟨holds_operator_norm_indicator_properties (v := pair_index_to_nat n) (fun _ => rfl) n0 (by simp [h0, n1]), holds_operator_norm_indicator_properties (v := pair_index_to_nat n) (fun _ => rfl) n0 (by simp [h0, n1])⟩
    suffices e : P_monotone_decreasing Y (Pi.single l 1) = 0 from ⟨e, by rw [anti_complex_linear, e, smul_zero]⟩
    ext j
    have e : G.e (eval_composed_with_w_is_zero j ∘L P_monotone_decreasing Y) G.top = 0 := by
      have := congrArg (G.a j) (k.symm.trans z)
      simpa [height_growth_analytic.term_app (x := G.a j) (G.e_anticommutation _ _), clifford_module_structure.a', auxiliary_lie_divisor_coefficient_bound, Pi.single_apply, apply_ite (G.e _)] using this
    have f := congrArg (G.q G.top) (DFunLike.congr_fun (d1 (eval_composed_with_w_is_zero j ∘L P_monotone_decreasing Y) (Pi.single l 1)).2.1 G.top)
    rw [add_apply, mul_apply_eq_comp, mul_apply_eq_comp, e, show G.i_component_plus _ G.top = 0 from (h_last_cond_5 l).2] at f
    simp only [map_zero, add_zero, smul_apply, one_apply_eq_self, map_smul, vanishing_of_t_entries, smul_eq_mul, mul_one, ContinuousLinearMap.comp_apply, anti_complex_linear] at f
    replace f : 0 = 1 / 2 * (P_monotone_decreasing Y (Pi.single l 1) j + I * (-I * P_monotone_decreasing Y (Pi.single l 1) j)) := f
    show P_monotone_decreasing Y (Pi.single l 1) j = 0
    linear_combination -f + (1 / 2 * P_monotone_decreasing Y (Pi.single l 1) j) * I_mul_I
  have e : ∀ j k, G.a j (G.b k (G.term_inv w G.top)) = -(w j • G.b k G.top) := fun j k => by rw [height_growth_analytic.term_app (x := G.a j) (y := G.b k) (G.e_anticommutation _ _), auxiliary_lie_divisor_coefficient_bound, map_smul]
  simp only [clifford_module_structure.L, smul_apply, sum_apply, mul_apply_eq_comp, e, smul_neg, Finset.sum_neg_distrib, neg_smul,
    Finset.sum_smul, smul_smul, mul_comm (w _)]
  rw [Finset.sum_comm]
end ideal_saturation_main_theorems.spectral_sl2_analytic
