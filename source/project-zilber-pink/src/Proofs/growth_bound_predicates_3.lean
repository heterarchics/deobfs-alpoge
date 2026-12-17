import Proofs.analytic_diophantine_approx
import Proofs.ackermann_growth_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.polynomial_analytic_approximation
open MvPolynomial Matrix fast_growing_bounds_algebraic.gl_scaling_invariance Set
open scoped Classical
variable {s a a' r j j' k : ℕ} {ζ : V s} {F : ℕ → ℕ} {R R' : ℕ} {ρ ρ' : ℝ}

section
variable {κ : Type} {P Q : MvPolynomial κ ℂ}
theorem base_case_polynomial : is_algebraic_relation ζ 1 (1 : MvPolynomial κ ℂ) := ⟨1, ⟨by simp, fun m => by rw [coeff_one]; split_ifs <;> simp⟩, by simp⟩
theorem mul_variable_step (h : is_algebraic_relation ζ R P) (i : κ) : is_algebraic_relation ζ (R + 1) (P * X i) := by
  obtain ⟨P, ⟨d, c⟩, rfl⟩ := h
  refine ⟨P * X (.inr i), ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega), fun m => ?_⟩, by simp⟩
  rw [coeff_mul_X']
  split_ifs
  · exact (c _).trans (Nat.cast_le.2 R.le_succ)
  · rw [abs_zero]; positivity
theorem subtraction_step (h : is_algebraic_relation ζ R P) (k : is_algebraic_relation ζ R' Q) : is_algebraic_relation ζ (R + R') (P - Q) := by
  obtain ⟨P, ⟨d, c⟩, rfl⟩ := h
  obtain ⟨Q, ⟨d', c'⟩, rfl⟩ := k
  refine ⟨P - Q, ⟨(totalDegree_sub _ _).trans (by omega), fun m => ?_⟩, by simp⟩
  rw [coeff_sub, Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (c m) (c' m))
theorem radius_monotone (h : is_algebraic_relation ζ R P) (l : R ≤ R') : is_algebraic_relation ζ R' P :=
  let ⟨P, ⟨d, c⟩, e⟩ := h; ⟨P, ⟨d.trans l, fun m => (c m).trans (Nat.cast_le.2 l)⟩, e⟩
theorem variable_radius_two (i : κ) : is_algebraic_relation ζ 2 (X i : MvPolynomial κ ℂ) := one_mul (X i : MvPolynomial κ ℂ) ▸ mul_variable_step base_case_polynomial i
end
theorem ball_subset_of_radius_le (l : ρ ≤ ρ') : subspace_data_structure ρ a ⊆ subspace_data_structure ρ' a := fun _ h j => ⟨(h j).1, (h j).2.trans_le l⟩
theorem compact_in_large_ball : monotone_predicate_le a ⊆ subspace_data_structure 1000 a := fun _ h j => ⟨(h j).1, (h j).2.trans_lt (by norm_num)⟩
theorem probability_x (i : Fin a) (x : V a) : AnalyticAt ℂ (fun y : V a => y i) x := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt x
theorem iInf_mem_x {f : V a → V r} {x : V a} : AnalyticAt ℂ f x ↔ ∀ i, AnalyticAt ℂ (f · i) x := analyticAt_pi_iff (f := fun i x => f x i)
theorem component_x {φ : V a → V r} (p : is_good_map ζ R ρ φ) (i : Fin r) : is_vanishing_on_set ζ R (subspace_data_structure ρ a) (φ · i) := by
  obtain ⟨-, -, m, -, f, -, g, e⟩ := p
  obtain ⟨l, e⟩ := e i
  obtain ⟨Q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := g l
  exact ⟨Q, q_bracket_bound, pm_identity, fun x hx => by simpa only [e x hx] using ev_negation_identity x hx⟩
theorem covering_criterion {S : Set (V r)} {Q : ∀ a, (V a → V r) → Prop} {ι : Type} [Fintype ι] (c : Fintype.card ι ≤ R) (d : ι → ℕ)
    (φ : ∀ i, V (d i) → V r) (h1 : ∀ i, big_bruhat_decomposition_data ζ R 1000 (φ i)) (h2 : ∀ p ∈ S, ∃ i, Q _ (φ i) ∧ ∃ x ∈ monotone_predicate_le (d i), φ i x = p) : auxiliary_structure_for_height_bound ζ R S Q := by
  let e := (Fintype.equivFin {i // Q _ (φ i)}).symm
  refine ⟨_, (Fintype.card_subtype_le _).trans c, fun n => d (e n).1, fun n => φ (e n).1, fun n => ⟨h1 _, (e n).2⟩, fun p hp => ?_⟩
  obtain ⟨i, q, x⟩ := h2 p hp
  obtain ⟨n, hn⟩ := e.surjective ⟨i, q⟩
  obtain rfl : i = (e n).1 := by rw [hn]
  exact ⟨n, x⟩

structure H (ζ : V s) (F : ℕ → ℕ) (R : ℕ) : Prop where
  (cmp : composition_compatibility) (unit : commuting_scaling_property) (minimizer_stability : lipschitz_bound_statement) (ref : submodule_matrix_factorization) (ord : power_series_order_bound) (L : good_growth_bound ζ F) (B : growth_param_conditions R)
namespace H
variable (h : H ζ F R) {φ : V a → V r} {ψ : V a' → V a} {S S' : Set (V r)} {Q Q' : ∀ a, (V a → V r) → Prop} {x : ℕ}
include h
theorem le (p : x ≤ F^[j] R) (l : j ≤ k := by omega) : x ≤ F^[k] R :=
  p.trans (Function.monotone_iterate_of_id_le (fun y => (base_three_property_automorphism_valuation_transfer le_rfl).trans (h.L.to_onnf_abbrev.le y)) l R)
theorem tower_one_lower_bound (j : ℕ) : growth_param_conditions (F^[j] R) := h.le (j := 0) h.B
theorem approx_star {i : ℕ} (p : x ≤ A i (F^[j] R)) (l : j + 1 ≤ k := by omega) (e : i ≤ 9 := by decide) : x ≤ F^[k] R :=
  h.le (((up p e).trans (h.L.to_onnf_abbrev.le _)).trans_eq (Function.iterate_succ_apply' F j R).symm) l
theorem on {P : ∀ {s : ℕ}, V s → ℕ → ℕ → Prop} (p : is_pull_family k P) (j : ℕ) : P ζ (F^[j] R) (F^[k + j] R) :=
  (Function.iterate_add_apply F k j R).symm ▸ p s ζ F _ h.L (h.tower_one_lower_bound j)
theorem analytic (p : is_good_map ζ (F^[j] R) ρ φ) : AnalyticOnNhd ℂ φ (subspace_data_structure ρ a) := (h.on h.cmp j a r ρ φ p).1
theorem homogenize_with_none (p : is_good_map ζ (F^[j] R) ρ φ) (l : j ≤ k := by omega) : is_good_map ζ (F^[k] R) ρ φ := (h.on h.cmp j a r ρ φ p).2.1 _ _ (h.le le_rfl l) le_rfl
theorem definable_x (p : big_bruhat_decomposition_data ζ (F^[j] R) ρ φ) (l : j ≤ k := by omega) : big_bruhat_decomposition_data ζ (F^[k] R) ρ φ := ⟨h.homogenize_with_none p.1 l, p.2⟩
theorem unit_conjugate (p : big_bruhat_decomposition_data ζ (F^[j] R) ρ φ) (q : big_bruhat_decomposition_data ζ (F^[j] R) ρ' ψ) (m : MapsTo ψ (subspace_data_structure ρ' a') (subspace_data_structure ρ a)) : big_bruhat_decomposition_data ζ (F^[4 + j] R) ρ' (φ ∘ ψ) :=
  ⟨(h.on h.cmp j a r ρ φ p.1).2.2.1 _ _ _ q.1 m, fun x hx => by
    rw [fderiv_comp x (h.analytic p.1 _ (m hx)).differentiableAt (h.analytic q.1 x hx).differentiableAt]
    exact (p.2 _ (m hx)).comp (q.2 x hx)⟩
theorem scaling_factor_existence {r' : ℕ} (p : is_good_map ζ (F^[j] R) ρ φ) (l : r' ≤ F^[j] R) (f : V a → V r') (P : Fin r' → MvPolynomial (Option (Fin r)) ℂ)
    (n : AnalyticOnNhd ℂ f (subspace_data_structure ρ a)) (z : ∀ i, is_algebraic_relation ζ 9 (P i))
    (e : ∀ x ∈ subspace_data_structure ρ a, ∀ i, (box_sum_over_finite_set (P i) (φ x)).eval (f x i) = 0 ∧ (box_sum_over_finite_set (P i) (φ x)).derivative.eval (f x i) ≠ 0) : is_good_map ζ (F^[4 + j] R) ρ f :=
  (h.on h.cmp j a r ρ φ p).2.2.2.2 r' l f P n fun i => ⟨radius_monotone (z i) (le_trans (by decide) (h.tower_one_lower_bound j)), fun x hx => e x hx i⟩
theorem monotone_sub (p : auxiliary_structure_for_height_bound ζ (F^[j] R) S Q) (hs : S' ⊆ S) (hq : ∀ a ψ, Q a ψ → Q' a ψ) (l : j ≤ k := by omega) : auxiliary_structure_for_height_bound ζ (F^[k] R) S' Q' :=
  let ⟨n, hn, d, φ, h1, h2⟩ := p
  ⟨n, h.le hn l, d, φ, fun i => ⟨h.definable_x (h1 i).1 l, hq _ _ (h1 i).2⟩, fun p hp => h2 p (hs hp)⟩
theorem bind_2 {ι : Type} [Fintype ι] (c : Fintype.card ι ≤ F^[j] R) (d : ι → ℕ) (χ : ∀ i, V (d i) → V r)
    (h1 : ∀ i, big_bruhat_decomposition_data ζ (F^[j] R) ρ (χ i)) (W : ∀ i a, (V a → V (d i)) → Prop)
    (hc : ∀ i, auxiliary_structure_for_height_bound ζ (F^[j] R) (monotone_predicate_le (d i)) fun a ψ => MapsTo ψ (subspace_data_structure 1000 a) (subspace_data_structure ρ (d i)) ∧ W i a ψ)
    (hp : ∀ p ∈ S, ∃ i, ∃ z ∈ monotone_predicate_le (d i), χ i z = p ∧ ∀ a ψ, MapsTo ψ (subspace_data_structure 1000 a) (subspace_data_structure ρ (d i)) → W i a ψ → ∀ x ∈ monotone_predicate_le a, ψ x = z →
      Q a (χ i ∘ ψ)) : auxiliary_structure_for_height_bound ζ (F^[4 + j] R) S Q := by
  choose n hn b ψ h2 h3 using hc
  refine covering_criterion (ι := Σ i, Fin (n i)) (h.approx_star (le_trans ?_ (filter_mul_step (j := 0) (h.tower_one_lower_bound j) c le_rfl))) (fun q => b q.1 q.2) (fun q => χ q.1 ∘ ψ q.1 q.2)
    (fun q => h.unit_conjugate (h1 _) (h2 _ _).1 (h2 _ _).2.1) fun p hs => ?_
  · rw [Fintype.card_sigma]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => (Fintype.card_fin _).trans_le (hn i)
  · obtain ⟨i, z, hz, rfl, e⟩ := hp p hs
    obtain ⟨m, x, hx, rfl⟩ := h3 i z hz
    exact ⟨⟨i, m⟩, e _ _ (h2 _ _).2.1 (h2 _ _).2.2 x hx rfl, x, hx, rfl⟩
theorem to_nat_primrec (j : ℕ) : (1 : ℝ) ≤ F^[j] R := Nat.one_le_cast.2 (le_trans (by decide) (h.tower_one_lower_bound j))
theorem iterate_R_ge_two (j : ℕ) : 1 + 1 / (F^[j] R : ℝ) ≤ 2 := by linarith [(div_le_one (one_pos.trans_le (h.to_nat_primrec j))).2 (h.to_nat_primrec j)]
theorem lipschitz_approximation_2 (l : a ≤ F^[j] R) : auxiliary_structure_for_height_bound ζ (F^[4 + (3 + j)] R) (monotone_predicate_le a) fun a' ψ => MapsTo ψ (subspace_data_structure 1000 a') (subspace_data_structure (1 + 1 / F^[j] R) a) ∧
    ∀ x ∈ subspace_data_structure 1000 a', ∀ y ∈ subspace_data_structure 1000 a', ∀ q : V a → ℂ, AnalyticOnNhd ℂ q (subspace_data_structure (1 + 1 / F^[j] R) a) →
      (∀ z ∈ subspace_data_structure (1 + 1 / F^[j] R) a, ‖q z‖ ≤ F^[j] R) → ‖q (ψ x) - q (ψ y)‖ < 1 / 2 := by
  obtain ⟨n, hn, d, χ, h1, h2⟩ := h.on h.ref j a l
  refine h.bind_2 (ρ := 1000) ((Fintype.card_fin n).trans_le (h.le hn)) d χ (fun i => h.definable_x (h1 i).1) (fun i a ψ => MapsTo ψ (subspace_data_structure 1000 a) (subspace_data_structure 2 (d i)) ∧
    ∀ x ∈ subspace_data_structure 1000 a, ∀ y ∈ subspace_data_structure 1000 a, ‖ψ x - ψ y‖ ≤ 1 / F^[2 + j] R) (fun i => h.monotone_sub (h.on h.ref (2 + j) _ (h.le (h1 i).1.1.1)) subset_rfl
      fun _ _ m => ⟨m.1.mono_right (ball_subset_of_radius_le ((h.iterate_R_ge_two _).trans (by norm_num))), m.1.mono_right (ball_subset_of_radius_le (h.iterate_R_ge_two _)), m.2⟩) fun p hp => ?_
  obtain ⟨i, z, hz, e⟩ := h2 p hp
  refine ⟨i, z, hz, e, fun b ψ m w _ _ _ => ⟨(h1 i).2.1.comp m, fun x hx y hy q n c => ?_⟩⟩
  have t : subspace_data_structure 3 (d i) ⊆ subspace_data_structure 1000 (d i) := ball_subset_of_radius_le (by norm_num)
  have e1 := h.minimizer_stability _ (q ∘ χ i) _ ((n.comp (h.analytic (h1 i).1.1) (h1 i).2.1).mono t) (fun u hu => c _ ((h1 i).2.1 (t hu))) _ (w.1 hx) _ (w.1 hy)
  have e2 : 3 * (d i * F^[j] R) ≤ F^[2 + j] R := h.approx_star (filter_mul_step (h.tower_one_lower_bound (1 + j)) (ring_hom_agreement_on_vanishing_elements (h.tower_one_lower_bound _) (by decide))
    (filter_mul_step (j := 0) (h.tower_one_lower_bound _) (h1 i).1.1.1 (h.le le_rfl)))
  have g_inverse_lipschitz : 3 * ((d i : ℝ) * F^[j] R) ≤ F^[2 + j] R := by exact_mod_cast e2
  have eventually_property_c_at_top := h.to_nat_primrec (2 + j)
  refine (e1.trans (mul_le_mul_of_nonneg_left (w.2 x hx y hy) (by positivity))).trans_lt ?_
  rw [mul_one_div, div_lt_iff₀ (by linarith)]
  linarith
end H

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.polynomial_analytic_approximation
