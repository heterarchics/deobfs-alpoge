module
public import Proofs.entropy_cone_product_bound
public import Proofs.rational_approximation_predicate
public import Proofs.pl_scaled_bound
public import Proofs.coboundary_entropy

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

def CRT_decomposition_map {q : ℕ} (P Ω v : ℕ) (X : saturation_set → ZMod q) : saturation_set → ZMod P × ZMod v :=
  pair_height_add (real_span_lie P (inv_apply_2 X)) (mod_reduction_by_division Ω v X)

variable (w : main_construction_data_additive_combinatorics_sieve) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

theorem crt_projection_distance_bound (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, saturation_set → ZMod (q α)}
    (hX : proper_analytic_action_data fun ω α => X α ω) (P : Nat.Primes) (s : σ → ℝ≥0) {minkowski_construction z : ℝ} (hs : ∀ α, (s α : ℝ) ≤ minkowski_construction)
    (hz : ∀ α, Real.log (q α) ≤ z) :
    dist ((w.A.pl P).nonunit_iff_valuation_lt_one (convex_combination_probabilistic_independence_bounds_3 w.A.toadmissible_structure_entropy_decomposition_determinant (fun α => CRT_decomposition_map P (Ω α) (v α) (X α)) s)) chain_of_boxes.o ^ 2 ≤
      minkowski_construction ^ 2 * Fintype.card σ * z := by
  have hI : mutually_independent fun α => CRT_decomposition_map P (Ω α) (v α) (X α) := shifted_family_equidistributed (P : ℕ) hX
  have h_det_unit : ∀ α, proper_analytic_action_data (X α) := (indep_pi_iff.1 hX).1
  rw [(w.A.pl P).dist_projection_to_origin_eq_norm, zero_coboundary_is_identity (loc_construction_vanishes (A := w.A) hI.1 s), ← norm_sq_eq_sq_norm,
    lift_pairing_formula_lift_interpolation_and_zmod_reduction w.A.toadmissible_structure_entropy_decomposition_determinant ⟨2, by norm_num, by norm_num⟩ hI hI.1]
  have hH : ∀ α, H (CRT_decomposition_map P (Ω α) (v α) (X α)) ≤ z := by
    intro α
    have h1 : H (CRT_decomposition_map P (Ω α) (v α) (X α)) ≤ H (X α) :=
      entropy_deterministic_map (h_det_unit α).1 (fun ω ω' h => by simp [CRT_decomposition_map, pair_height_add, real_span_lie, inv_apply_2, mod_reduction_by_division, h])
    have h2 : H (X α) ≤ Real.log (q α) := by
      have h3 := entropy_upper_bound_log_card (h_det_unit α).1
      rwa [ZMod.card] at h3
    exact h1.trans (h2.trans (hz α))
  calc ∑ α, (s α : ℝ) * s α * H (CRT_decomposition_map P (Ω α) (v α) (X α)) ≤ ∑ _α : σ, minkowski_construction ^ 2 * z := by
        refine Finset.sum_le_sum fun α _ => ?_
        have hs0 : (0 : ℝ) ≤ s α := (s α).2
        have h_alg_indep_apply := entropy_nonneg_of_random_variable (CRT_decomposition_map P (Ω α) (v α) (X α))
        have hss : (s α : ℝ) * s α ≤ minkowski_construction ^ 2 := by nlinarith [hs α]
        calc (s α : ℝ) * s α * H (CRT_decomposition_map P (Ω α) (v α) (X α))
            ≤ minkowski_construction ^ 2 * H (CRT_decomposition_map P (Ω α) (v α) (X α)) := mul_le_mul_of_nonneg_right hss h_alg_indep_apply
          _ ≤ minkowski_construction ^ 2 * z := mul_le_mul_of_nonneg_left (hH α) (sq_nonneg _)
    _ = minkowski_construction ^ 2 * Fintype.card σ * z := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem crt_bilinear_lower_bound (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, saturation_set → ZMod (q α)}
    (hX : proper_analytic_action_data fun ω α => X α ω) (P : Nat.Primes) (s : σ → ℝ≥0) (r : ℝ≥0) :
    r * ∑ α, (s α : ℝ) * Real.log (v α) ≤
      (w.A.pl P).b (r • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω))
        ((w.A.pl P).nonunit_iff_valuation_lt_one (convex_combination_probabilistic_independence_bounds_3 w.A.toadmissible_structure_entropy_decomposition_determinant (fun α => CRT_decomposition_map P (Ω α) (v α) (X α)) s)) := by
  have hI : mutually_independent fun α => CRT_decomposition_map P (Ω α) (v α) (X α) := shifted_family_equidistributed (P : ℕ) hX
  have h_det_unit : ∀ α, proper_analytic_action_data (X α) := (indep_pi_iff.1 hX).1
  have h_field_cond : mutually_independent fun α => mod_reduction_by_division (Ω α) (v α) (X α) :=
    composition_preserves_property_additive_combinatorics_sieve hI (fun α (p : ZMod (P : ℕ) × ZMod (v α)) => p.2)
  have h_height_bound_35 : gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω) =
      span_of_finset_pairwise Finset.univ fun β => (1 : ℝ≥0) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω β) (v β) (X β)) :=
    (scale_one_gives_second w.A.toadmissible_structure_entropy_decomposition_determinant h_field_cond h_field_cond.1).symm
  have step_mean_zero_2 : (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω)).step_mean = 0 := by
    rw [← scale_one_gives_second w.A.toadmissible_structure_entropy_decomposition_determinant h_field_cond h_field_cond.1]
    exact loc_construction_vanishes h_field_cond.1 1
  have v_le_bound_expr : ∀ α, Real.log (v α) ≤ fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω))
      (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (CRT_decomposition_map P (Ω α) (v α) (X α))) := by
    intro α
    rw [h_height_bound_35, hermitian_trace_form_symmetric]
    refine le_trans ?_ (pairing_finset_sum _ Finset.univ _)
    rw [Finset.sum_eq_single α]
    · rw [one_smul, inner_W_eq_H (Z' := mod_reduction_by_division (Ω α) (v α) (X α)) (hI.1 α) (fun ω ω' h => congrArg Prod.snd h),
        entropy_eq_log_card_uniform (lift_preserves_property_single (hq α) (h_det_unit α)), ZMod.card]
    · intro β _ hβ
      rw [one_smul, hermitian_trace_form_symmetric]
      exact cross_coboundary_vanishes w.A.toadmissible_structure_entropy_decomposition_determinant hI hβ Prod.snd
    · intro h
      exact absurd (Finset.mem_univ α) h
  have hb := (w.A.pl P).b_scales_linearly r 0 (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω)
    ((w.A.pl P).nonunit_iff_valuation_lt_one (convex_combination_probabilistic_independence_bounds_3 w.A.toadmissible_structure_entropy_decomposition_determinant (fun α => CRT_decomposition_map P (Ω α) (v α) (X α)) s))
  rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at hb
  rw [hb]
  refine mul_le_mul_of_nonneg_left ?_ r.2
  have number_field_height_bound_main := ((w.A.pl P).inner_product_and_distance_inequality (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω)
    (convex_combination_probabilistic_independence_bounds_3 w.A.toadmissible_structure_entropy_decomposition_determinant (fun α => CRT_decomposition_map P (Ω α) (v α) (X α)) s)).1
  rw [zero_coboundary_is_identity step_mean_zero_2, zero_coboundary_is_identity (loc_construction_vanishes (A := w.A) hI.1 s)] at number_field_height_bound_main
  refine le_trans ?_ number_field_height_bound_main
  unfold convex_combination_probabilistic_independence_bounds_3
  refine le_trans ?_ (pairing_finset_sum _ _ _)
  refine Finset.sum_le_sum fun α _ => ?_
  rw [inner_smul_right_normed_cone_structure]
  exact mul_le_mul_of_nonneg_left (v_le_bound_expr α) (s α).2

theorem scaled_bilinear_upper_bound_additive_combinatorics_sieve {X : ∀ α, saturation_set → ZMod (q α)} (P : Nat.Primes) (s t : σ → ℝ≥0) (minkowski_construction : ℝ≥0)
    (hst : s = minkowski_construction • t) (y : w.A.M.F) {K : ℝ}
    (hK : fin_sum_inclusion (w.A.field_map P y).is_rat_of (w.A.field_map P (convex_combination_probabilistic_independence_bounds_3 w.A.toadmissible_structure_entropy_decomposition_determinant (fun α => CRT_decomposition_map P (Ω α) (v α) (X α)) t)).is_rat_of
      ≤ K) :
    (w.A.pl P).b y ((w.A.pl P).nonunit_iff_valuation_lt_one (convex_combination_probabilistic_independence_bounds_3 w.A.toadmissible_structure_entropy_decomposition_determinant (fun α => CRT_decomposition_map P (Ω α) (v α) (X α)) s)) ≤
      minkowski_construction * K + 2 * p_adic_norm_formula y.is_rat_of := by
  have hs : convex_combination_probabilistic_independence_bounds_3 w.A.toadmissible_structure_entropy_decomposition_determinant (fun α => CRT_decomposition_map P (Ω α) (v α) (X α)) s =
      minkowski_construction • convex_combination_probabilistic_independence_bounds_3 w.A.toadmissible_structure_entropy_decomposition_determinant (fun α => CRT_decomposition_map P (Ω α) (v α) (X α)) t := by
    rw [hst, weighted_sum_smul_linearity]
  rw [hs]
  calc _ ≤ minkowski_construction * fin_sum_inclusion (w.A.field_map P y).is_rat_of
          (w.A.field_map P (convex_combination_probabilistic_independence_bounds_3 w.A.toadmissible_structure_entropy_decomposition_determinant (fun α => CRT_decomposition_map P (Ω α) (v α) (X α)) t)).is_rat_of + 2 * p_adic_norm_formula y.is_rat_of :=
        pl_b_scaled_bound (property_holds_additive_combinatorics_sieve_3 w.A) P y _ minkowski_construction
    _ ≤ minkowski_construction * K + 2 * p_adic_norm_formula y.is_rat_of := by gcongr

theorem main_composite_bilinear_bound (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (saturation_set → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, proper_analytic_action_data X → (S α X).step_mean = 0) {X : ∀ α, saturation_set → ZMod (q α)} (hX : proper_analytic_action_data fun ω α => X α ω)
    (P : Nat.Primes) (s t : σ → ℝ≥0) (minkowski_construction : ℝ≥0) (hst : s = minkowski_construction • t) (ht : ∀ α, t α ≤ 1) (r : ℕ) (hr : 1 ≤ r)
    {T τ σ₀ κ₁ κ₂ : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ)
    (h_scaling_3 : τ ≤ 1 / 4) (hnorm : ∀ α, p_adic_norm_formula (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : saturation_set → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ (2 * r : ℕ) * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (coprimality_of_Z_up (X α) (κ ∘ Z)) ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) (S α (X α) ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : saturation_set → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ fin_sum_inclusion (S α (X α)) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z))
    (h_morphism_eval_4 : ∀ α, fin_sum_inclusion (S α (X α)) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) ≤ κ₂) :
    (w.A.pl P).b (span_of_finset_pairwise Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω))
        ((w.A.pl P).nonunit_iff_valuation_lt_one (convex_combination_probabilistic_independence_bounds_3 w.A.toadmissible_structure_entropy_decomposition_determinant (fun α => CRT_decomposition_map P (Ω α) (v α) (X α)) s)) ≤
      ∑ α, (s α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) +
        minkowski_construction * (Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * mutual_info_fano_fintype (2 * τ) T))) +
        2 * p_adic_norm_formula (span_of_finset_pairwise Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω)).is_rat_of := by
  have h_det_unit : ∀ α, proper_analytic_action_data (X α) := (indep_pi_iff.1 hX).1
  have hI : mutually_independent fun α => CRT_decomposition_map P (Ω α) (v α) (X α) := shifted_family_equidistributed (P : ℕ) hX
  have h_field_cond : mutually_independent fun α => mod_reduction_by_division (Ω α) (v α) (X α) :=
    composition_preserves_property_additive_combinatorics_sieve hI (fun α (p : ZMod (P : ℕ) × ZMod (v α)) => p.2)
  have hcap := main_product_bound w hq S hS hS0 hX P t ht (2 * r) (by omega) hT hτ h_scaling_3 hnorm hshift hpos h_morphism_eval_4
  have hy0 : (span_of_finset_pairwise Finset.univ (fun α => S α (X α)) ⊞₂
      ((2 * r : ℕ) : ℝ≥0) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω)).step_mean = 0 := by
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, additive_combinatorics_sieve.sum_component_equals_sum, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, ← scale_one_gives_second w.A.toadmissible_structure_entropy_decomposition_determinant h_field_cond h_field_cond.1,
      loc_construction_vanishes h_field_cond.1 1, Finset.sum_eq_zero fun α _ => hS0 α (X α) (h_det_unit α)]
    simp
  have hK := scaled_bilinear_upper_bound_additive_combinatorics_sieve w (X := X) P s t minkowski_construction hst
    (span_of_finset_pairwise Finset.univ (fun α => S α (X α)) ⊞₂
      ((2 * r : ℕ) : ℝ≥0) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω))
    (K := ∑ α, (t α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) +
        Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * mutual_info_fano_fintype (2 * τ) T))) (by
      rw [← entropy_decomposition_determinant.probabilistic_independence_bounds.Lift.lift_proj_commutes, ← entropy_decomposition_determinant.probabilistic_independence_bounds.Lift.lift_proj_commutes, zero_coboundary_is_identity hy0, zero_coboundary_is_identity (loc_construction_vanishes (A := w.A) hI.1 t),
        prime_product_commutation w P hI hI.1 t]
      exact hcap)
  refine hK.trans (le_of_eq ?_)
  have hs' : ∀ α, (s α : ℝ) = minkowski_construction * t α := fun α => by rw [hst]; simp [Pi.smul_apply, smul_eq_mul]
  simp only [hs']
  rw [mul_add, Finset.mul_sum]
  simp only [mul_assoc]

end additive_combinatorics_sieve
