module
public import Proofs.valuation_dominance_properties
public import Proofs.valuation_height_bound_3
public import Proofs.height_finite_place_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height MvPolynomial diophantine_approximation_height_bounds bounded_height_framework.V IsDedekindDomain Module

namespace valuation_height_bounds_5

theorem finite_place_rational_bound {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (R : ℕ) :
    w (R : F) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_natCast_le_one (K := F) (v := w.maximalIdeal) (n := R)

open Classical in
theorem log_height_bound_with_auxiliary {F : Type} [Field F] [NumberField F] (R : ℕ) (hR : 0 < R) :
    ∃ K₁ : ℝ, ∀ {B κ η : Type} [Finite B] [Finite κ] [Finite η] (y : η → F) (i₀ : η), y i₀ ≠ 0 →
      ∀ (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
        (∀ v, j (a v) ≠ 0) → (∀ w, j (b w) ≠ 0) → (∀ w t, u (b w) t ≠ 0) →
        (∀ (v : InfinitePlace F) i, v (y i) ≤ R * v (j (a v))) →
        (∀ (w : FinitePlace F) i, w (R * y i) ≤ w (j (b w))) →
        (∀ w : FinitePlace F, w (R : F) = 1 → ∀ t, w (u (b w) t) = 1) →
        logHeight y ≤ height_sum_diophantine_approximation_framework_2_2 j u a b + K₁ := by
  have h_intro_77 : (R : F) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  have hfin : (Function.mulSupport fun w : FinitePlace F => w (R : F)).Finite :=
    FinitePlace.hasFiniteMulSupport h_intro_77
  refine ⟨∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log R + ∑ᶠ w : FinitePlace F, Real.log (w (R : F))⁻¹ +
    ∑ w ∈ hfin.toFinset, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal), ?_⟩
  intro B κ η _ _ _ y i₀ hy j u a b h_val_lt_one_2 h_j_eq_comp hu0 hinf h_frobenius hunit
  have h_partial_choice : ∀ w : FinitePlace F, 0 < w (R : F) := fun w => FinitePlace.pos_iff.2 h_intro_77
  have hle := schmidt_bunnell_jacobian.log_height_upper_bound_height_bounds_finite_places y i₀ hy j u a b h_val_lt_one_2 h_j_eq_comp hu0 (fun _ => (R : ℝ))
    (fun _ => by exact_mod_cast hR) (fun v i => hinf v i) (fun w => (w (R : F))⁻¹)
    (fun w => (one_le_inv₀ (h_partial_choice w)).2 (finite_place_rational_bound w R))
    (hfin.subset fun w hw h => hw (by simp [h])) (fun w i => by
      have h := h_frobenius w i
      rw [map_mul] at h
      rw [inv_mul_eq_div, le_div_iff₀ (h_partial_choice w), mul_comm]
      exact h)
  beta_reduce at hle
  have hc : (∑ᶠ w : FinitePlace F,
      if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ∑ w ∈ hfin.toFinset, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ (fun w hw => by
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_mulSupport]
      intro h
      exact hw (by simp [hunit w h]))]
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · exact le_rfl
    · exact Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  linarith

def pair_nonvanishing_indexed_family (P : Pair) (U : Finset P.K) : Type :=
  {t : Fin P.n → U // (∀ i, (t i : P.K) ≠ 0) ∧ P.determinant_ratio (fun i => (t i : P.K)) ≠ 0}

noncomputable instance (P : Pair) (U : Finset P.K) : Fintype (pair_nonvanishing_indexed_family P U) := by
  classical
  unfold pair_nonvanishing_indexed_family
  infer_instance

theorem pair_nonzero_component (P : Pair) {u : Fin P.n → P.K} (h : P.determinant_ratio u ≠ 0) (i : Fin P.n) :
    u i ≠ 0 := by
  intro hi
  apply h
  refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
  simp [hi]

end valuation_height_bounds_5

open valuation_height_bounds_5 in
theorem module_main_result : valuation_height_bounds_5 := by
  intro h_le_hi P f hn hind U R hR F _ _
  classical
  set ρ : Fin P.n → P.K := fun i => f i.succ / f 0 with h_rho_def_2
  set j₀ : Fin P.n := ⟨0, hn⟩
  have rational_in_zmultiples_implies_zero : f 0 ≠ 0 := fun h => by
    have := hind.transcendental j₀
    rw [show ρ j₀ = 0 by simp [h_rho_def_2, h]] at this
    exact this isAlgebraic_zero
  obtain ⟨G₀, E, C₃, hE, hypothesis_name⟩ := log_height_bound_via_algebraic_independence P hind F
  obtain ⟨K₁, hK₁⟩ := log_height_bound_with_auxiliary (F := F) R hR
  set h_prob_indep_3 : pair_nonvanishing_indexed_family P U → Fin P.n → P.K := fun β i => (β.1 i : P.K)
  set ε : ℝ := 1 / (2 * (E + 1)) with set_eps
  have hε : 0 < ε := by positivity
  have h_eps_bound_3 : ε * E ≤ 1 / 2 := by
    rw [set_eps, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨G₁, hG₁⟩ := h_le_hi (finrank ℚ F) P (pair_nonvanishing_indexed_family P U) h_prob_indep_3 (fun β => β.2.1) (fun β => β.2.2) ε hε
  obtain ⟨C₁, hC₁⟩ := hG₁ (finrank ℚ F) (Set.mem_singleton _)
  set H₀ : ℝ := 2 * (K₁ + C₁ * (1 + Real.log |(discr F : ℝ)|) + ε * C₃) with h_zero_def
  have hS := Northcott.finite_le (h := (logHeight₁ : F → ℝ)) H₀
  set h_extended_model_2 : MvPolynomial (Fin P.n) ℚ := ∏ a ∈ hS.toFinset, Polynomial.aeval (X j₀) (minpoly ℚ a)
  have hqv : ∀ (L : Type) [Field L] [Algebra ℚ L] (x : Fin P.n → L),
      aeval x h_extended_model_2 = ∏ a ∈ hS.toFinset, Polynomial.aeval (x j₀) (minpoly ℚ a) := fun L _ _ x => by
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
  have hq : aeval ρ h_extended_model_2 ≠ 0 := by
    rw [hqv]
    exact Finset.prod_ne_zero_iff.2 fun a _ h => hind.transcendental j₀
      ⟨minpoly ℚ a, minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) a), h⟩
  refine ⟨G₀ ∪ G₁ ∪ Finset.univ.image f ∪ Finset.univ.image ρ ∪ U ∪ U.image (·⁻¹) ∪
    {(f 0)⁻¹, (aeval ρ h_extended_model_2)⁻¹}, fun z witness_exists_5 h_eventually_eq_2 hinf cubic_diophantine_bound_for_helper_fn => ?_⟩
  have hfA : ∀ i, f i ∈ z.A := fun i => witness_exists_5 _ (by simp)
  have h_rho_eval_nonzero : ∀ i, ρ i ∈ z.A := fun i => witness_exists_5 _ (by simp)
  have f_inv_in_a : (f 0)⁻¹ ∈ z.A := witness_exists_5 _ (by simp)
  have h_val_bound_12 : ∀ c ∈ U, c ∈ z.A := fun c hc => witness_exists_5 _ (by simp [hc])
  have h_inverse_in_a : ∀ c ∈ U, c⁻¹ ∈ z.A := fun c hc => witness_exists_5 _ (by simp [hc])
  have h_val_nonzero_2 : z.val (f 0) ≠ 0 := (val_inverse_on_A z (hfA 0) f_inv_in_a rational_in_zmultiples_implies_zero).1
  have hcons : (Fin.cons 1 (fun i => z.val (ρ i)) : Fin (P.n + 1) → F) =
      (z.val (f 0))⁻¹ • fun i => z.val (f i) := by
    funext i
    induction i using Fin.cases with
    | zero => simp [h_val_nonzero_2]
    | succ k =>
      simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      show z.val (f k.succ / f 0) = (z.val (f 0))⁻¹ * z.val (f k.succ)
      rw [div_eq_mul_inv, z.valuation_preserves_multiplication_algebraic_independence_derivations_2 (hfA _) f_inv_in_a, (val_inverse_on_A z (hfA 0) f_inv_in_a rational_in_zmultiples_implies_zero).2, mul_comm]
  have h_log_height_8 : logHeight (Fin.cons 1 (fun i => z.val (ρ i)) : Fin (P.n + 1) → F) =
      logHeight fun i => z.val (f i) := by
    rw [hcons, logHeight_smul_eq_logHeight _ (inv_ne_zero h_val_nonzero_2)]
  choose ta hypotheses_imply_all_satisfying using hinf
  choose tb product_valuation_bound_relation_valuation_construction using cubic_diophantine_bound_for_helper_fn
  have hframe : ∀ u : Fin P.n → P.K, z.val (P.determinant_ratio u) ≠ 0 →
      (∀ i, u i ≠ 0) ∧ P.determinant_ratio u ≠ 0 := fun u hu => by
    have left_kernel_of_one_minus_eps : P.determinant_ratio u ≠ 0 := fun h => hu (by rw [h, z.valuation_zero_maps_zero])
    exact ⟨pair_nonzero_component P left_kernel_of_one_minus_eps, left_kernel_of_one_minus_eps⟩
  have hva : ∀ v, z.val (P.determinant_ratio (ta v)) ≠ 0 := fun v h => by
    have h' := (hypotheses_imply_all_satisfying v).2 0
    rw [h, map_zero, mul_zero] at h'
    exact (not_le.2 ((InfinitePlace.pos_iff (w := v)).2 h_val_nonzero_2)) h'
  have hwb : ∀ w, z.val (P.determinant_ratio (tb w)) ≠ 0 := fun w h => by
    have h' := (product_valuation_bound_relation_valuation_construction w).2.1 0
    rw [h, map_zero] at h'
    exact (not_le.2 ((FinitePlace.pos_iff (w := w)).2
      (mul_ne_zero (Nat.cast_ne_zero.2 hR.ne') h_val_nonzero_2))) h'
  let a : InfinitePlace F → pair_nonvanishing_indexed_family P U := fun v => ⟨fun i => ⟨ta v i, (hypotheses_imply_all_satisfying v).1 i⟩, hframe _ (hva v)⟩
  let b : FinitePlace F → pair_nonvanishing_indexed_family P U := fun w => ⟨fun i => ⟨tb w i, (product_valuation_bound_relation_valuation_construction w).1 i⟩, hframe _ (hwb w)⟩
  have hu0 : ∀ w t, z.val (h_prob_indep_3 (b w) t) ≠ 0 := fun w t =>
    (val_inverse_on_A z (h_val_bound_12 _ ((product_valuation_bound_relation_valuation_construction w).1 t)) (h_inverse_in_a _ ((product_valuation_bound_relation_valuation_construction w).1 t)) ((hframe _ (hwb w)).1 t)).1
  have ideal_restriction_norm_bound := hK₁ (fun i => z.val (f i)) 0 h_val_nonzero_2 (fun β => z.val (P.determinant_ratio (h_prob_indep_3 β)))
    (fun β t => z.val (h_prob_indep_3 β t)) a b hva hwb hu0 (fun v i => (hypotheses_imply_all_satisfying v).2 i) (fun w i => (product_valuation_bound_relation_valuation_construction w).2.1 i)
    (fun w h t => (product_valuation_bound_relation_valuation_construction w).2.2 h t)
  have bound_monotone_exponent := hC₁ F rfl z (fun g hg => witness_exists_5 g (by simp [hg])) h_eventually_eq_2 a b
  beta_reduce at bound_monotone_exponent
  have hx := hypothesis_name z (fun g hg => witness_exists_5 g (by simp [hg])) h_eventually_eq_2 h_rho_eval_nonzero
  rw [h_log_height_8] at hx
  have height_bound_with_discriminant_height_and_lattice_definitions := logHeight_nonneg fun i => z.val (f i)
  have eps_bound_sum := mul_le_mul_of_nonneg_left hx hε.le
  have h_eps_height : ε * E * logHeight (fun i => z.val (f i)) ≤ 1 / 2 * logHeight (fun i => z.val (f i)) :=
    mul_le_mul_of_nonneg_right h_eps_bound_3 height_bound_with_discriminant_height_and_lattice_definitions
  have hH : logHeight (fun i => z.val (f i)) ≤ H₀ := by
    rw [h_zero_def]
    nlinarith
  have hmem : z.val (ρ j₀) ∈ hS.toFinset := by
    rw [Set.Finite.mem_toFinset]
    have h := homogeneous_aeval_and_localization.logHeight_one_le_cons_height (fun i => z.val (ρ i)) j₀
    rw [h_log_height_8] at h
    exact h.trans hH
  have h_coeff_bounded := valuation_ring_hom_commutes_with_aeval z h_eventually_eq_2 ρ h_rho_eval_nonzero h_extended_model_2
  refine (val_inverse_on_A z h_coeff_bounded.1 (witness_exists_5 _ (by simp)) hq).1 ?_
  rw [h_coeff_bounded.2, hqv]
  exact Finset.prod_eq_zero hmem (minpoly.aeval ℚ _)

end valuation_height_bounds_4.derivation_height_main
