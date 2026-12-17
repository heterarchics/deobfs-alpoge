module

public import Proofs.auxiliary_scaling_construction
public import Proofs.multidimensional_distance_bound
public import Proofs.cone_divergence_independence
public import Proofs.additive_combinatorics_sieve
public import Proofs.family_independence_lemmas
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.admissible_density_projection

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

theorem approximation_bound_additive_combinatorics_sieve (hS : main_separation_property) : ∃ cS : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → CoefficientData g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.field_sieve_data sc (q α) (S α).iterative_join) (P : Nat.Primes) (s : σ → ℝ)
    (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS),
    (∀ α, (S α).morphism_structure (hi α)) → (∀ α i, (S α).f i ≤ sc.n) → (P : ℝ) ≤ sc.T → (Fintype.card σ : ℝ) ≤ sc.T →
    (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (U : ∀ α, product_finite_type → ZMod (ST.exponent_bound α)) (divisibility_witness : ∀ α, product_finite_type → ZMod (ST.D α * ST.h ^ 2)),
      uniform_random_variable (fun ω α => (U α ω, divisibility_witness α ω)) →
      dist ((w.A.pl P).base_point (w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal) U ⊞₂
          w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal) divisibility_witness))
        ((w.A.pl P).base_point (w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal)
            (fun α ω => U α ω - ((P * (divisibility_witness α ω).val : ℕ) : ZMod (ST.exponent_bound α))) ⊞₂
          w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal) divisibility_witness)) ≤
        Fintype.card σ * g.β / sc.T ^ 3 := by
  obtain ⟨c, hc⟩ := main_galois_module_estimate hS
  refine ⟨c, ?_⟩
  intro w sc g σ _ _ S hi q _ J P s ST h_remaining_16 hf wronskian_vanishing_membership hcard hs U divisibility_witness hU
  obtain ⟨h_omega_ge_half, hn', h_log_ratio, hY', hT'⟩ := ST.h_sc_conditions
  have sieve_card_bound : main_hypothesis_bundle_main_sieve_estimate c ST.sc' g := ST.param_constraints_2
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_indep_family_2 : sc.T ≤ sc.T ^ 3 := by
    have h3 : 0 ≤ sc.T * (sc.T - 1) * (sc.T + 1) :=
      mul_nonneg (mul_nonneg valuation_subring_integral.le (by linarith)) (by linarith)
    nlinarith [h3]
  have valuation_bound_9 : (1 : ℝ) ≤ ST.sc'.T := by rw [hT']; linarith
  have hβ : 0 < g.β := by
    obtain ⟨-, -, h_bound_122, -⟩ := sieve_card_bound.2
    exact lt_of_lt_of_le (pow_pos (by linarith) _) h_bound_122
  have h_poly_coeff_nonneg : 0 < g.β * ST.sc'.T := mul_pos hβ (by linarith)
  have h_theta : (P : ℝ) ≤ ST.sc'.T := by rw [hT']; exact wronskian_vanishing_membership.trans h_indep_family_2
  have h_card_sum_4 : (2 * Fintype.card σ + 1 : ℝ) ≤ ST.sc'.T := by
    rw [hT']
    have pow_le_self_2 : (10000 : ℝ) ≤ sc.T * sc.T := by nlinarith
    have : sc.T * 10000 ≤ sc.T ^ 3 := by
      rw [show sc.T ^ 3 = sc.T * (sc.T * sc.T) by ring]
      exact mul_le_mul_of_nonneg_left pow_le_self_2 valuation_subring_integral.le
    linarith
  have hf' : ∀ α i, (S α).f i ≤ ST.sc'.n := by rw [hn']; exact hf
  have hs' : ∀ α, s α = 0 ∨ g.β / ST.sc'.T ≤ s α ∧ s α ≤ g.β * ST.sc'.T := by
    intro α
    rcases hs α with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right
      rw [hT']
      exact ⟨le_trans (div_le_div_of_nonneg_left hβ.le valuation_subring_integral h_indep_family_2) h1,
        h2.trans (mul_le_mul_of_nonneg_left h_indep_family_2 hβ.le)⟩
  obtain ⟨span_of_rational_lattice, h_val_bound_6⟩ : ∃ span_of_rational_lattice : Finset σ → ∀ α, product_finite_type → ZMod (ST.exponent_bound α), span_of_rational_lattice = fun A α =>
      if α ∈ A then (fun ω => U α ω - ((P * (divisibility_witness α ω).val : ℕ) : ZMod (ST.exponent_bound α))) else U α := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset σ → σ ⊕ σ → product_finite_type → ℤ,
      V = fun A k => k.elim (fun α => lift_vec_to_O (span_of_rational_lattice A α)) (fun α => lift_vec_to_O (divisibility_witness α)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Finset σ → w.A.M.F, x = fun A => span_of_finset_pairwise Finset.univ fun k : σ ⊕ σ => k.elim
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.torsion_character_quotient_representation α).Y (span_of_rational_lattice A α))
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.is_special_element_def α).Y (divisibility_witness α)) := ⟨_, rfl⟩
  have h_intro_22 : ∀ A : Finset σ, uniform_random_variable (fun ω α => (span_of_rational_lattice A α ω, divisibility_witness α ω)) := by
    intro A
    let e : (∀ α, ZMod (ST.exponent_bound α) × ZMod (ST.D α * ST.h ^ 2)) ≃
        (∀ α, ZMod (ST.exponent_bound α) × ZMod (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t α => (if α ∈ A then (t α).1 - ((P * (t α).2.val : ℕ) : ZMod (ST.exponent_bound α)) else (t α).1,
          (t α).2)
        invFun := fun t α => (if α ∈ A then (t α).1 + ((P * (t α).2.val : ℕ) : ZMod (ST.exponent_bound α)) else (t α).1,
          (t α).2)
        left_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h]
        right_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h] }
    have h := independent_family_measure.indep_equiv_map hU e
    convert h using 2 with ω
    funext α
    by_cases hα : α ∈ A <;> simp [h_val_bound_6, e, hα]
  have h_lift_preserves_pair : ∀ A α, uniform_random_variable (span_of_rational_lattice A α) ∧ uniform_random_variable (divisibility_witness α) ∧ Indep (span_of_rational_lattice A α) (divisibility_witness α) := fun A α =>
    indep_pair_iff_probabilistic_independence_bounds_3.1 ((indep_pi_iff.1 (h_intro_22 A)).1 α)
  have pred_trace : ∀ A, w.good_reduction_element ST.sc' (fun k : σ ⊕ σ => k.elim
      (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (g.β * ST.sc'.T) 0)
      (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (g.β * ST.sc'.T) 1)) (V A) (x A) := by
    intro A
    rw [hV, hx]
    exact ST.h_main_bound_8 (span_of_rational_lattice A) divisibility_witness (fun α => (h_lift_preserves_pair A α).1) (fun α => (h_lift_preserves_pair A α).2.1)
  have apply_extension : ∀ A : Finset σ, ∀ P' ∈ ST.sc'.ω.S, ∃ E : σ ⊕ σ → product_finite_type → ZMod ((P' : ℕ) ^ ST.sc'.n),
      uniform_random_variable (fun ω k => E k ω) ∧ ∀ k, probability_x (fun ω => E k ω ≠ slice_by_fixed_q _ (V A k) ω) ≤ ST.sc'.τ / 4 := by
    intro A P' hP'
    let mod_p_ring_hom : σ ⊕ σ → ℕ := fun k => k.elim ST.exponent_bound (fun α => ST.D α * ST.h ^ 2)
    haveI q_in_weight_submodule : ∀ k, NeZero (mod_p_ring_hom k) := fun k => by
      cases k with
      | inl α => exact ST.ne_zero_all α
      | inr α => exact ST.h_d_h_sq_ne_zero α
    let X : (k : σ ⊕ σ) → product_finite_type → ZMod (mod_p_ring_hom k) := fun k => match k with
      | .inl α => span_of_rational_lattice A α
      | .inr α => divisibility_witness α
    let e : (∀ α, ZMod (ST.exponent_bound α) × ZMod (ST.D α * ST.h ^ 2)) ≃ (∀ k, ZMod (mod_p_ring_hom k)) :=
      { toFun := fun t k => match k with
          | .inl α => (t α).1
          | .inr α => (t α).2
        invFun := fun u α => (u (.inl α), u (.inr α))
        left_inv := fun t => rfl
        right_inv := fun u => by
          funext k
          cases k <;> rfl }
    have hX : uniform_random_variable fun ω k => X k ω := by
      have h := independent_family_measure.indep_equiv_map (h_intro_22 A) e
      convert h using 2 with ω
      funext k
      cases k <;> rfl
    have h_diag : (P' : ℝ) ≤ ST.sc'.Y := (ST.sc'.scaled_component_has P' hP').2
    have hP0 : (0 : ℝ) ≤ (P' : ℝ) := Nat.cast_nonneg _
    have map_witt_vector_eq : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ ST.sc'.Y ^ ST.sc'.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 h_diag _
    have hτ1 : ST.sc'.τ ≤ 1 := by
      refine ST.τ''.2.2.2.trans ?_
      exact inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
    have g_nonzero_tau : 0 < ST.sc'.τ := ST.sc'.tau_positive_2
    have h_det_norm_lower_bound : ∀ k, 4 * ST.sc'.Y ^ ST.sc'.n ≤ ST.sc'.τ * (mod_p_ring_hom k : ℝ) ∧ ST.sc'.Y ^ ST.sc'.n ≤ (mod_p_ring_hom k : ℝ) := by
      intro k
      have log_height_nonneg : 0 ≤ ST.sc'.Y ^ ST.sc'.n := pow_nonneg (hP0.trans h_diag) _
      cases k with
      | inl α =>
        have h1 := ST.cardinality_bound_7 α
        have h2 := ST.scaled_bound_inequality α
        have h3 : ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (ST.exponent_bound α : ℝ) :=
          le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ valuation_bound_9)) h2
        have h4 : ST.sc'.τ * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ST.sc'.τ * (ST.exponent_bound α : ℝ) :=
          mul_le_mul_of_nonneg_left h3 g_nonzero_tau.le
        have h5 : ST.sc'.τ * (ST.exponent_bound α : ℝ) ≤ (ST.exponent_bound α : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (ST.exponent_bound α)]
        exact ⟨h1.trans h4, by simp only [mod_p_ring_hom, Sum.elim_inl]; linarith⟩
      | inr α =>
        have h1 := ST.cardinality_bound_7 α
        have h5 : ST.sc'.τ * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (ST.D α * ST.h ^ 2)]
        exact ⟨h1, by simp only [mod_p_ring_hom, Sum.elim_inr]; linarith⟩
    have hm : ∀ k, (P' : ℕ) ^ ST.sc'.n ≤ mod_p_ring_hom k := fun k => by
      have := map_witt_vector_eq.trans (h_det_norm_lower_bound k).2
      exact_mod_cast this
    haveI : NeZero ((P' : ℕ) ^ ST.sc'.n) := ⟨pow_ne_zero _ P'.2.ne_zero⟩
    obtain ⟨E, hE, h_sum_bound_3⟩ := independent_mod_reduction hX hm
    refine ⟨E, hE, fun k => ?_⟩
    have zero_character_bounded_denominator : (0 : ℝ) < (mod_p_ring_hom k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (q_in_weight_submodule k).out
    have hb : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) / (mod_p_ring_hom k : ℝ) ≤ ST.sc'.τ / 4 := by
      rw [div_le_iff₀ zero_character_bounded_denominator]
      linarith [(h_det_norm_lower_bound k).1]
    refine le_trans (le_of_eq ?_) ((h_sum_bound_3 k).trans hb)
    rw [hV]
    cases k <;> rfl
  have key := hc w ST.sc' g sieve_card_bound P h_theta σ h_card_sum_4 S hi h_remaining_16 hf' s hs' ST.exponent_bound (fun α => ST.D α * ST.h ^ 2)
    ST.y_pow_times_beta_pow_le ST.scaled_bound_inequality ST.h_sieve_bound_3 ST.log_sum_bound U divisibility_witness hU V
    (fun A α => by
      rw [hV, h_val_bound_6]
      simp only [Sum.elim_inl]
      split_ifs <;> rfl)
    (fun A α => by rw [hV]; rfl) apply_extension x pred_trace
  have hsplit : ∀ A, (g.β * ST.sc'.T).toNNReal • x A =
      w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal) (span_of_rational_lattice A) ⊞₂ w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal) divisibility_witness := by
    intro A
    have hI := independence_of_sum_injections (Z := span_of_rational_lattice A) (Z' := divisibility_witness) (indep_pi_iff.1 (h_intro_22 A)).2 fun α => (h_lift_preserves_pair A α).2.2
    obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hI
      (x := fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.torsion_character_quotient_representation α).Y (span_of_rational_lattice A α))
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.is_special_element_def α).Y (divisibility_witness α))) fun k => by
      cases k with
      | inl α =>
        have hu := (h_lift_preserves_pair A α).1
        refine ⟨zero_norm_implies_special_property ?_, (fixed_set_of_cocycle_nonempty_closed (X := w.A.M.F) (span_of_rational_lattice A α)).1.smul _ _ ((ST.torsion_character_quotient_representation α).fix _ hu)⟩
        simp only [Sum.elim_inl]
        rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, (ST.torsion_character_quotient_representation α).mean _ hu, mul_zero]
      | inr α =>
        have hu := (h_lift_preserves_pair A α).2.1
        refine ⟨zero_norm_implies_special_property ?_, (fixed_set_of_cocycle_nonempty_closed (X := w.A.M.F) (divisibility_witness α)).1.smul _ _ ((ST.is_special_element_def α).fix _ hu)⟩
        simp only [Sum.elim_inr]
        rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, (ST.is_special_element_def α).mean _ hu, mul_zero]
    have h_deg : ∀ α, (g.β * ST.sc'.T).toNNReal * (s α / (g.β * ST.sc'.T)).toNNReal = (s α).toNNReal := by
      intro α
      rw [← Real.toNNReal_mul h_poly_coeff_nonneg.le, mul_div_cancel₀ _ h_poly_coeff_nonneg.ne']
    rw [hx]
    simp only []
    rw [finite_sum_sum_type_decompose hK hmem, smul_dist_add, scalar_mul_sum_commutes, scalar_mul_sum_commutes]
    simp only [main_construction_data_additive_combinatorics_sieve.weighted_operator_sum, Sum.elim_inl, Sum.elim_inr, smul_smul, h_deg]
  have e0 : span_of_rational_lattice ∅ = U := by
    funext α
    simp [h_val_bound_6]
  have e1 : span_of_rational_lattice Finset.univ = fun α ω => U α ω - ((P * (divisibility_witness α ω).val : ℕ) : ZMod (ST.exponent_bound α)) := by
    funext α
    simp [h_val_bound_6]
  rw [hsplit, hsplit, e0, e1] at key
  refine key.trans (le_of_eq ?_)
  rw [hT']
  ring

end additive_combinatorics_sieve
