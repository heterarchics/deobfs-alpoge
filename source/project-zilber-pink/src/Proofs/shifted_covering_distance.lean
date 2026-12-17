module
public import Proofs.field_sieve_construction
public import Proofs.projection_module_properties
public import Proofs.reduction_mod_prime_power
public import Proofs.galois_covering_bound
public import Proofs.approx_homomorphism_bounds
public import Proofs.cone_shift_invariance
public import Proofs.zmod_lift_equidistribution
public import Proofs.perm_homomorphism_commutes
public import Proofs.outer_measure_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem shifted_covering_distance_bound {sc : sieve_parameter_context} (hω : w.monotone_predicate_le sc.ω) (hc : w.supported_by_K_only ≤ sc.T) {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hs : ∀ i, decreasing_truncated_sequence_prop sc.n (a i))
    (ha : ∀ i k μ, a i k μ ≤ 1) {V V' : ν → saturation_set → 𝓞 L} {x x' : w.W.M.F}
    (hx : w.good_reduction_element sc a V x) (hx' : w.good_reduction_element sc a V' x') {Δ : Type} [Fintype Δ] {Z : saturation_set → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (h_mem_z_2 : proper_analytic_action_data Z) (hH : Real.log (Fintype.card Δ) ≤ sc.G) (κ : ν → Δ → 𝓞 L) {m : ℕ}
    (hm : 0 < m) (hml : (m : ℝ) < sc.lo)
    (hV' : ∀ α, probability_x (fun t => V' α t ≠ (m : 𝓞 L) * V α t + κ α (Z t)) ≤ sc.τ / 4)
    (hE : ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ sc.n),
      w.evasion_condition_field_sieve_construction_2 P sc.n (sc.τ / 4) E V ∧ Indep (fun t i => E i t) Z) :
    dist (x' ⊞₂ gamma_condition w.W Z) (x ⊞₂ gamma_condition w.W Z) ≤ 50 * sc.e := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have hτ : 0 < sc.τ := sc.tau_positive
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have h_ae_nonsingular : sc.ω.weight_exception_sum_bound (1 / 2) fun P =>
      dist (w.truncated_composition_in_kernel P x' ⊞₂ w.truncated_composition_in_kernel P (gamma_condition w.W Z)) (w.truncated_composition_in_kernel P x ⊞₂ w.truncated_composition_in_kernel P (gamma_condition w.W Z)) ≤ 2 * sc.e := by
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod sc.ω hx'.2.2 hx.2.2) (by norm_num) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.multiplicative_submultiplicative := hω hP
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
    have h_exists_bounded : sc.lo ≤ (P : ℝ) := (sc.scaled_component_has P hP).1
    obtain ⟨E, ⟨trunc_error_bound_2, h_proper_analytic_20⟩, h_indep_15⟩ := hE P hP
    have mul_le_mul_right_6 : m < (P : ℕ) := by exact_mod_cast hml.trans_le h_exists_bounded
    have hcop : Nat.Coprime m ((P : ℕ) ^ sc.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_comm).1
        ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt hm mul_le_mul_right_6)))
    set u : ν × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ sc.n))ˣ := fun _ => ZMod.unitOfCoprime m hcop with hu
    have hu' : ∀ i, ((u i : (ZMod ((P : ℕ) ^ sc.n))ˣ) : ZMod ((P : ℕ) ^ sc.n)) = (m : ZMod ((P : ℕ) ^ sc.n)) :=
      fun i => ZMod.coe_unitOfCoprime m hcop
    set κ' : ν × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ sc.n) := fun i c => w.gamma_existence_2 P sc.n (i.2 • κ i.1 c) with hκ'
    set E' : ν × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ sc.n) :=
      fun i o => (u i : ZMod ((P : ℕ) ^ sc.n)) * E i o + κ' i (Z o) with h_k_exists_3
    have hs₁ := Indep.apply_equiv_x trunc_error_bound_2 h_indep_15 fun _ => Equiv.piCongrRight fun i => Units.mulLeft (u i)
    have hs₂ := Indep.apply_equiv_x hs₁.1 hs₁.2 fun c => Equiv.addRight fun i => κ' i c
    have proper_analytic_data_6 : proper_analytic_action_data (fun o i => E' i o) := hs₂.1
    have h_evasion_condition : ∀ α τ', probability_x (fun o => E' (α, τ') o ≠ w.gamma_existence_2 P sc.n (τ' • V' α o)) ≤ sc.τ := by
      intro α τ'
      have hb := entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds.measure_subadditivity_union (h_proper_analytic_20 α τ') (hV' α) (A := fun o =>
        E' (α, τ') o ≠ w.gamma_existence_2 P sc.n (τ' • V' α o)) (fun o h1 h2 => by
          simp only [not_not, ne_eq] at h1 h2 ⊢
          have boolean_component_weight : τ' • ((m : 𝓞 L)) = (m : 𝓞 L) := by
            first
              | (rw [← nsmul_one, smul_comm, smul_one])
              | exact map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ') m
          rw [h2, smul_add, smul_mul', map_add, w.reduction_mul_multiplicative hSp, boolean_component_weight, w.reduction_of_nat_cast hSp, ← h1]
          simp only [h_k_exists_3, hκ', hu'])
      linarith
    have d₁ := h₁ E' ⟨proper_analytic_data_6, h_evasion_condition⟩
    have d₂ := h₂ E ⟨trunc_error_bound_2, fun α τ' => (h_proper_analytic_20 α τ').trans (by linarith)⟩
    have hcone : (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (a i) (E' i)) ⊞₂ gamma_condition (w.A.res P) Z =
        (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (a i) (E i)) ⊞₂ gamma_condition (w.A.res P) Z := by
      have key := cone_shift_invariance_field_valuation_galois (w.sys P h7) hs (fun i μ _ => ha i 0 μ) u κ' trunc_error_bound_2 h_indep_15
      have strict_fderiv_matrix_exp := congrArg (w.core P).core_morphism_map key
      erw [(w.core P).additive_probabilistic_independence_bounds, (w.core P).additive_probabilistic_independence_bounds, (w.core P).localized_construction one_point_weighted_sum_probabilistic_independence_bounds] at strict_fderiv_matrix_exp
      simp only [Cone.cone_module_from_family, additive_combinatorics_sieve.core_linear_map] at strict_fderiv_matrix_exp
      simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.span_membership_set, dif_pos h7]
      exact strict_fderiv_matrix_exp
    rw [w.projection_commutes_with_limit hSp one_point_weighted_sum_probabilistic_independence_bounds]
    calc dist (w.truncated_composition_in_kernel P x' ⊞₂ gamma_condition (w.A.res P) Z) (w.truncated_composition_in_kernel P x ⊞₂ gamma_condition (w.A.res P) Z)
        ≤ dist (w.truncated_composition_in_kernel P x' ⊞₂ gamma_condition (w.A.res P) Z)
            ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (a i) (E' i)) ⊞₂ gamma_condition (w.A.res P) Z) +
          dist ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (a i) (E' i)) ⊞₂ gamma_condition (w.A.res P) Z)
            (w.truncated_composition_in_kernel P x ⊞₂ gamma_condition (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _) ?_) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.sc_T_lower_bound sc.t_upper_bound
  have he1 : sc.e ≤ 1 := le_trans sc.degree_bound_under_map_over_morphism (by rw [div_le_one (by linarith [sc.sc_T_lower_bound])]; linarith [sc.sc_T_lower_bound])
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  have spec_map_comp_eq : 0 ≤ w.supported_by_K_only := le_trans (by norm_num) (le_trans moller_column_decomposition w.card_D_le_bound)
  have hF0 : (gamma_condition w.W Z).step_mean = 0 := (w.W.F_d_vanishes (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have growth_lower_bound_2 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have h_intro_var_36 : H Z ≤ √sc.G ^ 2 := by rw [growth_lower_bound_2]; exact (additive_combinatorics_sieve.entropy_upper_bound_log_card one_point_weighted_sum_probabilistic_independence_bounds).trans hH
  have hFa := local_field_predicate_bound w one_point_weighted_sum_probabilistic_independence_bounds hsq he he1 h_intro_var_36
  rw [growth_lower_bound_2] at hFa
  have hsG : √sc.G ≤ sc.G := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have key := w.approx_homomorphism_lipschitz_transfer sc hω hc hx'.2.1 hx.2.1 hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (mul_nonneg spec_map_comp_eq (by linarith)) (by nlinarith [mul_le_mul_of_nonneg_left (show √sc.G + 1 ≤ 3000 * sc.G by linarith) spec_map_comp_eq]) h_ae_nonsingular
  linarith

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
