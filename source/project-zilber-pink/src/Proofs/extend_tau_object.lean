module
public import Proofs.lipschitz_approximation_predicate
public import Proofs.field_sieve_reduction_map
public import Proofs.covering_contraction_bounds
public import Proofs.entropy_distance_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.shift_error_bound (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} (hω : w.monotone_predicate_le ω) {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} {R B e τ ε τ' h : ℝ} (J : w.approximation_structure_field_sieve_construction ω β q n a R B e τ ε) (ha : decreasing_truncated_sequence_prop n a)
    (imaginary_part_inequality : ∀ m μ, a m μ ≤ 1) (hτ : τ ≤ τ') (hτ' : 2 * τ' ≤ 1) (hq : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n / q ≤ τ)
    (hh : ∀ P ∈ ω.S, n * Real.log P ≤ h) :
    ∃ J' : w.approximation_structure_field_sieve_construction ω β q n a R B (e + 4 * sqrt_three_tau_power_plus_tau_h (2 * τ') h) τ' ε, J'.Y = J.Y := by
  have hκ : ∀ t s, 0 ≤ sqrt_three_tau_power_plus_tau_h t s := fun _ _ => Real.sqrt_nonneg _
  refine ⟨⟨J.Y, J.eqv, J.valid_implies_well_formed, J.fix,
    fun X hX => main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w (J.approx X hX) le_rfl le_rfl
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (hκ (2 * τ') h))),
    fun X hX => ?_⟩, rfl⟩
  refine prime_weight_structure.weight_exception_sum_bound.mono ω (J.names X hX) le_rfl ?_
  intro P hP left_kernel_of_one_minus_eps E hE
  have g_nonzero_tau : 0 ≤ τ := le_trans (by positivity) (hq P hP)
  obtain ⟨E₀, h_disjoint_surj_3⟩ := v_mod_p_reduction w (hω hP) (n := n) (β := β) hX
  have det_w_nonzero : w.good_reduction_condition_field_sieve_construction P n τ E₀ (fun o => inv_apply_2 (w.ext_galois_basis β) (X o)) := h_disjoint_surj_3.mono (by push_cast; exact hq P hP)
  have kernel_nonzero : probability_x (fun o => E o ≠ E₀ o) ≤ 2 * τ' := by linarith [hE.relation_orthogonality det_w_nonzero]
  have hU : ∀ F : saturation_set → ZMod ((P : ℕ) ^ n), proper_analytic_action_data F → proper_analytic_action_data fun o (_ : Unit) => F o := fun F hF => by
    have h' := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.equiv_preserves_valid_config hF (Equiv.funUnique Unit (ZMod ((P : ℕ) ^ n))).symm
    convert h' using 1
    funext o u
    simp
  have hd := w.omega_is_good.distance_bound_via_agreement P (a := fun _ => a) (fun _ => ha) (ϱ := 1) (fun _ m μ => by exact_mod_cast imaginary_part_inequality m μ)
    (E := fun _ => E) (E' := fun _ => E₀) (hU E hE.equiv_extension_preserves_injectivity) (hU E₀ h_disjoint_surj_3.equiv_extension_preserves_injectivity) (by linarith) hτ' (fun _ => kernel_nonzero)
  have g_lt_encard : ∀ F : Unit → saturation_set → ZMod ((P : ℕ) ^ n),
      w.omega_is_good.cone_module_from_family P n (fun _ => a) F = w.omega_is_good.span_membership_set P n a (F ()) := by
    intro F
    simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family, Finset.univ_unique]
    exact finprod_singleton _ _
  rw [g_lt_encard, g_lt_encard] at hd
  have hk : sqrt_three_tau_power_plus_tau_h (2 * τ') (n * Real.log P) ≤ sqrt_three_tau_power_plus_tau_h (2 * τ') h := by
    unfold sqrt_three_tau_power_plus_tau_h
    gcongr
    · linarith
    · exact hh P hP
  calc dist (w.truncated_composition_in_kernel P (J.Y X)) (w.omega_is_good.span_membership_set P n a E)
      ≤ dist (w.truncated_composition_in_kernel P (J.Y X)) (w.omega_is_good.span_membership_set P n a E₀) + dist (w.omega_is_good.span_membership_set P n a E₀) (w.omega_is_good.span_membership_set P n a E) :=
        dist_triangle _ _ _
    _ ≤ e + 4 * sqrt_three_tau_power_plus_tau_h (2 * τ') h := by
      rw [dist_comm (w.omega_is_good.span_membership_set P n a E₀)]
      have := left_kernel_of_one_minus_eps E₀ det_w_nonzero
      simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hd
      linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
