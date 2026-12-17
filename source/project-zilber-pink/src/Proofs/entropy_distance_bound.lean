module
public import Proofs.entropy_distance_bounds
public import Proofs.event_probability_bounds
public import Proofs.entropy_dependence_restriction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {Γ Δ : Type}

theorem entropy_bound_via_hamming {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hZ' : Loc Z') (f : Δ → Γ) (s : Finset Γ)
    (hs : ∀ o, Z o ∈ s) :
    H (pair_height_add Z Z') - H Z' ≤ Real.binEntropy (probability_x fun o => Z o ≠ f (Z' o)) +
      (probability_x fun o => Z o ≠ f (Z' o)) * Real.log s.card := by
  obtain ⟨I, hI, hI'⟩ := modular_update_probability.finite_support_union one_point_weighted_sum_probabilistic_independence_bounds hZ'
  have hp := independent_family_measure.depends_on_pair_independent_family_measure_3 hI hI'
  have hpr : (probability_x fun o => Z o ≠ f (Z' o)) = holomorphic_function.probability_x fun x => Z (extend_2 I x) ≠ f (Z' (extend_2 I x)) :=
    independent_family_measure.probability_depends_on_restriction hp (fun q => q.1 ≠ f q.2)
  rw [independent_family_measure.entropy_depends_on_restriction hp, independent_family_measure.entropy_depends_on_restriction hI', hpr]
  exact holomorphic_function.fano_inequality (fun x => Z (extend_2 I x)) (fun x => Z' (extend_2 I x)) f s (fun x => hs _)

theorem entropy_symmetry {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hZ' : Loc Z') : H (pair_height_add Z Z') = H (pair_height_add Z' Z) := by
  have h₁ : Loc (pair_height_add Z Z') := modular_update_probability.loc_pair_fst_snd one_point_weighted_sum_probabilistic_independence_bounds hZ' Prod.mk
  have h₂ : Loc (pair_height_add Z' Z) := modular_update_probability.loc_pair_fst_snd hZ' one_point_weighted_sum_probabilistic_independence_bounds Prod.mk
  refine le_antisymm (entropy_deterministic_map h₂ ?_) (entropy_deterministic_map h₁ ?_)
  · intro o o' h
    simp only [pair_height_add, Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩
  · intro o o' h
    simp only [pair_height_add, Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩

theorem log_k_bound_by_m {k M : ℕ} (hM : 1 ≤ M) (hk : k ≤ 3 * M * M) :
    Real.log k ≤ 2 * Real.log M + 2 := by
  have omega1_relation : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, Real.log_zero]
    linarith
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have h1 : Real.log k ≤ Real.log ((3 * M * M : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hk)
    have h2 : Real.log ((3 * M * M : ℕ) : ℝ) = Real.log 3 + 2 * Real.log M := by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
      ring
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    linarith

theorem entropy_difference_bound_additive_combinatorics_sieve {X : saturation_set → Γ} {X' : saturation_set → Δ} (hX : Loc X) (hX' : Loc X') (φ : Δ → Γ) (t : Finset Γ)
    (ht : ∀ o, X o ∈ t) {τ h : ℝ} (h_tau0_nonneg : 0 ≤ τ) (hπ : (probability_x fun o => X o ≠ φ (X' o)) ≤ τ)
    (nonvanishing_log_representation : Real.log t.card ≤ h) : H (pair_height_add X X') - H X' ≤ sqrt_three_tau_power_plus_tau_h τ h ^ 2 := by
  have hF := entropy_bound_via_hamming hX hX' φ t ht
  have pi_ne_zero_2 : 0 ≤ probability_x fun o => X o ≠ φ (X' o) := modular_update_probability.density_nonneg_equidistribution_zeta_properties_3 _
  have h_level_bound : (probability_x fun o => X o ≠ φ (X' o)) ≤ 1 := modular_update_probability.probability_at_most_one _
  have hb : Real.binEntropy (probability_x fun o => X o ≠ φ (X' o)) ≤ 3 * τ ^ ((3 : ℝ) / 4) :=
    (binomial_entropy_power_bound pi_ne_zero_2 h_level_bound).trans (by gcongr)
  have hcard : 0 ≤ Real.log t.card := by
    have orthogonal_pair_l : saturation_set := fun _ => 0
    have : 1 ≤ t.card := Finset.card_pos.mpr ⟨_, ht orthogonal_pair_l⟩
    exact Real.log_nonneg (by exact_mod_cast this)
  have hl : (probability_x fun o => X o ≠ φ (X' o)) * Real.log t.card ≤ τ * h := mul_le_mul hπ nonvanishing_log_representation hcard h_tau0_nonneg
  have hk : sqrt_three_tau_power_plus_tau_h τ h ^ 2 = 3 * τ ^ ((3 : ℝ) / 4) + τ * h := by
    unfold sqrt_three_tau_power_plus_tau_h
    have : 0 ≤ τ * h := mul_nonneg h_tau0_nonneg (hcard.trans nonvanishing_log_representation)
    rw [Real.sq_sqrt (by positivity)]
  linarith

theorem distance_bound_via_mutual_maps {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (hZ' : Loc Z') (f : Δ → Γ) (g : Γ → Δ) (s : Finset Γ) (s' : Finset Δ) (hs : ∀ o, Z o ∈ s)
    (hs' : ∀ o, Z' o ∈ s') {τ h : ℝ} (h_tau0_nonneg : 0 ≤ τ) (hf : (probability_x fun o => Z o ≠ f (Z' o)) ≤ τ)
    (hg : (probability_x fun o => Z' o ≠ g (Z o)) ≤ τ) (hh : Real.log s.card ≤ h) (hh' : Real.log s'.card ≤ h) :
    dist (gamma_condition W Z) (gamma_condition W Z') ≤ 2 * sqrt_three_tau_power_plus_tau_h τ h := by
  have h1 := entropy_difference_bound_additive_combinatorics_sieve one_point_weighted_sum_probabilistic_independence_bounds hZ' f s hs h_tau0_nonneg hf hh
  have h2 := entropy_difference_bound_additive_combinatorics_sieve hZ' one_point_weighted_sum_probabilistic_independence_bounds g s' hs' h_tau0_nonneg hg hh'
  rw [← entropy_symmetry one_point_weighted_sum_probabilistic_independence_bounds hZ'] at h2
  have transition_matrix_existence : 0 ≤ sqrt_three_tau_power_plus_tau_h τ h := Real.sqrt_nonneg _
  have e1 : √(H (pair_height_add Z Z') - H Z') ≤ sqrt_three_tau_power_plus_tau_h τ h :=
    (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq transition_matrix_existence)
  have e2 : √(H (pair_height_add Z Z') - H Z) ≤ sqrt_three_tau_power_plus_tau_h τ h :=
    (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq transition_matrix_existence)
  have hd := dist_W_triangle_bound (W := W) one_point_weighted_sum_probabilistic_independence_bounds hZ'
  linarith

end additive_combinatorics_sieve
