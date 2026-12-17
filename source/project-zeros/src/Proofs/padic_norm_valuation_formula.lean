module
public import Proofs.padic_val_norm_2
public import Proofs.block_lift_submodule_lattice

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace lattice_homomorphism_structure
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : matroid_structure_entropy_decomposition_determinant_3} (proj_omega_action : lattice_homomorphism_structure L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem padic_val_norm_formula_padic_valuation_submodule_lattice_2 (hb : ∀ j, b j = (ω j : L)) (deg : entropy_structure A) (ℓ : Nat.Primes) (S : proj_omega_action.W.M.Sub κ)
    (a : 𝓞 L) (ha : a ≠ 0) :
    proj_omega_action.local_valuation_weighted ω ℓ a S = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (finite_strict_complete_distance.is_pow_of_succ S) := by
  set N : ℕ := padicValInt ℓ (Algebra.norm ℤ a) with hN
  have hfin := proj_omega_action.valuation_sub_ne_top ω hb ℓ a ha S
  have h_intro_33 : ∀ S' : proj_omega_action.W.M.Sub κ, proj_omega_action.W.sub_module_closure_inductive S' →
      (proj_omega_action.local_valuation_weighted ω ℓ a S').toReal = (N : ℝ) * finite_strict_complete_distance.is_pow_of_succ S' := by
    intro S' hS'
    rw [proj_omega_action.padic_val_norm_formula_padic_valuation_submodule_lattice_3 ω hb deg ℓ S' hS' a ha, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)]
  have hlg : ∀ S' : proj_omega_action.W.M.Sub κ, |finite_strict_complete_distance.is_pow_of_succ S - finite_strict_complete_distance.is_pow_of_succ S'| ≤ valued_lattice.D1_lt_d S S' := by
    intro S'
    have h := valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_3 S S'
    simpa only [finite_strict_complete_distance.val_unfold] using h
  have h_n_inl : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  set C : ℝ := (N : ℝ) * Fintype.card D + N + 1 with hC
  have c_pos : 0 < C := by positivity
  have key : (proj_omega_action.local_valuation_weighted ω ℓ a S).toReal = (N : ℝ) * finite_strict_complete_distance.is_pow_of_succ S := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨S', hS', hdist⟩ := proj_omega_action.approximation_by_full_wide_submodule S (ε / C) (div_pos hε c_pos)
    have h1 := proj_omega_action.valuation_toReal_lipschitz ω hb ℓ a ha S S'
    have h2 := hlg S'
    have h3 := h_intro_33 S' hS'
    have moller_column_decomposition : 0 ≤ valued_lattice.D1_lt_d S S' := valued_lattice.dist_nonneg_modular_lattice_metric _ _
    have h_finrank_bound_3 : C * valued_lattice.D1_lt_d S S' ≤ ε := by
      have := (lt_div_iff₀ c_pos).1 hdist
      nlinarith
    rw [Real.dist_eq]
    have h4 : |(N : ℝ) * finite_strict_complete_distance.is_pow_of_succ S' - (N : ℝ) * finite_strict_complete_distance.is_pow_of_succ S| ≤ (N : ℝ) * valued_lattice.D1_lt_d S S' := by
      rw [← mul_sub, abs_mul, abs_of_nonneg h_n_inl, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left h2 h_n_inl
    calc |(proj_omega_action.local_valuation_weighted ω ℓ a S).toReal - (N : ℝ) * finite_strict_complete_distance.is_pow_of_succ S|
        = |((proj_omega_action.local_valuation_weighted ω ℓ a S).toReal - (proj_omega_action.local_valuation_weighted ω ℓ a S').toReal) +
            ((N : ℝ) * finite_strict_complete_distance.is_pow_of_succ S' - (N : ℝ) * finite_strict_complete_distance.is_pow_of_succ S)| := by rw [h3]; ring_nf
      _ ≤ |(proj_omega_action.local_valuation_weighted ω ℓ a S).toReal - (proj_omega_action.local_valuation_weighted ω ℓ a S').toReal| +
            |(N : ℝ) * finite_strict_complete_distance.is_pow_of_succ S' - (N : ℝ) * finite_strict_complete_distance.is_pow_of_succ S| := abs_add_le _ _
      _ ≤ (N : ℝ) * Fintype.card D * valued_lattice.D1_lt_d S S' + (N : ℝ) * valued_lattice.D1_lt_d S S' := add_le_add h1 h4
      _ ≤ C * valued_lattice.D1_lt_d S S' := by rw [hC]; nlinarith
      _ ≤ ε := h_finrank_bound_3
  rw [← ENNReal.ofReal_toReal hfin, key, ENNReal.ofReal_mul h_n_inl, ENNReal.ofReal_natCast]

end lattice_homomorphism_structure

end additive_combinatorics_sieve.Field
