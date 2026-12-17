module

public import Proofs.sieve_cone_construction
public import Proofs.three_point_amalgamation
import Proofs.scaled_convex_hull
import Proofs.binomial_triangular_matrix
import Proofs.cone_module_reindexing
import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.binomial_matrix_interpolation_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem three_point_interpolation_identity (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} (hn : 1 ≤ n)
    (hrp : r < (P : ℕ)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)) (hE : uniform_random_variable (fun o i => E i o))
    {a : ℝ≥0} (ha : 0 < a) (b c : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ β, decreasing_truncated_sequence_prop n (b β)) (hc : ∀ β, decreasing_truncated_sequence_prop n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F)
    (hz : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) =
      construct_modular_element w P n (fun β i => (a • weight_function_linear r (b β) (c β)) i)
        (fun _ => (((v.val + 1 : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n))) E)
    (u : ZMod ((P : ℕ) ^ n)) :
    limit_of_frobenius_twists (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) z
        (((u.val : ℕ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) =
      construct_modular_element w P n (fun β i => ((3 * a) • weight_function_adjusted r a (b β) (c β)) i) (fun _ => u) E := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have t_inv_span_singleton : ∀ (s : ZMod ((P : ℕ) ^ n)) (V : Fin (r + 1) → ZMod ((P : ℕ) ^ n)),
      spectral_character_approximation.cone_evaluation_bounds.binomial_power_matrix (-s) (spectral_character_approximation.cone_evaluation_bounds.binomial_power_matrix s V) = V := by
    intro s V
    simp only [spectral_character_approximation.cone_evaluation_bounds.binomial_power_matrix]
    rw [Matrix.mulVec_mulVec, spectral_character_approximation.cone_evaluation_bounds.multiplicative_cone_evaluation_bounds_3, neg_add_cancel, spectral_character_approximation.cone_evaluation_bounds.at_zero_is_one, Matrix.one_mulVec]
  have zmod_prop : ∀ (s : ZMod ((P : ℕ) ^ n)) (V : Fin (r + 1) → ZMod ((P : ℕ) ^ n)),
      spectral_character_approximation.cone_evaluation_bounds.binomial_power_matrix s (spectral_character_approximation.cone_evaluation_bounds.binomial_power_matrix (-s) V) = V := by
    intro s V
    have := t_inv_span_singleton (-s) V
    rwa [neg_neg] at this
  let eT : ZMod ((P : ℕ) ^ n) → (((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      ((κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) → ZMod ((P : ℕ) ^ n))) := fun s =>
    { toFun := fun f x => spectral_character_approximation.cone_evaluation_bounds.binomial_power_matrix s (fun i => f ((x.1.1, i), x.1.2)) x.2
      invFun := fun g ν => spectral_character_approximation.cone_evaluation_bounds.binomial_power_matrix (-s) (fun i => g ((ν.1.1, ν.2), i)) ν.1.2
      left_inv := fun f => funext fun ν => congrFun (t_inv_span_singleton s (fun i => f ((ν.1.1, i), ν.2))) ν.1.2
      right_inv := fun g => funext fun x => congrFun (zmod_prop s (fun i => g ((x.1.1, x.1.2), i))) x.2 }
  let eZ : ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      (κ × (L ≃ₐ[ℚ] L) → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f β i => f ((β.1, i), β.2)
      invFun := fun g ν => g (ν.1.1, ν.2) ν.1.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f_def : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) ≃ (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) :=
    { toFun := fun ν => ((ν.1.1, ν.2), ν.1.2)
      invFun := fun x => ((x.1.1, x.2), x.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable (fun ω (β : κ × (L ≃ₐ[ℚ] L)) (i : Fin (r + 1)) => E ((β.1, i), β.2) ω) :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map hE eZ
  have hasFDeriv_re_of_hasDerivAt : ∀ (T : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (_ : ∀ β i, decreasing_truncated_sequence_prop n (T β i)) (s : ZMod ((P : ℕ) ^ n)),
      construct_modular_element w P n T (fun _ => s) E =
        w.omega_is_good.cone_module_from_family P n (fun x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) => T x.1.1 x.2)
          (fun x ω => spectral_character_approximation.cone_evaluation_bounds.binomial_power_matrix s (fun i => E ((x.1.1, i), x.1.2) ω) x.2) := by
    intro T hT s
    have hU : uniform_random_variable fun ω (x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1)) =>
        spectral_character_approximation.cone_evaluation_bounds.binomial_power_matrix s (fun i => E ((x.1.1, i), x.1.2) ω) x.2 := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map hE (eT s)
    rw [← additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_invariant_under_reindexing w.omega_is_good P n f_def (a := fun x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) => T x.1.1 x.2)
      (fun x => hT _ _) (E := fun x ω => spectral_character_approximation.cone_evaluation_bounds.binomial_power_matrix s (fun i => E ((x.1.1, i), x.1.2) ω) x.2) hU]
    rfl
  have hK1 : ∀ β i, decreasing_truncated_sequence_prop n ((a • weight_function_linear r (b β) (c β)) i) := fun β i =>
    spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.scaled_convex_hull_decomposition.scaled_convex_hull_membership a (hb β) (hc β) i
  have hK2 : ∀ β i, decreasing_truncated_sequence_prop n (((3 * a) • weight_function_adjusted r a (b β) (c β)) i) := fun β i =>
    spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.scaled_convex_hull_decomposition.ternary_scaled_combination_property ha (hb β) (hc β) (hb01 β) (fun j μ h => (hbs β j μ h).2) i
  have key := three_point_amalgamation_identity w.omega_is_good P h7 hn hrp one_point_weighted_sum_probabilistic_independence_bounds ha (fun β => b β.1) (fun β => c β.1) (fun β => hb β.1)
    (fun β => hc β.1) (fun β => hb01 β.1) (fun β => hbs β.1) (fun β => hcb β.1) z
    (fun v => (hz v).trans (hasFDeriv_re_of_hasDerivAt _ hK1 _)) ((u.val : ℕ) : ℤ)
  have e1 : ((((u.val : ℕ) : ℤ) : algebraic_closure_zmod P)) = ((u.val : ℕ) : algebraic_closure_zmod P) := Int.cast_natCast _
  have e2 : ((((u.val : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n)) = u := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [e1, e2] at key
  rw [hasFDeriv_re_of_hasDerivAt _ hK2 u]
  exact key

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.binomial_matrix_interpolation_properties
