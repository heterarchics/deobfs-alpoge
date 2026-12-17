module
public import Proofs.field_sieve_approximation_2
public import Proofs.cone_evaluation_decay
import Proofs.cone_distance_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

section Core
variable {P : Nat.Primes} [Fact (P : ℕ).Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds (P : ℕ)} [W.IsDense] {D : dense_data_structure W}
  (automorphic_data_structure_automorphic_equivariance_bounds : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) {n : ℕ}

theorem cone_evaluation_distance_bound (w : main_construction_data_additive_combinatorics_sieve L) {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) {ϱ : ℝ≥0}
    (h_kernel_cond : ∀ α i μ, A α i μ ≤ ϱ) {E : σ → saturation_set → ZMod ((P : ℕ) ^ n)} {V : σ → saturation_set → 𝓞 L}
    (hV : ∀ α, Loc (V α)) {τ' : ℝ} (h_tau0_nonneg : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4) (hE : w.valid_modular_assignment P n τ' E V) :
    dist (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n A fun o α => E α o) (preserves_truncation (fun o α => V α o) (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n A fun o α => E α o)) ≤
      4 * ϱ * Fintype.card σ * sqrt_three_tau_power_plus_tau_h (2 * τ') (n * Real.log ((P : ℕ) : ℝ)) :=
  cone_localization_bound automorphic_data_structure_automorphic_equivariance_bounds hA h_kernel_cond hE.1 (Loc.iInf_mem_x hV) (f := fun α z => w.gamma_existence_2 P n (z α)) h_tau0_nonneg hτ₁ fun α => hE.2 α

end Core

theorem polynomial_log_inequality (w : main_construction_data_additive_combinatorics_sieve L) {S G : ℝ} (hS : 100 ≤ S) (hc : w.supported_by_K_only ≤ S) (hG : 1 ≤ G)
    (nonvanishing_log_representation : Real.log G ≤ S) {N : ℕ} (hN : (N : ℝ) ≤ 2 * S ^ 20) :
    400 * w.supported_by_K_only * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) ≤ S ^ 30 :=
  by
  have hS0 : 0 < S := by linarith
  have h_last_bound_4 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hl : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have linear_le_tower : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
  have h3 : S ^ 3 + 1 ≤ 2 * S ^ 3 := by
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ S by linarith) 3]
  have hX : 0 ≤ (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) := by positivity
  calc 400 * w.supported_by_K_only * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)
      = 400 * w.supported_by_K_only * ((N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)) := by ring
    _ ≤ 400 * S * ((N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) hX
    _ ≤ 400 * S * ((2 * S ^ 20) * (2 * S ^ 3) * (2 * S)) := by gcongr
    _ = 3200 * S ^ 25 := by ring
    _ ≤ S ^ 5 * S ^ 25 := by
        gcongr
        calc (3200 : ℝ) ≤ 100 ^ 5 := by norm_num
          _ ≤ S ^ 5 := by gcongr
    _ = S ^ 30 := by ring

end additive_combinatorics_sieve.Field.field_galois_approximation
