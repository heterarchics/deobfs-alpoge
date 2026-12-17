module

public import Proofs.measurable_indicator_ring
public import Proofs.sl2_filtered_module
import Proofs.binomial_mod_p_identities

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.periodic_function_ring
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {K : Type} [Field K]

theorem periodic_function_fourier_expansion (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) {g : ℤ → K}
    (hg : Function.Periodic g (p ^ k : ℕ)) :
    ∃ co : ℕ → K, ∀ H, g H = ∑ i ∈ Finset.range (p ^ k), co i * binomial_coefficient_seq K (-1) (-1) i H := by
  have hq : (0 : ℤ) < (p ^ k : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos k
  refine ⟨fun i => (fwdDiff 1)^[i] (fun r : ℕ => g (-(r : ℤ) - 1)) 0, fun H => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = (-H - 1) % (p ^ k : ℕ) :=
    ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')⟩
  have e := Int.emod_add_mul_ediv (-H - 1) (p ^ k : ℕ)
  have hrk : r < p ^ k := by have := Int.emod_lt_of_pos (-H - 1) hq; rw [← hr] at this; omega
  have h1 := hg.int_mul (-((-H - 1) / (p ^ k : ℕ))) (-(r : ℤ) - 1)
  rw [Int.cast_id, show -(r : ℤ) - 1 + _ = H by rw [hr]; linear_combination -e] at h1
  have h2 := shift_eq_sum_fwdDiff_iter (1 : ℕ) (fun r : ℕ => g (-(r : ℤ) - 1)) r 0
  simp only [zero_add, smul_eq_mul, mul_one] at h2
  rw [h1, h2, Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ p ^ k))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have := Function.Periodic.int_mul (f := fun m : ℤ => ((Ring.choose m i : ℤ) : K))
      (fun m => filtration_bounds_and_binomial_weights.choose_mod_pJ_invariant K p m (Finset.mem_range.1 hi))
      ((-H - 1) / (p ^ k : ℕ)) r
    simp only [binomial_coefficient_seq, nsmul_eq_mul, zero_add, smul_eq_mul, mul_one, Int.cast_id] at this ⊢
    rw [show -1 * H + -1 = r + (-H - 1) / (p ^ k : ℕ) * (p ^ k : ℕ) by
      rw [hr]; linear_combination -e, this, Ring.choose_natCast, Int.cast_natCast, mul_comm]
  · intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega), zero_smul]

variable {p : ℕ}

theorem digit_function_scaling (hp : p ≠ 0) (j l : ℕ) (a : ℝ) : floor_scaled_power_filtration_pair_tov_chain p j a = floor_scaled_power_filtration_pair_tov_chain p (j + l) a / (p ^ l : ℕ) := by
  rw [floor_scaled_power_filtration_pair_tov_chain, floor_scaled_power_filtration_pair_tov_chain, ← Int.floor_div_natCast]
  congr 1
  field_simp
  push_cast
  ring

def periodic_composed_function_set (K : Type) (p D : ℕ) : Set (ℝ → K) :=
  {f | ∃ (k : ℕ) (g : ℤ → K), Function.Periodic g (p ^ k : ℕ) ∧ f = g ∘ floor_scaled_power_filtration_pair_tov_chain p (D + k)}

theorem periodic_div_composition_periodic_function_ring_3 {β : Type} (hp : p ≠ 0) {k : ℕ} (l : ℕ) {g : ℤ → β}
    (hg : Function.Periodic g (p ^ k : ℕ)) :
    Function.Periodic (fun n : ℤ => g (n / (p ^ l : ℕ))) (p ^ (k + l) : ℕ) := fun n => by
  dsimp only
  rw [pow_add, Nat.cast_mul, Int.add_mul_ediv_right _ _ (by exact_mod_cast pow_ne_zero l hp), hg]

theorem polynomial_set_closed_under_mul (hp : p ≠ 0) (D : ℕ) :
    ∀ f ∈ periodic_composed_function_set K p D, ∀ f' ∈ periodic_composed_function_set K p D, f * f' ∈ periodic_composed_function_set K p D := by
  rintro _ ⟨k, g, hg, rfl⟩ _ ⟨l, g', hg', rfl⟩
  refine ⟨k + l, _, (periodic_div_composition_periodic_function_ring_3 hp l hg).mul (add_comm l k ▸ periodic_div_composition_periodic_function_ring_3 hp k hg'), ?_⟩
  ext a
  simp only [Pi.mul_apply, Function.comp, digit_function_scaling hp (D + k) l, digit_function_scaling hp (D + l) k]
  ring_nf

theorem digit_truncation_modulo (hp : p ≠ 0) (D k : ℕ) (a : ℝ) :
    floor_scaled_power_filtration_pair_tov_chain p (D + k) (truncated_composition_in_kernel p D a) = floor_scaled_power_filtration_pair_tov_chain p (D + k) a % (p ^ k : ℕ) := by
  rw [Int.emod_def, ← digit_function_scaling hp D k, truncated_composition_in_kernel, floor_scaled_power_filtration_pair_tov_chain, floor_scaled_power_filtration_pair_tov_chain, floor_scaled_power_filtration_pair_tov_chain, ← Int.floor_sub_intCast]
  congr 1
  field_simp [pow_add]
  push_cast
  ring

theorem digit_approx_converges (hp : 1 < p) (D : ℕ) (a : ℝ) :
    Tendsto (fun k => (floor_scaled_power_filtration_pair_tov_chain p (D + k) a : ℝ) / (p : ℝ) ^ (D + k)) atTop (𝓝 a) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => a - ((p : ℝ) ^ n)⁻¹)
    (f := fun n => (floor_scaled_power_filtration_pair_tov_chain p n a : ℝ) / (p : ℝ) ^ n)
    (by simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt h1)).const_sub a) tendsto_const_nhds
    (fun n => ?_) fun n => ?_).comp (tendsto_atTop_mono (fun k => Nat.le_add_left k D) tendsto_id)
  all_goals
    dsimp only [floor_scaled_power_filtration_pair_tov_chain]
    have := pow_pos (by positivity : (0 : ℝ) < p) n
  · rw [le_div_iff₀ this, sub_mul, inv_mul_cancel₀ this.ne']
    linarith [Int.sub_one_lt_floor (a * (p : ℝ) ^ n)]
  · exact (div_le_iff₀ this).2 (Int.floor_le _)

theorem truncation_measurable (hp : 1 < p) (D : ℕ) :
    Measurable[.generateFrom (setRingFromFunctions (periodic_composed_function_set K p D))] (truncated_composition_in_kernel p D) := by
  refine @measurable_of_tendsto_metrizable _ _ (.generateFrom _) _ _ _ _
    (fun k a => (floor_scaled_power_filtration_pair_tov_chain p (D + k) (truncated_composition_in_kernel p D a) : ℝ) / (p : ℝ) ^ (D + k)) _ (fun k => ?_)
    (tendsto_pi_nhds.2 fun a => digit_approx_converges hp D _)
  refine measurable_from_indicators fun T _ => ⟨k, fun n => T.indicator 1
    (((n % (p ^ k : ℕ) : ℤ) : ℝ) / (p : ℝ) ^ (D + k)), fun n => by simp, ?_⟩
  ext a
  simp only [Set.indicator, Function.comp, Pi.one_apply]
  rw [← digit_truncation_modulo (by omega : p ≠ 0)]
  rfl

end entropy_decomposition_determinant.module_map_teichmuller.periodic_function_ring
