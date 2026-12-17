module
public import Proofs.field_approximation_sieve
public import Proofs.field_sieve_approximation_5
public import Proofs.galois_field_property_2
public import Proofs.additive_sieve_constraints
public import Proofs.sieve_majorant_growth_bound
public import Proofs.projection_contraction_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

def main_hypothesis_bundle_field_sieve_construction (κ : ℕ) (ω : prime_weight_structure) (g : Parameters) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) : Prop :=
  parameter_constraints_structure_additive_combinatorics_sieve κ ω g Lp m h k Y ℓ S G wd ∧ w.field_approximation_condition_field_sieve_construction ω Y (S ^ κ)⁻¹ ∧ w.supported_by_K_only ≤ ℓ

variable {w} {κ : ℕ} {ω : prime_weight_structure} {g : Parameters} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ}

private theorem main_hypothesis_basic_bounds (hR : w.main_hypothesis_bundle_field_sieve_construction κ ω g Lp m h k Y ℓ S G wd) :
    ℓ ≤ m ∧ (1 : ℝ) ≤ m ∧ (m : ℝ) ^ 10 ≤ S := by
  have hC := hR.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hC.m_ge
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [hC.ell_lower_bound]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [hC.kappa_lower_bound] : κ ≠ 0)
    linarith [hC.power_bound_4, hC.ell_lower_bound]
  have eval_sum_result : (m : ℝ) ^ 10 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by linarith [hC.kappa_lower_bound])
  exact ⟨hℓ, hm1, eval_sum_result.trans hC.s_lower_bound_2⟩

private theorem supported_by_K_lower_bound (hR : w.main_hypothesis_bundle_field_sieve_construction κ ω g Lp m h k Y ℓ S G wd) : (1 : ℝ) ≤ w.supported_by_K_only := by
  obtain ⟨_, _, m₀, _, _, h0, hm, _⟩ := hR.2.1
  have : (1 : ℝ) ≤ m₀ := by exact_mod_cast h0
  linarith

theorem main_hypothesis_bundle_field_sieve_construction.main_hypothesis_implies_ultrafilter_growth (hR : w.main_hypothesis_bundle_field_sieve_construction κ ω g Lp m h k Y ℓ S G wd) : w.ultrafilter_growth_data ω S G := by
  obtain ⟨hℓ, -, eval_sum_result⟩ := main_hypothesis_basic_bounds hR
  have hc := supported_by_K_lower_bound hR
  refine ⟨hR.1.main_hypothesis_implies_ultrafilter_growth, hR.2.1.omega_is_valid, ?_⟩
  have : w.supported_by_K_only ^ 10 ≤ (m : ℝ) ^ 10 := pow_le_pow_left₀ (by linarith) (hR.2.2.trans hℓ) 10
  linarith

theorem main_hypothesis_bundle_field_sieve_construction.mono {κ' : ℕ} (hR : w.main_hypothesis_bundle_field_sieve_construction κ' ω g Lp m h k Y ℓ S G wd) (hκ : 10 ≤ κ)
    (hκκ' : κ ≤ κ') : w.main_hypothesis_bundle_field_sieve_construction κ ω g Lp m h k Y ℓ S G wd := by
  have hS : (100 : ℝ) ≤ S := hR.1.main_hypothesis_implies_ultrafilter_growth.1
  refine ⟨hR.1.mono hκ hκκ', main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono w ?_ hR.2.1, hR.2.2⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hκκ')

theorem main_hypothesis_bundle_field_sieve_construction.counting_and_lower_bound (hR : w.main_hypothesis_bundle_field_sieve_construction κ ω g Lp m h k Y ℓ S G wd) {n q : ℕ}
    (hq : sieving_condition_additive_combinatorics_sieve κ ω m ℓ S wd n q) (hd : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ S)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    w.parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : ι => q) ∧ ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
  obtain ⟨hF, z_sub_x_ne_zero⟩ := fiberwise_counting_bounds.counting_and_lower_bound hR.1 hq ι
  refine ⟨fun α => ⟨?_, (hF α).2⟩, z_sub_x_ne_zero⟩
  exact (mul_le_mul_of_nonneg_left hq.2 (Nat.cast_nonneg _)).trans hd

theorem main_hypothesis_bundle_field_sieve_construction.cardinality_times_m_ell_sq_leq_S (hR : w.main_hypothesis_bundle_field_sieve_construction κ ω g Lp m h k Y ℓ S G wd) :
    (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ S := by
  obtain ⟨hℓ, hm1, eval_sum_result⟩ := main_hypothesis_basic_bounds hR
  have nonneg_l : 0 ≤ ℓ := by linarith [hR.1.ell_lower_bound]
  have hd : (Fintype.card w.D : ℝ) ≤ m := (w.card_D_le_bound.trans hR.2.2).trans hℓ
  have h2 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ nonneg_l hℓ 2
  have h4 : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ (m : ℝ) * (m * (m : ℝ) ^ 2) :=
    mul_le_mul hd (mul_le_mul_of_nonneg_left h2 (by linarith)) (by positivity) (by linarith)
  have h5 : (m : ℝ) * (m * (m : ℝ) ^ 2) ≤ (m : ℝ) ^ 10 := by
    calc (m : ℝ) * (m * (m : ℝ) ^ 2) = (m : ℝ) ^ 4 := by ring
      _ ≤ (m : ℝ) ^ 10 := pow_le_pow_right₀ hm1 (by norm_num)
  linarith

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
