module
public import Proofs.sieve_majorant_bounds
public import Proofs.sieve_counting_bounds
public import Proofs.tiling_parameter_sequence
public import Proofs.energy_integral_bound
public import Proofs.sieve_weight_positivity
public import Proofs.field_sieve_main_hypothesis
public import Proofs.independent_family_bounds
public import Proofs.weight_function_transfer
public import Proofs.fin_pair_coordinate_splitting
public import Proofs.galois_diophantine_approx
public import Proofs.galois_partition_bound
public import Proofs.field_condition_transfer

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace fiberwise_counting_bounds
open additive_combinatorics_sieve.CoefficientData

section cone_approximation_exists
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {κ : ℕ} {ω : prime_weight_structure} {g : Parameters} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA commuting_subalgebra_def : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L}

theorem basic_parameter_bounds_fiberwise_counting_bounds (quadratic_fourier_bound : w.main_hypothesis_bundle_field_sieve_construction κ ω g Lp m h k Y ℓ S G wd) :
    (1 : ℝ) ≤ m ∧ ℓ ≤ m ∧ (m : ℝ) ^ 3 ≤ S ∧ (m : ℝ) ^ 3 ≤ wd ∧ ((2 : ℝ) ^ h) ^ 2 ≤ S :=
  additive_combinatorics_sieve.fiberwise_counting_bounds.basic_parameter_bounds_fiberwise_counting_bounds quadratic_fourier_bound.1

theorem product_upper_bound_G (quadratic_fourier_bound : w.main_hypothesis_bundle_field_sieve_construction κ ω g Lp m h k Y ℓ S G wd) :
    ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ ≤ G :=
  additive_combinatorics_sieve.fiberwise_counting_bounds.product_upper_bound_G quadratic_fourier_bound.1

theorem sieve_majorant_conclusion (quadratic_fourier_bound : w.main_hypothesis_bundle_field_sieve_construction κ ω g Lp m h k Y ℓ S G wd) {ι : Type} [Fintype ι]
    {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} (hc : (Fintype.card ι : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2)
    (hst : ∀ P ∈ ω.S, ∀ x, decreasing_truncated_sequence_prop (2 * m) (a P x)) (hle : ∀ P x i μ, (a P x i μ : ℝ) ≤ 1) :
    bounded_coefficient_condition_additive_combinatorics_sieve ω S (2 * m) a :=
  additive_combinatorics_sieve.fiberwise_counting_bounds.sieve_majorant_conclusion quadratic_fourier_bound.1 hc hst hle

theorem fiberwise_to_sigma_bound (quadratic_fourier_bound : w.main_hypothesis_bundle_field_sieve_construction κ ω g Lp m h k Y ℓ S G wd)
    (hT : tiling_hypotheses g Lp m (2 ^ h) k wd r iA commuting_subalgebra_def) (sign_eq_eval : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : sieving_condition_additive_combinatorics_sieve κ ω m ℓ S wd (2 * m) q)
    (H : ∀ α : Fin (2 ^ h), w.compatibility_condition_extension_data_boundedness ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (orbit_set_def (2 ^ h) a (sieve_sum_expression m k wd (r α) μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹) :
    w.compatibility_condition_extension_data_boundedness ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) i μ =>
                                                         (orbit_set_def (2 ^ h) (sign_eq_eval x).2 (sieve_sum_expression m k wd (r (sign_eq_eval x).1) μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal) β
        (fun _ => q) ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, h_wd_eq, analytic_bound⟩ := basic_parameter_bounds_fiberwise_counting_bounds quadratic_fourier_bound
  have h_nonneg_val_2 : 0 ≤ wd := le_trans (by positivity) h_wd_eq
  have nonneg_l : 0 ≤ 200 * ℓ := by linarith [quadratic_fourier_bound.1.ell_lower_bound_2]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have h_def_eq_2 := product_upper_bound_G quadratic_fourier_bound
  have hB1 : (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    refine le_trans ?_ h_def_eq_2
    have : 0 ≤ (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by positivity
    nlinarith
  have hcast : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
  have h_sum_mult_log : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ =
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have sum_const_eq : ∑ _a : Fin (2 ^ h), ((m : ℝ) ^ 30)⁻¹ = (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBs : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    rw [h_sum_mult_log]; refine le_trans (le_of_eq ?_) h_def_eq_2; ring
  have he : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have h_extra_37 : ∀ (α : Fin (2 ^ h)) (P : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ),
      (((orbit_set_def (2 ^ h) a (sieve_sum_expression m k wd (r α) μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    intro α P a i μ
    have : orbit_set_def (2 ^ h) a (sieve_sum_expression m k wd (r α) μ i / six_log_four_b_plus_one (m_div_four_minus_one m)) ≤ 1 := by
      unfold orbit_set_def; exact min_le_left _ _
    simpa using this
  have obtained_val : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by rw [hcast]; exact analytic_bound
  have H_product_rule := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.height_prod_le (w := w) quadratic_fourier_bound.main_hypothesis_implies_ultrafilter_growth (n := 2 * m) (A := 2 ^ h) obtained_val (β := β)
    (s := fun α (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
      (orbit_set_def (2 ^ h) a (sieve_sum_expression m k wd (r α) μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ)
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => hB1) hBs (fun _ => he)
    (fun α _ _ a => additive_combinatorics_sieve.fiberwise_counting_bounds.construction_from_tiling hT α a) h_extra_37
    (quadratic_fourier_bound.counting_and_lower_bound hq quadratic_fourier_bound.product_bound_c_times_three_Q_pow_thirteen _).1 H
  have hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S (2 * m) (fun (_ : Nat.Primes) (x : Fin (2 ^ h) × Fin (2 ^ h)) i μ =>
      (orbit_set_def (2 ^ h) x.1 (sieve_sum_expression m k wd (r x.2) μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal) := by
    refine sieve_majorant_conclusion quadratic_fourier_bound ?_ (fun _ _ x => additive_combinatorics_sieve.fiberwise_counting_bounds.construction_from_tiling hT x.2 x.1)
      (fun P x => h_extra_37 x.2 P x.1)
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [sq]
  have hasFDeriv_re_of_hasDerivAt := sieve_transfer_properties.type_equiv_reindexing (w := w) ((Equiv.prodComm _ _).trans sign_eq_eval.symm) (q := fun _ : σ => q)
    (p := fun _ => q) (fun _ => rfl)
    (a' := fun (_ : Nat.Primes) (x : σ) i μ =>
      (orbit_set_def (2 ^ h) (sign_eq_eval x).2 (sieve_sum_expression m k wd (r (sign_eq_eval x).1) μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal)
    hst (fun P _ y => by simp [Equiv.prodComm]) H_product_rule
  refine sieve_transfer_properties.monotone_sieve_error_approximation hasFDeriv_re_of_hasDerivAt ?_ ?_
  · rw [h_sum_mult_log]
  · rw [sum_const_eq]

theorem sigma_indexed_bound (quadratic_fourier_bound : w.main_hypothesis_bundle_field_sieve_construction κ ω g Lp m h k Y ℓ S G wd)
    (hT : tiling_hypotheses g Lp m (2 ^ h) k wd r iA commuting_subalgebra_def) (sign_eq_eval : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : sieving_condition_additive_combinatorics_sieve κ ω m ℓ S wd (2 * m) q)
    (H : ∀ x : σ, w.compatibility_condition_extension_data_boundedness ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) =>
        (make_tile hT (sign_eq_eval x).1 (sign_eq_eval x).2 (sign_eq_eval x).1.isLt).truncated_indicator_sum Lp) β (fun _ => q) (m * wd)
        ((m : ℝ) ^ 38)⁻¹) :
    w.compatibility_condition_extension_data_boundedness ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) =>
        (make_tile hT (sign_eq_eval x).1 (sign_eq_eval x).2 (sign_eq_eval x).1.isLt).truncated_indicator_sum Lp) β (fun _ => q)
      (Fintype.card σ * (m * wd) + S ^ 31) (Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, h_wd_eq, analytic_bound⟩ := basic_parameter_bounds_fiberwise_counting_bounds quadratic_fourier_bound
  have h_nonneg_val_2 : 0 ≤ wd := le_trans (by positivity) h_wd_eq
  have h_one_le_l : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ (by linarith [quadratic_fourier_bound.1.ell_lower_bound_2])
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have h_def_eq_2 := product_upper_bound_G quadratic_fourier_bound
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr sign_eq_eval, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hsum : ∑ _x : σ, (m : ℝ) * wd = Fintype.card σ * (m * wd) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have sum_const_eq : ∑ _x : σ, ((m : ℝ) ^ 38)⁻¹ = Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBs : ∑ _x : σ, (m : ℝ) * wd ≤ G := by
    rw [hsum, hcard]
    refine le_trans ?_ h_def_eq_2
    have h0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) := by positivity
    calc ((2 : ℝ) ^ h) ^ 2 * (m * wd) = ((2 : ℝ) ^ h) ^ 2 * (m * wd) * 1 * 1 := by ring
      _ ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) * m * (200 * ℓ) ^ κ := by gcongr
      _ = ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  have hB : (m : ℝ) * wd ≤ G := by
    refine le_trans ?_ hBs
    rw [hsum, hcard]
    have : (1 : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2 := one_le_pow₀ hA1
    have h0 : 0 ≤ (m : ℝ) * wd := by positivity
    nlinarith
  have he : ((m : ℝ) ^ 38)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have hσ : (Fintype.card σ : ℝ) ≤ S := hcard ▸ analytic_bound
  have hsg := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.multi_index_bound (w := w) quadratic_fourier_bound.main_hypothesis_implies_ultrafilter_growth (n := 2 * m) hσ (β := β)
    (s := fun x (_ : Nat.Primes) => (make_tile hT (sign_eq_eval x).1 (sign_eq_eval x).2 (sign_eq_eval x).1.isLt).truncated_indicator_sum Lp)
    (q := fun _ => q) (B := fun _ => (m : ℝ) * wd) (e := fun _ => ((m : ℝ) ^ 38)⁻¹)
    (fun _ => hB) hBs (fun _ => he) (fun x _ _ => additive_combinatorics_sieve.fiberwise_counting_bounds.from_tiling hT (sign_eq_eval x).1 (sign_eq_eval x).2)
    (fun x _ d μ => by exact_mod_cast additive_combinatorics_sieve.fiberwise_counting_bounds.t_le_one _ Lp d μ)
    (quadratic_fourier_bound.counting_and_lower_bound hq quadratic_fourier_bound.product_bound_c_times_three_Q_pow_thirteen σ).1 H
  refine sieve_transfer_properties.monotone_sieve_error_approximation hsg ?_ ?_
  · rw [hsum]
  · rw [sum_const_eq]

end cone_approximation_exists

end fiberwise_counting_bounds

end additive_combinatorics_sieve.Field.field_galois_approximation
