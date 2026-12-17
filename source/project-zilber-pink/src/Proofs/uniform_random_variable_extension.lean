module
public import Proofs.diophantine_approximation_majorant
public import Proofs.independent_family_props
public import Proofs.bounded_sum_collapse
public import Proofs.cone_shift_measurable

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space

variable {Γ : Type} [Fintype Γ]

theorem equidistributed_constant_extension {E : saturation_set → Γ} (h : proper_analytic_action_data E) : proper_analytic_action_data fun o (_ : Unit) => E o :=
  equiv_preserves_valid_config h (Equiv.funUnique Unit Γ).symm

theorem sum_extension_preserves_property {E E' : saturation_set → Γ} (h : proper_analytic_action_data (pair_height_add E E')) :
    proper_analytic_action_data fun o (α : Unit ⊕ Unit) => Sum.elim (fun _ => E) (fun _ => E') α o := by
  have := equiv_preserves_valid_config h (((Equiv.funUnique Unit Γ).symm.prodCongr (Equiv.funUnique Unit Γ).symm).trans
      (Equiv.sumArrowEquivProdArrow Unit Unit Γ).symm)
  convert this using 1
  funext o α
  cases α <;> rfl

theorem implies_unit {m : ℕ} [NeZero m] {τ : ℝ} {E : saturation_set → ZMod m} {V : saturation_set → ℤ} (h : exceptional_set_density_prop τ E V) :
    valid_modular_assignment τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨equidistributed_constant_extension h.1, fun _ => h.2⟩

theorem implies_sum {m : ℕ} [NeZero m] {τ : ℝ} {E E' : saturation_set → ZMod m} {V V' : saturation_set → ℤ} (h : exceptional_set_density_prop τ E V)
    (h' : exceptional_set_density_prop τ E' V') (hp : proper_analytic_action_data (pair_height_add E E')) :
    valid_modular_assignment τ (Sum.elim (fun _ : Unit => E) (fun _ : Unit => E')) (Sum.elim (fun _ => V) (fun _ => V')) := by
  refine ⟨sum_extension_preserves_property hp, fun α => ?_⟩
  cases α with
  | inl _ => exact h.2
  | inr _ => exact h'.2

theorem main_construction_data_additive_combinatorics_sieve.fourier_coefficient_sqrt_log_bound (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) {γ : ℝ → ℝ≥0} (h_card_sum_2 : Measurable γ)
    (hγ : ∀ μ, γ μ ≤ 1) {e : saturation_set → ZMod (P : ℕ)} (he : proper_analytic_action_data e) :
    p_adic_norm_formula (w.convolution_decomposition_under_partition P γ e) ≤ Real.sqrt (Real.log P) := by
  have hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B := ⟨1, hγ⟩
  have smear_eq_sum_elim : measurable_bdd_above_on_Ico (P : ℕ) (predicate_monotone_in_radius_v2 P γ) := by
    have := Cone.cone_shift_subtraction_properties.sieve_construction_is_valid (p := (P : ℕ)) (bounded_measurable_integrable_additive_combinatorics_sieve h_card_sum_2 hb) 0
    simpa [zero_or_gamma_selector] using this
  have h_k_g_snd : ∀ μ, (predicate_monotone_in_radius_v2 P γ μ : ℝ) ≤ 1 := by
    intro μ
    unfold predicate_monotone_in_radius_v2
    by_cases hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval (P : ℕ)
    · rw [Set.indicator_of_mem hμ]
      exact_mod_cast hγ μ
    · rw [Set.indicator_of_notMem hμ]
      simp
  unfold main_construction_data_additive_combinatorics_sieve.convolution_decomposition_under_partition
  rw [((w.core P).embedding_preserves_gram_and_norm ((w.digits P).convolution_decomposition_under_partition (predicate_monotone_in_radius_v2 P γ) e) ((w.digits P).convolution_decomposition_under_partition (predicate_monotone_in_radius_v2 P γ) e)).2]
  have hip := (w.digits P).invariant_2 smear_eq_sum_elim smear_eq_sum_elim he
  have hsq : p_adic_norm_formula ((w.digits P).convolution_decomposition_under_partition (predicate_monotone_in_radius_v2 P γ) e) ^ 2 = fin_sum_inclusion ((w.digits P).convolution_decomposition_under_partition (predicate_monotone_in_radius_v2 P γ) e) ((w.digits P).convolution_decomposition_under_partition (predicate_monotone_in_radius_v2 P γ) e) := by
    unfold fin_sum_inclusion
    rw [dist_self]
    ring
  obtain ⟨hfin, -, top_val_eq⟩ := (w.digits P).measure_properties_quadratic_form_energy_orthogonality_3
  have hle : ∫ μ, ((predicate_monotone_in_radius_v2 P γ μ : ℝ) * (predicate_monotone_in_radius_v2 P γ μ : ℝ)) ∂(w.digits P).m ≤ Real.log P := by
    rw [← top_val_eq]
    have : ∫ μ, ((predicate_monotone_in_radius_v2 P γ μ : ℝ) * (predicate_monotone_in_radius_v2 P γ μ : ℝ)) ∂(w.digits P).m ≤ ∫ _μ, (1 : ℝ) ∂(w.digits P).m := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
      · exact integrable_const 1
      · exact Filter.Eventually.of_forall fun μ => by
          have h1 := h_k_g_snd μ
          have h0 : (0 : ℝ) ≤ predicate_monotone_in_radius_v2 P γ μ := NNReal.coe_nonneg _
          nlinarith
    simpa [Measure.real] using this
  rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
  exact Real.sqrt_le_sqrt (by rw [hsq, hip]; exact hle)

end additive_combinatorics_sieve
