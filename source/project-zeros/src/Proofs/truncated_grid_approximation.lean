module

public import Proofs.gauss_sum_moment_function
public import Proofs.cone_measure_integral
public import Proofs.cone_set_integrability
public import Proofs.spectrum_truncation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.measurable_function_integral_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.truncation_cone_approximation

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

theorem support_in_interval (hf : bounded_support_function p n ϖ f) {μ : ℝ} (h : 0 < f μ) :
    μ ∈ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) := by
  by_contra hμ
  have := hf.support_outside_range μ hμ
  omega

theorem measurable_truncated_grid_property (hf : bounded_support_function p n ϖ f) (g : Fin (m + 1) → ℝ → ℝ≥0) (hg : ∀ i, Measurable (g i))
    (B : ℝ≥0) (hB : ∀ i μ, 0 < f μ → g i μ ≤ B) :
    all_satisfy_predicate n (fun i j μ => if j < f μ then g i μ else 0) := by
  intro i
  refine ⟨fun j => ?_, ⟨B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact Measurable.ite (hf.measurable MeasurableSet.of_discrete) (hg i) measurable_const
  · dsimp only
    split_ifs with h
    · exact hB i μ (by omega)
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    dsimp only
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem of_truncation_cone_approximation (hf : bounded_support_function p n ϖ f) : all_satisfy_predicate n (shifted_threshold_coefficient r m k f) := by
  intro i
  refine ⟨fun j => ?_, ⟨((5 * r + m : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ =>
      if (i : ℕ) + j < t then ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  · unfold shifted_threshold_coefficient
    split_ifs
    · exact_mod_cast (by omega)
    · exact zero_le
  · unfold shifted_threshold_coefficient
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold shifted_threshold_coefficient
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem of_derived : nondecreasing_with_shifted_j p (shifted_threshold_coefficient r m k f) := by
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · unfold shifted_threshold_coefficient
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · unfold shifted_threshold_coefficient
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exfalso; omega
    · exact le_rfl

theorem zero_function_satisfies_property : all_satisfy_predicate n (0 : mono_data m) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

def pair_reflection_below_threshold (m : ℕ) (F : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 + x.2 < F then (m - (m - (x.1 + x.2)) - x.1, x.2 + x.1 - (m - (m - (x.1 + x.2)) - x.1)) else x

theorem antisymmetric_sum_vanishes (m n F : ℕ) (hF : F ≤ n) (c : ℕ → ℝ) :
    ∑ i : Fin (m + 1), ∑ j ∈ Finset.range n,
      (if (i : ℕ) + j < F then c ((i : ℕ) + j) * (((m - (m - ((i : ℕ) + j)) : ℕ) : ℝ) - 2 * ((i : ℕ) : ℝ)) else 0) = 0 := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n,
      (if i + j < F then c (i + j) * (((m - (m - (i + j)) : ℕ) : ℝ) - 2 * (i : ℝ)) else 0)) (m + 1)]
  rw [← Finset.sum_product' (Finset.range (m + 1)) (Finset.range n) (fun i j =>
      (if i + j < F then c (i + j) * (((m - (m - (i + j)) : ℕ) : ℝ) - 2 * (i : ℝ)) else 0))]
  refine Finset.sum_involution (fun x _ => pair_reflection_below_threshold m F x) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    by_cases h : i + j < F
    · have e1 : m - (m - (i + j)) - i + (j + i - (m - (m - (i + j)) - i)) = i + j := by omega
      simp only [pair_reflection_below_threshold, if_pos h, e1]
      rw [Nat.cast_sub (by omega : i ≤ m - (m - (i + j)))]
      ring
    · simp only [pair_reflection_below_threshold, if_neg h, add_zero]
  · rintro ⟨i, j⟩ hx kernel_nonzero_2
    simp only [Finset.mem_product, Finset.mem_range] at hx
    by_cases h : i + j < F
    · simp only [pair_reflection_below_threshold, if_pos h]
      intro heq
      apply kernel_nonzero_2
      have hi : m - (m - (i + j)) - i = i := (Prod.mk.injEq _ _ _ _ ▸ heq).1
      simp only [if_pos h]
      have : ((m - (m - (i + j)) : ℕ) : ℝ) = 2 * (i : ℝ) := by
        have : m - (m - (i + j)) = 2 * i := by omega
        rw [this]; push_cast; ring
      rw [this, sub_self, mul_zero]
    · simp only [if_neg h] at kernel_nonzero_2
      exact absurd rfl kernel_nonzero_2
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
    unfold pair_reflection_below_threshold
    split_ifs with h
    · simp only
      constructor <;> omega
    · exact hx
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    unfold pair_reflection_below_threshold
    by_cases h : i + j < F
    · have e1 : m - (m - (i + j)) - i + (j + i - (m - (m - (i + j)) - i)) = i + j := by omega
      simp only [if_pos h, e1]
      ext <;> simp only <;> omega
    · simp only [if_neg h]

theorem cone_set_is_measurable : MeasurableSet (open_interval_one_to_p p) := additive_combinatorics_sieve.Cone.cone_set_is_measurable

theorem product_integrable_under_bounded_transforms {a b : ℝ → ℝ≥0} (ha : Measurable a) (hb : Measurable b)
    (hA : ∃ B : ℝ≥0, ∀ μ, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p a μ ≤ B) (hB : ∃ B : ℝ≥0, ∀ μ, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p b μ ≤ B) :
    Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p a μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p b μ : ℝ)) (inverse_measure_on_Ico p) := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  have hm : Measurable fun μ => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p a μ * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p b μ :=
    (show Measurable (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p a) from ha.indicator cone_set_is_measurable).mul
      (show Measurable (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p b) from hb.indicator cone_set_is_measurable)
  have := additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds.span_relation_cone_pairing_decomposition.bounded_measurable_integrable_cone (p := p) hm ⟨A * B, fun μ => mul_le_mul' (hA μ) (hB μ)⟩
  simpa using this

theorem bounded_transform_is_bounded {g : ℝ → ℝ≥0} (h : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) : ∃ B : ℝ≥0, ∀ μ, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ ≤ B := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun μ => ?_⟩
  unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps Set.indicator
  split_ifs
  · exact hB μ
  · exact zero_le

theorem exists_bound_for_identity_function (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) : ∃ B : ℝ≥0, ∀ μ, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => μ.toNNReal) μ ≤ B := by
  refine ⟨p, fun μ => ?_⟩
  unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps Set.indicator
  split_ifs with h
  · have h' := additive_combinatorics_sieve.Cone.spectrum_member_strict_bounds hW h
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [h'.1])]
    push_cast; exact h'.2.le
  · exact zero_le

theorem exists_bound_for_matrix_entry {a : mono_data m} (ha : all_satisfy_predicate n a) (i : Fin (m + 1)) (j : ℕ) :
    ∃ B : ℝ≥0, ∀ μ, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i j) μ ≤ B := by
  obtain ⟨B, hB⟩ := (ha i).2.1
  exact bounded_transform_is_bounded ⟨B, fun μ => hB j μ⟩

theorem integrable_double_sum_product {a b : mono_data m} (ha : all_satisfy_predicate n a) (hb : all_satisfy_predicate n b) :
    Integrable (fun μ => ∑ i, ∑ j ∈ Finset.range n, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i j) μ : ℝ))
      (inverse_measure_on_Ico p) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    product_integrable_under_bounded_transforms ((ha i).1 j) ((hb i).1 j) (exists_bound_for_matrix_entry ha i j) (exists_bound_for_matrix_entry hb i j)

theorem inner_product_integral_formula_measurable_function_integral_properties {a b : mono_data m} (ha : all_satisfy_predicate n a) (hb : all_satisfy_predicate n b) :
    cone_pairing_sum p n a b =
      ∫ μ, ∑ i, ∑ j ∈ Finset.range n, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i j) μ : ℝ) ∂inverse_measure_on_Ico p := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    product_integrable_under_bounded_transforms ((ha i).1 j) ((hb i).1 j) (exists_bound_for_matrix_entry ha i j) (exists_bound_for_matrix_entry hb i j)]
  unfold cone_pairing_sum additive_combinatorics_sieve.Cone.cross_sum_p_adic
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ =>
    product_integrable_under_bounded_transforms ((ha i).1 j) ((hb i).1 j) (exists_bound_for_matrix_entry ha i j) (exists_bound_for_matrix_entry hb i j)]
  rfl

theorem norm_squared_integral_formula (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {a : mono_data m} (ha : all_satisfy_predicate n a) :
    weighted_cone_sum_cone_evaluation_bounds_3 p n a = ∫ μ, 2 * ∑ i, spectral_character_approximation.cone_evaluation_bounds.density_x m i * ∑ j ∈ Finset.range n,
      (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => μ.toNNReal) μ : ℝ) ∂inverse_measure_on_Ico p := by
  have hI : ∀ i j, Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i j) μ : ℝ) *
      (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (inverse_measure_on_Ico p) := fun i j =>
    product_integrable_under_bounded_transforms ((ha i).1 j) measurable_id.real_toNNReal (exists_bound_for_matrix_entry ha i j) (exists_bound_for_identity_function hW)
  rw [integral_const_mul, integral_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun j _ => hI i j).const_mul _]
  unfold weighted_cone_sum_cone_evaluation_bounds_3
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun j _ => hI i j]
  rfl

theorem bilinear_form_reversal_symmetry (a b : mono_data m) : cone_pairing_sum_reversed p n a b = cone_pairing_sum p n (a ∘ Fin.rev) b := by
  unfold cone_pairing_sum_reversed cone_pairing_sum
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp [Function.comp, Fin.rev_rev]

theorem integral_linear_combination_measurable_function_integral_properties {A B C D E : ℝ → ℝ} (hA : Integrable A (inverse_measure_on_Ico p)) (hB : Integrable B (inverse_measure_on_Ico p))
    (hC : Integrable C (inverse_measure_on_Ico p)) (hD : Integrable D (inverse_measure_on_Ico p)) (hE : Integrable E (inverse_measure_on_Ico p)) (c : ℝ)
    (h : ∀ x, A x + A x + B x + C x - D x - c * E x = 0) :
    (∫ x, A x ∂inverse_measure_on_Ico p) + (∫ x, A x ∂inverse_measure_on_Ico p) + (∫ x, B x ∂inverse_measure_on_Ico p) + (∫ x, C x ∂inverse_measure_on_Ico p)
      - (∫ x, D x ∂inverse_measure_on_Ico p) = c * ∫ x, E x ∂inverse_measure_on_Ico p := by
  have h0 : ∫ x, (A x + A x + B x + C x - D x - c * E x) ∂inverse_measure_on_Ico p = 0 := by
    simp only [h, integral_zero]
  have e1 : ∫ x, (A x + A x + B x + C x - D x - c * E x) ∂inverse_measure_on_Ico p =
      (∫ x, (A x + A x + B x + C x - D x) ∂inverse_measure_on_Ico p) - ∫ x, c * E x ∂inverse_measure_on_Ico p :=
    integral_sub (((hA.add hA).add hB).add hC |>.sub hD) (hE.const_mul c)
  have e2 : ∫ x, (A x + A x + B x + C x - D x) ∂inverse_measure_on_Ico p =
      (∫ x, (A x + A x + B x + C x) ∂inverse_measure_on_Ico p) - ∫ x, D x ∂inverse_measure_on_Ico p :=
    integral_sub (((hA.add hA).add hB).add hC) hD
  have eval_rename_sum_inr_eq_aeval_map : ∫ x, (A x + A x + B x + C x) ∂inverse_measure_on_Ico p = (∫ x, (A x + A x + B x) ∂inverse_measure_on_Ico p) + ∫ x, C x ∂inverse_measure_on_Ico p :=
    integral_add ((hA.add hA).add hB) hC
  have bounded_rational_projection_from_linear_map : ∫ x, (A x + A x + B x) ∂inverse_measure_on_Ico p = (∫ x, (A x + A x) ∂inverse_measure_on_Ico p) + ∫ x, B x ∂inverse_measure_on_Ico p :=
    integral_add (hA.add hA) hB
  have bounded_height_and_index_main_implication : ∫ x, (A x + A x) ∂inverse_measure_on_Ico p = (∫ x, A x ∂inverse_measure_on_Ico p) + ∫ x, A x ∂inverse_measure_on_Ico p := integral_add hA hA
  have nonzero_weight_existence_main_implication_chains_2 : ∫ x, c * E x ∂inverse_measure_on_Ico p = c * ∫ x, E x ∂inverse_measure_on_Ico p := integral_const_mul c _
  linarith

theorem cone_pairing_sum_reversed_at_zero_is_zero (b : mono_data m) : cone_pairing_sum_reversed p n (0 : mono_data m) b = 0 := by
  simp [cone_pairing_sum_reversed, cone_pairing_sum, additive_combinatorics_sieve.Cone.cross_sum_p_adic, inner_product_module_map_teichmuller, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps]

theorem integrable_weighted_sum_identity (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {a : mono_data m} (ha : all_satisfy_predicate n a) :
    Integrable (fun μ => 2 * ∑ i, spectral_character_approximation.cone_evaluation_bounds.density_x m i * ∑ j ∈ Finset.range n,
      (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (inverse_measure_on_Ico p) :=
  (integrable_finsetSum _ fun i _ => (integrable_finsetSum _ fun j _ =>
    product_integrable_under_bounded_transforms ((ha i).1 j) measurable_id.real_toNNReal (exists_bound_for_matrix_entry ha i j) (exists_bound_for_identity_function hW)).const_mul _).const_mul 2

end spectral_character_approximation.measurable_function_integral_properties
