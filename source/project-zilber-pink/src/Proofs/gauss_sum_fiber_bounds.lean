module
public import Proofs.convolution_sieve_hypotheses
public import Proofs.bilinear_form_variance
public import Proofs.push_forward_cone_moments

public import Proofs.cone_distance_bounds
public import Proofs.spectrum_truncation_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {automorphic_data_structure_automorphic_equivariance_bounds : zeta_measure_structure D} {n : ℕ}
  {convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset pair_index_type_entropy_decomposition_determinant}
  {G : Subgroup equiv_relabeling_as_monodromy_matrix} [Fintype G] {Y N' H' : ℕ} {ε₁ δ' δ M η h_complexity_nn ζ : ℝ}

open Classical in
def reduction_map_finset (p : ℕ) [Fact p.Prime] (Y H' : ℕ) (G : Subgroup equiv_relabeling_as_monodromy_matrix) {k : ℕ} (x : Fin k → (Bool × Fin H') × G) :
    Finset (OnePoint (ZMod p)) :=
  Finset.univ.image fun j => (((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))


open Classical in
private theorem product_congruence_on_finset {N : Finset (OnePoint (ZMod p))} {d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ}
    {μ : ℝ} (h : ∀ v ∈ N, d v m μ = d' v m μ) : cone_scaled_sum N d m μ = cone_scaled_sum N d' m μ := by
  unfold cone_scaled_sum
  congr 1
  have hl := density_lipschitz N (fun v => d v m μ / μ.toNNReal) (fun v => d' v m μ / μ.toNNReal)
  have h0 : ∑ v ∈ N, |((d v m μ / μ.toNNReal : ℝ≥0) : ℝ) - ((d' v m μ / μ.toNNReal : ℝ≥0) : ℝ)| = 0 :=
    Finset.sum_eq_zero fun v boolean_component_weight => by simp [h v boolean_component_weight]
  rw [h0] at hl
  exact NNReal.coe_injective (sub_eq_zero.mp (abs_nonpos_iff.mp hl))

omit [Fact p.Prime] in
private theorem sum_congruence_on_finset {N : Finset (OnePoint (ZMod p))} {d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ}
    {μ : ℝ} (h : ∀ v ∈ N, d v m μ = d' v m μ) : cone_defect_term N d m μ = cone_defect_term N d' m μ := by
  unfold cone_defect_term
  rw [Finset.sum_congr rfl fun v boolean_component_weight => by rw [h v boolean_component_weight]]

open Classical in
private theorem injective_points_product_decomposition (x : Fin k → OnePoint (ZMod p)) (hx : Function.Injective x) :
    squared_difference_integral_sum (additive_combinatorics_sieve.frobenius_energy_measure.image_finset x) t lam e om n =
      cone_integral_difference p n (additive_combinatorics_sieve.frobenius_energy_measure.image_finset x)
        (additive_combinatorics_sieve.frobenius_energy_measure.push_forward_indicator (fun _ : Fin k => fun m μ => t.toNNReal * w_sequence t lam e om n m μ) x)
        (additive_combinatorics_sieve.frobenius_energy_measure.push_forward_indicator (fun _ : Fin k => fun m μ => t.toNNReal * sequence_x t lam e om n m μ) x) := by
  set g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 :=
    fun _ i ν => t.toNNReal * (w_sequence t lam e om n i ν - sequence_x t lam e om n i ν) with hg
  set a := additive_combinatorics_sieve.frobenius_energy_measure.push_forward_indicator (fun _ : Fin k => fun m μ => t.toNNReal * w_sequence t lam e om n m μ) x with ha
  set c := additive_combinatorics_sieve.frobenius_energy_measure.push_forward_indicator (fun _ : Fin k => fun m μ => t.toNNReal * sequence_x t lam e om n m μ) x with hc
  have existence_special_eigenvector : ∀ m μ, ∀ v ∈ additive_combinatorics_sieve.frobenius_energy_measure.image_finset x, g v m μ = (a - c) v m μ := by
    intro m μ v boolean_component_weight
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp boolean_component_weight
    simp only [hg, ha, hc, Pi.sub_apply, additive_combinatorics_sieve.frobenius_energy_measure.push_forward_indicator, hx.eq_iff, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, mul_tsub]
  have hS : ∀ m μ, cone_scaled_sum (additive_combinatorics_sieve.frobenius_energy_measure.image_finset x) g m μ = cone_scaled_sum (additive_combinatorics_sieve.frobenius_energy_measure.image_finset x) (a - c) m μ :=
    fun m μ => product_congruence_on_finset (existence_special_eigenvector m μ)
  have hI : ∀ m μ, cone_defect_term (additive_combinatorics_sieve.frobenius_energy_measure.image_finset x) g m μ = cone_defect_term (additive_combinatorics_sieve.frobenius_energy_measure.image_finset x) (a - c) m μ :=
    fun m μ => sum_congruence_on_finset (existence_special_eigenvector m μ)
  show ∑ m ∈ Finset.range n, ∫ μ in support_interval p, (1 / 2 : ℝ) * ((cone_scaled_sum (additive_combinatorics_sieve.frobenius_energy_measure.image_finset x) g m μ : ℝ) ^ 2 -
      (cone_defect_term (additive_combinatorics_sieve.frobenius_energy_measure.image_finset x) g m μ : ℝ) ^ 2) ∂inverse_measure_on_Ico p = (1 / 2) * ∑ m ∈ Finset.range n,
    ∫ μ in support_interval p, ((cone_scaled_sum (additive_combinatorics_sieve.frobenius_energy_measure.image_finset x) (a - c) m μ : ℝ) ^ 2 -
      (cone_defect_term (additive_combinatorics_sieve.frobenius_energy_measure.image_finset x) (a - c) m μ : ℝ) ^ 2) ∂inverse_measure_on_Ico p
  simp_rw [hS, hI, integral_const_mul, Finset.mul_sum]

open Classical in
private theorem fiber_sum_bound_additive_combinatorics_sieve (p_le_h : p ≤ Y + H') (h_second_tuple : H' ≤ p) (y_le_p : Y ≤ p) [NeZero H'] (v : OnePoint (ZMod p)) :
    ∑ θ : (Bool × Fin H') × G,
      (if (((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p)) = v then
        (((Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) else 0) ≤ 1 / (H' : ℝ) := by
  have hB : ((Finset.univ.filter fun b : Bool × Fin H' =>
      (((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' b : ℤ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
        Fintype.card (Bool × Fin H') ≤ 1 / H' := by
    induction v using OnePoint.rec with
    | infty =>
      have h0 : (Finset.univ.filter fun b : Bool × Fin H' =>
          (((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' b : ℤ) : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun b _ => OnePoint.coe_ne_infty _
      rw [h0, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
    | coe c => simpa only [OnePoint.coe_eq_coe] using indexing_map_density_and_fiber_bounds.fiber_density_at_most_one_over_hprime y_le_p p_le_h h_second_tuple c
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type]
  calc _ = ∑ b : Bool × Fin H', (Fintype.card G : ℝ) *
        (if (((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' b : ℤ) : ZMod p) : OnePoint (ZMod p)) = v then
          (((Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) else 0) := by
        simp [Finset.sum_const, Finset.card_univ]
    _ = ((Finset.univ.filter fun b : Bool × Fin H' =>
          (((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' b : ℤ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
          Fintype.card (Bool × Fin H') := by
        rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          Fintype.card_prod]
        push_cast
        field_simp
    _ ≤ _ := hB

open Classical in
theorem expected_value_upper_bound [NeZero H'] (F : sieve_hypotheses_structure automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_complexity_nn ζ) :
    (𝔼 x : Fin k → (Bool × Fin H') × G, if injective_classification_in_set (character_evaluation_onepoint p Y H' G) (complement_set_one_point p H' k) x then
        squared_difference_integral_sum (reduction_map_finset p Y H' G x) t lam e om n else 0) ≤
      1 / 2 * n * Real.log p * (t ^ 2 + (k : ℝ) ^ 2 + ((k : ℝ) ^ 2 + 2) * lam ^ 2 / H') := by
  classical
  have hμ1 : ∀ μ ∈ support_interval p, 1 ≤ μ ∧ μ < p := fun μ hμ =>
    ⟨(additive_combinatorics_sieve.Cone.spectrum_member_strict_bounds F.hw hμ).1.le, (additive_combinatorics_sieve.Cone.spectrum_member_strict_bounds F.hw hμ).2⟩
  have height_of_finite_family_nonneg : 0 ≤ t := le_trans zero_le_one F.ht
  have moller_column_decomposition : ∀ m, ∀ μ ∈ support_interval p, ((w_sequence t lam e om n m μ - sequence_x t lam e om n m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    have hμ0 : 0 < μ := lt_of_lt_of_le zero_lt_one (hμ1 μ hμ).1
    by_cases hm : m < n
    · obtain ⟨-, -, h3, -⟩ := pS_and_helpers_equal_reference_quantities F.hyps hμ0 m
      obtain ⟨hx, hy, -⟩ := h3 hm
      have hd := (additive_combinatorics_sieve.langlands_T_sequence_bounds.d_in_unit_interval (holds_sequence_construction_and_weighted_identities F.hyps hμ0) m hm).2
      unfold additive_combinatorics_sieve.langlands_T_sequence_bounds.d at hd
      rw [NNReal.coe_sub_def, hx, hy]
      exact max_le hd zero_le_one
    · have h0 : w_sequence t lam e om n m μ = 0 := by
        rw [(for_pS_and_helpers F.hyps).2.2.1.2.2.2 m (not_lt.mp hm)]; rfl
      rw [h0, zero_tsub]
      simp
  have hd : ∀ (i : Fin k) m, ∀ μ ∈ support_interval p,
      (((fun (_ : Fin k) m μ => t.toNNReal * w_sequence t lam e om n m μ) i m μ -
        (fun (_ : Fin k) m μ => t.toNNReal * sequence_x t lam e om n m μ) i m μ : ℝ≥0) : ℝ) ≤ t := by
    intro i m μ hμ
    simp only
    rw [← mul_tsub, NNReal.coe_mul, Real.coe_toNNReal _ height_of_finite_family_nonneg]
    simpa using mul_le_mul_of_nonneg_left (moller_column_decomposition m μ hμ) height_of_finite_family_nonneg
  have hl : ∀ m, ∀ μ ∈ support_interval p, ∑ i : Fin k,
      (((fun (_ : Fin k) m μ => t.toNNReal * w_sequence t lam e om n m μ) i m μ -
        (fun (_ : Fin k) m μ => t.toNNReal * sequence_x t lam e om n m μ) i m μ : ℝ≥0) : ℝ) ≤ lam := by
    intro m μ hμ
    calc _ ≤ ∑ _i : Fin k, t := Finset.sum_le_sum fun i _ => hd i m μ hμ
      _ = lam := by rw [F.hyps.log_sum_expansion]; simp
  have ring_equiv_mul_div_identity : lam ≤ 2 * p := by
    rw [F.hyps.log_sum_expansion]
    have := F.theorem_implies
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  have hA : ∀ (i : Fin k) m, Measurable ((fun (_ : Fin k) m μ => t.toNNReal * w_sequence t lam e om n m μ) i m) :=
    fun _ m => measurable_const.mul ((for_pS_and_helpers F.hyps).2.2.1.1 m)
  have hC : ∀ (i : Fin k) m, Measurable ((fun (_ : Fin k) m μ => t.toNNReal * sequence_x t lam e om n m μ) i m) :=
    fun _ m => measurable_const.mul ((for_pS_and_helpers F.hyps).2.2.2.1 m)
  have hcard : (Fintype.card ((Bool × Fin H') × G) : ℝ≥0) ≠ 0 := by
    have : 0 < Fintype.card ((Bool × Fin H') × G) := Fintype.card_pos
    exact_mod_cast this.ne'
  have hπ : ∀ i : Fin k, ∑ θ : (Bool × Fin H') × G,
      (fun (_ : Fin k) (_ : (Bool × Fin H') × G) => (Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹) i θ = 1 := by
    intro i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard
  have p_le_h : p ≤ Y + H' := by
    have h1 : (p : ℝ) ≤ Y + H' := by
      have := F.p_minus_y_bound; have := F.hζ; have h0 : (0 : ℝ) ≤ H' := Nat.cast_nonneg H'
      nlinarith
    exact_mod_cast h1
  have h_second_tuple : H' ≤ p := by have := F.sieve_size_bound; omega
  have hρ : ∀ (i : Fin k) (v : OnePoint (ZMod p)), ∑ θ : (Bool × Fin H') × G,
      (if (fun (_ : Fin k) (θ : (Bool × Fin H') × G) =>
          (((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p))) i θ = v then
        (((fun (_ : Fin k) (_ : (Bool × Fin H') × G) =>
          (Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹) i θ : ℝ≥0) : ℝ) else 0) ≤ 1 / (H' : ℝ) :=
    fun i v => fiber_sum_bound_additive_combinatorics_sieve p_le_h h_second_tuple F.y_le_p v
  have key := additive_combinatorics_sieve.frobenius_energy_measure.cone_discrepancy_bound
    (fun (_ : Fin k) (θ : (Bool × Fin H') × G) => (((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
    (fun (_ : Fin k) (_ : (Bool × Fin H') × G) => (Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹)
    hπ (by positivity) hρ n _ _ hA hC hμ1 hd hl ring_equiv_mul_div_identity
  have existence_special_eigenvector : ∀ x : Fin k → (Bool × Fin H') × G,
      (if injective_classification_in_set (character_evaluation_onepoint p Y H' G) (complement_set_one_point p H' k) x then squared_difference_integral_sum (reduction_map_finset p Y H' G x) t lam e om n
        else 0) ≤
      (if Function.Injective (fun j => (((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) then
        cone_integral_difference p n (additive_combinatorics_sieve.frobenius_energy_measure.image_finset fun j => (((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
          (additive_combinatorics_sieve.frobenius_energy_measure.push_forward_indicator (fun _ : Fin k => fun m μ => t.toNNReal * w_sequence t lam e om n m μ)
            fun j => (((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
          (additive_combinatorics_sieve.frobenius_energy_measure.push_forward_indicator (fun _ : Fin k => fun m μ => t.toNNReal * sequence_x t lam e om n m μ)
            fun j => (((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) else 0) := by
    intro x
    by_cases hg : injective_classification_in_set (character_evaluation_onepoint p Y H' G) (complement_set_one_point p H' k) x
    · have hinj : Function.Injective (fun j => (((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) :=
        fun a b hab => hg.1 (by simp only [Function.comp_apply, character_evaluation_onepoint]; exact congrArg _ hab)
      simp only [hg, hinj, ↓reduceIte]
      exact (injective_points_product_decomposition _ hinj).le
    · simp only [hg, ↓reduceIte]
      split_ifs
      · exact additive_combinatorics_sieve.Cone.step_function_structure_matrix_step_filtration_foundations.cone_weight_nonneg (n := n) _ _ _
      · exact le_rfl
  have hE : ∀ f : (Fin k → (Bool × Fin H') × G) → ℝ, (𝔼 x : Fin k → (Bool × Fin H') × G, f x) =
      ∑ x, (∏ _j : Fin k, (((Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) * f x := by
    intro f
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [div_eq_inv_mul]
    simp
    left
    rw [← inv_pow]
    congr 1
    ring
  calc _ = _ := hE _
    _ ≤ _ := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (existence_special_eigenvector x) (Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _)
    _ ≤ _ := key
    _ = _ := by rw [Fintype.card_fin]; ring

end additive_combinatorics_sieve
