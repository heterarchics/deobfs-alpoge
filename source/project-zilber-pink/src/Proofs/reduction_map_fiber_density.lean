module
public import Proofs.gauss_sum_measure_construction
public import Proofs.gauss_sum_fiber_bounds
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
namespace additive_combinatorics_sieve.Field.field_galois_approximation.field_data
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {automorphic_data_structure_automorphic_equivariance_bounds : zeta_measure_structure D} {n : ℕ}
  {convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset pair_index_type_entropy_decomposition_determinant}
  {G : Subgroup equiv_relabeling_as_monodromy_matrix} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → saturation_set → ℤ} {ε₁ δ' δ M η h_complexity_nn ζ ρ : ℝ}

open Classical in
def reduction_map_finset (p : ℕ) [Fact p.Prime] {Θ : Type} (c : Θ → ℤ) (G : Subgroup equiv_relabeling_as_monodromy_matrix) {k : ℕ} (x : Fin k → Θ × G) :
    Finset (OnePoint (ZMod p)) :=
  Finset.univ.image fun j => (((c (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))

open Classical in
private theorem congruence_on_agreeing_functions_distance_bound_and_measure_construction_2 {N : Finset (OnePoint (ZMod p))} {d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ}
    {μ : ℝ} (h : ∀ v ∈ N, d v m μ = d' v m μ) : cone_scaled_sum N d m μ = cone_scaled_sum N d' m μ := by
  unfold cone_scaled_sum
  congr 1
  have hl := density_lipschitz N (fun v => d v m μ / μ.toNNReal) (fun v => d' v m μ / μ.toNNReal)
  have h0 : ∑ v ∈ N, |((d v m μ / μ.toNNReal : ℝ≥0) : ℝ) - ((d' v m μ / μ.toNNReal : ℝ≥0) : ℝ)| = 0 :=
    Finset.sum_eq_zero fun v boolean_component_weight => by simp [h v boolean_component_weight]
  rw [h0] at hl
  exact NNReal.coe_injective (sub_eq_zero.mp (abs_nonpos_iff.mp hl))

omit [Fact p.Prime] in
private theorem congruence_on_agreeing_functions_distance_bound_and_measure_construction_3 {N : Finset (OnePoint (ZMod p))} {d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ}
    {μ : ℝ} (h : ∀ v ∈ N, d v m μ = d' v m μ) : cone_defect_term N d m μ = cone_defect_term N d' m μ := by
  unfold cone_defect_term
  rw [Finset.sum_congr rfl fun v boolean_component_weight => by rw [h v boolean_component_weight]]

open Classical in
private theorem injective_tuple_expansion (x : Fin k → OnePoint (ZMod p)) (hx : Function.Injective x) :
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
    fun m μ => congruence_on_agreeing_functions_distance_bound_and_measure_construction_2 (existence_special_eigenvector m μ)
  have hI : ∀ m μ, cone_defect_term (additive_combinatorics_sieve.frobenius_energy_measure.image_finset x) g m μ = cone_defect_term (additive_combinatorics_sieve.frobenius_energy_measure.image_finset x) (a - c) m μ :=
    fun m μ => congruence_on_agreeing_functions_distance_bound_and_measure_construction_3 (existence_special_eigenvector m μ)
  show ∑ m ∈ Finset.range n, ∫ μ in support_interval p, (1 / 2 : ℝ) * ((cone_scaled_sum (additive_combinatorics_sieve.frobenius_energy_measure.image_finset x) g m μ : ℝ) ^ 2 -
      (cone_defect_term (additive_combinatorics_sieve.frobenius_energy_measure.image_finset x) g m μ : ℝ) ^ 2) ∂inverse_measure_on_Ico p = (1 / 2) * ∑ m ∈ Finset.range n,
    ∫ μ in support_interval p, ((cone_scaled_sum (additive_combinatorics_sieve.frobenius_energy_measure.image_finset x) (a - c) m μ : ℝ) ^ 2 -
      (cone_defect_term (additive_combinatorics_sieve.frobenius_energy_measure.image_finset x) (a - c) m μ : ℝ) ^ 2) ∂inverse_measure_on_Ico p
  simp_rw [hS, hI, integral_const_mul, Finset.mul_sum]

open Classical in
private theorem fiber_density_bound [Nonempty Θ] (c : Θ → ℤ)
    (hat : ∀ z : ZMod p, ((Finset.univ.filter fun θ => ((c θ : ℤ) : ZMod p) = z).card : ℝ) /
      Fintype.card Θ ≤ ρ) (v : OnePoint (ZMod p)) :
    ∑ θ : Θ × G, (if (((c θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p)) = v then
        (((Fintype.card (Θ × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) else 0) ≤ ρ := by
  have h_delta_bound_3 : 0 ≤ ρ := le_trans (by positivity) (hat 0)
  have hB : ((Finset.univ.filter fun θ : Θ => (((c θ : ℤ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
      Fintype.card Θ ≤ ρ := by
    induction v using OnePoint.rec with
    | infty =>
      have h0 : (Finset.univ.filter fun θ : Θ =>
          (((c θ : ℤ) : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun b _ => OnePoint.coe_ne_infty _
      rw [h0, Finset.card_empty, Nat.cast_zero, zero_div]
      exact h_delta_bound_3
    | coe z => simpa only [OnePoint.coe_eq_coe] using hat z
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type]
  calc _ = ∑ b : Θ, (Fintype.card G : ℝ) *
        (if (((c b : ℤ) : ZMod p) : OnePoint (ZMod p)) = v then
          (((Fintype.card (Θ × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) else 0) := by
        simp [Finset.sum_const, Finset.card_univ]
    _ = ((Finset.univ.filter fun θ : Θ => (((c θ : ℤ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
          Fintype.card Θ := by
        rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          Fintype.card_prod]
        push_cast
        field_simp
    _ ≤ _ := hB

open Classical in
theorem expected_value_upper_bound (F : main_hypothesis_structure_distance_bound_and_measure_construction automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_complexity_nn ζ ρ) :
    (𝔼 x : Fin k → Θ × G, if injective_classification_in_set (character_evaluation_onepoint p (sl ∘ ν) G) (complement_set_one_point p N') x then
        squared_difference_integral_sum (reduction_map_finset p (sl ∘ ν) G x) t lam e om n else 0) ≤
      1 / 2 * n * Real.log p * (t ^ 2 + (k : ℝ) ^ 2 + ((k : ℝ) ^ 2 + 2) * lam ^ 2 * ρ) := by
  classical
  haveI := F.lifts.theta_nonempty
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
  have hcard : (Fintype.card (Θ × G) : ℝ≥0) ≠ 0 := by
    have : 0 < Fintype.card (Θ × G) := Fintype.card_pos
    exact_mod_cast this.ne'
  have hπ : ∀ i : Fin k, ∑ θ : Θ × G,
      (fun (_ : Fin k) (_ : Θ × G) => (Fintype.card (Θ × G) : ℝ≥0)⁻¹) i θ = 1 := by
    intro i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard
  have h_delta_bound_3 : 0 ≤ ρ := le_trans (by positivity) (F.lifts.atom 0)
  have hρ : ∀ (i : Fin k) (v : OnePoint (ZMod p)), ∑ θ : Θ × G,
      (if (fun (_ : Fin k) (θ : Θ × G) => ((((sl ∘ ν) θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p))) i θ = v then
        (((fun (_ : Fin k) (_ : Θ × G) => (Fintype.card (Θ × G) : ℝ≥0)⁻¹) i θ : ℝ≥0) : ℝ) else 0) ≤ ρ :=
    fun _ v => fiber_density_bound (G := G) (sl ∘ ν) F.lifts.atom v
  have key := additive_combinatorics_sieve.frobenius_energy_measure.cone_discrepancy_bound
    (fun (_ : Fin k) (θ : Θ × G) => ((((sl ∘ ν) θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
    (fun (_ : Fin k) (_ : Θ × G) => (Fintype.card (Θ × G) : ℝ≥0)⁻¹)
    hπ h_delta_bound_3 hρ n _ _ hA hC hμ1 hd hl ring_equiv_mul_div_identity
  have existence_special_eigenvector : ∀ x : Fin k → Θ × G,
      (if injective_classification_in_set (character_evaluation_onepoint p (sl ∘ ν) G) (complement_set_one_point p N') x then
        squared_difference_integral_sum (reduction_map_finset p (sl ∘ ν) G x) t lam e om n else 0) ≤
      (if Function.Injective (fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) then
        cone_integral_difference p n (additive_combinatorics_sieve.frobenius_energy_measure.image_finset fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
          (additive_combinatorics_sieve.frobenius_energy_measure.push_forward_indicator (fun _ : Fin k => fun m μ => t.toNNReal * w_sequence t lam e om n m μ)
            fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
          (additive_combinatorics_sieve.frobenius_energy_measure.push_forward_indicator (fun _ : Fin k => fun m μ => t.toNNReal * sequence_x t lam e om n m μ)
            fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) else 0) := by
    intro x
    by_cases hg : injective_classification_in_set (character_evaluation_onepoint p (sl ∘ ν) G) (complement_set_one_point p N') x
    · have hinj : Function.Injective (fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) :=
        fun a b hab => hg.1 (by simp only [Function.comp_apply, character_evaluation_onepoint] at hab ⊢; exact congrArg _ hab)
      simp only [hg, hinj, ↓reduceIte]
      exact (injective_tuple_expansion _ hinj).le
    · simp only [hg, ↓reduceIte]
      split_ifs
      · exact additive_combinatorics_sieve.Cone.step_function_structure_matrix_step_filtration_foundations.cone_weight_nonneg (n := n) _ _ _
      · exact le_rfl
  have hE : ∀ f : (Fin k → Θ × G) → ℝ, (𝔼 x : Fin k → Θ × G, f x) =
      ∑ x, (∏ _j : Fin k, (((Fintype.card (Θ × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) * f x := by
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

end additive_combinatorics_sieve.Field.field_galois_approximation.field_data
