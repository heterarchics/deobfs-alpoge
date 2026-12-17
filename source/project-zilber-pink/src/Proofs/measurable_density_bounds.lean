module
public import Proofs.truncated_sequence_regularity
public import Proofs.truncation_preservation
public import Proofs.galois_field_approximation_2
public import Proofs.iterate_step_gap_bounds
public import Proofs.weighted_analytic_order_sum_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

private theorem measurable_density_x (k : ℕ) (lam : ℝ) : Measurable (additive_combinatorics_sieve.decay_rate_function k lam) :=
  (((measurable_const.min ((measurable_id.mul_const _).div_const _)).const_mul 2).sub_const 1).sub
    ((measurable_id.const_mul 2).div_const _)

private theorem density_bounded_by_one {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (is_homogeneous_2 : 0 < lam) (μ : ℝ) :
    additive_combinatorics_sieve.decay_rate_function k lam μ ≤ 1 := by
  unfold additive_combinatorics_sieve.decay_rate_function
  rcases le_total 0 μ with hμ | hμ
  · have h1 : min 1 (μ * k / lam) ≤ 1 := min_le_left _ _
    have h2 : 0 ≤ 2 * μ / lam := div_nonneg (by linarith) is_homogeneous_2.le
    linarith
  · have h1 : min 1 (μ * k / lam) ≤ μ * k / lam := min_le_right _ _
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h3 : μ * k ≤ μ * 1 := mul_le_mul_of_nonpos_left hk' hμ
    have h2 : μ * k / lam ≤ μ / lam := by
      rw [div_le_div_iff_of_pos_right is_homogeneous_2]
      linarith
    have h4 : 2 * μ / lam = 2 * (μ / lam) := by ring
    linarith

private theorem averaged_density_bound {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (is_homogeneous_2 : 0 < lam) (D N m : ℕ) (μ : ℝ) :
    (additive_combinatorics_sieve.fold_list (additive_combinatorics_sieve.decay_rate_function k lam) (1 / (2 * D)) N m μ : ℝ) ≤ N / 4 := by
  have he : (0 : ℝ) ≤ 1 / (2 * D) := by positivity
  show ((iterate_step_gap_bounds.fold_list (additive_combinatorics_sieve.decay_rate_function k lam μ) (1 / (2 * D)) N m).toNNReal : ℝ) ≤ N / 4
  rw [Real.coe_toNNReal _ (iterate_step_gap_bounds.nonneg_iterate_step_gap_bounds _ _ _ _)]
  exact iterate_step_gap_bounds.upper_bound_N4 (density_bounded_by_one hk is_homogeneous_2 μ) he N m

private theorem major_arc_construction_satisfies_bound {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (is_homogeneous_2 : 0 < lam) {D n : ℕ}
    (hD : 1 ≤ D) (h_clearable_product : D ≤ n) (N : ℕ) : decreasing_truncated_sequence_prop n (additive_combinatorics_sieve.fold_list (additive_combinatorics_sieve.decay_rate_function k lam) (1 / (2 * D)) N) := by
  have he : (0 : ℝ) ≤ 1 / (2 * D) := by positivity
  refine ⟨fun m => (iterate_step_gap_bounds.measurable_in_gamma (measurable_density_x k lam) _ N m).real_toNNReal,
    ⟨(N / 4 : ℝ).toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact Real.toNNReal_le_toNNReal (iterate_step_gap_bounds.upper_bound_N4 (density_bounded_by_one hk is_homogeneous_2 μ) he N m)
  · exact Real.toNNReal_le_toNNReal (iterate_step_gap_bounds.antitone_in_i he N (Nat.le_succ m))
  · funext μ
    show (iterate_step_gap_bounds.fold_list (additive_combinatorics_sieve.decay_rate_function k lam μ) (1 / (2 * D)) N m).toNNReal = 0
    rw [iterate_step_gap_bounds.vanishes_explicit (density_bounded_by_one hk is_homogeneous_2 μ) hD N (h_clearable_product.trans hm), Real.toNNReal_zero]

private theorem zero_function_satisfies_bound (n : ℕ) : decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem sum_of_two_satisfies_bound {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) :
    decreasing_truncated_sequence_prop n (a + b) := by
  obtain ⟨ham, ⟨A, hA⟩, h_aux_property, h_z_prop⟩ := ha
  obtain ⟨main_result_assembled_ultrametric_germ_davenport, ⟨B, hB⟩, h_germ_bound, hbz⟩ := hb
  refine ⟨fun m => (ham m).add (main_result_assembled_ultrametric_germ_davenport m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (h_aux_property m μ) (h_germ_bound m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, h_z_prop m hm, hbz m hm, add_zero]

private theorem scalar_mult_satisfies_bound {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) :
    decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨ham, ⟨A, hA⟩, h_aux_property, h_z_prop⟩ := ha
  refine ⟨fun m => (ham m).const_smul t, ⟨t * A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hA m μ) (zero_le : (0 : ℝ≥0) ≤ t)
  · exact mul_le_mul_of_nonneg_left (h_aux_property m μ) (zero_le : (0 : ℝ≥0) ≤ t)
  · rw [Pi.smul_apply, h_z_prop m hm, _root_.smul_zero]

private theorem finset_sum_satisfies_bound {n : ℕ} (s : Finset ℕ) {a : ℕ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ B ∈ s, decreasing_truncated_sequence_prop n (a B)) : decreasing_truncated_sequence_prop n (∑ B ∈ s, a B) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_function_satisfies_bound n
  | insert B s hB ih =>
    rw [Finset.sum_insert hB]
    exact sum_of_two_satisfies_bound (ha B (Finset.mem_insert_self B s))
      (ih fun B' hB' => ha B' (Finset.mem_insert_of_mem hB'))

private theorem sieve_bound_from_weighted_log_inequality {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {r : ℕ → ℝ → ℝ≥0} (hr : decreasing_truncated_sequence_prop n r)
    (hrS : ∀ m μ, (r m μ : ℝ) ≤ S) (hS : 1 ≤ S) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    bounded_coefficient_condition_additive_combinatorics_sieve ω S n (fun (_ : Nat.Primes) (_ : Unit) => r) :=
  ⟨fun _ _ => ⟨fun _ => hr, fun _ => hrS⟩, by simpa using hS, hn⟩

private theorem major_arc_condition_implies_log_bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L}
    {ω : prime_weight_structure} {S : ℝ} {n q : ℕ} (hS : 1 ≤ S) (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : Unit => q)) :
    ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
  intro P hP
  have h_pow_bound_3 : 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := (hq ()).2 P hP
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  have hpos : (0 : ℝ) < (P : ℝ) ^ n := pow_pos (by linarith) n
  have h4 : (1 : ℝ) ≤ 4 * S ^ 20 := by
    have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hpos.le
  have h1 : (P : ℝ) ^ n ≤ q := by linarith
  have h_l_eq_q : (Fintype.card w.D : ℝ) * Real.log (q : ℝ) ≤ S := (hq ()).1
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := (one_le_pow₀ hP1).trans h1
  have h_log_nonneg_29 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg integral_valued_implies_bounded_denominator
  have kernel_nonzero : Nonempty w.D := Module.Basis.index_nonempty w.ω
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast Fintype.card_pos_iff.mpr kernel_nonzero
  have hlq : Real.log (q : ℝ) ≤ S := by nlinarith
  calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := (Real.log_pow _ _).symm
    _ ≤ Real.log q := Real.log_le_log hpos h1
    _ ≤ S := hlq

theorem main_mixture_construction (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hR : main_prop_existence L) :
    ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (S G AuxiliaryDataStructure z : ℝ)
    (Y n k q : ℕ) [NeZero q] (s : Finset ℕ) (lam : ℕ → ℝ) (D N : ℕ → ℕ) (wt : ℕ → ℝ≥0),
    w.ultrafilter_growth_data ω S G → w.supported_by_K_only ≤ AuxiliaryDataStructure → w.field_approximation_condition_field_sieve_construction ω Y (S ^ c)⁻¹ → 2 ≤ AuxiliaryDataStructure → Real.log S ≤ AuxiliaryDataStructure → Real.log G ≤ AuxiliaryDataStructure →
    Real.log Y ≤ AuxiliaryDataStructure → (n : ℝ) ≤ Real.sqrt S → S ^ c ≤ k → w.parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : Unit => q) → 1 ≤ z →
    Real.log q ≤ z → z ≤ Real.sqrt S → (s.card : ℝ) ≤ S →
    (∀ B ∈ s, 2 ≤ D B ∧ 2 * D B + 5 ≤ n ∧ (N B : ℝ) ≤ Real.sqrt S ∧ ((k : ℝ) * S) ^ c ≤ lam B / k ∧
      lam B ^ c ≤ Y ∧ lam B ^ 3 ≤ G ∧ (wt B : ℝ) ≤ S ∧ wt B * (10 * N B / S) ≤ 1 / 2 ∧
      N B * lam B * z * AuxiliaryDataStructure ^ c ≤ G) →
    ∑ B ∈ s, (wt B : ℝ) * N B ≤ S →
    ∑ B ∈ s, wt B * (N B * lam B * z * AuxiliaryDataStructure ^ c) ≤ G →
    w.compatibility_condition_extension_data_boundedness ω S n
      (fun (_ : Nat.Primes) (_ : Unit) =>
        ∑ B ∈ s, wt B • additive_combinatorics_sieve.fold_list (additive_combinatorics_sieve.decay_rate_function k (lam B)) (1 / (2 * D B)) (N B)) β
      (fun _ => q) (∑ B ∈ s, wt B * (N B * lam B * z * AuxiliaryDataStructure ^ c) + S ^ 30)
      (∑ B ∈ s, (wt B * (10 * N B / S) + 1 / S) + 1 / S) := by
  obtain ⟨c, hc⟩ := hR
  refine ⟨c, ?_⟩
  intro w ω β S G AuxiliaryDataStructure z Y n k q _ s lam D N wt hreg supported_by_k_3 volume_real_thin_eq hL h_finrank_le_s gamma_reduced_eq subfield_gen_canonical_le hn hk hq hz h_witness_91 h_witness_4 hs hB h_summable_norm_2
    h_in_span_4
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have from_membership : 1 ≤ k := by
    have : (1 : ℝ) ≤ S ^ c := one_le_pow₀ hS1
    exact_mod_cast this.trans hk
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast from_membership
  have is_homogeneous_2 : ∀ B ∈ s, 0 < lam B := fun B hBs =>
    (div_pos_iff_of_pos_right transition_matrix_existence).mp (lt_of_lt_of_le (pow_pos (mul_pos transition_matrix_existence hS0) c) (hB B hBs).2.2.2.1)
  have hnl := major_arc_condition_implies_log_bound hS1 hq
  have hsq : (10 : ℝ) ≤ Real.sqrt S := by
    nlinarith [Real.sqrt_nonneg S, Real.mul_self_sqrt hS0.le]
  have norm_card_upper_bound : ∀ B ∈ s, 10 * (N B : ℝ) ≤ S := fun B hBs => by
    have h := mul_le_mul hsq (hB B hBs).2.2.1 (Nat.cast_nonneg _) (Real.sqrt_nonneg S)
    rw [Real.mul_self_sqrt hS0.le] at h
    exact h
  have hinv : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hst : ∀ B ∈ s, decreasing_truncated_sequence_prop n (additive_combinatorics_sieve.fold_list (additive_combinatorics_sieve.decay_rate_function k (lam B)) (1 / (2 * D B)) (N B)) :=
    fun B hBs => major_arc_construction_satisfies_bound from_membership (is_homogeneous_2 B hBs) (by have := (hB B hBs).1; omega)
      (by have := (hB B hBs).2.1; omega) (N B)
  have h_fold_bound : ∀ B ∈ s, ∀ m μ,
      (additive_combinatorics_sieve.fold_list (additive_combinatorics_sieve.decay_rate_function k (lam B)) (1 / (2 * D B)) (N B) m μ : ℝ) ≤ N B := fun B hBs m μ => by
    have h := averaged_density_bound from_membership (is_homogeneous_2 B hBs) (D B) (N B) m μ
    have : (0 : ℝ) ≤ N B := Nat.cast_nonneg _
    linarith
  have h_eval_eq_one : ∀ B ∈ s, (wt B : ℝ) * N B ≤ S := fun B hBs =>
    (Finset.single_le_sum (f := fun B => (wt B : ℝ) * N B)
      (fun i _ => mul_nonneg (NNReal.coe_nonneg _) (Nat.cast_nonneg _)) hBs).trans h_summable_norm_2
  have bdd_coeff_all_b : ∀ B ∈ s, bounded_coefficient_condition_additive_combinatorics_sieve ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • additive_combinatorics_sieve.fold_list (additive_combinatorics_sieve.decay_rate_function k (lam B)) (1 / (2 * D B)) (N B)) := by
    intro B hBs
    refine sieve_bound_from_weighted_log_inequality (scalar_mult_satisfies_bound (hst B hBs) (wt B)) (fun m μ => ?_) hS1 hnl
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact (mul_le_mul_of_nonneg_left (h_fold_bound B hBs m μ) (NNReal.coe_nonneg _)).trans (h_eval_eq_one B hBs)
  have log_height_bound_2 : ∀ B ∈ s, w.compatibility_condition_extension_data_boundedness ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • additive_combinatorics_sieve.fold_list (additive_combinatorics_sieve.decay_rate_function k (lam B)) (1 / (2 * D B)) (N B)) β
      (fun _ => q) (wt B * (N B * lam B * z * AuxiliaryDataStructure ^ c)) (wt B * (10 * N B / S) + 1 / S) := by
    intro B hBs
    obtain ⟨hD, h_clearable_product, hN, exists_compatible_beta, h_extra_bound, rat_smul_apply, w_in_s, hwe, three_n_le_gn⟩ := hB B hBs
    have h1 := hc w ω β S G AuxiliaryDataStructure z (lam B) Y n (D B) (N B) k q hreg supported_by_k_3 volume_real_thin_eq hL h_finrank_le_s gamma_reduced_eq subfield_gen_canonical_le hD h_clearable_product hn hN hk
      exists_compatible_beta h_extra_bound rat_smul_apply hq hz h_witness_91 h_witness_4
    have ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n
        (fun (_ : Nat.Primes) (_ : Unit) => additive_combinatorics_sieve.fold_list (additive_combinatorics_sieve.decay_rate_function k (lam B)) (1 / (2 * D B)) (N B)) :=
      sieve_bound_from_weighted_log_inequality (hst B hBs) (fun m μ => by linarith [h_fold_bound B hBs m μ, norm_card_upper_bound B hBs]) hS1 hnl
    have hca : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (wt B • fun (_ : Nat.Primes) (_ : Unit) =>
        additive_combinatorics_sieve.fold_list (additive_combinatorics_sieve.decay_rate_function k (lam B)) (1 / (2 * D B)) (N B)) :=
      bdd_coeff_all_b B hBs
    have he : 10 * (N B : ℝ) / S ≤ 1 := by
      rw [div_le_one hS0]
      exact norm_card_upper_bound B hBs
    exact additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.smul hreg ha w_in_s hca hq three_n_le_gn he (by linarith) h1
  have heq : (∑ B ∈ s, fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • additive_combinatorics_sieve.fold_list (additive_combinatorics_sieve.decay_rate_function k (lam B)) (1 / (2 * D B)) (N B)) =
      fun (_ : Nat.Primes) (_ : Unit) =>
        ∑ B ∈ s, wt B • additive_combinatorics_sieve.fold_list (additive_combinatorics_sieve.decay_rate_function k (lam B)) (1 / (2 * D B)) (N B) := by
    funext P α
    simp only [Finset.sum_apply]
  have bounded_coeff_cond_4 : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (∑ B ∈ s, fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • additive_combinatorics_sieve.fold_list (additive_combinatorics_sieve.decay_rate_function k (lam B)) (1 / (2 * D B)) (N B)) := by
    rw [heq]
    refine sieve_bound_from_weighted_log_inequality
      (finset_sum_satisfies_bound s fun B hBs => scalar_mult_satisfies_bound (hst B hBs) (wt B)) (fun m μ => ?_) hS1 hnl
    rw [Finset.sum_apply, Finset.sum_apply, NNReal.coe_sum]
    refine le_trans (Finset.sum_le_sum fun B hBs => ?_) h_summable_norm_2
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (h_fold_bound B hBs m μ) (NNReal.coe_nonneg _)
  have h_bound_ge : ∀ B ∈ s, (wt B : ℝ) * (N B * lam B * z * AuxiliaryDataStructure ^ c) ≤ G := fun B hBs => by
    have norm_nonneg_z : 0 ≤ z := by linarith
    have l_pos : 0 ≤ AuxiliaryDataStructure ^ c := pow_nonneg (by linarith) c
    exact (Finset.single_le_sum (f := fun B => (wt B : ℝ) * (N B * lam B * z * AuxiliaryDataStructure ^ c))
      (fun i hi => mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg
        (Nat.cast_nonneg _) (is_homogeneous_2 i hi).le) norm_nonneg_z) l_pos)) hBs).trans h_in_span_4
  have hsum := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.height_sum_le_bounded_arithmetic_instances_3 hreg s hs (β := β)
    (a := fun B => fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • additive_combinatorics_sieve.fold_list (additive_combinatorics_sieve.decay_rate_function k (lam B)) (1 / (2 * D B)) (N B))
    (B := fun B => (wt B : ℝ) * (N B * lam B * z * AuxiliaryDataStructure ^ c)) (e := fun B => wt B * (10 * N B / S) + 1 / S)
    bdd_coeff_all_b bounded_coeff_cond_4 hq h_bound_ge h_in_span_4 (fun B hBs => by linarith [(hB B hBs).2.2.2.2.2.2.2.1]) log_height_bound_2
  rw [← heq]
  exact hsum

end additive_combinatorics_sieve.Field.field_galois_approximation
