module
public import Proofs.additive_combinatorics_sieve_17
public import Proofs.galois_field_major_prop
public import Proofs.galois_field_approximation_2
public import Proofs.truncation_preservation
public import Proofs.field_galois_approximation_transfer
public import Proofs.approximation_truncation
public import Proofs.field_ext_decoding_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.height_bound_transfer_lemma {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) (hS : 40000 ≤ S)
    {g : ℝ → ℝ≥0} (hgm : Measurable g) (h_g4_le_a : ∀ μ, (g μ : ℝ) ≤ 1 / 4)
    (hP : ∀ P ∈ ω.S, 13 * Real.log ((P : ℕ) : ℝ) ≤ S) {β : L ≃ₐ[ℚ] L} {Q q : ℕ} [NeZero Q] [NeZero q]
    (valuation_surjection : w.parameter_size_constraints_complexity_degree_bounds ω S 13 (fun _ : Unit => Q)) (h_q_plus_one_bound : w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => Q))
    (hq : w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q)) (h_pow_ineq_5 : ∀ P ∈ ω.S, 8 * ((P : ℕ) : ℝ) ^ 1 * S ^ 40 ≤ Q)
    (h_eq_q : (q : ℝ) * S ^ 20 ≤ Q) {K : ℝ} (hK0 : 0 ≤ K) (hKG : 12800 * K + 4 * S ^ 30 ≤ G)
    (h : w.compatibility_condition_extension_data_boundedness ω S 13 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector g) β (fun _ => Q) (800 * K) (10 / S)) :
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => min (16 * g μ) 1) β (fun _ => q)
      (12800 * K + 4 * S ^ 30) (181 / S) := by
  have hS1 : 1 ≤ S := by linarith
  have h_self_pow : 0 ≤ S ^ 30 := pow_nonneg (by linarith) 30
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / S := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hus : u ≤ 1 / 40000 := by rw [hu]; exact one_div_le_one_div_of_le (by norm_num) hS
  have h_first_component_10 : 1 / S = u := hu.symm
  have h2u : 2 / S = 2 * u := by rw [hu]; ring
  have eval_sum_result : 10 / S = 10 * u := by rw [hu]; ring
  have h_frac_rewrite : 181 / S = 181 * u := by rw [hu]; ring
  have hst : ∀ m, 1 ≤ m → m ≤ 13 → ∀ (M : ℝ) (f : ℝ → ℝ≥0), Measurable f → 0 ≤ M →
      (∀ μ, (f μ : ℝ) ≤ M) → M ≤ S → bounded_coefficient_condition_additive_combinatorics_sieve ω S m (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector f) :=
    fun m h1 h13 M f hf hM hfM bounded_lie_approx => bounded_log_product_bound hf hM hfM bounded_lie_approx h1 hS1 (fun P hP' => by
      have h0 : (0 : ℝ) ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
      have hm : (m : ℝ) ≤ 13 := by exact_mod_cast h13
      nlinarith [hP P hP', mul_le_mul_of_nonneg_right hm h0])
  have hg1 : ∀ μ, (g μ : ℝ) ≤ 1 := fun μ => (h_g4_le_a μ).trans (by norm_num)
  have h_bounded_log_bound := hst 1 le_rfl (by norm_num) 1 g hgm zero_le_one hg1 (by linarith)
  have h1 : w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector g) β (fun _ => Q) (800 * K) (10 / S + 1 / S) := by
    intro X hX
    exact (h X hX).indicator_energy_bound hreg (by norm_num)
      (field_ext_transfer_bound w hS1 hreg.2.1 (hst 13 (by norm_num) le_rfl 1 g hgm zero_le_one hg1 (by linarith)) valuation_surjection hX) h_bounded_log_bound
  have P_holds_for_algebra_map : (16 : ℝ≥0) • (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector g) =
      fun _ _ => zero_or_gamma_selector (fun μ => 16 * g μ) := by
    funext P α m μ
    simp only [Pi.smul_apply, smul_eq_mul, zero_or_gamma_selector]
    split_ifs <;> simp
  have h_measurable_8 : Measurable fun μ => 16 * g μ := hgm.const_mul 16
  have h_scaled_g_bound : ∀ μ, ((16 * g μ : ℝ≥0) : ℝ) ≤ 4 := fun μ => by push_cast; linarith [h_g4_le_a μ]
  have hst_result := hst 1 le_rfl (by norm_num) 4 (fun μ => 16 * g μ) h_measurable_8 (by norm_num) h_scaled_g_bound (by linarith)
  have h2 := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.smul hreg h_bounded_log_bound (c := 16) (by push_cast; linarith) (by rw [P_holds_for_algebra_map]; exact hst_result) h_q_plus_one_bound
    (by linarith) (by linarith) (by push_cast; linarith) h1
  rw [P_holds_for_algebra_map] at h2
  have h3 := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.meet_ladder hreg hst_result (by simp; linarith) h_q_plus_one_bound (fun _ => h_pow_ineq_5) (θ := 1)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) h2
  have third_component_7 : (fun (_ : Nat.Primes) (_ : Unit) (i : ℕ) (μ : ℝ) =>
      min (zero_or_gamma_selector (fun μ => 16 * g μ) i μ) (1 : ℝ≥0)) = fun _ _ => zero_or_gamma_selector fun μ => min (16 * g μ) 1 := by
    funext P α i μ
    simp only [zero_or_gamma_selector]
    split_ifs <;> simp
  rw [third_component_7] at h3
  have h_chi_mul_2 : Measurable fun μ => min (16 * g μ) (1 : ℝ≥0) := h_measurable_8.min measurable_const
  have b_in_k0 : ∀ μ, ((min (16 * g μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun μ => by
    exact_mod_cast (min_le_right (16 * g μ) (1 : ℝ≥0))
  have h4 := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.special_vector_sum_or_zero hreg (hst 1 le_rfl (by norm_num) 1 _ h_chi_mul_2 zero_le_one b_in_k0 (by linarith))
    (by simp; linarith) h_q_plus_one_bound hq (fun _ => h_eq_q) (by push_cast; linarith) (by push_cast; linarith) h3
  intro X hX
  exact (h4 X hX).mono (by push_cast; linarith) (by push_cast; linarith)


private theorem height_bound_trivial_regime {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S AuxiliaryDataStructure : ℝ} {m Q : ℕ} (supported_by_k_3 : w.supported_by_K_only ≤ AuxiliaryDataStructure)
    (h_finrank_le_s : 100 * AuxiliaryDataStructure ≤ Real.sqrt S) (hS0 : 0 ≤ S) (hQ : additive_combinatorics_sieve.parameter_size_constraints_complexity_degree_bounds ω S m (fun _ : Unit => Q))
    (h_log_eq : Real.log Q ≤ 100 * AuxiliaryDataStructure) : w.parameter_size_constraints_complexity_degree_bounds ω S m (fun _ : Unit => Q) := by
  intro α
  refine ⟨?_, (hQ α).2⟩
  have hd : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.norm_le_total_norm
  have h_support_ge_100_2 : (100 : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.hundred
  have l_pos : 0 ≤ AuxiliaryDataStructure := by linarith
  have h_log_nonneg_29 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  have hsq := Real.sq_sqrt hS0
  have h_sum_ne_zero_3 := Real.sqrt_nonneg S
  calc (Fintype.card w.D : ℝ) * Real.log (Q : ℝ) ≤ AuxiliaryDataStructure * (100 * AuxiliaryDataStructure) :=
        mul_le_mul (hd.trans supported_by_k_3) h_log_eq h_log_nonneg_29 l_pos
    _ ≤ S := by nlinarith [mul_le_mul h_finrank_le_s h_finrank_le_s (by positivity) h_sum_ne_zero_3]

theorem galois_number_field_property_transfer (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : main_prop_existence L) : galois_field_major_prop L := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c * c + 4 * c + 40, fun w ω β S G AuxiliaryDataStructure l Y q _inst hreg supported_by_k_3 hL2 sl_condition bound_result hW hT h_finrank_le_s h_smooth_number_bound _ _ log_4_le_3 h_extra_bound hq h_q_ne_zero => ?_⟩
  have h_height_bound_10 : 100 ≤ S := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hsq := Real.sq_sqrt hS0
  have h_sum_ne_zero_3 := Real.sqrt_nonneg S
  have monic_root_height_bound : 200 ≤ Real.sqrt S := by linarith
  have sqrt_bound_3 : 200 * Real.sqrt S ≤ S := by nlinarith
  have alg_dep_matroid_closure : 40000 ≤ S := by linarith
  have l_pos : 0 ≤ AuxiliaryDataStructure := by linarith
  have h_algebra_map_mem_2 : 100 * AuxiliaryDataStructure ≤ S := by linarith
  have bounded_class_nonempty : S ≤ l := (le_self_pow₀ hS1 (by omega)).trans h_smooth_number_bound
  have h_last_bound_4 : 0 < l := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [ω.gaussian_sum_one_dim_bound]; norm_num)
  have hζ : (S ^ (c * c + 4 * c + 40))⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have hq_inv : ∀ P : Nat.Primes, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P => by exact_mod_cast P.2.pos
  have nat_bound : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ≤ 2 * Y := fun P hP => by
    have h1 := (hT.1 P hP).2
    have log_height_nonneg_2 : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hζ log_height_nonneg_2]
  have h_one_le_y : (1 : ℝ) ≤ Y := by
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast ω.prime_lower_bound_2 P₀ hP₀
    linarith [nat_bound P₀ hP₀]
  have log_witness_bound : ∀ P ∈ ω.S, Real.log ((P : ℕ) : ℝ) ≤ AuxiliaryDataStructure := fun P hP =>
    (Real.log_le_iff_le_exp (hq_inv P)).mpr (hW P hP).2
  have h_log_y_eq : Real.log Y ≤ AuxiliaryDataStructure := by
    have evals_vanish : (Y : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (hT.1 P₀ hP₀).1.le
    exact (Real.log_le_log (by linarith) evals_vanish).trans (log_witness_bound P₀ hP₀)
  have hinv : (S ^ (c * c + 4 * c + 40))⁻¹ ≤ (S ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) c) (pow_le_pow_right₀ hS1 (by nlinarith))
  have hT' : w.field_approximation_condition_field_sieve_construction ω Y (S ^ c)⁻¹ := main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono w hinv hT
  obtain ⟨k, h_sixteen_a_le_bound, orthogonality_condition, exists_compatible_beta⟩ := exists_k_power_bound c h_height_bound_10 h_smooth_number_bound
  obtain ⟨Q, h_log_height_nonneg_2, h_good_regime, h_pow_ineq_5, h_eq_q, h_log_eq⟩ :=
    exists_large_Q (ω := ω) (q := q) alg_dep_matroid_closure hL2 sl_condition h_algebra_map_mem_2 h_one_le_y h_log_y_eq nat_bound h_q_ne_zero
  have : NeZero Q := ⟨h_log_height_nonneg_2⟩
  have h_param_bound_3 : ∀ m ≤ 13, w.parameter_size_constraints_complexity_degree_bounds ω S m (fun _ : Unit => Q) := fun m hm =>
    height_bound_trivial_regime supported_by_k_3 h_finrank_le_s (by linarith) (h_good_regime m hm) h_log_eq
  have h_inverse_bound : 8 * l ≤ l ^ 2 := by nlinarith
  have h_result_20 : (8 * l) ^ c ≤ (Y : ℝ) := by
    calc (8 * l) ^ c ≤ (l ^ 2) ^ c := pow_le_pow_left₀ (by linarith) h_inverse_bound c
      _ = l ^ (2 * c) := by rw [pow_mul]
      _ ≤ l ^ (c * c + 4 * c + 40) := pow_le_pow_right₀ (by linarith) (by nlinarith)
      _ ≤ Y := h_extra_bound
  have rat_smul_apply : (8 * l) ^ 3 ≤ G := by
    have : (8 * l) ^ 3 ≤ l ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_left (show (512 : ℝ) ≤ l by linarith) (pow_nonneg h_last_bound_4.le 3)]
    linarith
  have hsr := hc w ω β S G AuxiliaryDataStructure (100 * AuxiliaryDataStructure) (8 * l) Y 13 4 1 k Q hreg supported_by_k_3 hT' hL2 sl_condition bound_result h_log_y_eq
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) orthogonality_condition exists_compatible_beta h_result_20 rat_smul_apply
    (h_param_bound_3 13 le_rfl) (by linarith) h_log_eq h_finrank_le_s
  obtain ⟨hgm, h_g4_le_a, h_choose_result⟩ := truncated_properties h_sixteen_a_le_bound h_last_bound_4
  have h_defect_zero : fold_list (decay_rate_function k (8 * l)) (1 / (2 * ((4 : ℕ) : ℝ))) 1 =
      zero_or_gamma_selector fun μ => (max (max (decay_rate_function k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal := by
    rw [show (1 / (2 * ((4 : ℕ) : ℝ))) = 1 / 8 by norm_num]
    exact expansion_additive_combinatorics_sieve_3 _ (by norm_num)
  obtain ⟨hKG, h_finite_dim_7⟩ := polynomial_inequality_chain c alg_dep_matroid_closure hL2 h_algebra_map_mem_2 h_smooth_number_bound log_4_le_3
  have h13 : w.compatibility_condition_extension_data_boundedness ω S 13 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ =>
      (max (max (decay_rate_function k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) β (fun _ => Q)
      (800 * (l * AuxiliaryDataStructure ^ (c + 1))) (10 / S) := by
    intro X hX
    have hx := hsr X hX
    rw [h_defect_zero] at hx
    exact hx.mono (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
  have h_kronecker_eq : ∀ P ∈ ω.S, 13 * Real.log ((P : ℕ) : ℝ) ≤ S := fun P hP => by linarith [log_witness_bound P hP]
  have h4 := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.height_bound_transfer_lemma hreg alg_dep_matroid_closure hgm h_g4_le_a h_kronecker_eq (h_param_bound_3 13 le_rfl) (h_param_bound_3 1 (by norm_num)) hq h_pow_ineq_5
    h_eq_q (mul_nonneg h_last_bound_4.le (pow_nonneg l_pos _)) hKG h13
  refine ⟨fun μ => min (16 * (max (max (decay_rate_function k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) 1,
    (hgm.const_mul 16).min measurable_const, fun μ => min_le_right _ _, fun μ hμ => ?_, ?_⟩
  · apply min_eq_right
    have := h_choose_result μ hμ
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_ofNat]
    linarith
  · intro X hX
    exact (h4 X hX).mono h_finite_dim_7 (by rw [div_le_div_iff_of_pos_right (by linarith)]; norm_num)

end additive_combinatorics_sieve.Field.field_galois_approximation
