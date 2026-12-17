module
public import Proofs.field_sieve_approximation_2
public import Proofs.cone_module_rational_approx
public import Proofs.cone_module_approximation
public import Proofs.bounded_coefficient_cond
public import Proofs.uniform_random_preservation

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
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem measure_mono_of_pointwise_le {A B : saturation_set → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B :=
  measureReal_mono fun o ho => h o ho

private theorem trunc_succ_eq (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) (m : ℕ) (x : 𝓞 L) :
    entropy_decomposition_determinant.probabilistic_independence_bounds.truncated_composition_in_kernel (P : ℕ) m (w.gamma_existence_2 P (m + 1) x) = w.gamma_existence_2 P m x := by
  unfold main_construction_data_additive_combinatorics_sieve.gamma_existence_2
  split_ifs with hP
  · exact w.galois_approximation_bound P hP m x
  · simp [entropy_decomposition_determinant.probabilistic_independence_bounds.truncated_composition_in_kernel]

private theorem trunc_le_level_eq (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) {j n : ℕ} (hjn : j ≤ n) (x : 𝓞 L) :
    entropy_decomposition_determinant.probabilistic_independence_bounds.truncated_composition_in_kernel (P : ℕ) j (w.gamma_existence_2 P n x) = w.gamma_existence_2 P j x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjn
  clear hjn
  induction k with
  | zero =>
    show entropy_decomposition_determinant.probabilistic_independence_bounds.truncated_composition_in_kernel (P : ℕ) j (w.gamma_existence_2 P j x) = _
    rw [equals_cast_hom (P := P) (Nat.le_refl j)]
    exact RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom _ (ZMod ((P : ℕ) ^ j))) (RingHom.id _)) _
  | succ k ih =>
    have e1 : entropy_decomposition_determinant.probabilistic_independence_bounds.truncated_composition_in_kernel (P : ℕ) j (w.gamma_existence_2 P (j + k + 1) x) =
        entropy_decomposition_determinant.probabilistic_independence_bounds.truncated_composition_in_kernel (P : ℕ) j (entropy_decomposition_determinant.probabilistic_independence_bounds.truncated_composition_in_kernel (P : ℕ) (j + k) (w.gamma_existence_2 P (j + k + 1) x)) := by
      rw [equals_cast_hom (P := P) (by omega : j ≤ j + k + 1), equals_cast_hom (P := P) (by omega : j ≤ j + k),
        equals_cast_hom (P := P) (by omega : j + k ≤ j + k + 1)]
      exact RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom _ (ZMod ((P : ℕ) ^ j)))
        ((ZMod.castHom (pow_dvd_pow (P : ℕ) (by omega : j ≤ j + k)) (ZMod ((P : ℕ) ^ j))).comp
          (ZMod.castHom (pow_dvd_pow (P : ℕ) (by omega : j + k ≤ j + k + 1)) (ZMod ((P : ℕ) ^ (j + k)))))) _
    show entropy_decomposition_determinant.probabilistic_independence_bounds.truncated_composition_in_kernel (P : ℕ) j (w.gamma_existence_2 P (j + k + 1) x) = _
    rw [e1, trunc_succ_eq, ih]

private theorem measure_disagreement_triangle {w : main_construction_data_additive_combinatorics_sieve L} {P : Nat.Primes} {n : ℕ} {τ τ' : ℝ} {E E' : saturation_set → ZMod ((P : ℕ) ^ n)}
    {V : saturation_set → 𝓞 L} (h : probability_x (fun o => E o ≠ w.gamma_existence_2 P n (V o)) ≤ τ) (h' : probability_x (fun o => E' o ≠ w.gamma_existence_2 P n (V o)) ≤ τ') :
    probability_x (fun o => E o ≠ E' o) ≤ τ + τ' := by
  have hsub : {o | E o ≠ E' o} ⊆ {o | E o ≠ w.gamma_existence_2 P n (V o)} ∪ {o | E' o ≠ w.gamma_existence_2 P n (V o)} := by
    intro o ho
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact ho (hc.1.trans hc.2.symm)
  calc probability_x (fun o => E o ≠ E' o) = e7_structure.real {o | E o ≠ E' o} := rfl
    _ ≤ e7_structure.real ({o | E o ≠ w.gamma_existence_2 P n (V o)} ∪ {o | E' o ≠ w.gamma_existence_2 P n (V o)}) := measureReal_mono hsub
    _ ≤ e7_structure.real {o | E o ≠ w.gamma_existence_2 P n (V o)} + e7_structure.real {o | E' o ≠ w.gamma_existence_2 P n (V o)} := measureReal_union_le _ _
    _ ≤ τ + τ' := add_le_add h h'

theorem main_construction_data_additive_combinatorics_sieve.valid_modular_assignment.truncated_composition_in_kernel {w : main_construction_data_additive_combinatorics_sieve L} {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) {t : ℝ}
    {E : σ → saturation_set → ZMod ((P : ℕ) ^ n)} {V : σ → saturation_set → 𝓞 L} (h : w.valid_modular_assignment P n t E V) :
    w.valid_modular_assignment P j t (fun α o => entropy_decomposition_determinant.probabilistic_independence_bounds.truncated_composition_in_kernel (P : ℕ) j (E α o)) V := by
  refine ⟨zmod_reduction_preserves_property hjn h.1, fun α => le_trans ?_ (h.2 α)⟩
  refine measure_mono_of_pointwise_le fun o hA hB => hA ?_
  show entropy_decomposition_determinant.probabilistic_independence_bounds.truncated_composition_in_kernel (P : ℕ) j (E α o) = w.gamma_existence_2 P j (V α o)
  rw [hB]; exact trunc_le_level_eq w P hjn _

theorem main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.approx_sum_elim {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) {V : σ → saturation_set → 𝓞 L} {B e : ℝ}
    (h : w.approximation_with_fixed_radius ω S n a V B e) {σ' : Type} [Fintype σ'] [DecidableEq σ'] (V' : σ' → saturation_set → 𝓞 L) :
    w.approximation_with_fixed_radius ω S n (fun P => Sum.elim (a P) 0) (Sum.elim V V') B e := by
  unfold main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius main_construction_data_additive_combinatorics_sieve.approximation_bound_condition_field_sieve_construction at h ⊢
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, bilinear_form_sub_left, hf⟩ := h
  refine ⟨y, f, hy, rational_in_zmultiples_implies_zero, bilinear_form_sub_left, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P hP
  have hsa : ∀ x, decreasing_truncated_sequence_prop n (Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) x) := by
    rintro (α | β)
    · exact (hst.1 P hP).1 α
    · exact base_case_base_case_and_polynomial_bound n
  have h0 : w.omega_is_good.cone_module_from_family P n (fun β => Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) (Sum.inr β))
      (fun β => E (Sum.inr β)) = 0 :=
    w.omega_is_good.zero_rational_approximation_construction P h7 (independent_family_composition Sum.inr_injective hE.1)
  rw [w.omega_is_good.sum_type_decomposition P h7 hsa hE.1, h0, op_zero_right]
  exact hf P hP (fun α => E (Sum.inl α)) ⟨independent_family_composition Sum.inl_injective hE.1, fun α => hE.2 (Sum.inl α)⟩

theorem main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.approx_weight_increase {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) (hb : bounded_coefficient_condition_additive_combinatorics_sieve ω S n b) {r : ℝ} (hr : 0 ≤ r)
    (hab : ∀ P ∈ ω.S, ∑ α, Cone.defect_log (P : ℕ) n (a P α) (b P α) ≤ r ^ 2) {V : σ → saturation_set → 𝓞 L} {B e : ℝ}
    (h : w.approximation_with_fixed_radius ω S n a V B e) : w.approximation_with_fixed_radius ω S n b V B (e + r) := by
  unfold main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius main_construction_data_additive_combinatorics_sieve.approximation_bound_condition_field_sieve_construction at h ⊢
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, bilinear_form_sub_left, hf⟩ := h
  refine ⟨y, fun P => f P + r, hy, fun P => add_nonneg (rational_in_zmultiples_implies_zero P) hr, ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.gaussian_sum_one_dim_bound, one_mul]
    linarith
  · have h7 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P hP
    have hd := w.omega_is_good.transform_distance_formula_cone_evaluation_decomposition P h7 (ha.1 P hP).1 (hb.1 P hP).1 hE.1
    have hdr : dist (w.omega_is_good.cone_module_from_family P n (a P) E) (w.omega_is_good.cone_module_from_family P n (b P) E) ≤ r := by
      have h2 := hab P hP
      rw [← hd] at h2
      nlinarith [dist_nonneg (x := w.omega_is_good.cone_module_from_family P n (a P) E) (y := w.omega_is_good.cone_module_from_family P n (b P) E)]
    calc dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P n (b P) E)
        ≤ dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P n (a P) E) +
          dist (w.omega_is_good.cone_module_from_family P n (a P) E) (w.omega_is_good.cone_module_from_family P n (b P) E) := dist_triangle _ _ _
      _ ≤ f P + r := add_le_add (hf P hP E hE) hdr

theorem main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.height_shift_x {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S j a) {V : σ → saturation_set → 𝓞 L} {B e : ℝ}
    (h : w.approximation_with_fixed_radius ω S j a V B e) : w.approximation_with_fixed_radius ω S n a V B e := by
  unfold main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius main_construction_data_additive_combinatorics_sieve.approximation_bound_condition_field_sieve_construction at h ⊢
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, bilinear_form_sub_left, hf⟩ := h
  refine ⟨y, f, hy, rational_in_zmultiples_implies_zero, bilinear_form_sub_left, fun P hP E hE => ?_⟩
  rw [w.omega_is_good.restriction_truncation_compatibility P hjn (hst.1 P hP).1 hE.1]
  exact hf P hP _ (hE.truncated_composition_in_kernel hjn)

theorem main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.indicator_energy_bound {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → saturation_set → 𝓞 L} (ht : w.chain_and_tails_property ω S n a V) (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S j a)
    {B e : ℝ} (h : w.approximation_with_fixed_radius ω S n a V B e) : w.approximation_with_fixed_radius ω S j a V B (e + 1 / S) := by
  unfold main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius main_construction_data_additive_combinatorics_sieve.approximation_bound_condition_field_sieve_construction at h ⊢
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, bilinear_form_sub_left, hf⟩ := h
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have term_njquos : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_symm_zero : 0 ≤ S⁻¹ := inv_nonneg.mpr hS0.le
  have h_intro_126 : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hS
  refine ⟨y, fun P => f P + 1 / S, hy, fun P => add_nonneg (rational_in_zmultiples_implies_zero P) (by positivity), ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.gaussian_sum_one_dim_bound, one_mul]
    linarith
  · obtain ⟨-, hcard, htP⟩ := ht
    obtain ⟨-, -, h_remaining_assumption, H, hH⟩ := htP P hP
    have h_apply_11 := hH.truncated_composition_in_kernel (j := j) hjn
    have h_apply_10 := hst.1 P hP
    have h1 : dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P j (a P) (fun α o => entropy_decomposition_determinant.probabilistic_independence_bounds.truncated_composition_in_kernel (P : ℕ) j (H α o))) ≤ f P := by
      rw [← w.omega_is_good.restriction_truncation_compatibility P hjn h_apply_10.1 hH.1]
      exact hf P hP H hH
    have g_nonzero_tau : 0 ≤ delta_i S := by unfold delta_i; positivity
    have hτ1 : delta_i S ≤ S⁻¹ := by unfold delta_i; exact pow_le_of_le_one h_symm_zero term_njquos (by norm_num)
    have log_witness_bound : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have h_mem_p : (j : ℝ) * Real.log P ≤ S :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) log_witness_bound) h_remaining_assumption
    have kernel_nonzero : ∀ α, probability_x (fun o => entropy_decomposition_determinant.probabilistic_independence_bounds.truncated_composition_in_kernel (P : ℕ) j (H α o) ≠ E α o) ≤ delta_i S + delta_i S := fun α =>
      measure_disagreement_triangle (h_apply_11.2 α) (hE.2 α)
    have h2 := w.omega_is_good.distance_bound_via_agreement P h_apply_10.1 h_apply_10.2 h_apply_11.1 hE.1 (by linarith) (by linarith) kernel_nonzero
    have h_nonneg_expression : 0 ≤ sqrt_three_tau_power_plus_tau_h (delta_i S + delta_i S) (j * Real.log P) := Real.sqrt_nonneg _
    have h3 := cubic_quartic_inequality hS (by linarith) (by linarith : delta_i S + delta_i S ≤ 5 * delta_i S)
      (mul_nonneg (Nat.cast_nonneg _) log_witness_bound) h_mem_p
    have h4 : 4 * S * (Fintype.card σ : ℝ) * sqrt_three_tau_power_plus_tau_h (delta_i S + delta_i S) (j * Real.log P) ≤
        4 * S * S * sqrt_three_tau_power_plus_tau_h (delta_i S + delta_i S) (j * Real.log P) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity)) h_nonneg_expression
    have h5 : S⁻¹ ^ 4 ≤ 1 / S := by
      rw [one_div]; exact pow_le_of_le_one h_symm_zero term_njquos (by norm_num)
    calc dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P j (a P) E)
        ≤ dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P j (a P) (fun α o => entropy_decomposition_determinant.probabilistic_independence_bounds.truncated_composition_in_kernel (P : ℕ) j (H α o))) +
          dist (w.omega_is_good.cone_module_from_family P j (a P) (fun α o => entropy_decomposition_determinant.probabilistic_independence_bounds.truncated_composition_in_kernel (P : ℕ) j (H α o))) (w.omega_is_good.cone_module_from_family P j (a P) E) :=
          dist_triangle _ _ _
      _ ≤ f P + 1 / S := by linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
