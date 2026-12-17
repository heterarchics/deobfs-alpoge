module
public import Proofs.field_sieve_approximation_2
public import Proofs.large_sieve_local
public import Proofs.rational_approximation_sum
public import Proofs.field_galois_approximation_3
public import Proofs.reduction_map_commutes
public import Proofs.truncated_sequence_closure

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

namespace row_op_closed_property

private theorem base_case_base_case_and_polynomial_bound {n : ℕ} : decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem cone_property_additive {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) : decreasing_truncated_sequence_prop n (a + b) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  obtain ⟨matrix_right_inverse, ⟨C, hC⟩, unit_shift_lemma, pair_four_eq_neg_2⟩ := hb
  refine ⟨fun m => (h1 m).add (matrix_right_inverse m), ⟨B + C, fun m μ => add_le_add (hB m μ) (hC m μ)⟩,
    fun m μ => add_le_add (h3 m μ) (unit_shift_lemma m μ), fun m hm => ?_⟩
  funext μ
  simp [h4 m hm, pair_four_eq_neg_2 m hm]

private theorem property_list_sum {n : ℕ} (l : List (σ → ℕ → ℝ → ℝ≥0)) (hl : ∀ a ∈ l, ∀ α, decreasing_truncated_sequence_prop n (a α)) (α : σ) :
    decreasing_truncated_sequence_prop n (l.sum α) := by
  induction l with
  | nil => exact base_case_base_case_and_polynomial_bound
  | cons a l ih =>
    rw [List.sum_cons, Pi.add_apply]
    exact cone_property_additive (hl a (by simp) α) (ih fun b hb => hl b (by simp [hb]))

private theorem sum_decomposition_over_zmod_prime (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} (l : List (σ → ℕ → ℝ → ℝ≥0))
    (hl : ∀ a ∈ l, ∀ α, decreasing_truncated_sequence_prop n (a α)) {E : σ → saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data fun o α => E α o) :
    w.cone_module_from_family P n l.sum E = (l.map fun a => w.cone_module_from_family P n a E).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rw [List.sum_nil, List.map_nil, List.foldr_nil]; exact w.zero_rational_approximation_construction P hP hE
  | cons a l ih =>
    have hl' : ∀ b ∈ l, ∀ α, decreasing_truncated_sequence_prop n (b α) := fun b hb => hl b (by simp [hb])
    rw [List.sum_cons, w.additive_homomorphism_cone_pairing_decomposition P hP (hl a (by simp)) (property_list_sum l hl') hE, ih hl', List.map_cons,
      List.foldr_cons]

private theorem finset_sum_decompose (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} (s : Finset ι)
    (a : ι → σ → ℕ → ℝ → ℝ≥0) (ha : ∀ i ∈ s, ∀ α, decreasing_truncated_sequence_prop n (a i α)) {E : σ → saturation_set → ZMod ((P : ℕ) ^ n)}
    (hE : proper_analytic_action_data fun o α => E α o) : w.cone_module_from_family P n (∑ i ∈ s, a i) E = span_of_finset_pairwise s fun i => w.cone_module_from_family P n (a i) E := by
  have hl : ∀ b ∈ s.toList.map a, ∀ α, decreasing_truncated_sequence_prop n (b α) := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    exact ha i (Finset.mem_toList.1 hi)
  rw [← Finset.sum_map_toList, sum_decomposition_over_zmod_prime w P hP _ hl hE, List.map_map]
  rfl

private theorem power_bound_cs {S C : ℝ} (hS : 100 ≤ S) {k m : ℕ} (final_assembly_result : k ≤ m) (hC : C ≤ 100 ^ (m - k)) :
    C * S ^ k ≤ S ^ m := by
  have hS0 : 0 ≤ S := by linarith
  calc C * S ^ k ≤ 100 ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg hS0 k)
    _ ≤ S ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS _) (pow_nonneg hS0 k)
    _ = S ^ m := by rw [← pow_add, Nat.sub_add_cancel final_assembly_result]

private theorem regularity_parameter_bounds_truncated_sequence_regularity {ω : prime_weight_structure} {S G : ℝ} (hreg : additive_combinatorics_sieve.ultrafilter_growth_data ω S G) :
    100 ≤ G ∧ 1 / G ≤ S⁻¹ ^ 9 ∧ S⁻¹ ^ 9 ≤ 1 ∧ S ^ 3 ≤ G ∧ S⁻¹ ^ 9 ≤ S⁻¹ ^ 2 ∧ G ^ 10 ≤ ω.Λ ∧
      G ^ 70 ≤ ω.Λ ∧ 0 ≤ Real.log G ∧ Real.log G ≤ S := by
  obtain ⟨hS, h_s_upper_bound, nonvanishing_log_representation, hΛ⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_u_pos : (0 : ℝ) < S := by linarith
  have house_pow_le_pow_house : ∀ k : ℕ, k ≤ 50 → S ^ k ≤ G := fun k hk => (pow_le_pow_right₀ hS1 hk).trans h_s_upper_bound
  have hG : 100 ≤ G := by
    have := house_pow_le_pow_house 1 (by norm_num)
    rw [pow_one] at this
    linarith
  have wronskian_valuation_bounds : (1 : ℝ) ≤ G := by linarith
  have hinv : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
  have sigma_zero_result : 0 ≤ S⁻¹ := inv_nonneg.2 h_u_pos.le
  refine ⟨hG, ?_, pow_le_one₀ sigma_zero_result hinv, house_pow_le_pow_house 3 (by norm_num), pow_le_pow_of_le_one sigma_zero_result hinv (by norm_num),
    (pow_le_pow_right₀ wronskian_valuation_bounds (by norm_num)).trans hΛ, (pow_le_pow_right₀ wronskian_valuation_bounds (by norm_num)).trans hΛ,
    Real.log_nonneg wronskian_valuation_bounds, nonvanishing_log_representation⟩
  rw [inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (pow_pos h_u_pos 9) (house_pow_le_pow_house 9 (by norm_num))


theorem threshold_doubling {w : main_construction_data_additive_combinatorics_sieve L} {P : Nat.Primes} {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {E : σ → saturation_set → ZMod ((P : ℕ) ^ n)}
    {V : σ → saturation_set → 𝓞 L} (h : w.valid_modular_assignment P n τ E V) : w.valid_modular_assignment P n (4 * τ) E V :=
  ⟨h.1, fun α => (h.2 α).trans (by linarith)⟩

private theorem matrix_form_nonneg {S : ℝ} (hS : 0 ≤ S) : 0 ≤ delta_i S := pow_nonneg (inv_nonneg.2 hS) _

private theorem regularity_implies_bound_le_S {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) : w.supported_by_K_only ≤ S :=
  (le_self_pow₀ (by linarith [w.entropy_admissible.hundred]) (by norm_num)).trans hreg.2.2

private theorem map_respects_smul {w : main_construction_data_additive_combinatorics_sieve L} {P : Nat.Primes} (c : ℝ≥0) (y : w.W.M.F) :
    w.truncated_composition_in_kernel P (c • y) = c • w.truncated_composition_in_kernel P y := by
  unfold main_construction_data_additive_combinatorics_sieve.truncated_composition_in_kernel
  split_ifs
  · exact reduction_data_field_valuation_galois.proj_smul_x _ c y
  · simp

end row_op_closed_property

open row_op_closed_property

theorem main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.add {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → saturation_set → 𝓞 L} (ha : w.chain_and_tails_property ω S n a V) (hb : w.chain_and_tails_property ω S n b V)
    (hab : w.chain_and_tails_property ω S n (a + b) V) {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (he : e ≤ 1) (coroot_commutes_with_other_e : e' ≤ 1)
    (h : w.approximation_with_fixed_radius ω S n a V B e) (h' : w.approximation_with_fixed_radius ω S n b V B' e') :
    w.approximation_with_fixed_radius ω S n (a + b) V (B + B' + S ^ 30) (e + e' + 1 / S) := by
  obtain ⟨hG, delta_eq_pderiv, hδ1, cube_le_g, hδ2, h_complex_ineq, -, h_log_nonneg_29, h_log_le_4⟩ := regularity_parameter_bounds_truncated_sequence_regularity hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have imag_lower_bound : w.supported_by_K_only ≤ S := regularity_implies_bound_le_S hreg
  have hc0 : (0 : ℝ) ≤ w.supported_by_K_only := by linarith [w.entropy_admissible.hundred]
  have h_s_upper_bound : S ≤ G := (le_self_pow₀ (by linarith) (by norm_num)).trans cube_le_g
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, hfe, hf⟩ := h
  obtain ⟨y', f', hy', h_equiv_eq, h_idempotent_6, hf'⟩ := h'
  obtain ⟨z, hz, -, obtain_decomp⟩ := rational_approximation_sum_existence w ω hreg.2.1 hG (imag_lower_bound.trans h_s_upper_bound) delta_eq_pderiv hδ1 cube_le_g cube_le_g hB hB' h_complex_ineq hy hy'
  classical
  have h_poly_comb_prop : ∀ P ∈ ω.S, ∃ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), w.valid_modular_assignment P n (delta_i S) E V :=
    fun P hP => (hab.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → saturation_set → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (h_poly_comb_prop P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.valid_modular_assignment P n (delta_i S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (h_poly_comb_prop P hP).choose_spec
  have det_diophantine : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ (by linarith)
  have hR : S ^ 3 + S ^ 3 + S⁻¹ ^ 9 ≤ S ^ 7 := by
    have := power_bound_cs (C := 3) hS (k := 3) (m := 7) (by norm_num) (by norm_num)
    linarith
  have h_approx_bound_6 : ω.weight_exception_sum_bound (S⁻¹ ^ 9) fun P =>
      dist (w.truncated_composition_in_kernel P z) (w.omega_is_good.cone_module_from_family P n ((a + b) P) (E P)) ≤ (f P + f' P) + S⁻¹ ^ 2 := by
    refine prime_weight_structure.weight_exception_sum_bound.mono ω obtain_decomp le_rfl fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P hP
    have hsum : w.omega_is_good.cone_module_from_family P n ((a + b) P) (E P) = w.omega_is_good.cone_module_from_family P n (a P) (E P) ⊞₂ w.omega_is_good.cone_module_from_family P n (b P) (E P) :=
      w.omega_is_good.additive_homomorphism_cone_pairing_decomposition P h7 (ha.2.2 P hP).1 (hb.2.2 P hP).1 (hE P hP).1
    rw [hsum]
    calc dist (w.truncated_composition_in_kernel P z) (w.omega_is_good.cone_module_from_family P n (a P) (E P) ⊞₂ w.omega_is_good.cone_module_from_family P n (b P) (E P))
        ≤ dist (w.truncated_composition_in_kernel P z) (w.truncated_composition_in_kernel P y ⊞₂ w.truncated_composition_in_kernel P y') +
            dist (w.truncated_composition_in_kernel P y ⊞₂ w.truncated_composition_in_kernel P y') (w.omega_is_good.cone_module_from_family P n (a P) (E P) ⊞₂ w.omega_is_good.cone_module_from_family P n (b P) (E P)) :=
          dist_triangle _ _ _
      _ ≤ S⁻¹ ^ 9 + (f P + f' P) :=
          add_le_add hQ.1 ((normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans
            (add_le_add (hf P hP _ (hE P hP)) (hf' P hP _ (hE P hP))))
      _ ≤ (f P + f' P) + S⁻¹ ^ 2 := by linarith
  have independent_on_Z : ∑ P ∈ ω.S, ω.w P * (f P + f' P) ≤ e + e' := by
    simp only [mul_add, Finset.sum_add_distrib]
    linarith
  obtain ⟨u, g, hu, hg0, upper_tail_sup_bound, hg⟩ := w.main_counting_simplified hreg hab hz hR E
    (fun P hP => threshold_doubling (matrix_form_nonneg hS0) (hE P hP)) (fun P => add_nonneg (rational_in_zmultiples_implies_zero P) (h_equiv_eq P))
    (by linarith) independent_on_Z h_approx_bound_6
  refine ⟨u, g, hu.mono le_rfl ?_, hg0, upper_tail_sup_bound, hg⟩
  have t_pow_bound_2 := power_bound_cs (C := 30) hS (k := 5) (m := 30) (by norm_num) (by norm_num)
  have h1 : 10 * w.supported_by_K_only * (S ^ 3 + S ^ 3 + 1) ≤ 10 * S * (3 * S ^ 3) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hmul : 10 * w.supported_by_K_only * (S ^ 3 + S ^ 3 + 1) * Real.log G ≤ 10 * S * (3 * S ^ 3) * S :=
    mul_le_mul h1 h_log_le_4 h_log_nonneg_29 (by rw [show 10 * S * (3 * S ^ 3) = 30 * S ^ 4 by ring]; positivity)
  have mv_poly_bounded : 10 * S * (3 * S ^ 3) * S = 30 * S ^ 5 := by ring
  linarith

theorem main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.smul {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → saturation_set → 𝓞 L} (ha : w.chain_and_tails_property ω S n a V) {c : ℝ≥0} (hc : (c : ℝ) ≤ S)
    (hca : w.chain_and_tails_property ω S n (c • a) V) {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1)
    (h : w.approximation_with_fixed_radius ω S n a V B e) :
    w.approximation_with_fixed_radius ω S n (c • a) V (c * B) (c * e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, hfe, hf⟩ := h
  classical
  have h_poly_comb_prop : ∀ P ∈ ω.S, ∃ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), w.valid_modular_assignment P n (delta_i S) E V :=
    fun P hP => (hca.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → saturation_set → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (h_poly_comb_prop P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.valid_modular_assignment P n (delta_i S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (h_poly_comb_prop P hP).choose_spec
  have hR : (c : ℝ) * S ^ 3 ≤ S ^ 7 := by
    have h4 := power_bound_cs (C := 1) hS (k := 4) (m := 7) (by norm_num) (by norm_num)
    have : (c : ℝ) * S ^ 3 ≤ S * S ^ 3 := mul_le_mul_of_nonneg_right hc (pow_nonneg hS0 3)
    have mv_poly_bounded : S * S ^ 3 = 1 * S ^ 4 := by ring
    linarith
  have h_approx_bound_6 : ω.weight_exception_sum_bound (S⁻¹ ^ 9) fun P =>
      dist (w.truncated_composition_in_kernel P (c • y)) (w.omega_is_good.cone_module_from_family P n ((c • a) P) (E P)) ≤ c * f P + S⁻¹ ^ 2 := by
    refine prime_weight_structure.weight_exception_sum_bound.mono ω (prime_weight_structure.zero_of_all ω fun P hP => ?_) (by positivity) fun _ _ hQ => hQ
    have h7 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P hP
    rw [map_respects_smul, show (c • a) P = c • a P from rfl,
      w.omega_is_good.smul_rational_approximation_construction P h7 (ha.2.2 P hP).1 c (hE P hP).1]
    erw [normed_smul_metric_space.dist_smul_nnreal]
    have := mul_le_mul_of_nonneg_left (hf P hP _ (hE P hP)) (NNReal.coe_nonneg c)
    have : (0 : ℝ) ≤ S⁻¹ ^ 2 := by positivity
    linarith
  have independent_on_Z : ∑ P ∈ ω.S, ω.w P * (c * f P) ≤ c * e := by
    have : ∑ P ∈ ω.S, ω.w P * (c * f P) = c * ∑ P ∈ ω.S, ω.w P * f P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hfe (NNReal.coe_nonneg c)
  exact w.main_counting_simplified hreg hca (hy.smul c) hR E (fun P hP => threshold_doubling (matrix_form_nonneg hS0) (hE P hP))
    (fun P => mul_nonneg (NNReal.coe_nonneg c) (rational_in_zmultiples_implies_zero P)) (by linarith) independent_on_Z h_approx_bound_6

theorem main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.smul_unit {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} (hS : 0 ≤ S) (hω : w.monotone_predicate_le ω) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : ∀ P ∈ ω.S, ∀ α, decreasing_truncated_sequence_prop n (a P α)) {V : σ → saturation_set → 𝓞 L} {c : ℝ≥0}
    (hc : c ≤ 1) {B e : ℝ} (h : w.approximation_with_fixed_radius ω S n a V B e) :
    w.approximation_with_fixed_radius ω S n (c • a) V (c * B) (c * e) := by
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, hfe, hf⟩ := h
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  refine ⟨c • y, fun P => c * f P, (hy.smul c).mono ?_ le_rfl, fun P => mul_nonneg (NNReal.coe_nonneg c) (rational_in_zmultiples_implies_zero P),
    ?_, fun P hP E hE => ?_⟩
  · have := mul_le_mul_of_nonneg_right hc1 (pow_nonneg hS 3)
    linarith
  · have : ∑ P ∈ ω.S, ω.w P * (c * f P) = c * ∑ P ∈ ω.S, ω.w P * f P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hfe (NNReal.coe_nonneg c)
  · rw [map_respects_smul, show (c • a) P = c • a P from rfl, w.omega_is_good.smul_rational_approximation_construction P (ω.prime_lower_bound_2 P hP) (ha P hP) c hE.1]
    erw [normed_smul_metric_space.dist_smul_nnreal]
    exact mul_le_mul_of_nonneg_left (hf P hP E hE) (NNReal.coe_nonneg c)

theorem main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.height_sum_le_bounded_arithmetic_instances_3 {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ} {ι : Type}
    (s : Finset ι) (hs : (s.card : ℝ) ≤ S) {a : ι → Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → saturation_set → 𝓞 L}
    (ha : ∀ i ∈ s, w.chain_and_tails_property ω S n (a i) V) (hsum : w.chain_and_tails_property ω S n (∑ i ∈ s, a i) V) {B e : ι → ℝ}
    (hB : ∀ i ∈ s, B i ≤ G) (hBs : ∑ i ∈ s, B i ≤ G) (he : ∀ i ∈ s, e i ≤ 1)
    (h : ∀ i ∈ s, w.approximation_with_fixed_radius ω S n (a i) V (B i) (e i)) :
    w.approximation_with_fixed_radius ω S n (∑ i ∈ s, a i) V (∑ i ∈ s, B i + S ^ 30) (∑ i ∈ s, e i + 1 / S) := by
  obtain ⟨hG, delta_eq_pderiv, hδ1, cube_le_g, hδ2, -, regularity_bound, h_log_nonneg_29, h_log_le_4⟩ := regularity_parameter_bounds_truncated_sequence_regularity hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have imag_lower_bound : w.supported_by_K_only ≤ S := regularity_implies_bound_le_S hreg
  have hc0 : (0 : ℝ) ≤ w.supported_by_K_only := by linarith [w.entropy_admissible.hundred]
  have h_s_upper_bound : S ≤ G := (le_self_pow₀ (by linarith) (by norm_num)).trans cube_le_g
  classical
  simp only [main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius, main_construction_data_additive_combinatorics_sieve.approximation_bound_condition_field_sieve_construction] at h
  choose! y f hy rational_in_zmultiples_implies_zero hfe hf using h
  obtain ⟨z, hz, -, obtain_decomp⟩ := rat_approx_finite_set w ω hreg.2.1 hG (imag_lower_bound.trans h_s_upper_bound) delta_eq_pderiv hδ1 s (hs.trans h_s_upper_bound)
    (R := fun _ => S ^ 3) hy (fun _ _ => cube_le_g) hB regularity_bound
  have h_poly_comb_prop : ∀ P ∈ ω.S, ∃ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), w.valid_modular_assignment P n (delta_i S) E V :=
    fun P hP => (hsum.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → saturation_set → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (h_poly_comb_prop P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.valid_modular_assignment P n (delta_i S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (h_poly_comb_prop P hP).choose_spec
  have hcard0 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  have h_sum_le_iterate : ∑ _i ∈ s, S ^ 3 = s.card * S ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
  have alg_dep_matroid_closure : s.card * S ^ 3 ≤ S ^ 4 := by
    have := mul_le_mul_of_nonneg_right hs (pow_nonneg hS0 3)
    have mv_poly_bounded : S * S ^ 3 = S ^ 4 := by ring
    linarith
  have h_one_le_s_pow_four : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ (by linarith)
  have hR : ∑ _i ∈ s, S ^ 3 + S⁻¹ ^ 9 ≤ S ^ 7 := by
    have := power_bound_cs (C := 2) hS (k := 4) (m := 7) (by norm_num) (by norm_num)
    rw [h_sum_le_iterate]
    linarith
  have h_approx_bound_6 : ω.weight_exception_sum_bound (S⁻¹ ^ 9) fun P =>
      dist (w.truncated_composition_in_kernel P z) (w.omega_is_good.cone_module_from_family P n ((∑ i ∈ s, a i) P) (E P)) ≤ (∑ i ∈ s, f i P) + S⁻¹ ^ 2 := by
    refine prime_weight_structure.weight_exception_sum_bound.mono ω obtain_decomp le_rfl fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P hP
    rw [Finset.sum_apply, finset_sum_decompose w.omega_is_good P h7 s (fun i => a i P)
      (fun i hi => ((ha i hi).2.2 P hP).1) (hE P hP).1]
    calc dist (w.truncated_composition_in_kernel P z) (span_of_finset_pairwise s fun i => w.omega_is_good.cone_module_from_family P n (a i P) (E P))
        ≤ dist (w.truncated_composition_in_kernel P z) (span_of_finset_pairwise s fun i => w.truncated_composition_in_kernel P (y i)) +
            dist (span_of_finset_pairwise s fun i => w.truncated_composition_in_kernel P (y i)) (span_of_finset_pairwise s fun i => w.omega_is_good.cone_module_from_family P n (a i P) (E P)) :=
          dist_triangle _ _ _
      _ ≤ S⁻¹ ^ 9 + ∑ i ∈ s, f i P :=
          add_le_add hQ ((dist_weighted_avg_le_sum_dist s _ _).trans (Finset.sum_le_sum fun i hi => hf i hi P hP _ (hE P hP)))
      _ ≤ (∑ i ∈ s, f i P) + S⁻¹ ^ 2 := by linarith
  have independent_on_Z : ∑ P ∈ ω.S, ω.w P * ∑ i ∈ s, f i P ≤ ∑ i ∈ s, e i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i hi => hfe i hi
  have transcendence_linear_dependence_from_unique_derivation : ∑ i ∈ s, e i ≤ S + 1 := by
    have : ∑ i ∈ s, e i ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum he
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    linarith
  obtain ⟨u, g, hu, hg0, upper_tail_sup_bound, hg⟩ := w.main_counting_simplified hreg hsum hz hR E
    (fun P hP => threshold_doubling (matrix_form_nonneg hS0) (hE P hP)) (fun P => Finset.sum_nonneg fun i hi => rational_in_zmultiples_implies_zero i hi P)
    transcendence_linear_dependence_from_unique_derivation independent_on_Z h_approx_bound_6
  refine ⟨u, g, hu.mono le_rfl ?_, hg0, upper_tail_sup_bound, hg⟩
  have t_pow_bound_2 := power_bound_cs (C := 400) hS (k := 7) (m := 30) (by norm_num) (by norm_num)
  have h_log_height_nonneg_3 : (0 : ℝ) ≤ ∑ _i ∈ s, S ^ 3 + 1 := by
    rw [h_sum_le_iterate]
    nlinarith [pow_nonneg hS0 3]
  have hA : (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) ≤ S * (2 * S ^ 4) := by
    rw [h_sum_le_iterate]
    exact mul_le_mul hs (by linarith) (by positivity) hS0
  have c_le_x : 200 * w.supported_by_K_only * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) ≤ 200 * S * (S * (2 * S ^ 4)) := by
    have : 200 * w.supported_by_K_only * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) =
        (200 * w.supported_by_K_only) * ((s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1)) := by ring
    rw [this]
    exact mul_le_mul (by linarith) hA (mul_nonneg hcard0 h_log_height_nonneg_3) (by linarith)
  have hmul : 200 * w.supported_by_K_only * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) * Real.log G ≤
      200 * S * (S * (2 * S ^ 4)) * S :=
    mul_le_mul c_le_x h_log_le_4 h_log_nonneg_29 (by rw [show 200 * S * (S * (2 * S ^ 4)) = 400 * S ^ 6 by ring]; positivity)
  have mv_poly_bounded : 200 * S * (S * (2 * S ^ 4)) * S = 400 * S ^ 7 := by ring
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
