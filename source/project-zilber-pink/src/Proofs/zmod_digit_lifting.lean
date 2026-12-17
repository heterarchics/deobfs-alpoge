module
public import Proofs.distance_bounds_modular
public import Proofs.entropy_dependence_bound
public import Proofs.approximation_orthogonality
public import Proofs.coefficient_nnreal_shift
public import Proofs.truncated_integral_definitions
public import Proofs.cone_sequence_energy
public import Proofs.cone_relation_decomposition
public import Proofs.zmod_shear_independence
public import Proofs.cone_decomposition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space zmod_shear_convolutions

variable {p : ℕ} [Fact p.Prime]

def zmod_digit_extract (p n : ℕ) (x : ZMod (p ^ (n + 1))) : ZMod p := ((x.val / p ^ n : ℕ) : ZMod p)

structure lifting_data_additive_combinatorics_sieve (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (v : ℤ) (convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)) (I₀ : Finset pair_index_type_entropy_decomposition_determinant)
    (L L' : saturation_set → ℤ) (η : ℝ) where
  ρ : Type
  [fin : Fintype ρ]
  [dec : DecidableEq ρ]
  E₁ : saturation_set → ZMod (p ^ (n + 1))
  E₂ : saturation_set → ZMod (p ^ (n + 1))
  R : saturation_set → ρ
  R' : saturation_set → ρ
  equiv_extension_preserves_injectivity : proper_analytic_action_data fun o => (E₁ o, E₂ o, R o, R' o)
  lift_congruence : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o
  val_eq_mod : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = convolution_arg o
  h_measurable_16 : measurable_wrt L (coordinate_projection_probabilistic_independence_bounds I₀)
  coord_proj_measurable : measurable_wrt L' (coordinate_projection_probabilistic_independence_bounds I₀)
  Z_satisfies_relation : dist (gamma_condition W L) (gamma_condition W (pair_height_add E₁ R)) ≤ η
  conjugation_integrality_conclusion : dist (gamma_condition W L') (gamma_condition W (pair_height_add (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) R')) ≤ η
  dist_bound_3 : dist (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) (gamma_condition W fun o => (E₁ o, convolution_arg o, R o, R' o)) ≤ η

attribute [instance] lifting_data_additive_combinatorics_sieve.fin lifting_data_additive_combinatorics_sieve.dec

namespace lifting_data_additive_combinatorics_sieve

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {v : ℤ} {convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)} {I₀ : Finset pair_index_type_entropy_decomposition_determinant} {L L' : saturation_set → ℤ} {η : ℝ}
  (M : lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ L L' η)

def integer_vector : saturation_set → ZMod p × M.ρ := fun o => (zmod_digit_extract p n (M.E₁ o), M.R o)

def lifted_pair_second : saturation_set → ZMod p × M.ρ :=
  fun o => (zmod_digit_extract p n (M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o), M.R' o)

theorem lifted_pairs_measurable : proper_analytic_action_data (fun o => ((convolution_arg_2 o, convolution_arg o), M.integer_vector o)) ∧ proper_analytic_action_data (fun o => ((convolution_arg_2 o, convolution_arg o), M.lifted_pair_second o)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  refine ⟨repack_independence_zmod (v : ZMod (p ^ n)) M.equiv_extension_preserves_injectivity M.lift_congruence M.val_eq_mod, ?_⟩
  let sh : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × M.ρ × M.ρ ≃ ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × M.ρ × M.ρ :=
    { toFun := fun x => (x.1 + (p : ZMod (p ^ (n + 1))) * x.2.1, x.2.1, x.2.2.2, x.2.2.1)
      invFun := fun x => (x.1 - (p : ZMod (p ^ (n + 1))) * x.2.1, x.2.1, x.2.2.2, x.2.2.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have hu := M.equiv_extension_preserves_injectivity.comp (equiv_is_measurable sh)
  refine repack_independence_zmod ((v : ZMod (p ^ n)) + (p : ZMod (p ^ n))) (A := fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o)
    (B := M.E₂) (R := M.R') (R' := M.R) hu (fun o => ?_) M.val_eq_mod
  rw [zmod_mul_add_val_compat, M.lift_congruence, M.val_eq_mod]
  ring

variable [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)

open sequence_construction_and_weighted_identities measurable_bounded_integrals in
theorem convolution_shift_identity_lifted_convolution_and_cone_approximation (hW : prime_interval_and_condition_prop) {ω : ℕ → ℝ → ℝ≥0} (hω : decreasing_truncated_sequence_prop n ω) (h_box_reduction : proper_analytic_action_data (pair_height_add convolution_arg_2 convolution_arg)) :
    (mollifier_function_construction S n ω (fun o => convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) ⊞₂ mollifier_function_construction S n ω convolution_arg) ⊞₂ gamma_condition W (pair_height_add M.E₁ M.R) =
        (mollifier_function_construction S n (om_plus_one_truncated ω n) (fun o => convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) ⊞₂ mollifier_function_construction S n ω convolution_arg) ⊞₂
          gamma_condition W M.integer_vector ∧
      (mollifier_function_construction S n ω (fun o => convolution_arg_2 o + ((v + p : ℤ) : ZMod (p ^ n)) * convolution_arg o) ⊞₂ mollifier_function_construction S n ω convolution_arg) ⊞₂
          gamma_condition W (pair_height_add (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.R') =
        (mollifier_function_construction S n (om_plus_one_truncated ω n) (fun o => convolution_arg_2 o + ((v + p : ℤ) : ZMod (p ^ n)) * convolution_arg o) ⊞₂ mollifier_function_construction S n ω convolution_arg) ⊞₂
          gamma_condition W M.lifted_pair_second := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨h1, h2⟩ := M.lifted_pairs_measurable
  have i_two_ge_one : Indep (pair_height_add convolution_arg_2 convolution_arg) M.integer_vector := proper_analytic_action_data.indep_2 h1
  have inv_gamma_mul_eq_one : Indep (pair_height_add convolution_arg_2 convolution_arg) M.lifted_pair_second := proper_analytic_action_data.indep_2 h2
  refine ⟨?_, ?_⟩
  · refine convolution_lift_mod_p S hW hω (fun o => M.lift_congruence o) (independence_add_right h_box_reduction _) ?_
    refine i_two_ge_one.symm.mono (fun _ _ h => h) ?_
    intro o o' h
    obtain ⟨a, b⟩ := Prod.mk.inj h
    show (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o, convolution_arg o) = (convolution_arg_2 o' + (v : ZMod (p ^ n)) * convolution_arg o', convolution_arg o')
    rw [a, b]
  · have h_main_bound_2 : ∀ o, (((M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o).val : ℕ) : ZMod (p ^ n)) =
        convolution_arg_2 o + ((v + p : ℤ) : ZMod (p ^ n)) * convolution_arg o := by
      intro o
      rw [zmod_val_cast_compat_zmod_shear_convolutions, map_add, map_mul, map_natCast, ← zmod_val_cast_compat_zmod_shear_convolutions, ← zmod_val_cast_compat_zmod_shear_convolutions, M.lift_congruence, M.val_eq_mod]
      push_cast
      ring
    refine convolution_lift_mod_p S hW hω h_main_bound_2 (independence_add_right h_box_reduction _) ?_
    refine inv_gamma_mul_eq_one.symm.mono (fun _ _ h => h) ?_
    intro o o' h
    obtain ⟨a, b⟩ := Prod.mk.inj h
    show (convolution_arg_2 o + ((v + p : ℤ) : ZMod (p ^ n)) * convolution_arg o, convolution_arg o) = (convolution_arg_2 o' + ((v + p : ℤ) : ZMod (p ^ n)) * convolution_arg o', convolution_arg o')
    rw [a, b]

def x_implies_M (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : W.M.F :=
  (mollifier_function_construction S (n + 1) (sequence_construction_and_weighted_identities.truncated_a_prime t lam e om n) M.E₁ ⊞₂ mollifier_function_construction S (n + 1) (sequence_construction_and_weighted_identities.recurrence_seq t lam e om n) M.E₂) ⊞₂
    gamma_condition W M.R

def lifted_filter_second (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : W.M.F :=
  (mollifier_function_construction S (n + 1) (sequence_construction_and_weighted_identities.truncated_a_prime t lam e om n) (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) ⊞₂
      mollifier_function_construction S (n + 1) (sequence_construction_and_weighted_identities.recurrence_seq t lam e om n) M.E₂) ⊞₂ gamma_condition W M.R'

open sequence_construction_and_weighted_identities in
theorem midpoint_cone_decomposition (hW : prime_interval_and_condition_prop) {t lam e nat_le_mul_class : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e nat_le_mul_class k i₀ n om) (h_box_reduction : proper_analytic_action_data (pair_height_add convolution_arg_2 convolution_arg)) :
    mid (M.x_implies_M S t lam e om) (M.lifted_filter_second S t lam e om) =
      Cone.cone_construction_cone_evaluation_decomposition_2 S n (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n) (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) convolution_arg_2 convolution_arg ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
        (1 / 2 : ℝ≥0) • gamma_condition W (fun o => (M.E₁ o, convolution_arg o, M.R o, M.R' o)) := by
  exact additive_combinatorics_sieve.zmod_shear_convolutions.mid_decomposition_with_cotorsor S hW h h_box_reduction M.equiv_extension_preserves_injectivity M.lift_congruence M.val_eq_mod

open sequence_construction_and_weighted_identities in
theorem cone_approximation_bounds {h_complexity_nn ϱ : ℝ} (hH : diophantine_approximation_condition_additive_combinatorics_sieve S n I₀ ![convolution_arg_2, convolution_arg] h_complexity_nn ϱ) (hW : prime_interval_and_condition_prop) {t lam e nat_le_mul_class : ℝ}
    {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e nat_le_mul_class k i₀ n om) (h_kernel_cond : nat_le_mul_class + n ≤ ϱ) (h_box_reduction : proper_analytic_action_data (pair_height_add convolution_arg_2 convolution_arg)) :
    approximation_within_eta I₀ (h_complexity_nn + 2 * η)
        ((mollifier_function_construction S n om (fun o => convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) ⊞₂ mollifier_function_construction S n om convolution_arg) ⊞₂
          gamma_condition W (pair_height_add M.E₁ M.R)) ∧
      approximation_within_eta I₀ (h_complexity_nn + 2 * η)
        ((mollifier_function_construction S n om (fun o => convolution_arg_2 o + ((v + p : ℤ) : ZMod (p ^ n)) * convolution_arg o) ⊞₂ mollifier_function_construction S n om convolution_arg) ⊞₂
          gamma_condition W (pair_height_add (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.R')) ∧
      approximation_within_eta I₀ (h_complexity_nn + 2 * η) (M.x_implies_M S t lam e om) ∧ approximation_within_eta I₀ (h_complexity_nn + 2 * η) (M.lifted_filter_second S t lam e om) := by
  have hη : 0 ≤ η := le_trans dist_nonneg M.Z_satisfies_relation
  have hi₀ : i₀ ≤ n := by
    have := h.h_threshold_2
    have h2 : 0 < 1 / (2 * e) := by have := h.chain_edge_lengths_positive; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
  have hst : decreasing_truncated_sequence_prop n om := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.iterative_join
    exact ⟨h₁, h₂, h₃, fun m hm => h₄ m (hi₀.trans hm)⟩
  have hb : ∀ i μ, (om i μ : ℝ) ≤ ϱ := fun i μ => (h.product_bound_approximation_growth_bounds i μ).trans (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hA : approximation_within_eta I₀ h_complexity_nn (mollifier_function_construction S n om (fun o => convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) ⊞₂ mollifier_function_construction S n om convolution_arg) :=
    hH om om hst hst hb hb v
  have hA' : approximation_within_eta I₀ h_complexity_nn
      (mollifier_function_construction S n om (fun o => convolution_arg_2 o + ((v + p : ℤ) : ZMod (p ^ n)) * convolution_arg o) ⊞₂ mollifier_function_construction S n om convolution_arg) :=
    hH om om hst hst hb hb (v + p)
  have h_fast_growing : proper_analytic_action_data (pair_height_add (pair_height_add M.E₁ M.E₂) (pair_height_add M.R M.R')) :=
    M.equiv_extension_preserves_injectivity.comp (equiv_is_measurable (Equiv.prodAssoc _ _ _).symm)
  have hI0 : Indep (pair_height_add M.E₁ M.E₂) (pair_height_add M.R M.R') := proper_analytic_action_data.indep_2 h_fast_growing
  have hU : proper_analytic_action_data (pair_height_add M.E₁ M.E₂) := h_fast_growing.prod_fst_x
  have hIR : Indep M.R (pair_height_add M.E₁ M.E₂) :=
    (hI0.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)).symm
  have h_indep_shifted_pair_5 : Indep M.R' (pair_height_add M.E₁ M.E₂) :=
    (hI0.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)).symm
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hU' : proper_analytic_action_data (pair_height_add (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.E₂) := independence_add_right hU _
  have h_shifted_pair_indep : Indep M.R' (pair_height_add (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.E₂) := by
    refine h_indep_shifted_pair_5.mono (fun _ _ h => h) (fun o o' h => ?_)
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show (M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o, M.E₂ o) = (M.E₁ o' + (p : ZMod (p ^ (n + 1))) * M.E₂ o', M.E₂ o')
    rw [h1, h2]
  have h_map_degree : ∀ o, (((M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o).val : ℕ) : ZMod (p ^ n)) =
      convolution_arg_2 o + ((v + p : ℤ) : ZMod (p ^ n)) * convolution_arg o := by
    intro o
    rw [zmod_mul_add_val_compat, M.lift_congruence, M.val_eq_mod]
    push_cast
    ring
  obtain ⟨-, -, imag_lower_bound, haS⟩ := for_shifted_and_truncated h
  have rho_pos_3 : 0 ≤ ϱ := by
    have := h.product_bound_approximation_growth_bounds 0 0
    have := (om 0 0).coe_nonneg
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let a₀ : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then truncated_a_prime t lam e om n i μ - 1 else 0
  have ha₀ : decreasing_truncated_sequence_prop n a₀ := by
    refine ⟨fun m => ?_, ?_, fun m μ => ?_, fun m hm => ?_⟩
    · by_cases hm : m < n
      · simp only [a₀, hm, ↓reduceIte]
        exact (haS.1 m).sub measurable_const
      · simp only [a₀, hm, ↓reduceIte]
        exact measurable_const
    · obtain ⟨B, hB⟩ := haS.2.1
      refine ⟨B, fun m μ => ?_⟩
      simp only [a₀]
      split_ifs
      · exact tsub_le_self.trans (hB m μ)
      · exact bot_le
    · simp only [a₀]
      split_ifs with h1 h2
      · exact tsub_le_tsub_right (haS.2.2.1 m μ) 1
      · exact absurd (by omega : m < n) h2
      · exact bot_le
      · exact le_rfl
    · funext μ
      simp [a₀, show ¬ m < n by omega]
  have jacobian_eq : ∀ i, ∀ μ ∈ support_interval p, truncated_a_prime t lam e om n i μ = (a₀ + Cone.truncate_at_j (n + 1) (1 : ℝ → ℝ≥0)) i μ := by
    intro i μ hμ
    rw [hW.1 p] at hμ
    have hμ0 : 0 < μ := by linarith [hμ.1]
    have hy := holds_sequence_construction_and_weighted_identities h hμ0
    have hca := pS_and_helpers_equal_reference_quantities h hμ0 i
    simp only [Pi.add_apply, Cone.truncate_at_j, a₀]
    obtain hi | hi | hi := lt_trichotomy i n
    · simp only [hi, show i < n + 1 by omega, ↓reduceIte, Pi.one_apply]
      have independent_on_Z : (1 : ℝ≥0) ≤ truncated_a_prime t lam e om n i μ := by
        rw [← NNReal.coe_le_coe, NNReal.coe_one, hca.2.2.2 hi.le]
        have h0 : (0 : ℝ) ≤ cast_om_to_real om μ i := (om i μ).coe_nonneg
        have hq := (langlands_T_sequence_bounds.q_p_chain_of_inequalities hy i).1
        unfold langlands_T_sequence_bounds.a'
        linarith
      rw [tsub_add_cancel_of_le independent_on_Z]
    · subst hi
      simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, zero_add, Pi.one_apply]
      apply NNReal.eq
      rw [hca.2.2.2 le_rfl, NNReal.coe_one]
      have hz : cast_om_to_real om μ i = 0 := by simp [cast_om_to_real, h.iterative_join.2.2.2 i hi₀]
      have hq : langlands_T_sequence_bounds.q e (property_z_monotone_in_R t μ) (real_to_complex lam μ) (cast_om_to_real om μ) i i = 0 := by
        unfold langlands_T_sequence_bounds.q langlands_T_sequence_bounds.entropy_bound_function
        rw [Finset.Ioo_self, Finset.sum_empty, (langlands_T_sequence_bounds.T_antitone_and_eventually_zero hy).2 i (by omega)]
        split_ifs <;> simp [hy.pos_lattice_elem.le]
      unfold langlands_T_sequence_bounds.a'
      rw [hq, hz]
      norm_num
    · simp [show ¬ i < n by omega, show ¬ i < n + 1 by omega, haS.2.2.2 i (by omega)]
  have hb₀ : ∀ i μ, (a₀ i μ : ℝ) ≤ ϱ := by
    intro i μ
    simp only [a₀]
    split_ifs with hi
    · by_cases hμ : 0 < μ
      · have hy := holds_sequence_construction_and_weighted_identities h hμ
        have hca := pS_and_helpers_equal_reference_quantities h hμ i
        have hq := langlands_T_sequence_bounds.q_p_chain_of_inequalities hy i
        rw [NNReal.coe_sub_def, hca.2.2.2 hi.le, NNReal.coe_one]
        refine max_le ?_ rho_pos_3
        unfold langlands_T_sequence_bounds.a'
        have := h.product_bound_approximation_growth_bounds i μ
        have : cast_om_to_real om μ i = (om i μ : ℝ) := rfl
        linarith
      · simp [sequence_construction_and_weighted_identities.truncated_a_prime, sequence_construction_and_weighted_identities.approx_star, hμ, rho_pos_3]
    · simpa using rho_pos_3
  have hbc : ∀ i μ, (recurrence_seq t lam e om n i μ : ℝ) ≤ ϱ := by
    intro i μ
    by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · have hy := holds_sequence_construction_and_weighted_identities h hμ
        have hca := pS_and_helpers_equal_reference_quantities h hμ i
        have hq := langlands_T_sequence_bounds.q_p_chain_of_inequalities hy i
        rw [(hca.2.2.1 hi).2.2.2.2]
        unfold langlands_T_sequence_bounds.c'
        have := h.product_bound_approximation_growth_bounds i μ
        have : cast_om_to_real om μ i = (om i μ : ℝ) := rfl
        linarith
      · simp [sequence_construction_and_weighted_identities.recurrence_seq, sequence_construction_and_weighted_identities.approx_star, hμ, rho_pos_3]
    · rw [imag_lower_bound.2.2.2 i (not_lt.1 hi)]
      simpa using rho_pos_3
  refine ⟨((hA.box (dense_approximation_bound_zmod_shear_convolutions M.h_measurable_16 M.Z_satisfies_relation)).mono (by linarith)),
    ((hA'.box (dense_approximation_bound_zmod_shear_convolutions M.coord_proj_measurable M.conjugation_integrality_conclusion)).mono (by linarith)), ?_, ?_⟩
  · have heq := convolution_level_shift S hW (A := M.E₁) (B := M.E₂) (normalized_valuation_ratio_diophantine_approximation_and_valuation := M.R)
      (commutes_with_ad := fun o => convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) (F₂ := convolution_arg) ha₀ imag_lower_bound jacobian_eq M.lift_congruence M.val_eq_mod hU hIR
    unfold x_implies_M
    rw [heq]
    exact ((hH a₀ (recurrence_seq t lam e om n) ha₀ imag_lower_bound hb₀ hbc v).box (dense_approximation_bound_zmod_shear_convolutions M.h_measurable_16 M.Z_satisfies_relation)).mono (by linarith)
  · have heq := convolution_level_shift S hW (A := fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) (B := M.E₂)
      (normalized_valuation_ratio_diophantine_approximation_and_valuation := M.R') (commutes_with_ad := fun o => convolution_arg_2 o + ((v + p : ℤ) : ZMod (p ^ n)) * convolution_arg o) (F₂ := convolution_arg) ha₀ imag_lower_bound jacobian_eq
      h_map_degree M.val_eq_mod hU' h_shifted_pair_indep
    unfold lifted_filter_second
    rw [heq]
    exact ((hH a₀ (recurrence_seq t lam e om n) ha₀ imag_lower_bound hb₀ hbc (v + p)).box (dense_approximation_bound_zmod_shear_convolutions M.coord_proj_measurable M.conjugation_integrality_conclusion)).mono
      (by linarith)

end lifting_data_additive_combinatorics_sieve

private theorem auxiliary_bound_product_additive_combinatorics_sieve (H N' : ℕ) (v : ℤ) : measurable_wrt (combined_modular_function_with_weight H N' v) (coordinate_projection_probabilistic_independence_bounds (three_element_test_set H N')) := by
  intro ω ω' h
  have h₀ : ω (trace_JAJA H 0) = ω' (trace_JAJA H 0) := by
    simpa [coordinate_projection_probabilistic_independence_bounds] using congrFun h ⟨trace_JAJA H 0, by simp [three_element_test_set]⟩
  have h₁ : ω (trace_JAJA N' 1) = ω' (trace_JAJA N' 1) := by
    simpa [coordinate_projection_probabilistic_independence_bounds] using congrFun h ⟨trace_JAJA N' 1, by simp [three_element_test_set]⟩
  have h₂ : ω (trace_JAJA N' 2) = ω' (trace_JAJA N' 2) := by
    simpa [coordinate_projection_probabilistic_independence_bounds] using congrFun h ⟨trace_JAJA N' 2, by simp [three_element_test_set]⟩
  simp only [combined_modular_function_with_weight, weighted_index_function_def, difference_index_function_def, inv_apply_2, submodule_finite_support_basis, h₀, h₁, h₂]

theorem lifting_data_structure_additive_combinatorics_sieve.main_existence_theorem_additive_combinatorics_sieve_4 {n H N' H' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (boolean_component_weight : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (h_apply_11 : H' ≤ H) (hQ : p ^ (n + 1) ≤ H * N')
    {convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)} (h_box_reduction : proper_analytic_action_data (pair_height_add convolution_arg_2 convolution_arg)) {τ : ℝ} (h_tau0_nonneg : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (L : lifting_data_structure_additive_combinatorics_sieve p n H N' v convolution_arg_2 convolution_arg τ) (W : alg_closure_zmod_p_probabilistic_independence_bounds p) :
    Nonempty (lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg (three_element_test_set H N') (combined_modular_function_with_weight H N' v) (combined_modular_function_with_weight H N' (v + p))
      (2 * sqrt_three_tau_power_plus_tau_h τ (2 * Real.log (H * N') + 2))) := by
  obtain ⟨h₁, h₂, h₃⟩ := L.dist_W_triangle_bound hH hN hHp boolean_component_weight hv' h_apply_11 hQ h_box_reduction h_tau0_nonneg hτ₁ W
  exact ⟨{
    ρ := Fin (carry_count_bound_additive_combinatorics_sieve p n H N')
    E₁ := L.E₁
    E₂ := L.E₂
    R := L.R
    R' := L.R'
    equiv_extension_preserves_injectivity := L.equiv_extension_preserves_injectivity
    lift_congruence := L.lift_congruence
    val_eq_mod := L.val_eq_mod
    h_measurable_16 := auxiliary_bound_product_additive_combinatorics_sieve H N' v
    coord_proj_measurable := auxiliary_bound_product_additive_combinatorics_sieve H N' (v + p)
    Z_satisfies_relation := h₁
    conjugation_integrality_conclusion := h₂
    dist_bound_3 := h₃ }⟩

end additive_combinatorics_sieve
