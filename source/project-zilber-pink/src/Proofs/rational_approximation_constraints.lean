module
public import Proofs.galois_field_data_construction
public import Proofs.logarithmic_polynomial_bounds
public import Proofs.weighted_prime_exception
public import Proofs.projective_distance_sieve
public import Proofs.diophantine_approx_matrices
public import Proofs.reduction_map_commutes
public import Proofs.zeta_frobenius_convergence
public import Proofs.step_projection_volume
public import Proofs.entropy_step_convolution
public import Proofs.projection_orth_decomp
public import Proofs.projection_norm_lipschitz

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.log_polynomial_ratio_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem rat_approximation_with_projective_constraints (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.monotone_predicate_le ω)
    (hc : w.supported_by_K_only ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ}
    (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (differentiability_of_matrix_determinant : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v i j, NumberField.house ((parameterized_level_map v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, parameterized_level_map v 0 0 * (p.1 : 𝓞 L) + parameterized_level_map v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (term_cwfroh : 1 ≤ Hn) (nonvanishing_log_representation : Real.log Hn ≤ S) (h_approx_bound_22 : ht p ≤ Real.log Hn) {y : Fin k → w.W.M.F} {R : ℝ}
    {B : Fin k → ℝ} (hy : ∀ v, w.IsRat (y v) R (B v)) (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S)
    (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.supported_by_K_only * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3)))) ∧
      ω.weight_exception_sum_bound δ fun P => ∀ hP : P ∈ w.multiplicative_submultiplicative, ∀ nd : Fin k → OnePoint (algebraic_closure_zmod P), Function.Injective nd →
        (∀ v, w.ι P hP (parameterized_level_map v 0 0) * (matrix_step_filtration_foundations.scaled_y0 (nd v)).1 + w.ι P hP (parameterized_level_map v 0 1) * (matrix_step_filtration_foundations.scaled_y0 (nd v)).2 = 0) → ∀ s : OnePoint (algebraic_closure_zmod P), s ∉ Set.range nd →
        (matrix_step_filtration_foundations.scaled_y0 s).1 * (p.2 : algebraic_closure_zmod P) = (matrix_step_filtration_foundations.scaled_y0 s).2 * (p.1 : algebraic_closure_zmod P) → ∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F,
          dist (w.truncated_composition_in_kernel P x) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.truncated_composition_in_kernel P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).step_mean| := by
  classical
  have top_val_eq : lift_sum_formula (w.W.M.Sub Unit) = 1 := matrix_reduction_relation.sub_unit_trivial w.W
  have spec_map_comp_eq : (0 : ℝ) ≤ w.supported_by_K_only := by linarith [w.entropy_admissible.hundred]
  have hp_w : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    obtain ⟨u₀, u₁, huv⟩ := id hp
    by_contra hc
    push_neg at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set R' : ℕ := ⌈R⌉₊ + 2 with hR'
  have h_intro_var_66 : (k : ℝ) * R' ≤ k * (R + 3) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    · have r_nonneg : 0 ≤ R := (hy ⟨0, hk⟩).range.power_six_bound top_val_eq
      have h1 : (R' : ℝ) ≤ R + 3 := by
        have := Nat.ceil_lt_add_one r_nonneg
        rw [hR']; push_cast; linarith
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
  have h_approx_bound_21 : ∀ v, ∃ u : w.W.M.F, w.finite_step_range_condition u ∧ step_function_periodic_bounded u 1 (R' : ℝ) ∧ w.conductor_sum u ≤ B v ∧ dist u (y v) ≤ 2 ∧
      |u.step_mean| ≤ 2 := by
    intro v
    obtain ⟨u, h1, h2, h3, h4, h5⟩ := Ext.IsRat.quantize_step (hy v) (δ := 1) (R' := (R' : ℝ)) one_pos
      (by rw [hR']; push_cast; have := Nat.le_ceil R; linarith)
    exact ⟨u, h1, h2, h3, by linarith, by linarith⟩
  choose index_map_apply index_map_property h_index_map_prop h_witness_67 h_index_bound index_map_exists using h_approx_bound_21
  have step_filtration_prop : ∀ {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (u : M.F), step_function_periodic_bounded u 1 (R' : ℝ) → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations u R' := by
    intro K _ M u hu
    obtain ⟨hs, hr⟩ := hu
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 ((R' : ℝ) + 1) (by linarith)
  have hint : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (index_map_apply v) R' := fun v => step_filtration_prop _ (h_index_map_prop v)
  have h_matrix_prop_3 : ∀ v, (toF (𝔽 := L) (parameterized_level_map v)).det = 1 := by
    intro v
    have h1 := (algebraMap (𝓞 L) L).map_det (parameterized_level_map v)
    rw [RingHom.mapMatrix_apply, differentiability_of_matrix_determinant v, map_one] at h1
    simpa [toF] using h1.symm
  obtain ⟨E, he_apply, h_matrix_family, morphism_point, h_taylor_eq, h_eval_factorization⟩ : ∃ E : w.matrix_family_structure k, (∀ v, E.z v = index_map_apply v) ∧ E.parameterized_level_map = parameterized_level_map ∧
      E.H = Hn ∧ (∀ v, E.R v = R') ∧ ∀ v, E.g v = toF (𝔽 := L) (parameterized_level_map v) :=
    ⟨{ g := fun v => toF (𝔽 := L) (parameterized_level_map v)
       det := fun v => by rw [h_matrix_prop_3 v]; exact one_ne_zero
       reduced_matrix_construction := fun v v' hvw h => hap hvw (by
         have h2 : (((parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 : 𝓞 L)) : L) = 0 := by
           simp only [toF, Matrix.map_apply] at h
           push_cast
           rw [h]; ring
         exact_mod_cast h2)
       z := index_map_apply
       R := fun _ => R'
       int := hint
       parameterized_level_map := parameterized_level_map
       cast := fun _ => rfl
       one := differentiability_of_matrix_determinant
       fin := index_map_property
       H := Hn
       one_le := term_cwfroh
       bound := hH }, fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  set q : L × L := ((p.1 : L), (p.2 : L)) with hq
  have zero_character_bounded_denominator : q ≠ 0 := by
    intro h0
    simp only [hq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
    rcases hp_w L with h | h
    · exact h h0.1
    · exact h h0.2
  have h_involution_preserves : E.bounded_prime_predicate q := by
    refine ⟨zero_character_bounded_denominator, fun v => ?_⟩
    intro h0
    apply hoff v
    have h2 : ((parameterized_level_map v 0 0 * (p.1 : 𝓞 L) + parameterized_level_map v 0 1 * (p.2 : 𝓞 L) : 𝓞 L) : L) = 0 := by
      push_cast
      simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, h_eval_factorization, toF, hq] using h0
    exact_mod_cast h2
  obtain ⟨h_fund_domain_finite, h_finite_dim_4⟩ := (w.entropy_admissible.holds_scheme_height_bounds E).2 p hp h_involution_preserves
  set F := E.box_sum_over_finite_set q with hF
  have h_support_eq_2 : E.prime_power_vanishing.box_sum_over_finite_set q = F := distance_eq_canonical_on_valid E.tomatrix_step_function_data_structure h_involution_preserves
  have h_probabilistic_independence_bounds : step_function_threshold_probabilistic_independence_bounds F E.is_real_vector := by
    rw [← h_support_eq_2]; exact integrality_transfer (matrix_step_filtration_foundations.matrix_step_function_data_structure.bound_at_infinity E.tomatrix_step_function_data_structure zero_character_bounded_denominator)
  have step_mean_bound_2 : F.step_mean = ∑ v, (index_map_apply v).step_mean := by
    rw [← h_support_eq_2, matrix_step_filtration_foundations.matrix_step_function_data_structure.equals_sum E.tomatrix_step_function_data_structure zero_character_bounded_denominator]; simp only [he_apply]
  have h_matrix_eq : (E.is_real_vector : ℝ) = k * R' := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, h_taylor_eq]
  have step_mean_bound_3 : |F.step_mean| ≤ 2 * k := by
    rw [step_mean_bound_2]
    calc |∑ v, (index_map_apply v).step_mean| ≤ ∑ v, |(index_map_apply v).step_mean| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => index_map_exists v
      _ = 2 * k := by simp [mul_comm]
  have h_intro_var2 : ∑ v, w.conductor_sum (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => by rw [he_apply v]; exact h_witness_67 v
  have h_rank_sum_ne_zero : (0 : ℝ) ≤ E.is_real_vector := Nat.cast_nonneg _
  have h_rank_sum : (E.is_real_vector : ℝ) ≤ S := by rw [h_matrix_eq]; linarith
  have hw := Ext.IsRat.is_rat_of h_fund_domain_finite h_probabilistic_independence_bounds
  have h_one_le_hn : (1 : ℝ) ≤ Hn := by exact_mod_cast term_cwfroh
  have h_log_height_sum : w.conductor_sum F ≤
      ∑ v, B v + 4 * w.supported_by_K_only * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by
    rw [morphism_point] at h_finite_dim_4
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have h0 : (E.is_real_vector : ℝ) = 0 := by rw [h_matrix_eq]; simp
      rw [h0] at h_finite_dim_4
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add] at h_finite_dim_4 ⊢
      linarith
    · have r_nonneg : 0 ≤ R := (hy ⟨0, hk⟩).range.power_six_bound top_val_eq
      have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have rho_existence : (3 : ℝ) ≤ k * (R + 3) := by nlinarith only [from_membership, r_nonneg]
      have total_rank_sum_bound : (E.is_real_vector : ℝ) ≤ k * (R + 3) := by rw [h_matrix_eq]; exact h_intro_var_66
      have ht_nonneg : 0 ≤ ht p := by unfold ht; exact Real.log_natCast_nonneg _
      have hT := log_bound_quadratic spec_map_comp_eq h_rank_sum_ne_zero total_rank_sum_bound rho_existence h_one_le_hn ht_nonneg h_approx_bound_22
      linarith only [h_finite_dim_4, h_intro_var2, hT]
  refine ⟨F.is_rat_of, Ext.IsRat.mono hw (by rw [h_matrix_eq]; linarith) h_log_height_sum, ?_⟩
  obtain ⟨energy_minus_max_def, h_approx_sieve, good_reduction_bound, approximation_last_component⟩ := w.entropy_admissible.goodReduction E
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.is_real_vector * (∑ v, w.conductor_sum (E.z v) + w.supported_by_K_only * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector)) with hX
  set indicator_vec : ℝ := (Fintype.card w.D : ℝ) with iterated_deriv_eq
  have h_const_coeff_one : 0 < indicator_vec := by
    haveI := w.ω.index_nonempty
    rw [iterated_deriv_eq]; exact_mod_cast Fintype.card_pos
  have gen_diff_le_s : indicator_vec ≤ S := le_trans w.entropy_admissible.norm_le_total_norm hc
  have h_step_cond : indicator_vec * X ≤ 2 * S ^ 2 * (S + 3 * S ^ 4) := by
    have hr1 : (E.is_real_vector : ℝ) = 0 ∨ 1 ≤ (E.is_real_vector : ℝ) := by
      rcases Nat.eq_zero_or_pos E.is_real_vector with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    have one_le_h : (1 : ℝ) ≤ E.H := by rw [morphism_point]; exact h_one_le_hn
    have hlH : Real.log (E.H : ℝ) ≤ S := by rw [morphism_point]; exact nonvanishing_log_representation
    exact exp_decay_monotone_bound hS hc h_const_coeff_one.le gen_diff_le_s h_rank_sum_ne_zero hr1 h_rank_sum (h_intro_var2.trans hB) one_le_h hlH
  let f : transcendental_witness L → ℝ := fun r => 16 * E.is_real_vector * energy_minus_max_def r / δ ^ 2
  let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.multiplicative_submultiplicative then f (w.prime_index_pair P hP) else 0
  have hg0 : ∀ P, 0 ≤ g P := fun P => by
    simp only [g]
    split_ifs
    · have := h_approx_sieve (w.prime_index_pair P ‹_›); positivity
    · exact le_rfl
  have linear_dep_witness : ∑ P ∈ ω.S, g P * Real.log P ≤ 16 * E.is_real_vector * (indicator_vec * X) / δ ^ 2 := by
    let pa : ω.S → transcendental_witness L := fun P => w.prime_index_pair P.1 (hω (Finset.mem_coe.2 P.2))
    have hpa : Function.Injective pa := by
      intro a b hab
      have : (pa a).1.P = (pa b).1.P := by rw [hab]
      exact Subtype.ext this
    have key : ∀ P ∈ ω.S.attach, g P.1 * Real.log P.1 = indicator_vec * (f (pa P) * w.normalized_log_norm_field_ext_galois_submodule (pa P)) := by
      intro P _
      have hP : P.1 ∈ w.multiplicative_submultiplicative := hω (Finset.mem_coe.2 P.2)
      have hwt : w.normalized_log_norm_field_ext_galois_submodule (pa P) = Real.log (P.1 : ℕ) / indicator_vec := rfl
      have integer_primitive : g P.1 = f (pa P) := by simp only [g, dif_pos hP]; rfl
      rw [hwt, integer_primitive, mul_comm indicator_vec, mul_assoc, div_mul_cancel₀ _ h_const_coeff_one.ne']
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, indicator_vec * (f (pa P) * w.normalized_log_norm_field_ext_galois_submodule (pa P)) := Finset.sum_congr rfl key
      _ = indicator_vec * ∑ r ∈ ω.S.attach.image pa, f r * w.normalized_log_norm_field_ext_galois_submodule r := by
          rw [← Finset.mul_sum, Finset.sum_image (fun a _ b _ h => hpa h)]
      _ = indicator_vec * (16 * E.is_real_vector / δ ^ 2 * ∑ r ∈ ω.S.attach.image pa, energy_minus_max_def r * w.normalized_log_norm_field_ext_galois_submodule r) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [f]
          ring
      _ ≤ indicator_vec * (16 * E.is_real_vector / δ ^ 2 * X) := by
          gcongr
          exact good_reduction_bound _
      _ = 16 * E.is_real_vector * (indicator_vec * X) / δ ^ 2 := by ring
  refine prime_weight_structure.weight_exception_sum_bound.mono ω (prime_weight_structure.from_weighted_log_bound ω g hg0 (K := 1) one_pos linear_dep_witness)
    (ratio_bound_by_delta_log_polynomial_ratio_bounds hS hδ h_rank_sum_ne_zero h_rank_sum h_step_cond hΛ) ?_
  intro P _ integer_primitive hP nd hinj hnd s hs group_action_jet_smoothness z
  set pr := w.prime_index_pair P hP
  have hfP : 16 * (E.is_real_vector : ℝ) * energy_minus_max_def pr / δ ^ 2 < 1 := by
    have := integer_primitive
    simp only [g, dif_pos hP] at this
    exact this
  have h_exists_4 : 4 * (E.is_real_vector : ℝ) * energy_minus_max_def pr < (δ / 2) ^ 2 := by
    have h1 : 16 * (E.is_real_vector : ℝ) * energy_minus_max_def pr < δ ^ 2 := by
      rwa [div_lt_one (by positivity)] at hfP
    have h2 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [h2]
    linarith only [h1]
  have h_main_bound_2 : ∀ u : w.W.M.F, w.truncated_composition_in_kernel P u = w.field_map pr u := fun u => by
    unfold main_construction_data_additive_combinatorics_sieve.truncated_composition_in_kernel; rw [dif_pos hP]; rfl
  have height_bound_bilinear : ∀ v, w.ι P hP (parameterized_level_map v 0 0) ≠ 0 ∨ w.ι P hP (parameterized_level_map v 0 1) ≠ 0 := by
    intro v
    by_contra hc
    push_neg at hc
    have h1 := congrArg (w.ι P hP) ((Matrix.det_fin_two (parameterized_level_map v)).symm.trans (differentiability_of_matrix_determinant v))
    simp [hc.1, hc.2] at h1
  obtain ⟨c, hc0, hcs⟩ := one_point_proportional_to_vector (hp_w (algebraic_closure_zmod P)) group_action_jet_smoothness
  have h_degree_shift_nonzero : ∀ v, w.ι P hP (parameterized_level_map v 0 0) * (p.1 : algebraic_closure_zmod P) + w.ι P hP (parameterized_level_map v 0 1) * (p.2 : algebraic_closure_zmod P) ≠ 0 := by
    intro v h0
    apply hs
    refine ⟨v, one_point_linear_form_injective (height_bound_bilinear v) (hnd v) ?_⟩
    rw [hcs]
    simp only [Prod.smul_mk, smul_eq_mul]
    linear_combination c * h0
  have h_pairwise_coprime : Pairwise fun v v' => w.ι P hP (parameterized_level_map v 0 0) * w.ι P hP (parameterized_level_map v' 0 1) ≠
      w.ι P hP (parameterized_level_map v 0 1) * w.ι P hP (parameterized_level_map v' 0 0) := by
    intro v v' hvw hm
    apply hvw
    apply hinj
    apply one_point_linear_form_injective (height_bound_bilinear v) (hnd v)
    have hw := hnd v'
    rcases height_bound_bilinear v' with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination w.ι P hP (parameterized_level_map v 0 0) * hw - (matrix_step_filtration_foundations.scaled_y0 (nd v')).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (matrix_step_filtration_foundations.scaled_y0 (nd v')).1 * hm + w.ι P hP (parameterized_level_map v 0 1) * hw
  have bounded_height_matrix : ∀ v, ((parameterized_level_map v).map (w.ι P hP)).det = 1 := by
    intro v
    have h1 := (w.ι P hP).map_det (parameterized_level_map v)
    rw [RingHom.mapMatrix_apply, differentiability_of_matrix_determinant v, map_one] at h1
    exact h1.symm
  let E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (w.A.res P).M k :=
    { g := fun v => (parameterized_level_map v).map (w.ι P hP)
      det := fun v => by rw [bounded_height_matrix v]; exact one_ne_zero
      reduced_matrix_construction := h_pairwise_coprime
      z := fun v => w.field_map pr (index_map_apply v)
      R := fun _ => R'
      int := fun v => step_filtration_prop _ ((masking_structure.field_ext_map_preserves_and w.tomasking_structure pr).2 (h_index_map_prop v)) }
  have h_k_exists_3 : E.matrix_family_local_compat pr E' := by
    refine ⟨fun v => ?_, fun v => ?_, ?_⟩
    · show (parameterized_level_map v).map (w.ι P hP) = (E.parameterized_level_map v).map (w.ι P hP)
      rw [h_matrix_family]
    · show w.field_map pr (index_map_apply v) = w.field_map pr (E.z v)
      rw [he_apply v]
    · funext v
      exact (h_taylor_eq v).symm
  have twisted_all_steps_2 : E'.bounded_prime_predicate ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases hp_w (algebraic_closure_zmod P) with h | h
      · exact h h0.1
      · exact h h0.2
    · exact h_degree_shift_nonzero v
  have twisted_all_steps : E'.bounded_prime_predicate (pr.1.ι (p.1 : 𝓞 L), pr.1.ι (p.2 : 𝓞 L)) := by
    have e1 : pr.1.ι (p.1 : 𝓞 L) = (p.1 : algebraic_closure_zmod P) := map_intCast _ _
    have e2 : pr.1.ι (p.2 : 𝓞 L) = (p.2 : algebraic_closure_zmod P) := map_intCast _ _
    rw [e1, e2]; exact twisted_all_steps_2
  have dist_lt_half_delta : dist (w.field_map pr F) (E'.box_sum_over_finite_set ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P))) < δ / 2 := by
    have h := (approximation_last_component pr E' h_k_exists_3).2 ((p.1 : 𝓞 L), (p.2 : 𝓞 L)) twisted_all_steps
    have e1 : pr.1.ι (p.1 : 𝓞 L) = (p.1 : algebraic_closure_zmod P) := map_intCast _ _
    have e2 : pr.1.ι (p.2 : 𝓞 L) = (p.2 : algebraic_closure_zmod P) := map_intCast _ _
    have g_inverse_lipschitz : (((p.1 : 𝓞 L)) : L) = (p.1 : L) := by push_cast; rfl
    have eventually_property_c_at_top : (((p.2 : 𝓞 L)) : L) = (p.2 : L) := by push_cast; rfl
    have h' : dist (w.field_map pr F) (E'.box_sum_over_finite_set ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P))) ^ 2 ≤ 4 * E.is_real_vector * energy_minus_max_def pr := by
      rw [hF, hq, ← e1, ← e2, ← g_inverse_lipschitz, ← eventually_property_c_at_top]; exact h
    have h0 := dist_nonneg (x := w.field_map pr F) (y := E'.box_sum_over_finite_set ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)))
    nlinarith only [h', h0, h_exists_4, h_delta_nonneg_3]
  let z' : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then w.field_map pr (index_map_apply h.choose) else 0
  have hz' : ∀ v, z' (nd v) = w.truncated_composition_in_kernel P (index_map_apply v) := by
    intro v
    have h : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    show (if h : ∃ v', nd v' = nd v then w.field_map pr (index_map_apply h.choose) else 0) = _
    rw [dif_pos h, hinj h.choose_spec, h_main_bound_2]
  have h_apply_11 : limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z' s = E'.box_sum_over_finite_set ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)) := by
    rw [zeta_equals_divisor_eval_general (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, distance_invariant_under_scaling E' _ hc0, distance_eq_canonical_on_valid E' twisted_all_steps_2]
    · exact hnd v
    · exact ((hz' v).trans (h_main_bound_2 _)).symm
  have sub_unit_val_eq_one : lift_sum_formula ((w.A.res P).M.Sub Unit) = 1 := matrix_reduction_relation.sub_unit_trivial (w.A.res P)
  have hGH : dist (w.truncated_composition_in_kernel P F) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, (dist (w.truncated_composition_in_kernel P (y v)) (z (nd v)) + 2) := by
    calc dist (w.truncated_composition_in_kernel P F) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (w.truncated_composition_in_kernel P F) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z' s) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [h_apply_11, h_main_bound_2]; exact dist_lt_half_delta.le
          · exact sum_dist_le_sum_dist (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (w.truncated_composition_in_kernel P (index_map_apply v)) (z (nd v)) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          exact congrArg (δ / 2 + ·) (Finset.sum_congr rfl fun v _ => by rw [hz' v])
      _ ≤ δ / 2 + ∑ v, (dist (w.truncated_composition_in_kernel P (y v)) (z (nd v)) + 2) := by
          refine add_le_add_right (Finset.sum_le_sum fun (v : Fin k) _ => ?_) (δ / 2)
          have h1 : dist (w.truncated_composition_in_kernel P (index_map_apply v)) (w.truncated_composition_in_kernel P (y v)) ≤ 2 := by
            rw [h_main_bound_2, h_main_bound_2]; exact (masking_structure.map_is_lipschitz_one_lattice_configuration_box_element w.tomasking_structure pr _ _).trans (h_index_bound v)
          have h2 := dist_triangle (w.truncated_composition_in_kernel P (index_map_apply v)) (w.truncated_composition_in_kernel P (y v)) (z (nd v))
          linarith
  have h_step_mean_sum : (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s).step_mean = ∑ v, (z (nd v)).step_mean := by
    rw [sum_component (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z) (s := s),
      Finset.sum_image (fun a _ b _ h => hinj h)]
  have h_val_ideal : dist (w.truncated_composition_in_kernel P F).is_rat_of (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ≤
      dist (w.truncated_composition_in_kernel P F) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) +
        |(limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s).step_mean| := by
    set G := w.truncated_composition_in_kernel P F
    set H := limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s
    have h1 := step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps sub_unit_val_eq_one G.is_rat_of H
    rw [step_function_structure_entropy_decomposition_determinant.valuation_idempotent sub_unit_val_eq_one, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero sub_unit_val_eq_one] at h1
    have h2 := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist sub_unit_val_eq_one G H
    have h3 := dist_nonneg (x := G.is_rat_of) (y := H.is_rat_of)
    have h4 := dist_nonneg (x := G.is_rat_of) (y := H)
    have h5 := dist_nonneg (x := G) (y := H)
    have reduction_coordinate_height_dichotomy := abs_nonneg H.step_mean
    have h7 := sq_abs H.step_mean
    have hb2 : dist G.is_rat_of H.is_rat_of ^ 2 ≤ dist G H ^ 2 := by nlinarith only [h2, h3]
    have main_implication_one_holds_number_theoretic_transfer : dist G.is_rat_of H ^ 2 ≤ (dist G H + |H.step_mean|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, reduction_coordinate_height_dichotomy]
    nlinarith only [main_implication_one_holds_number_theoretic_transfer, h4, h5, reduction_coordinate_height_dichotomy]
  have h_submodule_transfer : w.truncated_composition_in_kernel P F.is_rat_of = (w.truncated_composition_in_kernel P F).is_rat_of := by
    rw [h_main_bound_2, h_main_bound_2]; exact reduction_data_field_valuation_galois.lift_proj_commutes (Z := w.res pr) (y := F)
  calc dist (w.truncated_composition_in_kernel P F.is_rat_of) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s)
      = dist (w.truncated_composition_in_kernel P F).is_rat_of (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) := by rw [h_submodule_transfer]
    _ ≤ dist (w.truncated_composition_in_kernel P F) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) +
        |(limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s).step_mean| := h_val_ideal
    _ ≤ δ / 2 + ∑ v, (dist (w.truncated_composition_in_kernel P (y v)) (z (nd v)) + 2) + |∑ v, (z (nd v)).step_mean| := by
        rw [h_step_mean_sum] at *
        linarith
    _ ≤ ∑ v, dist (w.truncated_composition_in_kernel P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).step_mean| := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.log_polynomial_ratio_bounds
