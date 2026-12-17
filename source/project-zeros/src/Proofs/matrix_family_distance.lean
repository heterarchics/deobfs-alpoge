module

public import Proofs.zeta_approximation_sieve
public import Proofs.rational_approximation_bound
import Proofs.projective_distance_sieve
import Proofs.zeta_frobenius_convergence
import Proofs.rank_filtration_monotone
import Proofs.step_infimum_distance_metric
import Proofs.step_projection_volume
import Proofs.coprime_matrix_submodule
import Proofs.entropy_step_convolution
import Proofs.lift_construction_height_bound
import Proofs.projection_norm_lipschitz
import Proofs.ball_truncation_lattice
import Proofs.admissible_density_projection
import Proofs.projection_orth_decomp
import Proofs.riemann_sum_norm_bounds
import Proofs.sup_convolution_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.matrix_family_distance

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

open Classical in
theorem matrix_family_construction_properties {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} (hA : d.good_curve_structure 2000) (ω : prime_weight_structure) {S δ : ℝ}
    (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1)
    {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, matrix_max_abs_entry (parameterized_level_map v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, parameterized_level_map v 0 0 * p.1 + parameterized_level_map v 0 1 * p.2 ≠ 0)
    (term_odirzr : 1 ≤ Hn) (nonvanishing_log_representation : Real.log Hn ≤ S) {zeta_eval_triple : Fin k → A.M.F} {R : ℕ}
    (hint : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (zeta_eval_triple v) R) (hfin : ∀ v, A.finite_step_range_condition (zeta_eval_triple v)) (hρ : (k : ℝ) * R ≤ S)
    (hB : ∑ v, d.D (zeta_eval_triple v) ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    A.finite_step_range_condition ((build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap zeta_eval_triple R hint).support_pair (int_pair_to_rat_pair p)) ∧
      step_function_threshold_probabilistic_independence_bounds ((build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap zeta_eval_triple R hint).support_pair (int_pair_to_rat_pair p)) ((k : ℝ) * R) ∧
      ((build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap zeta_eval_triple R hint).support_pair (int_pair_to_rat_pair p)).step_mean = ∑ v, (zeta_eval_triple v).step_mean ∧
      d.D ((build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap zeta_eval_triple R hint).support_pair (int_pair_to_rat_pair p)) ≤ ∑ v, d.D (zeta_eval_triple v) + ((k : ℝ) * R) ^ 2 * ht p +
        2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R) ∧
      ω.weight_exception_sum_bound δ fun P => ∀ nd : Fin k → OnePoint (algebraic_closure_zmod P), Function.Injective nd →
        (∀ v, matrix_linear_form_apply (parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)) = 0) → ∀ s : OnePoint (algebraic_closure_zmod P), s ∉ Set.range nd →
        (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).1 * (p.2 : algebraic_closure_zmod P) = (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).2 * (p.1 : algebraic_closure_zmod P) → ∀ z : OnePoint (algebraic_closure_zmod P) → (A.res P).M.F,
          dist (A.field_map P ((build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap zeta_eval_triple R hint).support_pair (int_pair_to_rat_pair p)).is_rat_of)
              (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (A.field_map P (zeta_eval_triple v)) (z (nd v)) + δ + |∑ v, (z (nd v)).step_mean| := by
  classical
  obtain ⟨u₀, u₁, huv⟩ := id hp
  have hp_w : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    by_contra hc
    push_neg at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k := build_sl2_family parameterized_level_map det_bound_divisibility hap zeta_eval_triple R hint hfin Hn hH with hE
  have hFE : (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap zeta_eval_triple R hint).support_pair (int_pair_to_rat_pair p) = E.support_pair (int_pair_to_rat_pair p) := rfl
  rw [hFE]
  have twisted_steps_in_complement : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p) := coprime_pair_in_kernel det_bound_divisibility hap hp hoff zeta_eval_triple R hint
  set F := E.support_pair (int_pair_to_rat_pair p) with hF
  have h_matrix_eq : (E.total_rank_sum : ℝ) = k * R := degree_eq_kR parameterized_level_map det_bound_divisibility hap zeta_eval_triple R hint
  have h_pos_12 : (0 : ℝ) < Hn := by exact_mod_cast term_odirzr
  have h_one_le_hn : (1 : ℝ) ≤ Hn := by exact_mod_cast term_odirzr
  have h_rank_sum_ne_zero : (0 : ℝ) ≤ E.total_rank_sum := Nat.cast_nonneg _
  have h_rank_sum : (E.total_rank_sum : ℝ) ≤ S := by rw [h_matrix_eq]; exact hρ
  have h_intro_var2 : ∑ v, d.D (E.z v) ≤ S := hB
  refine ⟨matroid_structure_entropy_decomposition_determinant_3.field_element_property E.tomatrix_step_function_data_structure hfin (int_pair_to_rat_pair p), ?_, euclidean_step_telescoping_bounds.equals_sum E twisted_steps_in_complement, ?_, ?_⟩
  · have h := Lift.integrality_transfer (euclidean_step_telescoping_bounds.bound_at_infinity E twisted_steps_in_complement)
    rw [h_matrix_eq] at h
    exact h
  · refine (hA.elliptic_height E p hp twisted_steps_in_complement).trans (le_of_eq ?_)
    have e2 : (E.H : ℝ) = Hn := rfl
    have eval_rename_sum_inr_eq_aeval_map : (∑ v, d.D (E.z v)) = ∑ v, d.D (zeta_eval_triple v) := rfl
    rw [h_matrix_eq, e2, eval_rename_sum_inr_eq_aeval_map]
    ring_nf
  obtain ⟨energy_minus_max_def, h_approx_sieve, good_reduction_bound, approximation_last_component⟩ := hA.goodReduction E
  have hS0 : 0 < S := by linarith
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.total_rank_sum * (∑ v, d.D (E.z v) + 2000 * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum)) with hX
  have h_step_cond : X ≤ 2 * S * (S + 6000 * S ^ 3) := by
    have log_e_eq_bx : Real.log (2 * E.H * E.total_rank_sum) ≤ 3 * S := by
      rcases eq_or_lt_of_le h_rank_sum_ne_zero with h0 | h0
      · rw [← h0]; simp; linarith
      · have h2 : Real.log (2 * E.H * E.total_rank_sum) = Real.log 2 + Real.log E.H + Real.log E.total_rank_sum := by
          have h_alg_indep_apply : (0 : ℝ) < E.H := h_pos_12
          rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) h_alg_indep_apply.ne']
        have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have h4 : Real.log E.total_rank_sum ≤ E.total_rank_sum - 1 := Real.log_le_sub_one_of_pos h0
        have h5 : Real.log (E.H : ℝ) ≤ S := nonvanishing_log_representation
        linarith
    have h_log_nonneg_59 : 0 ≤ Real.log (2 * E.H * E.total_rank_sum) := by
      rcases eq_or_lt_of_le h_rank_sum_ne_zero with h0 | h0
      · rw [← h0]; simp
      · apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ E.total_rank_sum := by
          have : 0 < E.total_rank_sum := by exact_mod_cast h0
          exact_mod_cast this
        have h2 : (1 : ℝ) ≤ E.H := h_one_le_hn
        nlinarith
    have opaque_X_property_from_group_data : ∑ v, d.D (E.z v) + 2000 * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum) ≤ S + 6000 * S ^ 3 := by
      have h1 : (E.total_rank_sum : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ h_rank_sum_ne_zero h_rank_sum 2
      have h2 : (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * E.H * E.total_rank_sum) ≤ S ^ 2 * (3 * S) :=
        mul_le_mul h1 log_e_eq_bx h_log_nonneg_59 (sq_nonneg _)
      have h3 : S ^ 2 * (3 * S) = 3 * S ^ 3 := by ring
      linarith only [h_intro_var2, h2, h3]
    calc X = 2 * E.total_rank_sum * (∑ v, d.D (E.z v) + 2000 * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum)) := rfl
      _ ≤ 2 * E.total_rank_sum * (S + 6000 * S ^ 3) := mul_le_mul_of_nonneg_left opaque_X_property_from_group_data (by positivity)
      _ ≤ 2 * S * (S + 6000 * S ^ 3) := by gcongr
  let f : Nat.Primes → ℝ := fun P => 16 * E.total_rank_sum * energy_minus_max_def P / δ ^ 2
  have rational_in_zmultiples_implies_zero : ∀ P, 0 ≤ f P := fun P => by have := h_approx_sieve P; positivity
  have h_f_property_2 : ∑ P ∈ ω.S, f P * Real.log P ≤ 16 * E.total_rank_sum * X / δ ^ 2 := by
    calc ∑ P ∈ ω.S, f P * Real.log P = 16 * E.total_rank_sum / δ ^ 2 * ∑ P ∈ ω.S, energy_minus_max_def P * Real.log P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f]
          ring
      _ ≤ 16 * E.total_rank_sum / δ ^ 2 * X := mul_le_mul_of_nonneg_left (good_reduction_bound ω.S) (by positivity)
      _ = 16 * E.total_rank_sum * X / δ ^ 2 := by ring
  refine prime_weight_structure.weight_exception_sum_bound.mono ω (prime_weight_structure.from_weighted_log_bound ω f rational_in_zmultiples_implies_zero (K := 1) one_pos h_f_property_2)
    (sieve_parameter_inequality hS hδ h_rank_sum_ne_zero h_rank_sum h_step_cond hΛ) ?_
  intro P _ hfP nd hinj hnd s hs group_action_jet_smoothness z
  have h_exists_6 : 4 * (E.total_rank_sum : ℝ) * energy_minus_max_def P < (δ / 2) ^ 2 := by
    have h1 : 16 * (E.total_rank_sum : ℝ) * energy_minus_max_def P < δ ^ 2 := by
      have := hfP
      simp only [f] at this
      rwa [div_lt_one (by positivity)] at this
    have h2 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [h2]
    linarith only [h1]
  have height_bound_bilinear : ∀ v, ((parameterized_level_map v 0 0 : ℤ) : algebraic_closure_zmod P) ≠ 0 ∨ ((parameterized_level_map v 0 1 : ℤ) : algebraic_closure_zmod P) ≠ 0 := by
    intro v
    by_contra hc
    push_neg at hc
    have h1 := congrArg (fun x : ℤ => (x : algebraic_closure_zmod P)) ((Matrix.det_fin_two (parameterized_level_map v)).symm.trans (det_bound_divisibility v))
    simp [hc.1, hc.2] at h1
  obtain ⟨c, hc0, hcs⟩ := one_point_proportional_to_vector (hp_w (algebraic_closure_zmod P)) group_action_jet_smoothness
  have h_degree_shift_nonzero : ∀ v, matrix_linear_form_apply (parameterized_level_map v) ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)) ≠ 0 := by
    intro v h0
    apply hs
    refine ⟨v, one_point_linear_form_injective (height_bound_bilinear v) (hnd v) ?_⟩
    rw [hcs]
    simp only [matrix_linear_form_apply, Prod.smul_mk, smul_eq_mul] at h0 ⊢
    linear_combination c * h0
  have h_pairwise_coprime : Pairwise fun v v' => ¬ ((P : ℕ) : ℤ) ∣ parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 := by
    intro v v' hvw hdvd
    apply hvw
    apply hinj
    have hm : ((parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 : ℤ) : algebraic_closure_zmod P) = 0 :=
      (CharP.intCast_eq_zero_iff (algebraic_closure_zmod P) P _).2 hdvd
    push_cast at hm
    apply one_point_linear_form_injective (height_bound_bilinear v) (hnd v)
    have hw := hnd v'
    simp only [matrix_linear_form_apply] at hw
    rcases height_bound_bilinear v' with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination ((parameterized_level_map v 0 0 : ℤ) : algebraic_closure_zmod P) * hw - (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v')).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v')).1 * hm + ((parameterized_level_map v 0 1 : ℤ) : algebraic_closure_zmod P) * hw
  obtain ⟨E', h_k_exists_2⟩ := E.exists_reduction_mod_prime_submodule_elimination_and_entropy_3 P h_pairwise_coprime
  have twisted_all_steps_2 : E'.twisted_all_steps_in_complement ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases hp_w (algebraic_closure_zmod P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have hg' : ∀ v, E'.g v = matrix_map_int_to_ring (algebraic_closure_zmod P) (parameterized_level_map v) := h_k_exists_2.1
      have := h_degree_shift_nonzero v
      simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, hg' v, matrix_map_int_to_ring, matrix_linear_form_apply] using this
  have dist_lt_half_delta : dist (A.field_map P F) (E'.support_pair ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P))) < δ / 2 := by
    have h := (approximation_last_component P E' h_k_exists_2).2 p twisted_all_steps_2
    have h0 := dist_nonneg (x := A.field_map P F) (y := E'.support_pair ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)))
    nlinarith only [h, h0, h_exists_6, h_delta_nonneg_3]
  let z' : OnePoint (algebraic_closure_zmod P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.field_map P (zeta_eval_triple h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.field_map P (zeta_eval_triple v) := by
    intro v
    have h : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [z', dif_pos h]
    rw [hinj h.choose_spec]
  have h_apply_3 : limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z' s = E'.support_pair ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)) := by
    have hg' : ∀ v, E'.g v = matrix_map_int_to_ring (algebraic_closure_zmod P) (parameterized_level_map v) := h_k_exists_2.1
    rw [zeta_equals_divisor_eval_general (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, distance_invariant_under_scaling E' _ hc0, distance_eq_canonical_on_valid E' twisted_all_steps_2]
    · have := hnd v
      simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, hg' v, matrix_map_int_to_ring, matrix_linear_form_apply] using this
    · rw [h_k_exists_2.2.1 v, hz' v]
      rfl
  have sub_unit_val_eq_one : top_val ((A.res P).M.Sub Unit) = 1 := field_lifting_and_implicit_function.sub_unit_trivial (A.res P)
  have hGH : dist (A.field_map P F) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, dist (A.field_map P (zeta_eval_triple v)) (z (nd v)) := by
    calc dist (A.field_map P F) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (A.field_map P F) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z' s) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [h_apply_3]; exact dist_lt_half_delta.le
          · exact sum_dist_le_sum_dist (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (A.field_map P (zeta_eval_triple v)) (z (nd v)) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          simp only [hz']
  have h_step_mean_sum : (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s).step_mean = ∑ v, (z (nd v)).step_mean := by
    rw [sum_component (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z) (s := s),
      Finset.sum_image (fun a _ b _ h => hinj h)]
  have h_val_ideal : dist (A.field_map P F).is_rat_of (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ≤
      dist (A.field_map P F) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) +
        |(limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s).step_mean| := by
    set G := A.field_map P F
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
  calc dist (A.field_map P F.is_rat_of) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s)
      = dist (A.field_map P F).is_rat_of (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) := by rw [Lift.lift_proj_commutes]
    _ ≤ dist (A.field_map P F) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) +
        |(limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s).step_mean| := h_val_ideal
    _ ≤ δ / 2 + ∑ v, dist (A.field_map P (zeta_eval_triple v)) (z (nd v)) + |∑ v, (z (nd v)).step_mean| := by
        rw [h_step_mean_sum] at *
        linarith
    _ ≤ ∑ v, dist (A.field_map P (zeta_eval_triple v)) (z (nd v)) + δ + |∑ v, (z (nd v)).step_mean| := by linarith

theorem scaling_distance_bound {x q : w.A.M.F} {A : ℕ} (hq : step_function_threshold_probabilistic_independence_bounds q (A : ℝ)) {e : ℝ}
    (h : dist x q ≤ e) : dist (matrix_step_filtration_foundations.trunc_id_of_bounded A x) q ≤ e + 1 := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have h1 : dist (x.is_rat_trunc (A : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded A x) ≤ 1 := by
    have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos (x.is_rat_trunc (A : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hq' : step_function_threshold_probabilistic_independence_bounds q ((A : ℝ≥0) : ℝ) := by simpa using hq
  have hc : q.is_rat_trunc (A : ℝ≥0) = q := step_function_threshold_probabilistic_independence_bounds.norm_bound_idempotent hq'
  have h2 : dist (x.is_rat_trunc (A : ℝ≥0)) q ≤ dist x q := by
    calc dist (x.is_rat_trunc (A : ℝ≥0)) q = dist (x.is_rat_trunc (A : ℝ≥0)) (q.is_rat_trunc (A : ℝ≥0)) := by rw [hc]
      _ ≤ dist x q := by simpa using (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (A : ℝ≥0)).dist_le_mul x q
  calc dist (matrix_step_filtration_foundations.trunc_id_of_bounded A x) q ≤ dist (matrix_step_filtration_foundations.trunc_id_of_bounded A x) (x.is_rat_trunc (A : ℝ≥0)) + dist (x.is_rat_trunc (A : ℝ≥0)) q :=
        dist_triangle _ _ _
    _ ≤ e + 1 := by rw [dist_comm (matrix_step_filtration_foundations.trunc_id_of_bounded A x)]; linarith

end spectral_character_approximation.matrix_family_distance
