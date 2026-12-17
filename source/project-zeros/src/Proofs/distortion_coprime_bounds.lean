module

public import Proofs.sieve_equidistribution_estimate
public import Proofs.rational_approximation_bound
public import Proofs.sl2_approximation
public import Proofs.projective_distance_sieve
public import Proofs.matrix_null_vector_bounds
public import Proofs.zeta_frobenius_convergence
public import Proofs.step_projection_volume
public import Proofs.frobenius_twist_construction
public import Proofs.coprime_matrix_submodule
public import Proofs.lift_construction_height_bound
public import Proofs.projection_norm_lipschitz
public import Proofs.admissible_density_projection
public import Proofs.projection_orth_decomp
public import Proofs.riemann_sum_norm_bounds
public import Proofs.step_function_lattice_metric
public import Proofs.step_function_convolution_2
public import Proofs.joint_measure_shifts
public import Proofs.sup_convolution_approximation
public import Proofs.step_function_operations

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.truncation_scaling_distortion_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

set_option maxHeartbeats 800000 in
open Classical in
theorem matrix_distortion_bound {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} (hA : d.good_curve_structure 2000) (ω : prime_weight_structure) {δ ε : ℝ}
    (h_delta_nonneg_3 : 0 < δ) {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v w => parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0 ≠ 0) {Hn : ℕ} (term_odirzr : 1 ≤ Hn)
    (hH : ∀ v, matrix_max_abs_entry (parameterized_level_map v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, parameterized_level_map v 0 0 * p.1 + parameterized_level_map v 0 1 * p.2 ≠ 0) (y : Fin k → A.M.F) {R : ℕ}
    (hint : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) R) (hfin : ∀ v, A.finite_step_range_condition (y v)) {B : ℝ} (hB : ∑ v, d.D (y v) ≤ B)
    (h_log_cubed_eq_2 : 16 * ((k : ℝ) * R) * (2 * ((k : ℝ) * R) * (B + 2000 * ((k : ℝ) * R) ^ 2 *
      Real.log (2 * Hn * ((k : ℝ) * R)))) / δ ^ 2 / (1 * ω.Λ) ≤ ε) :
    ω.weight_exception_sum_bound ε fun P => ∀ nd : Fin k → OnePoint (algebraic_closure_zmod P), Function.Injective nd →
      (∀ v, matrix_linear_form_apply (parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)) = 0) → ∀ s : OnePoint (algebraic_closure_zmod P), s ∉ Set.range nd →
      (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).1 * (p.2 : algebraic_closure_zmod P) = (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).2 * (p.1 : algebraic_closure_zmod P) → ∀ z : OnePoint (algebraic_closure_zmod P) → (A.res P).M.F,
        dist (A.field_map P ((build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap y R hint).mk_step_function_data.support_pair ((p.1 : ℚ), (p.2 : ℚ))))
          (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ≤ δ / 2 + ∑ v, dist (A.field_map P (y v)) (z (nd v)) := by
  classical
  have hp_w : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    obtain ⟨u₀, u₁, huv⟩ := id hp
    by_contra hc
    push Not at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set E := build_sl2_family parameterized_level_map det_bound_divisibility hap y R hint hfin Hn hH with hE
  have hEF : (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap y R hint).mk_step_function_data.support_pair ((p.1 : ℚ), (p.2 : ℚ)) = E.support_pair (int_pair_to_rat_pair p) :=
    proportional_vectors_same_value _ (coprime_int_pair_nonzero_mod_p 0 zero_ne_one hp) (coprime_pair_in_kernel det_bound_divisibility hap hp hoff y R hint) (by simp only [int_pair_to_rat_pair]; ring)
  have h_matrix_eq : (E.total_rank_sum : ℝ) = k * R := degree_eq_kR parameterized_level_map det_bound_divisibility hap y R hint
  have he_apply : ∀ v, E.z v = y v := fun _ => rfl
  have h_matrix_family : E.parameterized_level_map = parameterized_level_map := rfl
  have morphism_point : E.H = Hn := rfl
  obtain ⟨energy_minus_max_def, h_approx_sieve, good_reduction_bound, approximation_last_component⟩ := hA.goodReduction E
  have h_rank_sum_ne_zero : (0 : ℝ) ≤ k * R := by positivity
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * Hn * ((k : ℝ) * R)) := by
    rcases eq_or_lt_of_le h_rank_sum_ne_zero with h0 | h0
    · rw [← h0]; simp
    · apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ k * R := by
        have h2 : 0 < k * R := by exact_mod_cast (show (0 : ℝ) < ((k * R : ℕ) : ℝ) by push_cast; exact h0)
        exact_mod_cast h2
      have h2 : (1 : ℝ) ≤ Hn := by exact_mod_cast term_odirzr
      nlinarith
  set X : ℝ := 2 * ((k : ℝ) * R) * (B + 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * ((k : ℝ) * R))) with hX
  let f : Nat.Primes → ℝ := fun P => 16 * E.total_rank_sum * energy_minus_max_def P / δ ^ 2
  have rational_in_zmultiples_implies_zero : ∀ P, 0 ≤ f P := fun P => by have := h_approx_sieve P; positivity
  have h_f_property_2 : ∑ P ∈ ω.S, f P * Real.log P ≤ 16 * ((k : ℝ) * R) * X / δ ^ 2 := by
    have hS := good_reduction_bound ω.S
    have hXE : 2 * (E.total_rank_sum : ℝ) * (∑ v, d.D (E.z v) + 2000 * (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * E.H * E.total_rank_sum)) ≤ X := by
      rw [h_matrix_eq, hX]
      simp only [he_apply, morphism_point]
      have : (2 * (Hn : ℝ) * (k * R)) = 2 * Hn * ((k : ℝ) * R) := rfl
      gcongr
    calc ∑ P ∈ ω.S, f P * Real.log P = 16 * E.total_rank_sum / δ ^ 2 * ∑ P ∈ ω.S, energy_minus_max_def P * Real.log P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f]
          ring
      _ ≤ 16 * E.total_rank_sum / δ ^ 2 * X := mul_le_mul_of_nonneg_left (hS.trans hXE) (by positivity)
      _ = 16 * ((k : ℝ) * R) * X / δ ^ 2 := by rw [h_matrix_eq]; ring
  refine prime_weight_structure.weight_exception_sum_bound.mono ω (prime_weight_structure.from_weighted_log_bound ω f rational_in_zmultiples_implies_zero (K := 1) one_pos h_f_property_2) h_log_cubed_eq_2 ?_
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
    push Not at hc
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
  have h_pairwise_coprime : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0 := by
    intro v w hvw hdvd
    apply hvw
    apply hinj
    have hm : ((parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0 : ℤ) : algebraic_closure_zmod P) = 0 :=
      (CharP.intCast_eq_zero_iff (algebraic_closure_zmod P) P _).2 hdvd
    push_cast at hm
    apply one_point_linear_form_injective (height_bound_bilinear v) (hnd v)
    have hw := hnd w
    simp only [matrix_linear_form_apply] at hw
    rcases height_bound_bilinear w with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination ((parameterized_level_map v 0 0 : ℤ) : algebraic_closure_zmod P) * hw - (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd w)).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd w)).1 * hm + ((parameterized_level_map v 0 1 : ℤ) : algebraic_closure_zmod P) * hw
  obtain ⟨E', h_k_exists_2⟩ := E.exists_reduction_mod_prime_submodule_elimination_and_entropy_3 P (by rw [h_matrix_family]; exact h_pairwise_coprime)
  have twisted_all_steps_2 : E'.twisted_all_steps_in_complement ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases hp_w (algebraic_closure_zmod P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have := h_degree_shift_nonzero v
      simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, h_k_exists_2.1 v, h_matrix_family, matrix_map_int_to_ring, matrix_linear_form_apply] using this
  have dist_lt_half_delta : dist (A.field_map P (E.support_pair (int_pair_to_rat_pair p))) (E'.support_pair ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P))) < δ / 2 := by
    have h := (approximation_last_component P E' h_k_exists_2).2 p twisted_all_steps_2
    have h0 := dist_nonneg (x := A.field_map P (E.support_pair (int_pair_to_rat_pair p))) (y := E'.support_pair ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)))
    nlinarith only [h, h0, h_exists_6, h_delta_nonneg_3]
  let z' : OnePoint (algebraic_closure_zmod P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.field_map P (y h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.field_map P (y v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    simp only [z', dif_pos h]
    rw [hinj h.choose_spec]
  have h_apply_3 : limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z' s = E'.support_pair ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)) := by
    rw [zeta_equals_divisor_eval_general (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, distance_invariant_under_scaling E' _ hc0, distance_eq_canonical_on_valid E' twisted_all_steps_2]
    · have := hnd v
      simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, h_k_exists_2.1 v, h_matrix_family, matrix_map_int_to_ring, matrix_linear_form_apply] using this
    · rw [h_k_exists_2.2.1 v, hz' v, he_apply v]
  rw [hEF]
  calc dist (A.field_map P (E.support_pair (int_pair_to_rat_pair p))) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s)
      ≤ dist (A.field_map P (E.support_pair (int_pair_to_rat_pair p))) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z' s) +
        dist (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z' s) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) :=
        dist_triangle _ _ _
    _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
        gcongr
        · rw [h_apply_3]; exact dist_lt_half_delta.le
        · exact sum_dist_le_sum_dist (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
    _ = δ / 2 + ∑ v, dist (A.field_map P (y v)) (z (nd v)) := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        simp only [hz']

theorem coprime_modular_existence (ω : prime_weight_structure) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt) {H : ℝ} (one_le_h : 1 ≤ H) (scaled_k_pow8_eq : (k : ℝ) ≤ H) (diff_helper : ∀ v, (|ν v| : ℝ) ≤ H)
    (hp1 : (|pt.1| : ℝ) ≤ H) (hp2 : (|pt.2| : ℝ) ≤ H) :
    ω.weight_exception_sum_bound (4 * H ^ 3 / ω.Λ) fun P =>
      (∀ v v', v ≠ v' → ¬ ((P : ℕ) : ℤ) ∣ ν v - ν v') ∧ ∀ v, ¬ ((P : ℕ) : ℤ) ∣ pt.1 - ν v * pt.2 := by
  classical
  set N₁ : ℤ := ∏ v, (pt.1 - ν v * pt.2) with hN₁
  set N₂ : ℤ := ∏ v, ∏ v' ∈ Finset.univ.erase v, (ν v - ν v') with hN₂
  have h1 : ∀ v, pt.1 - ν v * pt.2 ≠ 0 := existence_special_eigenvector.2
  have h2 : ∀ v, ∀ v' ∈ Finset.univ.erase v, ν v - ν v' ≠ 0 := by
    intro v v' hv' h0
    exact (Finset.ne_of_mem_erase hv') (hν (sub_eq_zero.1 h0)).symm
  have h_n1_nonneg_2 : N₁ ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => h1 v
  have h_n2_ne_zero : N₂ ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => Finset.prod_ne_zero_iff.2 (h2 v)
  have valuation_bound_submodule_2 : N₁ * N₂ ≠ 0 := mul_ne_zero h_n1_nonneg_2 h_n2_ne_zero
  have h_log_finrank_le : ∀ a : ℤ, a ≠ 0 → Real.log |(a : ℝ)| ≤ |(a : ℝ)| := by
    intro a ha
    have hpos : 0 < |(a : ℝ)| := abs_pos.2 (by exact_mod_cast ha)
    linarith [Real.log_le_sub_one_of_pos hpos]
  have h_log_nonneg_26 : Real.log |(N₁ : ℝ)| ≤ ∑ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| := by
    rw [hN₁, Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v _ => by
      have : ((pt.1 - ν v * pt.2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h1 v
      exact abs_ne_zero.2 this)]
    exact Finset.sum_le_sum fun v _ => h_log_finrank_le _ (h1 v)
  have h_log_two_nonneg : Real.log |(N₂ : ℝ)| ≤ ∑ v, ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)| := by
    rw [hN₂, Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v _ => by
      rw [Int.cast_prod, Finset.abs_prod]
      exact Finset.prod_ne_zero_iff.2 fun v' hv' => abs_ne_zero.2 (by exact_mod_cast h2 v v' hv'))]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v' hv' => abs_ne_zero.2 (by exact_mod_cast h2 v v' hv'))]
    exact Finset.sum_le_sum fun v' hv' => h_log_finrank_le _ (h2 v v' hv')
  have hb1 : ∀ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| ≤ 2 * H ^ 2 := by
    intro v
    push_cast
    calc |(pt.1 : ℝ) - ν v * pt.2| ≤ |(pt.1 : ℝ)| + |(ν v : ℝ)| * |(pt.2 : ℝ)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ H + H * H := by gcongr; exact diff_helper v
      _ ≤ 2 * H ^ 2 := by nlinarith
  have hb2 : ∀ v v', |((ν v - ν v' : ℤ) : ℝ)| ≤ 2 * H := by
    intro v v'
    push_cast
    calc |(ν v : ℝ) - ν v'| ≤ |(ν v : ℝ)| + |(ν v' : ℝ)| := abs_sub _ _
      _ ≤ H + H := add_le_add (diff_helper v) (diff_helper v')
      _ = 2 * H := by ring
  have log_bound_26 : Real.log |((N₁ * N₂ : ℤ) : ℝ)| ≤ 4 * H ^ 3 := by
    push_cast
    rw [abs_mul, Real.log_mul (abs_ne_zero.2 (by exact_mod_cast h_n1_nonneg_2)) (abs_ne_zero.2 (by exact_mod_cast h_n2_ne_zero))]
    have s1 : ∑ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| ≤ k * (2 * H ^ 2) := by
      calc _ ≤ ∑ _v : Fin k, 2 * H ^ 2 := Finset.sum_le_sum fun v _ => hb1 v
        _ = k * (2 * H ^ 2) := by simp
    have s2 : ∑ v, ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)| ≤ k * (k * (2 * H)) := by
      calc _ ≤ ∑ _v : Fin k, ∑ sum_finrank : Fin k, 2 * H := by
            refine Finset.sum_le_sum fun v _ => ?_
            calc ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)|
                ≤ ∑ v' ∈ Finset.univ.erase v, 2 * H := Finset.sum_le_sum fun v' _ => hb2 v v'
              _ ≤ ∑ sum_finrank : Fin k, 2 * H := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                  (fun _ _ _ => by linarith)
        _ = k * (k * (2 * H)) := by simp
    have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e1 : (k : ℝ) * (2 * H ^ 2) ≤ 2 * H ^ 3 := by nlinarith
    have e2 : (k : ℝ) * (k * (2 * H)) ≤ 2 * H ^ 3 := by
      have : (k : ℝ) * k ≤ H * H := mul_le_mul scaled_k_pow8_eq scaled_k_pow8_eq transition_matrix_existence (by linarith)
      nlinarith
    linarith
  have hM := matrix_null_vector_bounds.nondivisibility_ae ω valuation_bound_submodule_2
  have h_norm_nonzero : 0 < ω.Λ := ω.h_lambda_positive
  refine prime_weight_structure.weight_exception_sum_bound.mono ω hM (div_le_div_of_nonneg_right log_bound_26 h_norm_nonzero.le) ?_
  intro P _ hP
  refine ⟨fun v v' hvv' hd => hP ?_, fun v hd => hP ?_⟩
  · refine dvd_mul_of_dvd_right (hd.trans ?_) _
    exact (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hvv'.symm, Finset.mem_univ _⟩)).trans
      (Finset.dvd_prod_of_mem (fun v => ∏ v' ∈ Finset.univ.erase v, (ν v - ν v')) (Finset.mem_univ v))
  · exact dvd_mul_of_dvd_left (hd.trans (Finset.dvd_prod_of_mem (fun v => pt.1 - ν v * pt.2) (Finset.mem_univ v))) _

theorem linear_bound_in_inverse {G T Λ Q B L : ℝ} (hT : 100 ≤ T) (h_ideal_gen_prop : T ≤ G) (hΛ : G ^ 100 ≤ Λ) (h_log_height_nonneg_2 : 0 ≤ Q)
    (hQ : Q ≤ 4 * G ^ 5) (hB : B ≤ G ^ 22) (hL : L ≤ 16 * G ^ 6) :
    16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) / (1 / (2 * T)) ^ 2 / (1 * Λ) ≤ 1 / (2 * T) := by
  have hG : 100 ≤ G := hT.trans h_ideal_gen_prop
  have h_min_spec : 0 < G := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have wronskian_valuation_bounds_2 : 1 ≤ G := by linarith
  have point_map_eval : ∀ n : ℕ, 0 < G ^ n := fun n => pow_pos h_min_spec n
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (point_map_eval 100) hΛ
  have card_lower_bound_5 : Q ^ 2 ≤ 16 * G ^ 10 := by
    have := pow_le_pow_left₀ h_log_height_nonneg_2 hQ 2
    calc Q ^ 2 ≤ (4 * G ^ 5) ^ 2 := this
      _ = 16 * G ^ 10 := by ring
  have h_common_denom : 0 ≤ Q ^ 2 := sq_nonneg Q
  have reduction_coordinate_height_dichotomy : (512000 : ℝ) ≤ G ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 6
    norm_num at this
    linarith
  have opaque_X_property_from_group_data : B + 2000 * Q ^ 2 * L ≤ 2 * G ^ 22 := by
    have h1 : 2000 * Q ^ 2 * L ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by
      rcases le_or_gt L 0 with l_pos | l_pos
      · have : 2000 * Q ^ 2 * L ≤ 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2000) h_common_denom) l_pos
          linarith
        have : 0 ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by positivity
        linarith
      · calc 2000 * Q ^ 2 * L ≤ 2000 * (16 * G ^ 10) * L := by gcongr
          _ ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by gcongr
    have h2 : 2000 * (16 * G ^ 10) * (16 * G ^ 6) = 512000 * G ^ 16 := by ring
    have h3 : 512000 * G ^ 16 ≤ G ^ 6 * G ^ 16 := by
      have := point_map_eval 16
      nlinarith
    have h4 : G ^ 6 * G ^ 16 = G ^ 22 := by ring
    linarith
  have hN : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) ≤ 1024 * G ^ 32 := by
    have e : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) = 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) := by ring
    rw [e]
    rcases le_or_gt (B + 2000 * Q ^ 2 * L) 0 with hs | hs
    · have : 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hs
      have : (0 : ℝ) ≤ 1024 * G ^ 32 := by positivity
      linarith
    · calc 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) ≤ 32 * (16 * G ^ 10) * (2 * G ^ 22) := by gcongr
        _ = 1024 * G ^ 32 := by ring
  have e1 : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) / (1 / (2 * T)) ^ 2 / (1 * Λ) =
      16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) / Λ := by
    field_simp
    ring
  rw [e1, div_le_div_iff₀ h_norm_nonzero (by positivity)]
  have iterated_tower_bounds_2 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ valuation_subring_integral.le h_ideal_gen_prop 2
  have analytic_approx : 2 * T ≤ 2 * G := by linarith
  have pow_succ_rewrite : (8192 : ℝ) ≤ G ^ 65 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 65
    have lam_ge_hundred : (8192 : ℝ) ≤ 100 ^ 65 := by norm_num
    linarith
  calc 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) * (2 * T)
      ≤ 1024 * G ^ 32 * (4 * G ^ 2) * (2 * G) := by
        have h4 : 0 ≤ 4 * T ^ 2 := by positivity
        have h5 : 0 ≤ 2 * T := by positivity
        calc 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) * (2 * T)
            ≤ 1024 * G ^ 32 * (4 * T ^ 2) * (2 * T) := by
              apply mul_le_mul_of_nonneg_right _ h5
              exact mul_le_mul_of_nonneg_right hN h4
          _ ≤ 1024 * G ^ 32 * (4 * G ^ 2) * (2 * G) := by gcongr
    _ = 8192 * G ^ 35 := by ring
    _ ≤ G ^ 65 * G ^ 35 := by have := point_map_eval 35; nlinarith
    _ = G ^ 100 := by ring
    _ ≤ 1 * Λ := by linarith

theorem cubic_over_lambda_bound {G T Λ H : ℝ} (hT : 100 ≤ T) (h_ideal_gen_prop : T ≤ G) (hΛ : G ^ 100 ≤ Λ) (h_alg_indep_apply : 0 ≤ H)
    (hH : H ≤ T) : 4 * H ^ 3 / Λ ≤ 1 / (2 * T) := by
  have hG : 100 ≤ G := hT.trans h_ideal_gen_prop
  have h_min_spec : 0 < G := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (pow_pos h_min_spec 100) hΛ
  rw [div_le_div_iff₀ h_norm_nonzero (by positivity)]
  have h_ge_three : H ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ h_alg_indep_apply (hH.trans h_ideal_gen_prop) 3
  have r_z_pow_lower_bound : (8 : ℝ) ≤ G ^ 96 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 96
    have lam_ge_hundred : (8 : ℝ) ≤ 100 ^ 96 := by norm_num
    linarith
  calc 4 * H ^ 3 * (2 * T) ≤ 4 * G ^ 3 * (2 * G) := by gcongr
    _ = 8 * G ^ 4 := by ring
    _ ≤ G ^ 96 * G ^ 4 := by have := pow_pos h_min_spec 4; nlinarith
    _ = G ^ 100 := by ring
    _ ≤ 1 * Λ := by linarith


end spectral_character_approximation.truncation_scaling_distortion_bounds
