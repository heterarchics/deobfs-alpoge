module
public import Proofs.rational_approximation_bound
import Proofs.projective_distance_sieve
import Proofs.zeta_frobenius_convergence
import Proofs.projection_orth_decomp
import Proofs.lift_construction_height_bound
import Proofs.projection_norm_lipschitz

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A}

open Classical in
theorem determinant_method_bound (hA : d.good_curve_structure 2000) (ω : prime_weight_structure) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ)
    {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v w => parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, matrix_max_abs_entry (parameterized_level_map v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (term_odirzr : 1 ≤ Hn) (nonvanishing_log_representation : Real.log Hn ≤ S) {R : ℕ} (y : Fin k → A.M.F) (hy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) R)
    (hfin : ∀ v, A.finite_step_range_condition (y v)) (hρ : (k : ℝ) * R ≤ S) (hB : ∑ v, d.D (y v) ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ω.weight_exception_sum_bound δ fun P => ∀ nd : Fin k → OnePoint (algebraic_closure_zmod P), Function.Injective nd →
      (∀ v, matrix_linear_form_apply (parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)) = 0) → ∀ s : OnePoint (algebraic_closure_zmod P), s ∉ Set.range nd →
      (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).1 * (p.2 : algebraic_closure_zmod P) = (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).2 * (p.1 : algebraic_closure_zmod P) → ∀ z : OnePoint (algebraic_closure_zmod P) → (A.res P).M.F,
        dist (A.field_map P ((build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap y R hy).support_pair (int_pair_to_rat_pair p)).is_rat_of)
            (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ≤
          ∑ v, dist (A.field_map P (y v)) (z (nd v)) + δ + |∑ v, (z (nd v)).step_mean| := by
  classical
  have hp_w : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    obtain ⟨u₀, u₁, huv⟩ := id hp
    intro K _
    by_contra hc
    push Not at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set E := build_sl2_family parameterized_level_map det_bound_divisibility hap y R hy hfin Hn hH with hE
  have h_matrix_eq : (E.total_rank_sum : ℝ) = k * R := degree_eq_kR parameterized_level_map det_bound_divisibility hap y R hy
  have morphism_point : E.H = Hn := rfl
  have h_matrix_family : E.parameterized_level_map = parameterized_level_map := rfl
  have he_apply : ∀ v, E.z v = y v := fun _ => rfl
  have h_intro_var2 : ∑ v, d.D (E.z v) ≤ S := hB
  have h_rank_sum_ne_zero : (0 : ℝ) ≤ E.total_rank_sum := Nat.cast_nonneg _
  have h_rank_sum : (E.total_rank_sum : ℝ) ≤ S := by rw [h_matrix_eq]; exact hρ
  have h_pos_12 : (0 : ℝ) < Hn := by exact_mod_cast term_odirzr
  have h_one_le_hn : (1 : ℝ) ≤ Hn := by exact_mod_cast term_odirzr
  obtain ⟨energy_minus_max_def, h_approx_sieve, good_reduction_bound, approximation_last_component⟩ := hA.goodReduction E
  have h_eq_3 : (0 : ℝ) < S := by linarith
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.total_rank_sum * (∑ v, d.D (E.z v) + 2000 * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum)) with hX
  have h_step_cond : X ≤ 2 * S * (S + 6000 * S ^ 3) := by
    have hS0 : 0 < S := by linarith
    have nonvanishing_log_representation : Real.log (2 * E.H * E.total_rank_sum) ≤ 3 * S := by
      rcases eq_or_lt_of_le h_rank_sum_ne_zero with h0 | h0
      · rw [← h0]; simp; linarith
      · have h2 : Real.log (2 * E.H * E.total_rank_sum) = Real.log 2 + Real.log E.H + Real.log E.total_rank_sum := by
          have h_alg_indep_apply : (0 : ℝ) < E.H := by rw [morphism_point]; exact h_pos_12
          rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) h_alg_indep_apply.ne']
        have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have h4 : Real.log E.total_rank_sum ≤ E.total_rank_sum - 1 := Real.log_le_sub_one_of_pos h0
        have h5 : Real.log (E.H : ℝ) ≤ S := by rw [morphism_point]; exact nonvanishing_log_representation
        linarith
    have h_log_nonneg_59 : 0 ≤ Real.log (2 * E.H * E.total_rank_sum) := by
      rcases eq_or_lt_of_le h_rank_sum_ne_zero with h0 | h0
      · rw [← h0]; simp
      · apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ E.total_rank_sum := by
          have : 0 < E.total_rank_sum := by exact_mod_cast h0
          exact_mod_cast this
        have h2 : (1 : ℝ) ≤ E.H := by rw [morphism_point]; exact h_one_le_hn
        nlinarith
    have opaque_X_property_from_group_data : ∑ v, d.D (E.z v) + 2000 * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum) ≤ S + 6000 * S ^ 3 := by
      have h1 : (E.total_rank_sum : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ h_rank_sum_ne_zero h_rank_sum 2
      have h2 : (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * E.H * E.total_rank_sum) ≤ S ^ 2 * (3 * S) :=
        mul_le_mul h1 nonvanishing_log_representation h_log_nonneg_59 (sq_nonneg _)
      have h3 : S ^ 2 * (3 * S) = 3 * S ^ 3 := by ring
      linarith only [h_intro_var2, h2, h3]
    have h_analytic_closure : 0 ≤ S + 6000 * S ^ 3 := by positivity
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
  set F := E.support_pair (int_pair_to_rat_pair p) with hF
  refine prime_weight_structure.weight_exception_sum_bound.mono ω (prime_weight_structure.from_weighted_log_bound ω f rational_in_zmultiples_implies_zero (K := 1) one_pos h_f_property_2)
    (sieve_parameter_inequality hS hδ h_rank_sum_ne_zero h_rank_sum h_step_cond hΛ) ?_
  intro P _ hfP nd hinj hnd s hs group_action_jet_smoothness z
  show dist (A.field_map P F.is_rat_of) _ ≤ _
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
  obtain ⟨E', h_k_exists_2⟩ := E.exists_reduction_mod_prime_submodule_elimination_and_entropy_3 P h_pairwise_coprime
  have twisted_all_steps_2 : E'.twisted_all_steps_in_complement ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases hp_w (algebraic_closure_zmod P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have := h_degree_shift_nonzero v
      simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, h_k_exists_2.1 v, h_matrix_family, matrix_map_int_to_ring, matrix_linear_form_apply] using this
  have dist_lt_half_delta : dist (A.field_map P F) (E'.support_pair ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P))) < δ / 2 := by
    have h := (approximation_last_component P E' h_k_exists_2).2 p twisted_all_steps_2
    have h0 := dist_nonneg (x := A.field_map P F) (y := E'.support_pair ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)))
    nlinarith only [h, h0, h_exists_6, h_delta_nonneg_3]
  let z' : OnePoint (algebraic_closure_zmod P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.field_map P (y h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.field_map P (y v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    simp only [z', dite_eq_left_iff, dif_pos h]
    rw [hinj h.choose_spec]
  have h_apply_3 : limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z' s = E'.support_pair ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)) := by
    rw [zeta_equals_divisor_eval_general (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, distance_invariant_under_scaling E' _ hc0, distance_eq_canonical_on_valid E' twisted_all_steps_2]
    · have := hnd v
      simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, h_k_exists_2.1 v, h_matrix_family, matrix_map_int_to_ring, matrix_linear_form_apply] using this
    · rw [h_k_exists_2.2.1 v, hz' v, he_apply v]
  have sub_unit_val_eq_one : top_val ((A.res P).M.Sub Unit) = 1 := field_lifting_and_implicit_function.sub_unit_trivial (A.res P)
  have hGH : dist (A.field_map P F) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, dist (A.field_map P (y v)) (z (nd v)) := by
    calc dist (A.field_map P F) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (A.field_map P F) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z' s) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [h_apply_3]; exact dist_lt_half_delta.le
          · exact sum_dist_le_sum_dist (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (A.field_map P (y v)) (z (nd v)) := by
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
    _ ≤ δ / 2 + ∑ v, dist (A.field_map P (y v)) (z (nd v)) + |∑ v, (z (nd v)).step_mean| := by
        rw [h_step_mean_sum] at *
        linarith
    _ ≤ ∑ v, dist (A.field_map P (y v)) (z (nd v)) + δ + |∑ v, (z (nd v)).step_mean| := by linarith

end spectral_character_approximation.canonical_submodule_pair.approximation_bounds
