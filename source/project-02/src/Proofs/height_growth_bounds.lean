module
public import Proofs.derivation_transfer_theorem
public import Proofs.place_growth_bounds
public import Proofs.finite_place_log_support
public import Proofs.fast_growing_iterate_bounds
import Proofs.mv_polynomial_l1_norm_2
import Proofs.poly_representation_theta

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

namespace algebraic_independence_bounding
open bounded_height_framework.V.algebraic_independence_bounding

variable {r : ℕ} {B : Finset (Fin (r + 1))}

private lemma nonvanishing_coordinate_under_hypothesis {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
    {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (group_action_orbit_separation : approximation_data_structure_extension_existence_and_growth_bounds G θ ρ μ qs e z o B m₀) :
    z o ≠ 0 := by
  intro h0
  have bounded_integer_matrix_span : (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image o : variable_index_type_extension_existence_and_growth_bounds r B) ∉ linear_vars_excluding o := by
    simp [linear_vars_excluding, variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image]
  have h := group_action_orbit_separation.etale.1 _ fun h => bounded_integer_matrix_span (group_action_orbit_separation.t_subset_vars h)
  rw [group_action_orbit_separation.keep _ bounded_integer_matrix_span] at h
  simp [system_polynomials_extension_existence_and_growth_bounds, variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image, eval_scaled_polynomial_at_ratios, quotient_mk_xb_eq_one_and_sigma_vanishes, h0] at h

private lemma evaluation_nonvanishing_extension_existence_and_growth_bounds {k : Type} [Field k] [NumberField k] {Z : number_field_data_structure_derivations_and_power_series_independence k r}
    {w : variable_index_type_extension_existence_and_growth_bounds r B → Z.K} {F : Type} [Field F] {φ : bounded_height_framework.V.pointed_stalk_hom Z.K F}
    {I : Fin Z.n → variable_index_type_extension_existence_and_growth_bounds r B} (h : regulator_determinant Z w φ I ≠ 0) (t : Fin Z.n) :
    φ.val (w (I t)) ≠ 0 := by
  intro h0
  apply h
  unfold regulator_determinant
  exact Matrix.det_eq_zero_of_column_eq_zero t fun j => by simp [h0]

private lemma iterate_growth_bound_extension_existence_and_growth_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (m d : ℕ) :
    d * G^[2] m + (G^[2] m + 1) * d * G^[2] m +
        G^[2] m * (d * (G^[2] m + 1) + (G^[2] m + 1) * d * G^[2] m) ≤ G (G^[12] m + d) := by
  set K := G^[2] m
  set b := G^[12] m + d
  have log_approx_bound : K ≤ G^[12] m := hG.lift_iterate_monotone (by norm_num) le_rfl
  have hK : 1000 ≤ K := hG.thousand_le_double_iterate m
  have hd : d ≤ b + 2 := by omega
  have hK1 : K + 1 ≤ b + 2 := by omega
  have hK2 : K ≤ b + 2 := by omega
  have h5 : 5 ≤ b + 2 := by omega
  calc d * K + (K + 1) * d * K + K * (d * (K + 1) + (K + 1) * d * K)
        ≤ (b + 2) * (b + 2) + (b + 2) * (b + 2) * (b + 2) +
          (b + 2) * ((b + 2) * (b + 2) + (b + 2) * (b + 2) * (b + 2)) := by gcongr
    _ = (b + 2) ^ 2 + 2 * (b + 2) ^ 3 + (b + 2) ^ 4 := by ring
    _ ≤ (b + 2) ^ 4 + 2 * (b + 2) ^ 4 + (b + 2) ^ 4 :=
        Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by norm_num))
          (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by norm_num)))) le_rfl
    _ = 4 * (b + 2) ^ 4 := by ring
    _ ≤ (b + 2) * (b + 2) ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = (b + 2) ^ 5 := by ring
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) h5
    _ ≤ G b := hG.2 b

open Classical in
theorem height_bound_main_extension_existence_and_growth_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : gluing_data ρ) (h_condition_5 : bounded_complexity_condition_derivation_height_main g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ}
    (hq : bounded_height_number_field_structure g qs) {e : ℕ} (hs : (eval_poly_ring_hom θ qs).IsHomogeneous e) {F : Type} [Field F]
    [NumberField F] [Algebra k F] {z : Fin (r + 1) → F} (log_height_upper_bound_height_bounds_and_monotonicity : aeval z (eval_poly_ring_hom θ qs) ≠ 0)
    {o : Fin (r + 1)} (hB : ∀ b, b ∈ B ↔ z b ≠ 0)
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (group_action_orbit_separation : approximation_data_structure_extension_existence_and_growth_bounds G θ ρ μ qs e z o B m₀)
    (h_intro_var_23 : auxiliary_height_bound_multivariable G (shifted_bound_function_algebraic_independence_bounding G)) (φ : bounded_height_framework.V.pointed_stalk_hom group_action_orbit_separation.Z.K F)
    (hφ : ∀ i, group_action_orbit_separation.w i ∈ φ.A ∧ φ.val (group_action_orbit_separation.w i) = eval_scaled_polynomial_at_ratios θ qs e z o i)
    (hD : ∀ j i, group_action_orbit_separation.Z.D j (group_action_orbit_separation.w i) ∈ φ.A) (bv : AbsoluteValue F ℝ → Fin (r + 1))
    (hpos : ∀ v : AbsoluteValue F ℝ,
      0 < sup_absolute_value_extension_existence_and_growth_bounds group_action_orbit_separation.Z ω (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e φ v (bv v))
    (h_variable_index_type : AbsoluteValue F ℝ → Fin group_action_orbit_separation.Z.n → variable_index_type_extension_existence_and_growth_bounds r B)
    (hI : ∀ v, regulator_determinant group_action_orbit_separation.Z group_action_orbit_separation.w φ (h_variable_index_type v) ≠ 0 ∧
      sup_absolute_value_extension_existence_and_growth_bounds group_action_orbit_separation.Z ω (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e φ v (bv v) ≤
        (if IsNonarchimedean v then 1 else (G^[2] group_action_orbit_separation.m : ℝ)) *
          max 1 (v (algebraMap k F θ)) ^ (G^[2] group_action_orbit_separation.m) * v (regulator_determinant group_action_orbit_separation.Z group_action_orbit_separation.w φ (h_variable_index_type v)) ∧
      (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = bv v ∧
          (h_variable_index_type v t = variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b' ∨ h_variable_index_type v t = variable_index_type_extension_existence_and_growth_bounds.shift l b')) ∨
        ∃ b' : B, b'.1 = bv v ∧ h_variable_index_type v t = variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b') ∧
      (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (group_action_orbit_separation.w (h_variable_index_type v t))) = 1 ∨
        ∃ b' : B, h_variable_index_type v t = variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b' ∧ v (φ.val (group_action_orbit_separation.w (h_variable_index_type v t))) ≤ 1)) :
    ∑ v : InfinitePlace F,
        v.mult * Real.log (sup_absolute_value_extension_existence_and_growth_bounds group_action_orbit_separation.Z ω (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e φ v.1 (bv v.1)) +
        ∑ᶠ w : FinitePlace F,
          Real.log (sup_absolute_value_extension_existence_and_growth_bounds group_action_orbit_separation.Z ω (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e φ w.1 (bv w.1)) ≤
      aux_h_list_length_sum z (aeval z (eval_poly_ring_hom θ qs)) e +
        ((Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) * (e + 2) : ℕ) : ℝ) / (iterate_G_ten G group_action_orbit_separation.m + 1) * logHeight z +
        scaled_G_iterate_plus_d G group_action_orbit_separation.m (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  set d := finrank ℚ F
  set K := G^[2] group_action_orbit_separation.m
  set t := algebraMap k F θ
  set g' := iterate_G_ten G group_action_orbit_separation.m
  have ho : z o ≠ 0 := nonvanishing_coordinate_under_hypothesis group_action_orbit_separation
  obtain ⟨μ', nonzero_poly_exists, derivative_nonvanishing_2, h_nonzero_poly⟩ := h_condition_5.exists_nonzero_poly_vanishing_at_theta
  have hH : logHeight₁ t ≤ d * g := log_height_bound_from_polynomial nonzero_poly_exists derivative_nonvanishing_2 h_nonzero_poly F
  have hgm : g ≤ group_action_orbit_separation.m := ((hG.lower_tail_sup g).le.trans hm₀).trans group_action_orbit_separation.main_hypothesis_basic_bounds
  have minpoly_nat_degree_ne_zero : group_action_orbit_separation.m ≤ K := hG.le_iterate_self 2 group_action_orbit_separation.m
  have hK1 : (1 : ℝ) ≤ K := by have := hG.thousand_le_double_iterate group_action_orbit_separation.m; exact_mod_cast (by omega : 1 ≤ K)
  have h_row_support_log_sum : group_action_orbit_separation.m ≤ g' := hG.le_iterate_self 10 group_action_orbit_separation.m
  obtain ⟨σ, ν, _, _, _, _, ρ', x', v', eqv, τ, hcard, hbdd, htan, hx', h_weighted_result, det_ratio_eq⟩ :=
    main_transfer_theorem_extension_existence_and_growth_bounds hG ω h_condition_5 hm₀ group_action_orbit_separation
  rcases h_intro_var_23 g' σ ν ρ' (hcard.trans h_row_support_log_sum) (fun i => bounded_height_number_field_structure.mono h_row_support_log_sum (hbdd i)) F x' v' htan
    with hex | hfr
  · refine absurd (bounded_algebraic_dependence.mono ?_ hex) h_weighted_result
    change G (G^[10] group_action_orbit_separation.m) ≤ G^[16] group_action_orbit_separation.m
    rw [← Function.iterate_succ_apply' G 10 group_action_orbit_separation.m]
    exact hG.lift_iterate_monotone (by norm_num) le_rfl
  set J : AbsoluteValue F ℝ → F := fun v => regulator_determinant group_action_orbit_separation.Z group_action_orbit_separation.w φ (h_variable_index_type v)
  set Q : AbsoluteValue F ℝ → ℝ :=
    fun v => sup_absolute_value_extension_existence_and_growth_bounds group_action_orbit_separation.Z ω (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e φ v (bv v)
  have left_kernel_of_one_minus_eps : ∀ v, cauchy_determinant x' v' (fun s => eqv (h_variable_index_type v (τ.symm s))) = J v :=
    fun v => (det_ratio_eq φ hφ hD (h_variable_index_type v)).symm
  have hf := hfr (fun v s => eqv (h_variable_index_type v.1 (τ.symm s))) (fun w s => eqv (h_variable_index_type w.1 (τ.symm s)))
    (fun v => by rw [left_kernel_of_one_minus_eps]; exact (hI v.1).1) (fun w => by rw [left_kernel_of_one_minus_eps]; exact (hI w.1).1)
  unfold bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2 shifted_bound_function_algebraic_independence_bounding at hf
  simp only [left_kernel_of_one_minus_eps] at hf
  set place_condition : FinitePlace F → Prop := fun w => ∃ i : σ, w (x' (eqv (h_variable_index_type w.1 (τ.symm i)))) ≠ 1
  set h_place_map : FinitePlace F → ℝ :=
    fun w => if place_condition w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0
  have h_all_places : ∀ v : InfinitePlace F,
      Real.log (Q v.1) ≤ Real.log (v.1 (J v.1)) + (Real.log K + K * Real.posLog (v.1 t)) := by
    intro v
    have j_squared_eq_neg_one : 0 < v.1 (J v.1) := v.1.pos (hI v.1).1
    have hK' : (if IsNonarchimedean v.1 then 1 else (K : ℝ)) ≤ K := by
      split_ifs
      · exact hK1
      · exact le_rfl
    have h2 : Q v.1 ≤ K * max 1 (v.1 t) ^ K * v.1 (J v.1) :=
      (hI v.1).2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK'
        (by positivity)) (v.1.nonneg _))
    have hl := Real.log_le_log (hpos v.1) h2
    rw [Real.log_mul (by positivity) j_squared_eq_neg_one.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, ← Real.posLog_eq_log_max_one (v.1.nonneg t)] at hl
    linarith
  have h_extend_bound : ∀ w : FinitePlace F,
      Real.log (Q w.1) ≤ Real.log (w.1 (J w.1)) + K * Real.posLog (w.1 t) := by
    intro w
    have j_squared_eq_neg_one : 0 < w.1 (J w.1) := w.1.pos (hI w.1).1
    have h2 : Q w.1 ≤ max 1 (w.1 t) ^ K * w.1 (J w.1) := by
      have := (hI w.1).2.1
      have hna : IsNonarchimedean w.1 := FinitePlace.add_le w
      rwa [ite_eq_left hna, one_mul] at this
    have hl := Real.log_le_log (hpos w.1) h2
    rw [Real.log_mul (by positivity) j_squared_eq_neg_one.ne', Real.log_pow,
      ← Real.posLog_eq_log_max_one (w.1.nonneg t)] at hl
    linarith
  have h_log_support_finite_3 : (Function.support fun w : FinitePlace F => Real.log (Q w.1)).Finite := by
    refine support_finite_indexed_finite (fun w : FinitePlace F => bv w.1) (fun b w => Real.log
      (⨆ f : group_action_orbit_separation.Z.candidate_roots_set (number_field_embedding_matrix group_action_orbit_separation.Z ω) (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e b,
        w (φ.val f))) fun w₀ => ?_
    refine finite_support_log_sup_of_values _ _ ?_
    by_contra cubic_diophantine_bound_for_helper_fn
    simp only [not_exists, not_and, not_not] at cubic_diophantine_bound_for_helper_fn
    have h0 : Q w₀.1 ≤ 0 := Real.iSup_le (fun f => by simp [cubic_diophantine_bound_for_helper_fn f f.2]) le_rfl
    exact absurd (hpos w₀.1) (not_lt.mpr h0)
  have h_log_support_finite_2 : (Function.support fun w : FinitePlace F => Real.log (w (J w.1))).Finite :=
    support_finite_indexed_finite (fun w : FinitePlace F => h_variable_index_type w.1)
      (fun I w => Real.log (w (regulator_determinant group_action_orbit_separation.Z group_action_orbit_separation.w φ I)))
      fun w₀ => support_poslog_finite_2.finite_place_log_support_finite_extension_existence_and_growth_bounds _
  have support_finite_14 : (Function.support h_place_map).Finite := by
    refine support_finite_indexed_finite (fun w : FinitePlace F => h_variable_index_type w.1) (fun I w => if ∃ i : σ,
      w (x' (eqv (I (τ.symm i)))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
      fun w₀ => ?_
    have kernel_nonzero : ∀ i : σ, x' (eqv (h_variable_index_type w₀.1 (τ.symm i))) ≠ 0 := fun i => by
      rw [hx', ← (hφ _).2]
      exact evaluation_nonvanishing_extension_existence_and_growth_bounds (hI w₀.1).1 _
    refine (Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (kernel_nonzero i)).subset
      fun w hw => ?_
    by_contra hout
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hout
    exact hw (by simp [hout])
  have h_support_finite_2 := support_poslog_finite_2.support_poslog_finite (F := F) t
  have h_main_7 :
      (Function.support fun w : FinitePlace F => Real.log (w (J w.1)) - h_place_map w).Finite :=
    (h_log_support_finite_2.union support_finite_14).subset (Function.support_sub _ _)
  have support_finite_13 : (Function.support fun w : FinitePlace F => (K : ℝ) * Real.posLog (w t)).Finite :=
    h_support_finite_2.subset fun w hw => right_ne_zero_of_mul hw
  have sum_finite_places : ∑ᶠ w : FinitePlace F, Real.log (Q w.1) ≤
      ∑ᶠ w : FinitePlace F, (Real.log (w (J w.1)) - h_place_map w) +
        ∑ᶠ w : FinitePlace F, h_place_map w + K * ∑ᶠ w : FinitePlace F, Real.posLog (w t) := by
    have support_subset_2 := (h_main_7.union support_finite_14).subset (Function.support_add _ _)
    rw [mul_finsum, ← finsum_add_distrib h_main_7 support_finite_14, ← finsum_add_distrib support_subset_2 support_finite_13]
    refine finsum_le_finsum h_log_support_finite_3 ((support_subset_2.union support_finite_13).subset (Function.support_add _ _))
      fun w => ?_
    have := h_extend_bound w
    change Real.log (Q w.1) ≤
      Real.log (w.1 (J w.1)) - h_place_map w + h_place_map w + K * Real.posLog (w.1 t)
    linarith
  have hT : ∀ w : FinitePlace F, place_condition w → w t ≤ 1 →
      ∃ b, w (aeval z (eval_poly_ring_hom θ qs)) < w (z b) ^ e := by
    rintro w ⟨i, hi⟩ hwt
    have complex_sign_to_zmod2 : x' (eqv (h_variable_index_type w.1 (τ.symm i))) = φ.val (group_action_orbit_separation.w (h_variable_index_type w.1 (τ.symm i))) := by
      rw [hx', (hφ _).2]
    rw [complex_sign_to_zmod2] at hi
    rcases (hI w.1).2.2.2 (FinitePlace.add_le w) hwt (τ.symm i) with h1 | ⟨b', hb', hle⟩
    · exact absurd h1 hi
    · have hlt : w.1 (φ.val (group_action_orbit_separation.w (h_variable_index_type w.1 (τ.symm i)))) < 1 := lt_of_le_of_ne hle hi
      have hzb : z b'.1 ≠ 0 := (hB b'.1).mp b'.2
      rw [(hφ _).2, hb', equals_aeval_div θ hs ho b' hzb] at hlt
      refine ⟨b'.1, ?_⟩
      have h_z_in_ball : 0 < w (z b'.1) ^ e := pow_pos (FinitePlace.pos_iff.mpr hzb) e
      change w (aeval z (eval_poly_ring_hom θ qs) / z b'.1 ^ e) < 1 at hlt
      rwa [map_div₀, map_pow, div_lt_one h_z_in_ball] at hlt
  have norm_sq_eq_3 : ∑ᶠ w : FinitePlace F, h_place_map w ≤ aux_h_list_length_sum z (aeval z (eval_poly_ring_hom θ qs)) e +
      ∑ᶠ w : FinitePlace F, Real.posLog (w t) := by
    convert conditional_sum_bound_by_height z log_height_upper_bound_height_bounds_and_monotonicity e t place_condition hT
  have infinite_place_sum : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (J v.1)) +
        (d * Real.log K + K * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t)) := by
    have aeval_homogeneous_scaling_span_integrality_transcendence : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    calc ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1)
        ≤ ∑ v : InfinitePlace F, ((v.mult : ℝ) * Real.log (v (J v.1)) +
            ((v.mult : ℝ) * Real.log K + K * ((v.mult : ℝ) * Real.posLog (v t)))) :=
          Finset.sum_le_sum fun v _ => by
            have := mul_le_mul_of_nonneg_left (h_all_places v) (Nat.cast_nonneg (α := ℝ) v.mult)
            change _ ≤ (v.mult : ℝ) *
              (Real.log (v.1 (J v.1)) + (Real.log K + K * Real.posLog (v.1 t))) at this
            change (v.mult : ℝ) * Real.log (Q v.1) ≤ (v.mult : ℝ) * Real.log (v.1 (J v.1)) +
              ((v.mult : ℝ) * Real.log K + K * ((v.mult : ℝ) * Real.posLog (v.1 t)))
            linarith
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, aeval_homogeneous_scaling_span_integrality_transcendence,
            ← Finset.mul_sum]
  have hhx : ∑ l, logHeight₁ (x' l) ≤ (Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) : ℝ) *
      ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t) := by
    rw [← Fintype.sum_equiv eqv (fun i => logHeight₁ (x' (eqv i))) _ (fun i => rfl)]
    calc ∑ i, logHeight₁ (x' (eqv i)) ≤ ∑ _i : variable_index_type_extension_existence_and_growth_bounds r B,
          ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t) :=
          Finset.sum_le_sum fun i _ => by rw [hx']; exact log_height_bound_extension_existence_and_growth_bounds hq hs ho hB i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hf' : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (J v.1)) +
      ∑ᶠ w : FinitePlace F, (Real.log (w (J w.1)) - h_place_map w) ≤
        1 / (g' + 1) * ∑ l, logHeight₁ (x' l) +
          (G (g' + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    convert hf using 4
    simp only [h_place_map, place_condition]
    split_ifs <;> rfl
  have h_def_eq : logHeight₁ t = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) +
      ∑ᶠ w : FinitePlace F, Real.posLog (w t) := NumberField.logHeight₁_eq t
  have p_inf_exists : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have h_triple_component_2 : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w t) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have hL := nonneg_log_discriminant F
  have log_k_nonneg : Real.log K ≤ K := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < K); linarith
  have hN : (Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) : ℝ) ≤ K := by
    have : Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) = Fintype.card (σ ⊕ ν) := Fintype.card_congr eqv
    exact_mod_cast (this ▸ hcard).trans minpoly_nat_degree_ne_zero
  have h_le_add : (g : ℝ) ≤ K := by exact_mod_cast hgm.trans minpoly_nat_degree_ne_zero
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have height_bound_with_discriminant_height_and_lattice_definitions := logHeight_nonneg z
  have h_alg_indep_apply := zero_le_logHeight₁ t
  have measurable_g : (G (g' + d) : ℝ) ≤ G (G^[12] group_action_orbit_separation.m + d) := by
    exact_mod_cast hG.1 (Nat.add_le_add_right (hG.lift_iterate_monotone (by norm_num) le_rfl) d)
  have hconst : (d * K + (K + 1) * d * K + K * (d * (K + 1) + (K + 1) * d * K) : ℝ) ≤
      G (G^[12] group_action_orbit_separation.m + d) := by exact_mod_cast iterate_growth_bound_extension_existence_and_growth_bounds hG group_action_orbit_separation.m d
  have approx_comap_prop : (0 : ℝ) ≤ G (G^[12] group_action_orbit_separation.m + d) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ 1 / (g' + 1) := by positivity
  have hc1 : 1 / ((g' : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have hX : (0 : ℝ) ≤ d * (g + 1) + (g + 1) * logHeight₁ t := by positivity
  have hsplit : 1 / ((g' : ℝ) + 1) * ((Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) : ℝ) *
      ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t)) =
      (Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) * (e + 1)) / (g' + 1) * logHeight z +
        1 / ((g' : ℝ) + 1) *
          ((Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) := by
    ring
  have h_deg : (Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) * (e + 1) : ℝ) / (g' + 1) * logHeight z ≤
      ((Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) * (e + 2) : ℕ) : ℝ) / (g' + 1) * logHeight z := by
    push_cast
    gcongr
    linarith
  have h_prod_bound : 1 / ((g' : ℝ) + 1) *
      ((Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) ≤
      K * (d * (K + 1) + (K + 1) * d * K) := by
    calc _ ≤ 1 * ((Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ ≤ K * (d * (K + 1) + (K + 1) * (d * K)) := by
          rw [one_mul]
          gcongr
          nlinarith
      _ = _ := by ring
  have card_nonneg : (0 : ℝ) ≤ Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hhx hc0
  have h_uniform_zero_bound : (K : ℝ) * logHeight₁ t ≤ (K : ℝ) * (d * K) :=
    mul_le_mul_of_nonneg_left (hH.trans (by gcongr)) (by linarith)
  have h_log_le_linear : (d : ℝ) * Real.log K ≤ d * K := mul_le_mul_of_nonneg_left log_k_nonneg moller_character_formula
  have hHK : logHeight₁ t ≤ d * K := hH.trans (by gcongr)
  have bound_result_2 : (G (g' + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      G (G^[12] group_action_orbit_separation.m + d) * (1 + Real.log |(discr F : ℝ)|) := by gcongr
  have h_aux_result_2 : (G (G^[12] group_action_orbit_separation.m + d) : ℝ) ≤ G (G^[12] group_action_orbit_separation.m + d) * (1 + Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right approx_comap_prop (by linarith)
  have h_total_deg_zero : (scaled_G_iterate_plus_d G group_action_orbit_separation.m d : ℝ) * (1 + Real.log |(discr F : ℝ)|) =
      G (G^[12] group_action_orbit_separation.m + d) * (1 + Real.log |(discr F : ℝ)|) +
        G (G^[12] group_action_orbit_separation.m + d) * (1 + Real.log |(discr F : ℝ)|) := by
    unfold scaled_G_iterate_plus_d; push_cast; ring
  have h_compact_covering : (K : ℝ) * (d * K) + d * K = (K + 1) * d * K := by ring
  have hKP : (K : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) +
      K * ∑ᶠ w : FinitePlace F, Real.posLog (w t) = K * logHeight₁ t := by rw [h_def_eq]; ring
  change ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1) +
    ∑ᶠ w : FinitePlace F, Real.log (Q w.1) ≤ _
  linarith [infinite_place_sum, sum_finite_places, norm_sq_eq_3, hf', h_def_eq, hsplit, hmul, h_deg, h_prod_bound, bound_result_2, h_aux_result_2, h_log_le_linear, h_uniform_zero_bound, hHK,
    hconst, h_total_deg_zero, h_compact_covering, hKP]

end algebraic_independence_bounding

end valuation_height_bounds_3.derivations_and_power_series_independence
