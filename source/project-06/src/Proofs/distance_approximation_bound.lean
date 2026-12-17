import Proofs.indicator_weight_bounds
import Proofs.auxiliary_bounds_structure
import Proofs.evaluation_lipschitz_scaling
import Proofs.shear_matrix_discriminant

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice)

namespace lattice_weighted_bounds
variable {A : masking_structure} {n : ℕ} {S : algebraic_cocycle_data A n} {P : A.pair_type_of_A_F} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {w : 𝒜 → A.computable_with_exp_bound} {j : Fin n}
  {K : ℕ} {N : Fin (K + 2) → ℤ} {s : A.computable_with_exp_bound} {E : zmod_equidistribution_main A n P (𝒜 ⊕ 𝒜)} {u y : Fin (K + 2) → (A.project_x P).M.F} {x : (A.project_x P).M.F}
  {e : ℝ} (hP : P ∈ S.W) (pair_AD_satisfies : uniform_random_variable fun ω α => E α ω) (frame : matrix_nonsingularity_mod_p P (half_module w 0))
  (inj : Function.Injective fun v => (N v : ZMod P.1)) (unit : ∀ v, IsUnit (P.2 s - (N v : witt_vector_over_Zp P.1)))
  (hd : ∀ v, dist (y v) (S.scaled_y0 (half_module w (N v)) (indicator_pair_function j) P E) ≤ e) (hu : ∀ v, dist (u v) (weight_nnratio v • y v) ≤ 2)
  (hx : dist x (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) u (constant_term_to_one_point (P.2 s))) ≤ 1)
include hP pair_AD_satisfies frame inj unit hd hu hx

theorem distance_bound_approximation_lattice_weighted_bounds : dist x ((∑ v : Fin (K + 2), weight_nnratio v) • S.scaled_y0 (half_module w s) (indicator_pair_function j) P E) ≤
    (2 + K / 2) * e + (1 + 2 * (K + 2) + √(2 * S.κ)) := by
  have exact := (S.cont P hP).fibre E _ j K N weight_nnratio (P.2 s) pair_AD_satisfies frame inj unit (if_pos (by simp)) (if_pos (by simp))
    fun v => by unfold weight_nnratio; split_ifs <;> norm_num
  simp only [← map_intCast P.2, ← matrix_tagged_weight_decomposition_identity] at exact
  have realized_L_lipschitz := (dist_and_weight_bound (A.project_x P).mass P.1 (N := fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (shear_update_and_product_bounds.zmod_to_algebraic_closure_injective.comp inj) u
    (fun v => weight_nnratio v • S.scaled_y0 (half_module w (N v)) (indicator_pair_function j) P E) (constant_term_to_one_point (P.2 s))).1
  have sum : ∑ v, dist (u v) (weight_nnratio v • S.scaled_y0 (half_module w (N v)) (indicator_pair_function j) P E) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (weight_nnratio v : ℝ) * e + 2) fun v _ => ?_).trans_eq ?_
    · have triangular_map := dist_triangle (u v) (weight_nnratio v • y v) (weight_nnratio v • S.scaled_y0 (half_module w (N v)) (indicator_pair_function j) P E)
      rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure] at triangular_map
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (weight_nnratio v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, weight_nnratio_sum]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (realized_L_lipschitz.trans sum)) exact).trans_eq (by ring))

theorem radius_bound_inequality (sup_icIci_family : midpoint_distance_bound_sieve_bilinear_intersection_axioms) {r ρ : ℝ} (poly_f : 0 < r) (he : 2 * e ≤ r) (hy : ∀ v, poly_resultant (y v) = ρ)
    (hr : ∀ t, poly_resultant (S.scaled_y0 (half_module w t) (indicator_pair_function j) P E) = r ∧ (S.scaled_y0 (half_module w t) (indicator_pair_function j) P E).step_mean = 0) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - S.κ ≤ poly_resultant x.shift_by_neg_mean * r := by
  have hm : entropy_decomposition_determinant.top_val ((A.project_x P).M.Sub Unit) = 1 := (A.project_x P).mass
  have def_X := (S.cont P hP).def_X E _ (indicator_pair_function j) (fun _ : Unit => false) (fun _ => true) (K + 2) N u (P.2 s) pair_AD_satisfies frame
    (by rintro (_ | _) (_ | _) h <;> simp_all) (fun _ => false_true_indicator_interleave j) inj unit
  simp only [← map_intCast P.2, ← matrix_tagged_weight_decomposition_identity, sub_rank_eq_card, Finset.univ_unique, Finset.sum_singleton] at def_X
  have sum_bound_2 : ∑ v, r * (r - dist (u v) (S.scaled_y0 (half_module w (N v)) (indicator_pair_function j) P E)) - S.κ ≤
      inner_product_form (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) u (constant_term_to_one_point (P.2 s))) (S.scaled_y0 (half_module w s) (indicator_pair_function j) P E) :=
    (hr 0).1 ▸ def_X
  have pair_from_finset := metric_sum_lower_bound_lattice_weighted_bounds_2 sup_icIci_family poly_f he (fun v => (hr (N v)).1) hy hd hu
  have of_target := bregman_one_sided_lipschitz (S.scaled_y0 (half_module w s) (indicator_pair_function j) P E)
    (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) u (constant_term_to_one_point (P.2 s))) x
  have cs := (abs_le.1 (inner_le_norm_mul_norm_normed_cone_structure_2 x.shift_by_neg_mean (S.scaled_y0 (half_module w s) (indicator_pair_function j) P E).shift_by_neg_mean)).2
  have c₂ := mul_le_mul_of_nonneg_left ((step_function_structure_entropy_decomposition_determinant.projective_height_bound hm _).trans_eq (hr s).1) (norm_nonneg_normed_cone_structure_2 x.shift_by_neg_mean)
  rw [step_function_structure_entropy_decomposition_determinant.proj_bilinear_subtraction hm, (hr s).2, mul_zero, sub_zero, dist_symm_normed_cone_structure] at cs
  rw [(hr s).1, dist_comm, dist_symm_normed_cone_structure] at of_target
  linarith [mul_le_mul_of_nonneg_left hx poly_f.le]
end lattice_weighted_bounds
open lattice_weighted_bounds

theorem implication_chain_concludes : hypothesis_chain_main := by
  intro density_zero_filter house point move box_existence_main prop_chain_c_sieve sup_icIci_family finish A n L hN 𝒜 _ _ z z' w j u D c ok distance_p1X_2L u0 hu lift Z indexed_family_indep
  have zero : (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0) : Bool → 𝒜 ⊕ 𝒜 → A.computable_with_exp_bound) = half_module w 0 := by
    funext b l
    cases b <;> cases l <;> simp [half_module]
  rw [zero] at lift
  obtain ⟨y, ⟨fin, approximation_step_frobenius_approximation_convergence, hD⟩, rep⟩ := lift Z indexed_family_indep
  obtain ⟨K, un⟩ : ∃ K, lifting_hypotheses L K := ⟨_, valuation_two_three_p hN⟩
  have M := density_zero_filter L.S
  have card : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast ok.card
  have param_bound_2 : (c : ℝ) ≤ L.U := by exact_mod_cast ok.complexity_card_filter
  have pi_ne_zero_3 := hN.normalized_squared_norm.1
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have flat_case_split : L.S.good_tuple_structure_truncated_gauge_approximation Z L.π := fun P hP => ((box_existence_main Z _ L.x indexed_family_indep).1 L.S ok.sigma_tendsto_at_top P hP).imp fun E h => ⟨h.1, h.2.trans
    ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.normalized_squared_norm.1)⟩
  obtain ⟨N, norm_times_unit⟩ : ∃ N : Fin (K + 2) → ℤ, ∀ v : Fin (K + 2), N v = -(((v : ℕ) : ℤ) + 1) := ⟨_, fun _ => rfl⟩
  have neg : ∀ v, N v < 0 := fun v => by rw [norm_times_unit]; omega
  have le : ∀ v, |N v| ≤ (K + 2 : ℕ) := fun v => by
    have := v.2
    rw [abs_of_neg (neg v), norm_times_unit]
    omega
  have sieve_swap_invariance : ∀ v, ∃ g : exists_renaming_subgroup, twisted_all_steps_in_complement (transformed_process g Z) (canonical_choice (fun x => x + shift (N v) x) Z) L.π := fun v => by
    refine ((box_existence_main Z _ L.x indexed_family_indep).2 (Set.range Sum.inl) (shift (N v)) ?_ ?_ ?_).imp fun g h => le_trans h
      ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.normalized_squared_norm.2)
    · rintro (α | α) x x' h
      · exact congrArg (N v * ·) (h (.inr α) (by simp))
      · rfl
    · rintro x (α | α) h
      · simp at h
      · rfl
    · rintro x hx (α | α)
      · have h₁ : |(N v : ℝ)| ≤ Real.exp L.x := le_trans (by exact_mod_cast le v) un.range.2.2.1
        simp only [shift, Sum.elim_inl, Int.cast_mul, abs_mul]
        refine (mul_le_mul h₁ (hx (.inr α)) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp, Sum.elim_inr]
        linarith [distance_p1X_2L α]
      · simpa [shift] using (Real.exp_pos _).le
  choose g off using sieve_swap_invariance
  have finsupp_from_box : ∀ v : Fin (K + 2), ∃ y', A.equivariant_module L.ρ (weight_nnratio v * A.D y) y' ∧ dist y' (weight_nnratio v • y) ≤ 2 := fun v => by
    unfold weight_nnratio
    split_ifs
    · exact ⟨y, ⟨fin, approximation_step_frobenius_approximation_convergence, by simp⟩, by simp⟩
    · obtain ⟨y', f, l, d, of_target⟩ := A.approximate_scalar_multiple_existence fin approximation_step_frobenius_approximation_convergence.exists_bounded 2⁻¹
      refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := L.ρ) ?_))), d⟩, of_target⟩
      · have : (4 : ℝ) ≤ L.ρ := by exact_mod_cast un.range.2.2.2
        rw [Nat.cast_sub (by have := un.range.2.2.2; omega)]
        push_cast
        linarith
      · have := un.range.2.2.2
        omega
  choose p obj of_target using finsupp_from_box
  obtain ⟨C⟩ := L.S.f_is_additive.def_X.sieve_bilinear_field (K + 2) L.ρ (K + 2) N (fun v => g v • p v)
    (fun v v' h => Fin.ext (by rw [norm_times_unit, norm_times_unit] at h; omega)) le (by omega)
    fun v => ⟨(obj v).1.map_scalar_mult _, asymptotic_bounds_and_scaling.group_action_preserves_predicate (obj v).2.1 _⟩
  have h_sum_d_bound : ∑ v, A.D (g v • p v) ≤ (2 + K / 2) * (D + c * L.h) := by
    refine (Finset.sum_le_sum fun v _ => (A.degree_invariant_under_torsor (g v) (obj v).1).trans_le (obj v).2.2).trans ?_
    rw [← Finset.sum_mul, weight_nnratio_sum]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  have ne : ∀ v, (u : A.computable_with_exp_bound) ≠ N v := fun v h => by
    have : (u : ℤ) = N v := by exact_mod_cast h
    have := neg v
    omega
  have u1 : (0 : ℝ) < u := by exact_mod_cast u0
  have log_house_le_l : height_bound_monomial_system.log_house (u : A.computable_with_exp_bound) ≤ L.J := by
    have := (house (0 : A.computable_with_exp_bound) 0).2.2.2.2.2.2.1 u L.J ((Real.log_natCast_nonneg u).trans hu)
      (by simpa using (Real.log_le_iff_le_exp u1).1 hu)
    rwa [Int.cast_natCast] at this
  have ch := mul_le_mul_of_nonneg_right param_bound_2 un.height.1
  have red := prop_chain_c_sieve L.S C u _ (2 * L.J) ne un.range.2.1 (le_trans (add_le_add (h_sum_d_bound.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ L.top by linarith [ok.ht, un.height.2.1]) (by positivity))) le_rfl) un.height.2.2.2) (by linarith [un.sieve_constant.2.1])
  have good := M.mono (M.and rep red) (m' := ((c + 1 : ℕ) : ℝ) * L.μ₁) (by rw [Nat.cast_succ c]; linarith [un.sieve_constant.1]) fun _ _ h => h
  have pair_from_finset : ∀ P ∈ L.S.W, L.S.approx_with_error_bound P Z (half_module w 0) (indicator_pair_function j) y (c * L.ε) (100 * L.π) → ∀ E,
      good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (∀ v, dist (A.fiber_map_x P (g v • y)) (L.S.scaled_y0 (half_module w (N v)) (indicator_pair_function j) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.fiber_map_x P (g v • p v)) (weight_nnratio v • A.fiber_map_x P (g v • y)) ≤ 2 := fun P hP h E hE =>
    ⟨fun v => ((move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g v) _ indexed_family_indep.1 (off v) (shift_orthogonality_condition w (N v))).2 E
      ⟨hE.1, hE.2.trans (by linarith)⟩, fun v => by
      rw [← masking_structure.proj_smul_x, show (weight_nnratio v • g v • y : A.M.F) = g v • weight_nnratio v • y from (A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul _ _ _).symm]
      refine ((masking_structure.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, _root_.dist_smul]
      exact of_target v⟩
  have frames : ∀ P ∈ L.S.W, matrix_nonsingularity_mod_p P (half_module w 0) → ∀ t, matrix_nonsingularity_mod_p P (half_module w t) := fun P hP f t => by
    obtain ⟨E, hE⟩ := flat_case_split P hP
    have := ((point L.S P _ E hP f hE.1).shear_map (fun _ : Unit => false) (fun _ => true) (fun _ => t)
      ⟨fun _ _ _ => rfl, by simp⟩).1
    rwa [show modified_weights (fun _ : Unit => false) (fun _ => true) (fun _ => t) (half_module w 0) = half_module w t by
      funext b l; cases b <;> cases l <;> simp [half_module, modified_weights]] at this
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, k = ∑ v : Fin (K + 2), weight_nnratio v := ⟨_, rfl⟩
  have eval2_hom_from_base : (k : ℝ) = 2 + K / 2 := by rw [hk, NNReal.coe_sum, weight_nnratio_sum]
  have valuation_subring_triple_property : ∀ P ∈ L.S.W, L.S.approx_with_error_bound P Z (half_module w 0) (indicator_pair_function j) y (c * L.ε) (100 * L.π) ∧
      Function.Injective (fun v => (N v : ZMod P.1)) ∧ (∀ v, IsUnit (P.2 u - (N v : witt_vector_over_Zp P.1))) ∧ dist (A.fiber_map_x P (C.ef u))
        (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (fun v => A.fiber_map_x P (g v • p v)) (constant_term_to_one_point (P.2 u))) ≤ 1 → ∀ E, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      dist (A.fiber_map_x P (C.ef u)) (k • L.S.scaled_y0 (half_module w u) (indicator_pair_function j) P E) ≤ k * (c * L.ε + L.ε / 2) :=
    fun P hP h E hE => by
      have := distance_bound_approximation_lattice_weighted_bounds (x := A.fiber_map_x P (C.ef u)) (s := (u : A.computable_with_exp_bound)) hP hE.1 h.1.1 h.2.1 h.2.2.1
        (pair_from_finset P hP h.1 E hE).1 (pair_from_finset P hP h.1 E hE).2 h.2.2.2
      rw [eval2_hom_from_base, hk]
      linarith [un.valuation_subring_triple_property.2.2]
  have height : A.D (C.ef u) ≤ k * (D + L.κ₁ * Real.log u + (c + 1 : ℕ) * L.h) := by
    obtain ⟨P, hP, h, inj, unit, hx⟩ := M.sieve_bilinear_field good
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by push_cast; linarith) un.sieve_constant.2.2.2) un.sieve_constant.2.2.1)
    obtain ⟨E, h_disjoint_surj_2⟩ := flat_case_split P hP
    have hE : good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E (90 * L.π) := ⟨h_disjoint_surj_2.1, h_disjoint_surj_2.2.trans (by linarith)⟩
    have hx := hx.trans un.valuation_subring_triple_property.2.1
    have hm : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.top_val
    have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) un.valuation_subring_triple_property.1.le
    have main_bound_on_absolute_value := kappa_bound_via_indicator j L.S
    obtain ⟨existence_algebraic_additive_map, lo, small, G₁, G₂⟩ := un.power_param (kernel_induced_distance L.S (indicator_pair_function j) 0) _ (Real.sqrt_nonneg _) e0 (mul_le_mul_of_nonneg_right param_bound_2 un.valuation_subring_triple_property.1.le)
      main_bound_on_absolute_value.1 (main_bound_on_absolute_value.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ok.sum 2)
        (mul_nonneg (Nat.cast_nonneg _) L.S.kappa_nonneg)))
    have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (indicator_pair_function j) (indicator_pair_function j)).2
    have indicator_weighted_sum_circuit_complexity_encoding : ∀ (a : exists_renaming_subgroup) (x : A.M.F), poly_resultant (a • x) = poly_resultant x := fun a x =>
      (pow_left_inj₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _) two_ne_zero).1 (by rw [← dist_self_eq_norm_sq, ← dist_self_eq_norm_sq]; exact A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_distance_admissible_group_action a x x)
    have poly_f := (half_pos existence_algebraic_additive_map).trans_le lo
    have low := radius_bound_inequality hP hE.1 h.1 inj unit (pair_from_finset P hP h E hE).1 (pair_from_finset P hP h E hE).2 hx sup_icIci_family poly_f small
      (fun v => (masking_structure.map_preserves_lattice_configuration_box_element_4 P _).trans (indicator_weighted_sum_circuit_complexity_encoding _ y)) fun t => ⟨(hr t).1, (hr t).2.1⟩
    have T_r_determine_point : poly_resultant (A.fiber_map_x P (C.ef u)).shift_by_neg_mean = poly_resultant (C.ef u).shift_by_neg_mean := by
      rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, masking_structure.map_preserves_lattice_configuration_box_element_3, ← masking_structure.proj_translation, masking_structure.map_preserves_lattice_configuration_box_element_4, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean]
    have up : poly_resultant (C.ef u).shift_by_neg_mean ≤ k * (kernel_induced_distance L.S (indicator_pair_function j) 0 + (c * L.ε + L.ε / 2)) := by
      have triangular_map : poly_resultant (A.fiber_map_x P (C.ef u)) ≤ _ + normed_smul_metric_space.poly_resultant (k • L.S.scaled_y0 (half_module w u) (indicator_pair_function j) P E) :=
        dist_triangle (A.fiber_map_x P (C.ef u)) (k • L.S.scaled_y0 (half_module w u) (indicator_pair_function j) P E) 0
      rw [masking_structure.map_preserves_lattice_configuration_box_element_4, norm_smul_normed_cone_structure, (hr u).1] at triangular_map
      linarith [step_function_structure_entropy_decomposition_determinant.projective_height_bound hm (C.ef u), valuation_subring_triple_property P hP ⟨h, inj, unit, hx⟩ E hE]
    have polynomial_norm_bound_matrix_norm_nilpotence_and_rational_coeffi : ∑ v, poly_resultant (g v • p v).shift_by_neg_mean ≤ (2 + K / 2) * poly_resultant y + 2 * (K + 2) := by
      refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (weight_nnratio v : ℝ) * poly_resultant y + 2) fun v _ => ?_).trans_eq ?_
      · have triangular_map : poly_resultant (p v) ≤ _ + normed_smul_metric_space.poly_resultant (weight_nnratio v • y) := dist_triangle (p v) (weight_nnratio v • y) 0
        rw [norm_smul_normed_cone_structure] at triangular_map
        linarith [step_function_structure_entropy_decomposition_determinant.projective_height_bound hm (g v • p v), indicator_weighted_sum_circuit_complexity_encoding (g v) (p v), of_target v]
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, weight_nnratio_sum]
        simp
        ring
    rw [T_r_determine_point] at low
    have drop_first_var_aeval := L.S.kappa_nonneg
    have power_param := product_bound_via_chain (S := ∑ v, poly_resultant (g v • p v).shift_by_neg_mean) (norm_nonneg_normed_cone_structure_2 _) k.coe_nonneg (by linarith [un.valuation_subring_triple_property.1]) existence_algebraic_additive_map lo up
      (by linarith [mul_le_mul_of_nonneg_right polynomial_norm_bound_matrix_norm_nilpotence_and_rational_coeffi poly_f.le]) (by positivity) G₁ G₂
    have law := L.S.f_is_additive.def_X.power_param C u u0 neg
    have := mul_le_mul_of_nonneg_left power_param (Real.log_natCast_nonneg u)
    have one := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 + K / 2 by linarith) un.height.1
    rw [eval2_hom_from_base] at this ⊢
    push_cast at law ⊢
    have err := un.height.2.2.1
    push_cast at err
    linarith
  obtain ⟨y', obj', aeval_support_subset_expansion⟩ := finish L hN Z Z id (half_module w u) (half_module w u) (indicator_pair_function j) (C.ef u) 1 k _ (c * L.ε + L.ε / 2) _
    (by rw [← NNReal.coe_pos, eval2_hom_from_base]; positivity) (L.S.f_is_additive.def_X.height C u ne).1 height
    (M.mono good le_rfl fun P hP h => ⟨frames P hP h.1.1 u, fun E hE => by
      rw [algebraic_cocycle_data.scaled_y0, (L.S.cont P hP).construct_jacket_instance.smul E _ k _ hE.1 (frames P hP h.1.1 u)]
      exact valuation_subring_triple_property P hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans un.valuation_subring_triple_property.2.1⟩ E hE⟩) flat_case_split indexed_family_indep.1
    (le_trans (show probability_x (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [probabilistic_independence_bounds.probability_x]) pi_ne_zero_3.le)
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y', obj', ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring] at aeval_support_subset_expansion

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
