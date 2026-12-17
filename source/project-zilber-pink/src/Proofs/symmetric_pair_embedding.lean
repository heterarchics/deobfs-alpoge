import Proofs.symmetric_map_von_mangoldt
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def symmetric_pair_matrix {G : ℕ} (a n : Fin G) : triplet_structure G := single a n 1 + single n a 1
theorem symmetric_pair_is_symm {G : ℕ} (a n : Fin G) : (symmetric_pair_matrix a n).IsSymm := by
  rw [symmetric_pair_matrix, IsSymm, transpose_add, transpose_single, transpose_single, add_comm]

theorem tag_of {M L : ℕ} (hL : 0 < L) (h : M ∣ L) : ∃ ι : separating_model_data g M → separating_model_data g L, ∀ (T : triplet_structure (g + r)) o c,
    co M T (o, c) = co L T (o, ι c) := by
  obtain ⟨q, rfl⟩ := h
  have hq : 0 < q := Nat.pos_of_mul_pos_left hL
  have e : ∀ a : ℕ, ((a * q : ℕ) : ℚ) / (M * q : ℕ) = (a : ℚ) / M := fun a => by
    push_cast
    exact mul_div_mul_right _ _ (by exact_mod_cast hq.ne')
  exact ⟨fun c i => ⟨c i * q, Nat.mul_lt_mul_of_pos_right (c i).2 hq⟩, fun T o c => by simp only [co, e]⟩

theorem theta_equivariance (choice_q_H_pi_bound : symplectic_action_axiom) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) {γ : multiplicative_submultiplicative (g + r)} (hγ : fixes_low_vectors γ) : ∃ γ₀ : multiplicative_submultiplicative g, γ₀.1 = submatrix_top_left_sum_type γ.1 ∧
    ∀ T ∈ extended_siegel_domain g r, delta_i (multiplicative_action_instance γ.1 T) = multiplicative_action_instance γ₀.1 (delta_i T) ∧ multiplicative_action_instance γ₀.1 (delta_i T) ∈ symm_implies g ∧ (den γ.1 T).det ≠ 0 ∧
      (den γ₀.1 (delta_i T)).det ≠ 0 ∧ (∀ i a, den γ.1 T (Fin.natAdd g i) a = (1 : triplet_structure (g + r)) (Fin.natAdd g i) a) ∧
      ∀ a b, den γ.1 T (Fin.castAdd r a) (Fin.castAdd r b) = den γ₀.1 (delta_i T) a b := by
  obtain ⟨q_bracket_bound, γ₀, -, -, pm_identity, -⟩ := (double_poly_map g r).2.2.1 γ hγ
  obtain ⟨matrix_right_inverse, -, matrix_left_inverse⟩ := (double_poly_map g r).1 ℚ
  obtain ⟨γ', h1, b, c, h2, h3⟩ := (matrix_right_inverse _).1 q_bracket_bound
  have h5 : γ' = omega_is_good γ₀.1 := by rw [← (matrix_left_inverse γ' h1 b c).1, ← h3, pm_identity]; rfl
  subst h5
  have row : ∀ i x, γ.1 (.inr (Fin.natAdd g i)) x = (1 : matrix_over (g + r) ℤ) (.inr (Fin.natAdd g i)) x := fun i x => by
    obtain ⟨x, rfl⟩ := (g_inverse_lipschitz g r).surjective x
    have h4 := congrFun (congrFun h3 (g_inverse_lipschitz g r (.inr (.inr i)))) (g_inverse_lipschitz g r x)
    change γ.1 (g_inverse_lipschitz g r (.inr (.inr i))) _ = (1 : matrix_over (g + r) ℤ) (g_inverse_lipschitz g r (.inr (.inr i))) _
    apply Int.cast_injective (α := ℚ)
    refine h4.trans ?_
    simp only [six_zero_instance, fromBlocks_2, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq]
    rcases x with x | x | x <;> simp [Matrix.one_apply]
  have col : ∀ a j, γ.1 (.inr a) (.inl (Fin.natAdd g j)) = 0 := fun a j => by
    simpa [low] using congrFun (hγ j) (.inr a)
  refine ⟨γ₀, pm_identity, fun T hm => ?_⟩
  have hτ : delta_i T ∈ symm_implies g := hm.2
  have d := (((choice_q_H_pi_bound g).2.1 γ₀).2 _ hτ).1
  refine ⟨?_, ?_, by rwa [(ad_J_is_idempotent_cubed g r).2.2.1 γ hγ, ← pm_identity], d, fun i a => ?_, fun a b => ?_⟩
  · obtain ⟨a1, a2, -⟩ := (ad_J_is_idempotent_cubed g r).1 T hm
    rw [(choice_q_H_pi_bound g).1]
    conv_lhs => rw [(choice_q_H_pi_bound _).1, h3, ← a1, ((ad_J_is_idempotent_cubed g r).2.1 _ hτ _ _ a2).2.2.2.2 _ h1 b c h2]
    ext i j
    simp [delta_i, scaled_y0]
  · rw [(choice_q_H_pi_bound g).1]
    exact (((choice_q_H_pi_bound g).2.2.2 _ h1).2 _ hτ).1
  · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, row, Matrix.one_apply]
  · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, col, pm_identity, submatrix_top_left_sum_type, delta_i]

theorem instance_symmetric_maps_and_von_mangoldt_structure : main_hypothesis_chain_good_uniformization_hypotheses := by
  intro choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed delta_eq_difference galois_analytic_div bound_iterated graded_alg_hom_iterated max_bound_bounded_arithmetic_instances_3_2 h_exp_size_bound g r M L c 𝒯 good hM h2 hL c₀ y k
  have B := graded_alg_hom_iterated g r L c 𝒯 good
  obtain ⟨op, -, 𝓗, hH, -, -, co_intertwining, -⟩ := max_bound_bounded_arithmetic_instances_3_2 g r
  obtain ⟨ι, hι⟩ := tag_of (g := g) (r := r) good.compatible_structure_canonical_family.1 ((dvd_pow_self M two_ne_zero).trans hL)
  have nu : ∀ T ∈ extended_siegel_domain g r, co M T (none, c₀) = rational_theta_series M (delta_i T) c₀ :=
    fun T hT => (((bound_iterated g r).1 T hT).2.2.2 M (none, c₀)).2
  have relation_monotone_zero_level : ∀ v ∈ evaluation_structure_derivation_wronskian_galois_invariance g r, rational_theta_series M (delta_i (sym v)) c₀ ≠ 0 → ∀ κ,
      DifferentiableAt ℂ (fun x => F.proportional_entries_from (co M) (none, c₀) (sym x) κ) v := fun v boolean_component_weight h0 κ =>
    (AnalyticAt.div (g := fun v => co M (sym v) (none, c₀)) (((hH _).1 (co_intertwining M κ)).1 v boolean_component_weight)
      (((hH _).1 (co_intertwining M (none, c₀))).1 v boolean_component_weight) ((nu _ boolean_component_weight).trans_ne h0)).differentiableAt
  have st : ∀ γ ∈ star_preserves_lie_bracket g r L, ∀ v ∈ evaluation_structure_derivation_wronskian_galois_invariance g r, sym (extend_action γ v) = multiplicative_action_instance γ.1 (sym v) ∧ extend_action γ v ∈ evaluation_structure_derivation_wronskian_galois_invariance g r ∧
      ∃ s : ℂ, s ≠ 0 ∧ co L (multiplicative_action_instance γ.1 (sym v)) = s • co L (sym v) ∧
        ∀ κ, co M (sym (extend_action γ v)) κ = s * co M (sym v) κ := fun γ hγ v boolean_component_weight => by
    obtain ⟨p1, p2⟩ := (B.mem γ).1 hγ
    obtain ⟨γ₀, -, h⟩ := theta_equivariance choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed p1
    obtain ⟨a1, a2, a3, -⟩ := h _ boolean_component_weight
    have e := ((delta_eq_difference _ v).2 γ a3).2.1
    obtain ⟨s, s0, s1⟩ := p2 _ boolean_component_weight
    refine ⟨e, ⟨sym_preserves_symmetry _, ?_⟩, s, s0, s1, fun κ => ?_⟩
    · change delta_i _ ∈ _
      rwa [e, a1]
    · rw [e, ← Prod.mk.eta (p := κ), hι, hι, s1]; rfl
  refine ⟨fun γ hγ => ?_, fun v boolean_component_weight h0 hk hw => ?_, ?_⟩
  · obtain ⟨γ₀, q, h⟩ := theta_equivariance choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed ((B.mem γ).1 hγ).1
    obtain ⟨ε, e1, e2, g_inverse_lipschitz⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ approx_mod_integer (2 * M ^ 2) γ₀.1 (ε • 1) ∧ (0 < r → ε = 1) := by
      have d : ((2 * M ^ 2 : ℕ) : ℤ) ∣ (2 * L : ℕ) := Int.natCast_dvd_natCast.2 (mul_dvd_mul_left 2 hL)
      rcases (B.gamma_component_divisibility γ hγ).1 with h1 | ⟨h0, h1⟩
      · exact ⟨1, .inl rfl, fun i j => d.trans (by rw [q, one_smul]; exact h1 i j), fun _ => rfl⟩
      · exact ⟨-1, .inr rfl, fun i j => d.trans (by rw [q, neg_one_smul]; exact h1 i j), fun h => absurd h0 h.ne'⟩
    refine ⟨ε, by rcases e1 with rfl | rfl <;> simp, fun v boolean_component_weight h0 => ?_⟩
    obtain ⟨a1, -, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := h _ boolean_component_weight
    obtain ⟨s1, s2, s, s0, -, cancellation_mod_three⟩ := st γ hγ v boolean_component_weight
    have n0 : rational_theta_series M (delta_i (sym (extend_action γ v))) c₀ ≠ 0 := by
      rw [← nu _ s2, cancellation_mod_three, nu _ boolean_component_weight]; exact mul_ne_zero s0 h0
    ext a b
    rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    induction b using Fin.addCases with
    | left b =>
      induction a using Fin.addCases with
      | left a =>
        have t1 : sym (restrict_upper (delta_i (sym v))) = delta_i (sym v) := sym_is_symm_inv boolean_component_weight.2.1
        have t2 := congrFun ((h_exp_size_bound g M hM h2).2 γ₀ ε e1 e2 (restrict_upper (delta_i (sym v))) (by
          change sym _ ∈ symm_implies g
          rw [t1]; exact boolean_component_weight.2) c₀ (y b)) a
        rw [((delta_eq_difference _ _).2 γ₀ (by rwa [t1])).2.1, t1, ← a1, ← s1] at t2
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at t2
        simp only [structure_jordan_hom_data, of_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, mul_zero,
          Finset.sum_const_zero, add_zero, iterate_ack_four_le_ack_six, ← mul_div_assoc, ← Finset.sum_div]
        rw [div_eq_div_iff n0 h0]
        linear_combination t2
      | right a =>
        simp only [ackermann_bound_by_A]
        rw [← Matrix.mul_apply, Matrix.one_mul]
        simp only [structure_jordan_hom_data, of_apply, Fin.addCases_left, Fin.addCases_right, mul_zero]
    | right i =>
      simp only [structure_jordan_hom_data, of_apply, Fin.addCases_right, g_inverse_lipschitz i.pos, Int.cast_one, one_mul]
      generalize ((some ⟨(i, i), le_rfl⟩, k i) : coefficient_sum_type g r M) = κ
      have t1 : (fun x => F.proportional_entries_from (co M) (none, c₀) (sym x) κ) =ᶠ[𝓝 v]
          (fun x => F.proportional_entries_from (co M) (none, c₀) (sym x) κ) ∘ extend_action γ :=
        (op.eventually_mem boolean_component_weight).mono fun x hx => by
          obtain ⟨-, -, s, s0, -, cancellation_mod_three⟩ := st γ hγ x hx
          simp only [Function.comp_apply, F.proportional_entries_from, cancellation_mod_three, mul_div_mul_left _ _ s0]
      have t2 : ∑ x, den γ.1 (sym v) a x • restrict_upper (symmetric_pair_matrix x (Fin.natAdd g i)) =
          restrict_upper ((den γ.1 (sym v))ᵀ * symmetric_pair_matrix a (Fin.natAdd g i) * den γ.1 (sym v)) := by
        generalize den γ.1 (sym v) = j at ackermann_bound_by_A
        funext p
        simp only [Finset.sum_apply, Pi.smul_apply, restrict_upper, symmetric_pair_matrix, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
          smul_eq_mul, mul_add, Finset.sum_add_distrib, single_eq_single_vecMulVec_single, mul_vecMulVec, vecMulVec_mul,
          vecMulVec_apply]
        simp [ackermann_bound_by_A, Pi.single_apply, Matrix.one_apply, eq_comm]
      have sum_bounded_by_next_growth := galois_analytic_div _ γ v (restrict_upper ((den γ.1 (sym v))ᵀ * symmetric_pair_matrix a (Fin.natAdd g i) * den γ.1 (sym v))) a3
      have u := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 a3)
      have u' : IsUnit (den γ.1 (sym v))ᵀ := by rwa [Matrix.isUnit_transpose]
      rw [sym_is_symm_inv (by rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, (symmetric_pair_is_symm _ _).eq,
        Matrix.mul_assoc]), u.mul_left_inj, u'.mul_right_inj] at sum_bounded_by_next_growth
      have opaque_implication_3 := congrArg (fderiv ℂ (fun x => F.proportional_entries_from (co M) (none, c₀) (sym x) κ) v) t2
      simp only [map_sum, map_smul, smul_eq_mul] at opaque_implication_3
      refine Eq.trans ?_ opaque_implication_3.symm
      rw [t1.fderiv_eq, fderiv_comp v (relation_monotone_zero_level _ s2 n0 κ) ((delta_eq_difference _ v).2 γ a3).1.differentiableAt,
        ContinuousLinearMap.comp_apply, ← sym_inv_x (fderiv ℂ (extend_action γ) v _), sum_bounded_by_next_growth]
      rfl
  · have t1 : ∀ i' i : Fin r, structure_jordan_hom_data M c₀ y k v (Fin.natAdd g i') (Fin.natAdd g i) =
        F.proportional_entries_from (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) * (2 * Real.pi * I * (symmetric_pair_matrix i' i i i / 2)) := by
      intro i' i
      have e : ∀ t : ℂ, F.proportional_entries_from (co M) (none, c₀) (sym (v + t • restrict_upper (symmetric_pair_matrix (Fin.natAdd g i') (Fin.natAdd g i))))
          (some ⟨(i, i), le_rfl⟩, k i) = F.proportional_entries_from (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) *
            exp (2 * Real.pi * I * (symmetric_pair_matrix i' i i i / 2) * t) := fun t => by
        obtain ⟨-, a2, -, a_le_t_minus_invR_times_J_with_Q⟩ := (ad_J_is_idempotent_cubed g r).1 _ boolean_component_weight
        have ackermann_bound_by_A : t • symmetric_pair_matrix (Fin.natAdd g i') (Fin.natAdd g i) = corner_pair g (t • symmetric_pair_matrix i' i) := by
          have ne : ∀ (j : Fin r) (p : Fin g), Fin.natAdd g j ≠ Fin.castAdd r p := fun j p e =>
            Sum.inr_ne_inl (finSumFinEquiv.injective (a₁ := .inr j) (a₂ := .inl p) e)
          ext p q
          induction p using Fin.addCases <;> induction q using Fin.addCases <;>
            simp [corner_pair, symmetric_pair_matrix, Matrix.single_apply, ne, mul_add]
        obtain ⟨c1, c2, abs_le_one_cases, main_result_step_three, -⟩ := (ad_J_is_idempotent_cubed g r).2.1 (delta_i (sym v)) boolean_component_weight.2 (abs_ev (sym v)) _ (a2.add ((symmetric_pair_is_symm i' i).smul t))
        have V_intersect_E_trivial : (fun j => (fin_enum_to_poly_ring (some ⟨(i, i), le_rfl⟩) j : ℂ)) = Pi.single i 1 := funext fun j => by
          simp [fin_enum_to_poly_ring, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
        rw [sym_linear_symmetric_maps_and_von_mangoldt_structure, sym_is_symm_inv (symmetric_pair_is_symm _ _), ackermann_bound_by_A, a_le_t_minus_invR_times_J_with_Q, F.proportional_entries_from, F.proportional_entries_from, nu _ c1, nu _ boolean_component_weight, (((bound_iterated g r).1 _ c1).2.2.2 M _).1,
          (((bound_iterated g r).1 _ boolean_component_weight).2.2.2 M _).1, c2, abs_le_one_cases, main_result_step_three, V_intersect_E_trivial, ex, ex, div_mul_eq_mul_div _ (rational_theta_series M _ _), mul_assoc (box_sum_over_finite_set _ _ _ _),
          ← exp_add]
        congr 3
        simp
        ring
      have d1 := (relation_monotone_zero_level v boolean_component_weight h0 (some ⟨(i, i), le_rfl⟩, k i)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
        (((hasDerivAt_id (0 : ℂ)).smul_const (restrict_upper (symmetric_pair_matrix (Fin.natAdd g i') (Fin.natAdd g i)))).const_add v) (by simp)
      have d2 := ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * Real.pi * I * (symmetric_pair_matrix i' i i i / 2))).cexp).const_mul
        (F.proportional_entries_from (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i))).congr_of_eventuallyEq (.of_forall e)
      have d3 := d1.unique d2
      simp only [one_smul, id, mul_zero, exp_zero, mul_one, one_mul] at d3
      simp only [structure_jordan_hom_data, of_apply, Fin.addCases_right]
      exact d3
    have t2 : (structure_jordan_hom_data M c₀ y k v).submatrix finSumFinEquiv finSumFinEquiv = fromBlocks
        ((rational_theta_series M (delta_i (sym v)) c₀)⁻¹ • of fun j a => tau_shifted_sum (delta_i (sym v)) (fun i => ((y a i : ℕ) : ℂ) / M) j)
        ((structure_jordan_hom_data M c₀ y k v).submatrix (Fin.castAdd r) (Fin.natAdd g)) 0
        (diagonal fun i => F.proportional_entries_from (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) * (2 * Real.pi * I)) := by
      ext (a | a) (b | b)
      · simp [structure_jordan_hom_data, div_eq_inv_mul]
      · rfl
      · simp [structure_jordan_hom_data]
      · refine (t1 a b).trans ?_
        by_cases e : a = b
        · simp [e, symmetric_pair_matrix]
        · simp [e, symmetric_pair_matrix]
    rw [← det_submatrix_equiv_self finSumFinEquiv, t2, det_fromBlocks_zero₂₁, det_smul, det_diagonal]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) hw) (Finset.prod_ne_zero_iff.2 fun i _ =>
      mul_ne_zero (div_ne_zero (hk i) (by rwa [nu _ boolean_component_weight])) two_pi_I_ne_zero)
  · obtain ⟨e, e0, he⟩ := B.mono
    have n0 : 0 < e * Fintype.card (Equiv.Perm (separating_model_data g L)) := Nat.mul_pos e0 Fintype.card_pos
    refine ⟨_, n0, fun γ hγ v boolean_component_weight => ?_⟩
    obtain ⟨π, ζ, integer_matrix_one, -, total_scale⟩ := he γ ((B.mem γ).1 hγ).1
    obtain ⟨s₀, power_p_minus_one_in_closure, four_vector_interleave⟩ := total_scale _ boolean_component_weight
    obtain ⟨-, s2, s, -, s1, cancellation_mod_three⟩ := st γ hγ v boolean_component_weight
    have it : ∀ (j : ℕ) c, (s ^ e) ^ j * co L (sym v) (none, ((show Equiv.Perm (separating_model_data g L) from π none) ^ j) c) ^ e =
        (s₀ ^ e) ^ j * co L (sym v) (none, c) ^ e := fun j => by
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih =>
        intro c
        have h1 := congrArg (· ^ e) (four_vector_interleave (none, c))
        simp only [s1, Pi.smul_apply, smul_eq_mul, mul_pow, integer_matrix_one, mul_one] at h1
        rw [pow_succ' (s ^ e), pow_succ (show Equiv.Perm (separating_model_data g L) from π none), Equiv.Perm.mul_apply, mul_assoc, ih,
          mul_left_comm, h1, pow_succ, mul_assoc]
    have h1 := it (Fintype.card (Equiv.Perm (separating_model_data g L))) (ι c₀)
    rw [pow_card_eq_one, Equiv.Perm.one_apply, ← hι] at h1
    rw [← nu _ s2, ← nu _ boolean_component_weight, cancellation_mod_three, mul_pow]
    by_cases h0 : co M (sym v) (none, c₀) = 0
    · rw [h0, zero_pow (by omega), mul_zero, mul_zero]
    rw [pow_mul' s, pow_mul s, mul_right_cancel₀ (pow_ne_zero e h0) h1, pow_mul (det _), ← power_p_minus_one_in_closure, pow_mul' s₀,
      pow_right_comm]

end theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure
