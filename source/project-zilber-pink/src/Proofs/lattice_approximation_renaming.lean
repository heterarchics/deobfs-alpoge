import Proofs.lattice_approximation_construction_2
import Proofs.zmod_reduction_lift

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace renaming_approximation_bounds

theorem renaming_preserves_structure {q l : ℕ} {J : Finset pair_index_type_entropy_decomposition_determinant} (h : trace_JAJA q l ∈ J) : measurable_wrt (submodule_finite_support_basis q l) (coordinate_projection_probabilistic_independence_bounds J) :=
  kernel_distance_bounds.depends_on_implies_membership ((depends_on_singleton_modular_update_probability_3 q l).mono (by simpa using h))

theorem renaming_action_stability {g : equiv_relabeling_as_monodromy_matrix} {J : Finset pair_index_type_entropy_decomposition_determinant} (h : Renaming g.1 J) : measurable_wrt (loc_action g (coordinate_projection_probabilistic_independence_bounds J)) (coordinate_projection_probabilistic_independence_bounds J) :=
  fun ω ω' e => by
    have key := (kernel_distance_bounds.renaming_iff_fixed_and_preserves_agreement.1 h.action_preserves_membership).2 ω ω' fun n hn => congrFun e ⟨n, hn⟩
    exact funext fun n => key n.1 n.2

theorem decreasing_sequence_bound {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (left_kernel_of_one_minus_eps : 1 < J) (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (norm_inv_two_rat_le_one : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have pos : (0 : ℝ) < q (b + 1) := by exact_mod_cast (by linarith [norm_inv_two_rat_le_one (b + 1)] : 0 < q (b + 1))
      have tower_one_lower_bound : (1 : ℝ) < J ^ 45 := one_lt_pow₀ left_kernel_of_one_minus_eps (by norm_num)
      exact_mod_cast (show (q (b + 1) : ℝ) < q b by nlinarith)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | h
    · exact step.trans (ih h (by omega))
    · exact h ▸ step


theorem preimage_of_generated_element {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {q : ℕ → ℕ}
    [∀ i, NeZero (q i)] (c : chain_of_boxes n q) {I : Finset pair_index_type_entropy_decomposition_determinant} {u : W.M.F} {e m J : ℝ} (left_kernel_of_one_minus_eps : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (norm_inv_two_rat_le_one : ∀ i, 2 ≤ q i) (hI : ∀ i < n, c.name i ∈ I)
    (he : ∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e) (hm : m * J ^ 5 ≤ q n) :
    ∀ r ≤ n, ∃ γ : equiv_relabeling_as_monodromy_matrix, Renaming γ.1 (insert (c.name n) I) ∧ dist (γ • u) u ≤ r * e ∧
      (∀ k < n - r, loc_action γ (c.X k) = c.X k) ∧
      ∀ {Γ : Type} (T : saturation_set → Γ) (S : Γ → ℤ) (τ : equiv_relabeling_as_monodromy_matrix), Indep T (coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I)) →
        (∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m) → loc_action τ (coordinate_projection_probabilistic_independence_bounds I) = coordinate_projection_probabilistic_independence_bounds I →
        loc_action τ (c.X n) = coprimality_of_Z_up (c.X n) (S ∘ T) →
        probability_x (fun ω => loc_action τ (loc_action γ (c.X (n - r))) ω ≠ coprimality_of_Z_up (loc_action γ (c.X (n - r))) (fun ω => (p : ℤ) ^ r * S (T ω)) ω)
          ≤ r * J⁻¹ ^ 5 := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1, Renaming.one_2 _, by simp, fun k _ => rfl, fun T S τ _ _ _ h_inductive_result => ?_⟩
    refine (sieve_projection_bounds.density_monotone_equidistribution_zeta_properties_3 fun ω h => ?_).trans (le_of_eq (by simp [probability_x]) : probability_x (fun _ => False) ≤ _)
    apply h
    rw [Nat.sub_zero, kernel_distance_bounds.rename_one_is_identity, h_inductive_result]
    simp [coprimality_of_Z_up]
  | succ r ih =>
    intro hr
    obtain ⟨γ, gamma_bound_3, ih_component, h_gamma_composition, h_induction_result⟩ := ih (by omega)
    set k := n - (r + 1) with hk
    have main_result_q_submodule_and_formal_series : k < n := by omega
    have from_membership : n - r = k + 1 := by omega
    let i : Fin n := ⟨k, main_result_q_submodule_and_formal_series⟩
    let B := c.box i
    have box_dim : B.box_dim = c.idx k := (c.two_element_finset i).1
    have box_nat : B.box_nat = c.idx (k + 1) := (c.two_element_finset i).2
    have variable_inl : loc_action (B.g p) (c.X k) = coprimality_of_Z_up (c.X k) fun ω => (p : ℤ) * inv_apply_2 (c.X (k + 1)) ω := by
      have := B.variable_inl p
      rw [box_dim, box_nat] at this
      simpa using this
    have sub : ({trace_JAJA (q k) B.box_dim, trace_JAJA (q (k + 1)) B.box_nat} : Finset pair_index_type_entropy_decomposition_determinant) ⊆ insert (c.name n) I := by
      rw [box_dim, box_nat]
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact Finset.mem_insert_of_mem (hI k main_result_q_submodule_and_formal_series)
      · rw [Finset.mem_singleton.1 ha]
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact Finset.mem_insert_of_mem (hI (k + 1) h)
        · have : k + 1 = n := by omega
          rw [this]
          exact Finset.mem_insert_self _ _
    refine ⟨γ * B.g p, gamma_bound_3.mul ((B.project_all p).mono sub), ?_, fun k' hk' => ?_, ?_⟩
    · rw [mul_smul]
      have h1 : dist (γ • B.g p • u) (γ • u) = dist (B.g p • u) u := _root_.dist_smul γ _ _
      have h2 := he i
      calc dist (γ • B.g p • u) u ≤ dist (γ • B.g p • u) (γ • u) + dist (γ • u) u := dist_triangle _ _ _
        _ ≤ e + r * e := by linarith
        _ = ((r + 1 : ℕ) : ℝ) * e := by push_cast; ring
    · rw [kernel_distance_bounds.group_action_composition_probabilistic_independence_bounds]
      have kernel_nonzero : c.name k' ∉ ({trace_JAJA (q k) B.box_dim, trace_JAJA (q (k + 1)) B.box_nat} : Finset pair_index_type_entropy_decomposition_determinant) := by
        rw [box_dim, box_nat]
        have a1 := renaming_approximation_bounds.decreasing_sequence_bound left_kernel_of_one_minus_eps hq norm_inv_two_rat_le_one (show k' < k by omega) (by omega)
        have a2 := renaming_approximation_bounds.decreasing_sequence_bound left_kernel_of_one_minus_eps hq norm_inv_two_rat_le_one (show k' < k + 1 by omega) (by omega)
        have bound_iterated := norm_inv_two_rat_le_one k
        have k_leq_R_bound := norm_inv_two_rat_le_one (k + 1)
        intro hmem
        rcases Finset.mem_insert.1 hmem with h | h
        · have := congrArg Prod.fst h
          simp only [chain_of_boxes.name, trace_JAJA] at this
          omega
        · have := congrArg Prod.fst (Finset.mem_singleton.1 h)
          simp only [chain_of_boxes.name, trace_JAJA] at this
          omega
      rw [Renaming.renaming_fixes_independent_probabilistic_independence_bounds (B.project_all p) (Finset.disjoint_singleton_right.2 kernel_nonzero) (depends_on_singleton_modular_update_probability_3 _ _)]
      exact h_gamma_composition k' (by omega)
    · intro Γ T S τ hT hS h_height_bound_20 h_inductive_result
      set Y := loc_action γ (c.X (k + 1)) with hY
      have reindexed_eq : loc_action γ (c.X k) = c.X k := h_gamma_composition k (by omega)
      have h_tau_fixed : loc_action τ (c.X k) = c.X k := stabilizer_preserves_compatible h_height_bound_20 (renaming_approximation_bounds.renaming_preserves_structure (hI k main_result_q_submodule_and_formal_series))
      have form : loc_action (γ * B.g p) (c.X k) = fun ω => c.X k ω + (((p : ℤ) * inv_apply_2 Y ω : ℤ) : ZMod (q k)) := by
        rw [kernel_distance_bounds.group_action_composition_probabilistic_independence_bounds, variable_inl]
        funext ω
        have := congrFun reindexed_eq ω
        simp only [loc_action, Function.comp_apply, coprimality_of_Z_up] at this ⊢
        rw [this]
        rfl
      have hS' : ∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m := fun ω => by
        refine le_trans ?_ (hS ω)
        have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
        push_cast
        rw [pow_succ, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ))]
        have := mul_le_mul_of_nonneg_left p1
          (mul_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r) (abs_nonneg ((S (T ω) : ℝ))))
        linarith
      have applied_bound_2 := h_induction_result T S τ hT hS' h_height_bound_20 h_inductive_result
      rw [from_membership] at applied_bound_2
      have proper_analytic : proper_analytic_action_data Y := (modular_update_probability.eval_is_monic (norm_inv_two_rat_le_one (k + 1)) _).loc_action γ
      have h_measurable_20 : measurable_wrt Y (coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I)) := by
        have opaque_X_property_from_group_data : c.name (k + 1) ∈ insert (c.name n) I := by
          rcases Nat.lt_or_ge (k + 1) n with h | h
          · exact Finset.mem_insert_of_mem (hI (k + 1) h)
          · have : k + 1 = n := by omega
            rw [this]
            exact Finset.mem_insert_self _ _
        exact sieve_projection_bounds.measurable_transitivity (renaming_stabilizer_and_projections.equivalence_preserved_under_group_action (renaming_approximation_bounds.renaming_preserves_structure opaque_X_property_from_group_data) γ)
          (renaming_approximation_bounds.renaming_action_stability gamma_bound_3)
      have indep_scaled : Indep Y fun ω => (p : ℤ) ^ r * S (T ω) :=
        Indep.mono hT.symm h_measurable_20 (independent_family_measure.measurable_function_is_renaming T fun g => (p : ℤ) ^ r * S g)
      have h_discrepancy_bound_2 := exceptional_set_degree_bound proper_analytic indep_scaled hS'
      have h_q_n_le_q_k1 : (q n : ℝ) ≤ q (k + 1) := by
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact_mod_cast (renaming_approximation_bounds.decreasing_sequence_bound left_kernel_of_one_minus_eps hq norm_inv_two_rat_le_one h le_rfl).le
        · have : k + 1 = n := by omega
          rw [this]
      have scaling_factor_positive_cone_pullback_descent : (0 : ℝ) < q (k + 1) := by exact_mod_cast (by linarith [norm_inv_two_rat_le_one (k + 1)] : 0 < q (k + 1))
      have wj_pos : (0 : ℝ) < J := by linarith
      have wrap : m / q (k + 1) ≤ J⁻¹ ^ 5 := by
        rw [div_le_iff₀ scaling_factor_positive_cone_pullback_descent, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
      refine (sieve_projection_bounds.density_monotone_equidistribution_zeta_properties_3 fun ω h => ?_).trans ((sieve_projection_bounds.outer_measure_subadditive_zmod_encode_decode applied_bound_2 (h_discrepancy_bound_2.trans wrap)).trans
        (le_of_eq (by push_cast; ring)))
      by_contra hc
      simp only [not_or, ne_eq, not_not] at hc
      apply h
      rw [form]
      have e1 := hc.1
      have e2 := hc.2
      have lhs : loc_action τ (fun ω => c.X k ω + (((p : ℤ) * inv_apply_2 Y ω : ℤ) : ZMod (q k))) ω =
          c.X k ω + (((p : ℤ) * inv_apply_2 (loc_action τ Y) ω : ℤ) : ZMod (q k)) := by
        have := congrFun h_tau_fixed ω
        simp only [loc_action, Function.comp_apply] at this ⊢
        rw [this]
        rfl
      rw [lhs]
      have g_inverse_lipschitz : inv_apply_2 (loc_action τ Y) ω = inv_apply_2 Y ω + (p : ℤ) ^ r * S (T ω) := by
        rw [← e2]
        simp only [inv_apply_2]
        rw [show loc_action τ Y ω = coprimality_of_Z_up Y (fun ω => (p : ℤ) ^ r * S (T ω)) ω from e1]
      simp only [coprimality_of_Z_up, g_inverse_lipschitz]
      push_cast
      ring

theorem local_to_global_transfer_renaming_approximation_bounds {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {q : ℕ → ℕ}
    [∀ i, NeZero (q i)] (c : chain_of_boxes n q) {I : Finset pair_index_type_entropy_decomposition_determinant} {u : W.M.F} {e m J : ℝ} (left_kernel_of_one_minus_eps : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (norm_inv_two_rat_le_one : ∀ i, 2 ≤ q i) (hI : ∀ i < n, c.name i ∈ I)
    (hnI : c.name n ∉ I) (hu : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) u) (he : ∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e)
    (hm : m * J ^ 5 ≤ q n) (disjoint_not_mem : (n : ℝ) ≤ J) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I) = c.X i) {a : ℝ≥0} (ha : (a : ℝ) ≤ 2) :
    equivariant_projection (coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I)) x (a • u) (n - i) m J (4 * n * e) := by
  intro Γ T S hT hS
  set Z := coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I) with one_point_weighted_sum_probabilistic_independence_bounds
  have opaque_X_property_from_group_data : n - (n - (i : ℕ)) = (i : ℕ) := by omega
  obtain ⟨γ, gamma_bound_3, ih_component, -, h_induction_result⟩ := preimage_of_generated_element c left_kernel_of_one_minus_eps hq norm_inv_two_rat_le_one hI he hm (n - i) (by omega)
  rw [opaque_X_property_from_group_data] at h_induction_result
  set S' : Γ → ℤ := fun g => S g / (p : ℤ) ^ (n - (i : ℕ))
  have eval_homogeneous_division_equivalence : ∀ ω, (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) = S (T ω) := fun ω => Int.mul_ediv_cancel' (hS ω).2
  have proper_analytic_data : proper_analytic_action_data Z := indep_finset_family _
  have h_indep_16 : Indep (loc_action γ Z) T := Indep.mono hT.symm (renaming_action_stability gamma_bound_3) (independent_family_measure.Z_independent_of_itself T)
  obtain ⟨γ₁, congruence_pair_witness, h_congruence_pair⟩ := independent_family_measure.exists_equiv_pair (proper_analytic_data.1.pair_height_add hT.1) ((proper_analytic_data.loc_action γ).1.pair_height_add hT.1)
    (independent_family_measure.measurable_pair_preservation hT.symm h_indep_16 (independent_family_measure.independent_implies proper_analytic_data (proper_analytic_data.loc_action γ)) fun _ => rfl)
  have h_indep_21 : Indep (c.X n) (coordinate_projection_probabilistic_independence_bounds I) :=
    indep_of_disjoint_index_sets (depends_on_singleton_modular_update_probability_3 _ _) (independent_family_measure.depends_on_projection I) (Finset.disjoint_singleton_left.2 hnI)
  have h_indep_14 : Indep (pair_height_add (c.X n) (coordinate_projection_probabilistic_independence_bounds I)) T :=
    Indep.mono hT.symm (sieve_projection_bounds.indep_pair_transitivity (renaming_preserves_structure (Finset.mem_insert_self _ _))
      (coordinate_projection_support.depends_on_implies_membership (Finset.subset_insert _ _))) (independent_family_measure.Z_independent_of_itself T)
  have h_indep_26 : Indep (c.X n) (pair_height_add T (coordinate_projection_probabilistic_independence_bounds I)) :=
    Indep.mono (indep_of_finite_family h_indep_21 h_indep_14) (independent_family_measure.Z_independent_of_itself _)
      fun ω ω' e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  obtain ⟨τ, h_inductive_result, tau_norm_pos⟩ := exists_shift_fixing_independent (f := fun ω => ((S' (T ω) : ℤ) : ZMod (q n)))
    (modular_update_probability.eval_is_monic (norm_inv_two_rat_le_one n) _) h_indep_26
    (sieve_projection_bounds.measurable_transitivity (independent_family_measure.measurable_function_is_renaming T fun g => ((S' g : ℤ) : ZMod (q n)))
      (independent_family_measure.array_satisfies_property_with_shift T (coordinate_projection_probabilistic_independence_bounds I)))
  have reindexed_eq_t : loc_action τ T = T := funext fun ω => congrArg Prod.fst (congrFun tau_norm_pos ω)
  have h_height_bound_20 : loc_action τ (coordinate_projection_probabilistic_independence_bounds I) = coordinate_projection_probabilistic_independence_bounds I := funext fun ω => congrArg Prod.snd (congrFun tau_norm_pos ω)
  have h_reindex_eq : loc_action γ₁⁻¹ T = T := by
    calc loc_action γ₁⁻¹ T = loc_action γ₁⁻¹ (loc_action γ₁ T) := by rw [h_congruence_pair]
      _ = T := action_inverse_cancel_weighted_triple_approximation γ₁ T
  have h1 : loc_action γ₁ (c.X i) = loc_action γ (c.X i) := by
    rw [← hx]
    show x ∘ loc_action γ₁ Z = x ∘ loc_action γ Z
    rw [congruence_pair_witness]
  have h_proper_analytic_7 : proper_analytic_action_data (c.X i) := modular_update_probability.eval_is_monic (norm_inv_two_rat_le_one i) _
  have j_squared_eq_neg_one : (0 : ℝ) < J := by linarith
  refine ⟨γ₁⁻¹ * τ * γ₁, ⟨?_, ?_⟩, ?_⟩
  · rw [kernel_distance_bounds.group_action_composition_probabilistic_independence_bounds, kernel_distance_bounds.group_action_composition_probabilistic_independence_bounds, h_congruence_pair, reindexed_eq_t, h_reindex_eq]
  · have gb_result : coprimality_of_Z_up (c.X i) (S ∘ T) = loc_action γ₁⁻¹ (coprimality_of_Z_up (loc_action γ₁ (c.X i)) (S ∘ T)) := by
      calc coprimality_of_Z_up (c.X i) (S ∘ T) = coprimality_of_Z_up (loc_action γ₁⁻¹ (loc_action γ₁ (c.X i))) (S ∘ loc_action γ₁⁻¹ T) := by rw [action_inverse_cancel_weighted_triple_approximation, h_reindex_eq]
        _ = loc_action γ₁⁻¹ (coprimality_of_Z_up (loc_action γ₁ (c.X i)) (S ∘ T)) := rfl
    have property_A_100 : Loc fun ω => loc_action τ (loc_action γ₁ (c.X i)) ω ≠ coprimality_of_Z_up (loc_action γ₁ (c.X i)) (S ∘ T) ω :=
      modular_update_probability.loc_pair_fst_snd ((h_proper_analytic_7.loc_action γ₁).loc_action τ).1 ((h_proper_analytic_7.loc_action γ₁).1.pair_height_add hT.1)
        fun a b => a ≠ b.1 + ((S b.2 : ℤ) : ZMod (q i))
    rw [hx, kernel_distance_bounds.group_action_composition_probabilistic_independence_bounds, kernel_distance_bounds.group_action_composition_probabilistic_independence_bounds, gb_result]
    rw [show (fun ω => loc_action γ₁⁻¹ (loc_action τ (loc_action γ₁ (c.X i))) ω ≠ loc_action γ₁⁻¹ (coprimality_of_Z_up (loc_action γ₁ (c.X i)) (S ∘ T)) ω) =
      loc_action γ₁⁻¹ (fun ω => loc_action τ (loc_action γ₁ (c.X i)) ω ≠ coprimality_of_Z_up (loc_action γ₁ (c.X i)) (S ∘ T) ω) from rfl,
      prob_action_invariant γ₁⁻¹ property_A_100, h1]
    have hS' : ∀ ω, |(((p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) : ℤ) : ℝ)| ≤ m := fun ω => by
      rw [eval_homogeneous_division_equivalence]; exact (hS ω).1
    have key := h_induction_result T S' τ hT hS' h_height_bound_20 h_inductive_result
    rw [show (fun ω => (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω)) = S ∘ T from funext eval_homogeneous_division_equivalence] at key
    refine key.trans ?_
    have hc : ((n - (i : ℕ) : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 (Nat.sub_le _ _)).trans disjoint_not_mem
    calc ((n - (i : ℕ) : ℕ) : ℝ) * J⁻¹ ^ 5 ≤ J * J⁻¹ ^ 5 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = J⁻¹ ^ 4 := by field_simp
      _ ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ left_kernel_of_one_minus_eps.le) (by norm_num)
  · have h_units_action_eq : stabilizer_of_coloring Z u := hu.mono (coordinate_projection_support.depends_on_implies_membership (Finset.subset_insert _ _))
    have h_smul_2 : γ₁ • u = γ • u := by
      have := h_units_action_eq (γ⁻¹ * γ₁) (by rw [kernel_distance_bounds.group_action_composition_probabilistic_independence_bounds, congruence_pair_witness, action_inverse_cancel_weighted_triple_approximation])
      rwa [mul_smul, inv_smul_eq_iff] at this
    have h_bool_weight : τ • u = u := hu τ h_height_bound_20
    have e0 : 0 ≤ e := dist_nonneg.trans (he ⟨0, by omega⟩)
    have hd : dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ 2 * (n * e) := by
      have conj : dist ((γ₁⁻¹ * τ * γ₁) • u) u = dist (τ • γ₁ • u) (γ₁ • u) := by
        rw [mul_smul, mul_smul, ← _root_.dist_smul γ₁, smul_inv_smul]
      rw [conj, h_smul_2]
      have t1 : dist (τ • γ • u) (τ • u) = dist (γ • u) u := _root_.dist_smul τ _ _
      have t2 := dist_triangle (τ • γ • u) (τ • u) (γ • u)
      rw [t1, h_bool_weight, dist_comm u] at t2
      have hr : ((n - (i : ℕ) : ℕ) : ℝ) * e ≤ n * e :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) e0
      linarith
    rw [smul_comm _ a u, normed_smul_metric_space.dist_smul_nnreal]
    have a0 : (0 : ℝ) ≤ a := a.2
    have theta_nonzero_on_X : 0 ≤ (n : ℝ) * e := by positivity
    calc (a : ℝ) * dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ a * (2 * (n * e)) := mul_le_mul_of_nonneg_left hd a0
      _ ≤ 2 * (2 * (n * e)) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 4 * n * e := by ring

theorem positive_scale_bound {p : ℕ} {η : ℝ} {l : ℝ≥0} (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) :
    0 < epsilon_bound_lo η l ∧ ((l / epsilon_bound_lo η l : ℝ≥0) : ℝ) ≤ 2 := by
  have choice_q_H_pi_bound : (2 : ℝ) ≤ l := h.choice_q_H_pi_bound
  have lower_endpoint_bound : (l : ℝ) / 2 ≤ lo η l := by
    rw [lo]
    nlinarith [h.eta_lt_quarter, h.eta_pos]
  have lo_pos_and_le_upper : 0 < lo η l := by linarith
  have coe : ((epsilon_bound_lo η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ lo_pos_and_le_upper.le
  refine ⟨by rw [← NNReal.coe_pos, coe]; exact lo_pos_and_le_upper, ?_⟩
  rw [NNReal.coe_div, coe, div_le_iff₀ lo_pos_and_le_upper]
  linarith

theorem transfer_across_rings {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n : ℕ} {l : ℝ≥0} {η δ : ℝ}
    {D : dense_data_structure W} (L : iterative_sequence_structure D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : chain_of_boxes n q) {I : Finset pair_index_type_entropy_decomposition_determinant}
    {u : W.M.F} (embed_extended_into_augmented : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (hI : ∀ i < n, c.name i ∈ I) (hu : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) u)
    (hA : weighted_homogeneous_support_condition L c I δ u) (sum_decomposition_3 : sum_decomposition_by_erase) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I) = c.X i) :
    covering_condition_weight_decomposition_proximity (coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I)) x ((l / epsilon_bound_lo η l) • u) (fun E => l • L.G (n - i) E) (2 * δ) := by
  set Z := coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I) with one_point_weighted_sum_probabilistic_independence_bounds
  have h_units_action_eq : stabilizer_of_coloring Z u := hu.mono (coordinate_projection_support.depends_on_implies_membership (Finset.subset_insert _ _))
  obtain ⟨E', h_k_exists_3, h_surj_5⟩ := integer_module_rank_bound (Fin n → ZMod (p ^ n)) (indep_finset_family (insert (c.name n) I)).1
  let xs : (saturation_set → Fin n → ZMod (p ^ n)) → Fin n → W.M.F :=
    fun E k => epsilon_bound_lo η l • (L.G (n - k)).up n fun ω => E ω k
  have comp : ∀ {E : saturation_set → Fin n → ZMod (p ^ n)}, proper_analytic_action_data E → ∀ k, proper_analytic_action_data fun ω => E ω k :=
    fun {E} hE k => ((indep_pi_iff (E := fun k ω => E ω k)).1 hE).1 k
  have hxs : ∀ {E : saturation_set → Fin n → ZMod (p ^ n)}, proper_analytic_action_data E → ∀ k, is_nonpositive_on_special_set (xs E k) ∧ stabilizer_of_coloring (fun ω => E ω k) (xs E k) :=
    fun {E} hE k => ⟨((L.good _).Z_is_equivalence.valid_implies_well_formed _ (lift_reduction_interpolation.zmod_reduction_preserves_property (Nat.sub_le _ _) (comp hE k))).smul _,
      measurable_smul_closed (((L.good (n - k)).Z_is_equivalence.eqv.span_implies (lift_reduction_interpolation.zmod_reduction_preserves_property (Nat.sub_le _ _) (comp hE k))).mono
        (independent_family_measure.measurable_function_is_renaming (fun ω => E ω k) (truncated_composition_in_kernel p (n - k)))) _⟩
  have h_proj_eq_self : preserves_truncation Z u = u := katet_metric_space.proj_of_mem_eq_self ((fixed_set_of_cocycle_nonempty_closed Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2) h_units_action_eq
  have proj : ∀ {E : saturation_set → Fin n → ZMod (p ^ n)}, proper_analytic_action_data E → Indep E Z →
      preserves_truncation (pair_height_add (fun ω => E ω i) Z) (g_interpolation_def L n E ⊞₂ u) = xs E i ⊞₂ u := by
    intro E hE h_indep_15
    have shifted_scaled_element := ((indep_pi_iff (E := fun k ω => E ω k)).1 hE).2
    have peel : g_interpolation_def L n E = xs E i ⊞₂ span_of_finset_pairwise (Finset.univ.erase i) (xs E) :=
      sum_decomposition_3 shifted_scaled_element (hxs hE) (Finset.mem_univ i)
    obtain ⟨𝒦, cone_indep_bounds, hmem, hN⟩ := exists_normed_set_containing_family shifted_scaled_element (hxs hE)
    have valid_implies_well_formed : is_nonpositive_on_special_set (span_of_finset_pairwise (Finset.univ.erase i) (xs E)) :=
      hN _ (convex_cone_with_addition.span_of_finset_pairwise ⟨cone_indep_bounds.zero, cone_indep_bounds.smul, cone_indep_bounds.box⟩ fun k _ => hmem k)
    have invariant_element_in_range : stabilizer_of_coloring (fun ω (β : {β // β ≠ i}) => E ω β) (span_of_finset_pairwise (Finset.univ.erase i) (xs E)) :=
      convex_cone_with_addition.span_of_finset_pairwise (fixed_set_of_cocycle_nonempty_closed _).1 fun k hk =>
        (hxs hE k).2.mono fun ω ω' e => congrFun e ⟨k, (Finset.mem_erase.1 hk).1⟩
    have h_indep_swap := sc_butterfly_convolution.indep_of_finite_family (E := fun k ω => E ω k) hE i
    have h_independent_shifted : Indep (pair_height_add (fun ω => E ω i) fun ω (β : {β // β ≠ i}) => E ω β) Z :=
      Indep.mono h_indep_15 (fun ω ω' e => by
        show (E ω i, fun β : {β // β ≠ i} => E ω β) = (E ω' i, fun β : {β // β ≠ i} => E ω' β)
        rw [e]) (independent_family_measure.Z_independent_of_itself Z)
    rw [peel, indep_mixture_marginalization h_indep_swap h_independent_shifted (independent_family_measure.Z_independent_of_itself Z) (hxs hE i).1 (hxs hE i).2 valid_implies_well_formed invariant_element_in_range h_units_action_eq,
      h_proj_eq_self]
  have measurable_wrt_proof : measurable_wrt (fun ω (k : Fin n) => real_span_lie (p ^ n) (inv_apply_2 (c.X k)) ω) Z := fun ω ω' e => funext fun k => by
    have hk : c.X k ω = c.X k ω' := renaming_preserves_structure (Finset.mem_insert_of_mem (hI k k.2)) ω ω' e
    simp only [real_span_lie, inv_apply_2]
    rw [hk]
  obtain ⟨hF₀, h_shift_bound_4⟩ := sieve_projection_bounds.shift h_k_exists_3 h_surj_5 measurable_wrt_proof
  have hF : proper_analytic_action_data fun ω (k : Fin n) => E' ω k + real_span_lie (p ^ n) (inv_apply_2 (c.X k)) ω := hF₀
  have h_kernel_bound_4 : Indep (fun ω (k : Fin n) => E' ω k + real_span_lie (p ^ n) (inv_apply_2 (c.X k)) ω) Z := h_shift_bound_4
  have h_not_in_ideal_4 : measurable_wrt (fun ω => real_span_lie (p ^ n) (inv_apply_2 (c.X i)) ω) Z := fun ω ω' e => congrFun (measurable_wrt_proof ω ω' e) i
  have congr : ∀ w : W.M.F, preserves_truncation (pair_height_add (fun ω => E' ω i + real_span_lie (p ^ n) (inv_apply_2 (c.X i)) ω) Z) w =
      preserves_truncation (pair_height_add (fun ω => E' ω i) Z) w := fun w => barycenter_eq_of_equivalent
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have g_inverse_lipschitz := h_not_in_ideal_4 ω ω' e2
      simp only at g_inverse_lipschitz
      exact Prod.ext (show E' ω i + real_span_lie (p ^ n) (inv_apply_2 (c.X i)) ω = E' ω' i + real_span_lie (p ^ n) (inv_apply_2 (c.X i)) ω' by
        rw [e1, g_inverse_lipschitz]) e2)
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have g_inverse_lipschitz := h_not_in_ideal_4 ω ω' e2
      simp only at g_inverse_lipschitz
      rw [g_inverse_lipschitz] at e1
      exact Prod.ext (add_right_cancel e1) e2) w
  have above := hA E' h_k_exists_3 (Indep.mono h_surj_5 (independent_family_measure.Z_independent_of_itself _) (coordinate_projection_support.depends_on_implies_membership (Finset.subset_insert _ _)))
  have key : dist (xs (fun ω k => E' ω k + real_span_lie (p ^ n) (inv_apply_2 (c.X k)) ω) i ⊞₂ u) (xs E' i ⊞₂ u) ≤ δ := by
    rw [← proj hF h_kernel_bound_4, ← proj h_k_exists_3 h_surj_5, congr]
    exact (conditional_expectation_is_contraction _ _ _).trans above
  set E₀ : saturation_set → ZMod (p ^ (n - i)) := truncated_composition_in_kernel p (n - i) ∘ fun ω => E' ω i with h_disjoint_surj_3
  have submodule_transfer_eq : (truncated_composition_in_kernel p (n - i) ∘ fun ω => E' ω i + real_span_lie (p ^ n) (inv_apply_2 (c.X i)) ω) =
      fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i))) := by
    funext ω
    have h_eval_eq_2 : x (Z ω) = c.X i ω := congrFun hx ω
    simp only [Function.comp_apply, h_disjoint_surj_3, h_eval_eq_2, real_span_lie, inv_apply_2, Int.cast_natCast]
    rw [reduction_additive (Nat.sub_le _ _), lift_reduction_interpolation.zmod_reduction_nat_cast_lift_interpolation_and_zmod_reduction_3 (Nat.sub_le _ _)]
  obtain ⟨positive_scale_bound_2, div_inv_bound⟩ := positive_scale_bound embed_extended_into_augmented
  have h_analytic_data : proper_analytic_action_data E₀ := lift_reduction_interpolation.zmod_reduction_preserves_property (Nat.sub_le _ _) (comp h_k_exists_3 i)
  have h_indep_10 : Indep E₀ Z :=
    Indep.mono h_surj_5 (fun ω ω' e => by simp only [h_disjoint_surj_3, Function.comp_apply, e]) (independent_family_measure.Z_independent_of_itself Z)
  refine delta_approx_from_dist_bound (equivariant_smul_preserves_equivariance (L.good _).Z_is_equivalence.eqv l) (measurable_smul_closed h_units_action_eq _) h_analytic_data h_indep_10 ?_
  have scale : ∀ y : W.M.F, l • y ⊞₂ (l / epsilon_bound_lo η l) • u = (l / epsilon_bound_lo η l) • (epsilon_bound_lo η l • y ⊞₂ u) := fun y => by
    rw [box_equivariant, smul_smul, div_mul_cancel₀ _ positive_scale_bound_2.ne']
  have d0 : 0 ≤ δ := dist_nonneg.trans key
  rw [scale, scale, normed_smul_metric_space.dist_smul_nnreal]
  have strict_fderiv_matrix_exp : dist (epsilon_bound_lo η l • L.G (n - i) (fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i)))) ⊞₂ u)
      (epsilon_bound_lo η l • L.G (n - i) E₀ ⊞₂ u) ≤ δ := by
    rw [← submodule_transfer_eq]
    exact key
  calc ((l / epsilon_bound_lo η l : ℝ≥0) : ℝ) * _ ≤ ((l / epsilon_bound_lo η l : ℝ≥0) : ℝ) * δ := mul_le_mul_of_nonneg_left strict_fderiv_matrix_exp (by positivity)
    _ ≤ 2 * δ := mul_le_mul_of_nonneg_right div_inv_bound d0

end renaming_approximation_bounds

theorem main_theorem_lattice_approximation_construction_2 (sum_decomposition_3 : sum_decomposition_by_erase) : renaming_approximation_bounds := by
  intro p _ _ W _ n l θ R t J m η δ e D L q _ c I u hnum embed_extended_into_augmented hq norm_inv_two_rat_le_one hI hnI hu hA he hm disjoint_not_mem i x hx
  have left_kernel_of_one_minus_eps : 1 < J := by nlinarith [hnum.matrix_eq_entrywise.2.1, hnum.matrix_eq_entrywise.2.2]
  exact ⟨renaming_approximation_bounds.local_to_global_transfer_renaming_approximation_bounds c left_kernel_of_one_minus_eps hq norm_inv_two_rat_le_one hI hnI hu he hm disjoint_not_mem i x hx (renaming_approximation_bounds.positive_scale_bound embed_extended_into_augmented).2,
    renaming_approximation_bounds.transfer_across_rings L c embed_extended_into_augmented hI hu hA sum_decomposition_3 i x hx⟩

end bounded_height_framework.E.lattice_approximation_construction
