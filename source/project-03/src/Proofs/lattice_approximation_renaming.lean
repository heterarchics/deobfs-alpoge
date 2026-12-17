import Proofs.lattice_approximation_construction_2
import Proofs.zmod_gauss_sum_reduction

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace renaming_approximation_bounds

theorem renaming_preserves_structure {q l : ℕ} {J : Finset pair_index_type_entropy_decomposition_determinant} (h : index_shift_fn q l ∈ J) : measurable_wrt (var_image q l) (coordinate_projection_probabilistic_independence_bounds J) :=
  kernel_distance_bounds.depends_on_subset ((depends_on_singleton_modular_update_probability_2 q l).mono (by simpa using h))

theorem renaming_action_stability {g : equiv_relabeling_as_monodromy_matrix} {J : Finset pair_index_type_entropy_decomposition_determinant} (h : Renaming g.1 J) : measurable_wrt (loc_rename g (coordinate_projection_probabilistic_independence_bounds J)) (coordinate_projection_probabilistic_independence_bounds J) :=
  fun ω ω' e => by
    have key := (kernel_distance_bounds.renaming_iff_characterization.1 h.inv_2).2 ω ω' fun n hn => congrFun e ⟨n, hn⟩
    exact funext fun n => key n.1 n.2

theorem decreasing_sequence_bound {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (left_kernel_of_one_minus_eps : 1 < J) (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (norm_inv_two_rat_le_one : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have pos : (0 : ℝ) < q (b + 1) := by exact_mod_cast (by linarith [norm_inv_two_rat_le_one (b + 1)] : 0 < q (b + 1))
      have sigma_tendsto_at_top : (1 : ℝ) < J ^ 45 := one_lt_pow₀ left_kernel_of_one_minus_eps (by norm_num)
      exact_mod_cast (show (q (b + 1) : ℝ) < q b by nlinarith)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | h
    · exact step.trans (ih h (by omega))
    · exact h ▸ step


theorem preimage_of_generated_element {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {q : ℕ → ℕ}
    [∀ i, NeZero (q i)] (c : chain_of_boxes n q) {I : Finset pair_index_type_entropy_decomposition_determinant} {u : W.M.F} {e m J : ℝ} (left_kernel_of_one_minus_eps : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (norm_inv_two_rat_le_one : ∀ i, 2 ≤ q i) (hI : ∀ i < n, c.name i ∈ I)
    (he : ∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e) (hm : m * J ^ 5 ≤ q n) :
    ∀ r ≤ n, ∃ γ : equiv_relabeling_as_monodromy_matrix, Renaming γ.1 (insert (c.name n) I) ∧ dist (γ • u) u ≤ r * e ∧
      (∀ k < n - r, loc_rename γ (c.X k) = c.X k) ∧
      ∀ {Γ : Type} (T : product_finite_type → Γ) (S : Γ → ℤ) (τ : equiv_relabeling_as_monodromy_matrix), Indep T (coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I)) →
        (∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m) → loc_rename τ (coordinate_projection_probabilistic_independence_bounds I) = coordinate_projection_probabilistic_independence_bounds I →
        loc_rename τ (c.X n) = shift_label (c.X n) (S ∘ T) →
        probability_x (fun ω => loc_rename τ (loc_rename γ (c.X (n - r))) ω ≠ shift_label (loc_rename γ (c.X (n - r))) (fun ω => (p : ℤ) ^ r * S (T ω)) ω)
          ≤ r * J⁻¹ ^ 5 := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1, Renaming.one_2 _, by simp, fun k _ => rfl, fun T S τ _ _ _ h_inductive_result => ?_⟩
    refine (sieve_projection_bounds.prob_mono_modular_update_probability fun ω h => ?_).trans (le_of_eq (by simp [probability_x]) : probability_x (fun _ => False) ≤ _)
    apply h
    rw [Nat.sub_zero, kernel_distance_bounds.action_one_id, h_inductive_result]
    simp [shift_label]
  | succ r ih =>
    intro hr
    obtain ⟨γ, gamma_bound_2, ih_component, h_gamma_composition, h_induction_result⟩ := ih (by omega)
    set k := n - (r + 1) with hk
    have main_result_q_submodule_and_formal_series : k < n := by omega
    have from_membership : n - r = k + 1 := by omega
    let i : Fin n := ⟨k, main_result_q_submodule_and_formal_series⟩
    let B := c.box i
    have box_dim : B.box_dim = c.idx k := (c.two_element_finset i).1
    have box_nat : B.box_nat = c.idx (k + 1) := (c.two_element_finset i).2
    have variable_inl : loc_rename (B.g p) (c.X k) = shift_label (c.X k) fun ω => (p : ℤ) * zmod_to_int_lift (c.X (k + 1)) ω := by
      have := B.variable_inl p
      rw [box_dim, box_nat] at this
      simpa using this
    have sub : ({index_shift_fn (q k) B.box_dim, index_shift_fn (q (k + 1)) B.box_nat} : Finset pair_index_type_entropy_decomposition_determinant) ⊆ insert (c.name n) I := by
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
    refine ⟨γ * B.g p, gamma_bound_2.mul ((B.multi_poly_index_map p).mono sub), ?_, fun k' hk' => ?_, ?_⟩
    · rw [mul_smul]
      have h1 : dist (γ • B.g p • u) (γ • u) = dist (B.g p • u) u := _root_.dist_smul γ _ _
      have h2 := he i
      calc dist (γ • B.g p • u) u ≤ dist (γ • B.g p • u) (γ • u) + dist (γ • u) u := dist_triangle _ _ _
        _ ≤ e + r * e := by linarith
        _ = ((r + 1 : ℕ) : ℝ) * e := by push_cast; ring
    · rw [kernel_distance_bounds.rename_mul]
      have kernel_nonzero : c.name k' ∉ ({index_shift_fn (q k) B.box_dim, index_shift_fn (q (k + 1)) B.box_nat} : Finset pair_index_type_entropy_decomposition_determinant) := by
        rw [box_dim, box_nat]
        have a1 := renaming_approximation_bounds.decreasing_sequence_bound left_kernel_of_one_minus_eps hq norm_inv_two_rat_le_one (show k' < k by omega) (by omega)
        have a2 := renaming_approximation_bounds.decreasing_sequence_bound left_kernel_of_one_minus_eps hq norm_inv_two_rat_le_one (show k' < k + 1 by omega) (by omega)
        have exponential_size_bound := norm_inv_two_rat_le_one k
        have product_le_exponential := norm_inv_two_rat_le_one (k + 1)
        intro hmem
        rcases Finset.mem_insert.1 hmem with h | h
        · have := congrArg Prod.fst h
          simp only [chain_of_boxes.name, index_shift_fn] at this
          omega
        · have := congrArg Prod.fst (Finset.mem_singleton.1 h)
          simp only [chain_of_boxes.name, index_shift_fn] at this
          omega
      rw [Renaming.renaming_fixes_disjoint (B.multi_poly_index_map p) (Finset.disjoint_singleton_right.2 kernel_nonzero) (depends_on_singleton_modular_update_probability_2 _ _)]
      exact h_gamma_composition k' (by omega)
    · intro Γ T S τ hT hS h_height_bound_20 h_inductive_result
      set Y := loc_rename γ (c.X (k + 1)) with hY
      have reindexed_eq : loc_rename γ (c.X k) = c.X k := h_gamma_composition k (by omega)
      have h_tau_fixed : loc_rename τ (c.X k) = c.X k := stabilizer_preserves_dependent h_height_bound_20 (renaming_approximation_bounds.renaming_preserves_structure (hI k main_result_q_submodule_and_formal_series))
      have form : loc_rename (γ * B.g p) (c.X k) = fun ω => c.X k ω + (((p : ℤ) * zmod_to_int_lift Y ω : ℤ) : ZMod (q k)) := by
        rw [kernel_distance_bounds.rename_mul, variable_inl]
        funext ω
        have := congrFun reindexed_eq ω
        simp only [loc_rename, Function.comp_apply, shift_label] at this ⊢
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
      have applied_bound := h_induction_result T S τ hT hS' h_height_bound_20 h_inductive_result
      rw [from_membership] at applied_bound
      have proper_analytic : uniform_random_variable Y := (modular_update_probability.proj_satisfies_property (norm_inv_two_rat_le_one (k + 1)) _).loc_rename γ
      have h_measurable_5 : measurable_wrt Y (coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I)) := by
        have opaque_X_property_from_group_data : c.name (k + 1) ∈ insert (c.name n) I := by
          rcases Nat.lt_or_ge (k + 1) n with h | h
          · exact Finset.mem_insert_of_mem (hI (k + 1) h)
          · have : k + 1 = n := by omega
            rw [this]
            exact Finset.mem_insert_self _ _
        exact sieve_projection_bounds.measurable_wrt_trans (renaming_stabilizer_and_projections.preserved_under_map_renaming_stabilizer_and_projections (renaming_approximation_bounds.renaming_preserves_structure opaque_X_property_from_group_data) γ)
          (renaming_approximation_bounds.renaming_action_stability gamma_bound_2)
      have indep_scaled : Indep Y fun ω => (p : ℤ) ^ r * S (T ω) :=
        Indep.mono hT.symm h_measurable_5 (independent_family_measure.relation_composition_right T fun g => (p : ℤ) ^ r * S g)
      have h_discrepancy_bound_2 := small_v_discrepancy_bound proper_analytic indep_scaled hS'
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
      refine (sieve_projection_bounds.prob_mono_modular_update_probability fun ω h => ?_).trans ((sieve_projection_bounds.outer_measure_union_bound_sieve_projection_bounds_2 applied_bound (h_discrepancy_bound_2.trans wrap)).trans
        (le_of_eq (by push_cast; ring)))
      by_contra hc
      simp only [not_or, ne_eq, not_not] at hc
      apply h
      rw [form]
      have e1 := hc.1
      have e2 := hc.2
      have lhs : loc_rename τ (fun ω => c.X k ω + (((p : ℤ) * zmod_to_int_lift Y ω : ℤ) : ZMod (q k))) ω =
          c.X k ω + (((p : ℤ) * zmod_to_int_lift (loc_rename τ Y) ω : ℤ) : ZMod (q k)) := by
        have := congrFun h_tau_fixed ω
        simp only [loc_rename, Function.comp_apply] at this ⊢
        rw [this]
        rfl
      rw [lhs]
      have eval_rename_sum_inr_eq_aeval_map : zmod_to_int_lift (loc_rename τ Y) ω = zmod_to_int_lift Y ω + (p : ℤ) ^ r * S (T ω) := by
        rw [← e2]
        simp only [zmod_to_int_lift]
        rw [show loc_rename τ Y ω = shift_label Y (fun ω => (p : ℤ) ^ r * S (T ω)) ω from e1]
      simp only [shift_label, eval_rename_sum_inr_eq_aeval_map]
      push_cast
      ring

theorem local_to_global_transfer_renaming_approximation_bounds {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {q : ℕ → ℕ}
    [∀ i, NeZero (q i)] (c : chain_of_boxes n q) {I : Finset pair_index_type_entropy_decomposition_determinant} {u : W.M.F} {e m J : ℝ} (left_kernel_of_one_minus_eps : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (norm_inv_two_rat_le_one : ∀ i, 2 ≤ q i) (hI : ∀ i < n, c.name i ∈ I)
    (hnI : c.name n ∉ I) (hu : stabilizer_of_fixed_point (coordinate_projection_probabilistic_independence_bounds I) u) (he : ∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e)
    (hm : m * J ^ 5 ≤ q n) (disjoint_not_mem : (n : ℝ) ≤ J) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I) = c.X i) {a : ℝ≥0} (ha : (a : ℝ) ≤ 2) :
    approx_condition_B (coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I)) x (a • u) (n - i) m J (4 * n * e) := by
  intro Γ T S hT hS
  set Z := coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I) with morphism_evaluation_at_points
  have opaque_X_property_from_group_data : n - (n - (i : ℕ)) = (i : ℕ) := by omega
  obtain ⟨γ, gamma_bound_2, ih_component, -, h_induction_result⟩ := preimage_of_generated_element c left_kernel_of_one_minus_eps hq norm_inv_two_rat_le_one hI he hm (n - i) (by omega)
  rw [opaque_X_property_from_group_data] at h_induction_result
  set S' : Γ → ℤ := fun g => S g / (p : ℤ) ^ (n - (i : ℕ))
  have log_height_division_bound : ∀ ω, (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) = S (T ω) := fun ω => Int.mul_ediv_cancel' (hS ω).2
  have proper_analytic_data : uniform_random_variable Z := image_preserves_automorphic_data _
  have h_indep_6 : Indep (loc_rename γ Z) T := Indep.mono hT.symm (renaming_action_stability gamma_bound_2) (independent_family_measure.measurable_self T)
  obtain ⟨γ₁, congruence_pair_witness, h_congruence_pair⟩ := independent_family_measure.congruence_pair_local (proper_analytic_data.1.computable_pair_computable_function_closure_5_2 hT.1) ((proper_analytic_data.loc_rename γ).1.computable_pair_computable_function_closure_5_2 hT.1)
    (independent_family_measure.independent_pair_equivalence hT.symm h_indep_6 (independent_family_measure.sigma_finite_independence_unique proper_analytic_data (proper_analytic_data.loc_rename γ)) fun _ => rfl)
  have h_indep_9 : Indep (c.X n) (coordinate_projection_probabilistic_independence_bounds I) :=
    indep_of_disjoint_supports_probabilistic_independence_bounds (depends_on_singleton_modular_update_probability_2 _ _) (independent_family_measure.reindex_depends_on I) (Finset.disjoint_singleton_left.2 hnI)
  have h_indep_4 : Indep (computable_pair_computable_function_closure_5_2 (c.X n) (coordinate_projection_probabilistic_independence_bounds I)) T :=
    Indep.mono hT.symm (sieve_projection_bounds.indep_pair_projection (renaming_preserves_structure (Finset.mem_insert_self _ _))
      (coordinate_projection_support.depends_on_subset (Finset.subset_insert _ _))) (independent_family_measure.measurable_self T)
  have h_indep_13 : Indep (c.X n) (computable_pair_computable_function_closure_5_2 T (coordinate_projection_probabilistic_independence_bounds I)) :=
    Indep.mono (indep_swap_pair h_indep_9 h_indep_4) (independent_family_measure.measurable_self _)
      fun ω ω' e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  obtain ⟨τ, h_inductive_result, tau_norm_pos⟩ := exists_group_element_adding_function (f := fun ω => ((S' (T ω) : ℤ) : ZMod (q n)))
    (modular_update_probability.proj_satisfies_property (norm_inv_two_rat_le_one n) _) h_indep_13
    (sieve_projection_bounds.measurable_wrt_trans (independent_family_measure.relation_composition_right T fun g => ((S' g : ℤ) : ZMod (q n)))
      (independent_family_measure.relation_left_projection T (coordinate_projection_probabilistic_independence_bounds I)))
  have reindexed_eq_t : loc_rename τ T = T := funext fun ω => congrArg Prod.fst (congrFun tau_norm_pos ω)
  have h_height_bound_20 : loc_rename τ (coordinate_projection_probabilistic_independence_bounds I) = coordinate_projection_probabilistic_independence_bounds I := funext fun ω => congrArg Prod.snd (congrFun tau_norm_pos ω)
  have h_reindex_eq : loc_rename γ₁⁻¹ T = T := by
    calc loc_rename γ₁⁻¹ T = loc_rename γ₁⁻¹ (loc_rename γ₁ T) := by rw [h_congruence_pair]
      _ = T := group_action_inverse_compose γ₁ T
  have h1 : loc_rename γ₁ (c.X i) = loc_rename γ (c.X i) := by
    rw [← hx]
    show x ∘ loc_rename γ₁ Z = x ∘ loc_rename γ Z
    rw [congruence_pair_witness]
  have h_proper_analytic_2 : uniform_random_variable (c.X i) := modular_update_probability.proj_satisfies_property (norm_inv_two_rat_le_one i) _
  have j_squared_eq_neg_one : (0 : ℝ) < J := by linarith
  refine ⟨γ₁⁻¹ * τ * γ₁, ⟨?_, ?_⟩, ?_⟩
  · rw [kernel_distance_bounds.rename_mul, kernel_distance_bounds.rename_mul, h_congruence_pair, reindexed_eq_t, h_reindex_eq]
  · have gb_result : shift_label (c.X i) (S ∘ T) = loc_rename γ₁⁻¹ (shift_label (loc_rename γ₁ (c.X i)) (S ∘ T)) := by
      calc shift_label (c.X i) (S ∘ T) = shift_label (loc_rename γ₁⁻¹ (loc_rename γ₁ (c.X i))) (S ∘ loc_rename γ₁⁻¹ T) := by rw [group_action_inverse_compose, h_reindex_eq]
        _ = loc_rename γ₁⁻¹ (shift_label (loc_rename γ₁ (c.X i)) (S ∘ T)) := rfl
    have property_A_100 : Loc fun ω => loc_rename τ (loc_rename γ₁ (c.X i)) ω ≠ shift_label (loc_rename γ₁ (c.X i)) (S ∘ T) ω :=
      modular_update_probability.loc_pair_fst_snd ((h_proper_analytic_2.loc_rename γ₁).loc_rename τ).1 ((h_proper_analytic_2.loc_rename γ₁).1.computable_pair_computable_function_closure_5_2 hT.1)
        fun a b => a ≠ b.1 + ((S b.2 : ℤ) : ZMod (q i))
    rw [hx, kernel_distance_bounds.rename_mul, kernel_distance_bounds.rename_mul, gb_result]
    rw [show (fun ω => loc_rename γ₁⁻¹ (loc_rename τ (loc_rename γ₁ (c.X i))) ω ≠ loc_rename γ₁⁻¹ (shift_label (loc_rename γ₁ (c.X i)) (S ∘ T)) ω) =
      loc_rename γ₁⁻¹ (fun ω => loc_rename τ (loc_rename γ₁ (c.X i)) ω ≠ shift_label (loc_rename γ₁ (c.X i)) (S ∘ T) ω) from rfl,
      measure_invariant_under_reindexing γ₁⁻¹ property_A_100, h1]
    have hS' : ∀ ω, |(((p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) : ℤ) : ℝ)| ≤ m := fun ω => by
      rw [log_height_division_bound]; exact (hS ω).1
    have key := h_induction_result T S' τ hT hS' h_height_bound_20 h_inductive_result
    rw [show (fun ω => (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω)) = S ∘ T from funext log_height_division_bound] at key
    refine key.trans ?_
    have hc : ((n - (i : ℕ) : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 (Nat.sub_le _ _)).trans disjoint_not_mem
    calc ((n - (i : ℕ) : ℕ) : ℝ) * J⁻¹ ^ 5 ≤ J * J⁻¹ ^ 5 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = J⁻¹ ^ 4 := by field_simp
      _ ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ left_kernel_of_one_minus_eps.le) (by norm_num)
  · have h_units_action_eq : stabilizer_of_fixed_point Z u := hu.mono (coordinate_projection_support.depends_on_subset (Finset.subset_insert _ _))
    have h_smul : γ₁ • u = γ • u := by
      have := h_units_action_eq (γ⁻¹ * γ₁) (by rw [kernel_distance_bounds.rename_mul, congruence_pair_witness, group_action_inverse_compose])
      rwa [mul_smul, inv_smul_eq_iff] at this
    have h_bool_weight : τ • u = u := hu τ h_height_bound_20
    have e0 : 0 ≤ e := dist_nonneg.trans (he ⟨0, by omega⟩)
    have hd : dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ 2 * (n * e) := by
      have conj : dist ((γ₁⁻¹ * τ * γ₁) • u) u = dist (τ • γ₁ • u) (γ₁ • u) := by
        rw [mul_smul, mul_smul, ← _root_.dist_smul γ₁, smul_inv_smul]
      rw [conj, h_smul]
      have t1 : dist (τ • γ • u) (τ • u) = dist (γ • u) u := _root_.dist_smul τ _ _
      have t2 := dist_triangle (τ • γ • u) (τ • u) (γ • u)
      rw [t1, h_bool_weight, dist_comm u] at t2
      have hr : ((n - (i : ℕ) : ℕ) : ℝ) * e ≤ n * e :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) e0
      linarith
    rw [smul_comm _ a u, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
    have a0 : (0 : ℝ) ≤ a := a.2
    have mvpoly_nonvanishing_eventually : 0 ≤ (n : ℝ) * e := by positivity
    calc (a : ℝ) * dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ a * (2 * (n * e)) := mul_le_mul_of_nonneg_left hd a0
      _ ≤ 2 * (2 * (n * e)) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 4 * n * e := by ring

theorem positive_scale_bound {p : ℕ} {η : ℝ} {l : ℝ≥0} (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) :
    0 < epsilon_bound_lo η l ∧ ((l / epsilon_bound_lo η l : ℝ≥0) : ℝ) ≤ 2 := by
  have q_times_H1_times_exp_le_H1_pi : (2 : ℝ) ≤ l := h.q_times_H1_times_exp_le_H1_pi
  have lower_endpoint_bound : (l : ℝ) / 2 ≤ lo η l := by
    rw [lo]
    nlinarith [h.eta_lt_quarter, h.eta_pos]
  have lo_positive_row_ops_weighted_comb : 0 < lo η l := by linarith
  have coe : ((epsilon_bound_lo η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ lo_positive_row_ops_weighted_comb.le
  refine ⟨by rw [← NNReal.coe_pos, coe]; exact lo_positive_row_ops_weighted_comb, ?_⟩
  rw [NNReal.coe_div, coe, div_le_iff₀ lo_positive_row_ops_weighted_comb]
  linarith

theorem low_weight_vanishing {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n : ℕ} {l : ℝ≥0} {η δ : ℝ}
    {D : dense_data_structure W} (L : step_finite_decomposition D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : chain_of_boxes n q) {I : Finset pair_index_type_entropy_decomposition_determinant}
    {u : W.M.F} (embed_extended_into_augmented : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (hI : ∀ i < n, c.name i ∈ I) (hu : stabilizer_of_fixed_point (coordinate_projection_probabilistic_independence_bounds I) u)
    (hA : good_bound_structure_ackermann_iterate_bounds_3 L c I δ u) (sum_decomposition : sum_decomposition_by_erase) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I) = c.X i) :
    ge_pow_two (coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I)) x ((l / epsilon_bound_lo η l) • u) (fun E => l • L.G (n - i) E) (2 * δ) := by
  set Z := coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I) with morphism_evaluation_at_points
  have h_units_action_eq : stabilizer_of_fixed_point Z u := hu.mono (coordinate_projection_support.depends_on_subset (Finset.subset_insert _ _))
  obtain ⟨E', h_k_exists_2, h_surj_3⟩ := exists_independent_surjective (Fin n → ZMod (p ^ n)) (image_preserves_automorphic_data (insert (c.name n) I)).1
  let xs : (product_finite_type → Fin n → ZMod (p ^ n)) → Fin n → W.M.F :=
    fun E k => epsilon_bound_lo η l • (L.G (n - k)).up n fun ω => E ω k
  have comp : ∀ {E : product_finite_type → Fin n → ZMod (p ^ n)}, uniform_random_variable E → ∀ k, uniform_random_variable fun ω => E ω k :=
    fun {E} hE k => ((indep_pi_family_iff (E := fun k ω => E ω k)).1 hE).1 k
  have hxs : ∀ {E : product_finite_type → Fin n → ZMod (p ^ n)}, uniform_random_variable E → ∀ k, is_nonpositive_on_special_set (xs E k) ∧ stabilizer_of_fixed_point (fun ω => E ω k) (xs E k) :=
    fun {E} hE k => ⟨((L.good _).Z_equiv.phi_satisfies_property _ (lift_reduction_interpolation.exponential_sum_preserved_under_reduction (Nat.sub_le _ _) (comp hE k))).smul _,
      cond_set_closed_smul (((L.good (n - k)).Z_equiv.eqv.holds_operator_norm_indicator_properties (lift_reduction_interpolation.exponential_sum_preserved_under_reduction (Nat.sub_le _ _) (comp hE k))).mono
        (independent_family_measure.relation_composition_right (fun ω => E ω k) (lift_to_residue_field p (n - k)))) _⟩
  have h_proj_eq_self : proj_onto_config_range Z u = u := katet_metric_space.proj_of_mem_eq_self ((config_range_nonempty_closed Z).1.cone_is_star_convex (config_range_nonempty_closed Z).2) h_units_action_eq
  have proj : ∀ {E : product_finite_type → Fin n → ZMod (p ^ n)}, uniform_random_variable E → Indep E Z →
      proj_onto_config_range (computable_pair_computable_function_closure_5_2 (fun ω => E ω i) Z) (g_interpolation_def L n E ⊞₂ u) = xs E i ⊞₂ u := by
    intro E hE h_indep_5
    have shifted_scaled_element := ((indep_pi_family_iff (E := fun k ω => E ω k)).1 hE).2
    have peel : g_interpolation_def L n E = xs E i ⊞₂ box_finset_sum (Finset.univ.erase i) (xs E) :=
      sum_decomposition shifted_scaled_element (hxs hE) (Finset.mem_univ i)
    obtain ⟨𝒦, cone_indep_bounds, hmem, hN⟩ := exists_convex_set_containing_family shifted_scaled_element (hxs hE)
    have phi_satisfies_property : is_nonpositive_on_special_set (box_finset_sum (Finset.univ.erase i) (xs E)) :=
      hN _ (cone_structure_probabilistic_independence_bounds.box_finset_sum ⟨cone_indep_bounds.zero, cone_indep_bounds.smul, cone_indep_bounds.box⟩ fun k _ => hmem k)
    have invariant_element_in_range : stabilizer_of_fixed_point (fun ω (β : {β // β ≠ i}) => E ω β) (box_finset_sum (Finset.univ.erase i) (xs E)) :=
      cone_structure_probabilistic_independence_bounds.box_finset_sum (config_range_nonempty_closed _).1 fun k hk =>
        (hxs hE k).2.mono fun ω ω' e => congrFun e ⟨k, (Finset.mem_erase.1 hk).1⟩
    have h_indep_swap := sc_butterfly_convolution.indep_swap_pair (E := fun k ω => E ω k) hE i
    have h_independent_shifted : Indep (computable_pair_computable_function_closure_5_2 (fun ω => E ω i) fun ω (β : {β // β ≠ i}) => E ω β) Z :=
      Indep.mono h_indep_5 (fun ω ω' e => by
        show (E ω i, fun β : {β // β ≠ i} => E ω β) = (E ω' i, fun β : {β // β ≠ i} => E ω' β)
        rw [e]) (independent_family_measure.measurable_self Z)
    rw [peel, conditional_convolution_collapse h_indep_swap h_independent_shifted (independent_family_measure.measurable_self Z) (hxs hE i).1 (hxs hE i).2 phi_satisfies_property invariant_element_in_range h_units_action_eq,
      h_proj_eq_self]
  have measurable_wrt_proof : measurable_wrt (fun ω (k : Fin n) => int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X k)) ω) Z := fun ω ω' e => funext fun k => by
    have hk : c.X k ω = c.X k ω' := renaming_preserves_structure (Finset.mem_insert_of_mem (hI k k.2)) ω ω' e
    simp only [int_to_zmod_reduction, zmod_to_int_lift]
    rw [hk]
  obtain ⟨hF₀, h_shift_bound_2⟩ := sieve_projection_bounds.shift h_k_exists_2 h_surj_3 measurable_wrt_proof
  have hF : uniform_random_variable fun ω (k : Fin n) => E' ω k + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X k)) ω := hF₀
  have h_kernel_bound_4 : Indep (fun ω (k : Fin n) => E' ω k + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X k)) ω) Z := h_shift_bound_2
  have h_not_in_ideal_2 : measurable_wrt (fun ω => int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X i)) ω) Z := fun ω ω' e => congrFun (measurable_wrt_proof ω ω' e) i
  have congr : ∀ w : W.M.F, proj_onto_config_range (computable_pair_computable_function_closure_5_2 (fun ω => E' ω i + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X i)) ω) Z) w =
      proj_onto_config_range (computable_pair_computable_function_closure_5_2 (fun ω => E' ω i) Z) w := fun w => barycenter_well_defined
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have eval_rename_sum_inr_eq_aeval_map := h_not_in_ideal_2 ω ω' e2
      simp only at eval_rename_sum_inr_eq_aeval_map
      exact Prod.ext (show E' ω i + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X i)) ω = E' ω' i + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X i)) ω' by
        rw [e1, eval_rename_sum_inr_eq_aeval_map]) e2)
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have eval_rename_sum_inr_eq_aeval_map := h_not_in_ideal_2 ω ω' e2
      simp only at eval_rename_sum_inr_eq_aeval_map
      rw [eval_rename_sum_inr_eq_aeval_map] at e1
      exact Prod.ext (add_right_cancel e1) e2) w
  have above := hA E' h_k_exists_2 (Indep.mono h_surj_3 (independent_family_measure.measurable_self _) (coordinate_projection_support.depends_on_subset (Finset.subset_insert _ _)))
  have key : dist (xs (fun ω k => E' ω k + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X k)) ω) i ⊞₂ u) (xs E' i ⊞₂ u) ≤ δ := by
    rw [← proj hF h_kernel_bound_4, ← proj h_k_exists_2 h_surj_3, congr]
    exact (projection_lipschitz_sieve_projection_bounds _ _ _).trans above
  set E₀ : product_finite_type → ZMod (p ^ (n - i)) := lift_to_residue_field p (n - i) ∘ fun ω => E' ω i with h_disjoint_surj_2
  have submodule_transfer_eq : (lift_to_residue_field p (n - i) ∘ fun ω => E' ω i + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X i)) ω) =
      fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i))) := by
    funext ω
    have h_eval_eq_3 : x (Z ω) = c.X i ω := congrFun hx ω
    simp only [Function.comp_apply, h_disjoint_surj_2, h_eval_eq_3, int_to_zmod_reduction, zmod_to_int_lift, Int.cast_natCast]
    rw [cast_zmod_add (Nat.sub_le _ _), lift_reduction_interpolation.zmod_lift_of_nat_is_identity (Nat.sub_le _ _)]
  obtain ⟨positive_scale_bound_2, div_inv_bound⟩ := positive_scale_bound embed_extended_into_augmented
  have h_analytic_data : uniform_random_variable E₀ := lift_reduction_interpolation.exponential_sum_preserved_under_reduction (Nat.sub_le _ _) (comp h_k_exists_2 i)
  have h_indep_2 : Indep E₀ Z :=
    Indep.mono h_surj_3 (fun ω ω' e => by simp only [h_disjoint_surj_2, Function.comp_apply, e]) (independent_family_measure.measurable_self Z)
  refine approx_from_dist_bound (equivalence_preserved_under_scaling (L.good _).Z_equiv.eqv l) (cond_set_closed_smul h_units_action_eq _) h_analytic_data h_indep_2 ?_
  have scale : ∀ y : W.M.F, l • y ⊞₂ (l / epsilon_bound_lo η l) • u = (l / epsilon_bound_lo η l) • (epsilon_bound_lo η l • y ⊞₂ u) := fun y => by
    rw [smul_sup_x, smul_smul, div_mul_cancel₀ _ positive_scale_bound_2.ne']
  have d0 : 0 ≤ δ := dist_nonneg.trans key
  rw [scale, scale, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
  have F_a_relation : dist (epsilon_bound_lo η l • L.G (n - i) (fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i)))) ⊞₂ u)
      (epsilon_bound_lo η l • L.G (n - i) E₀ ⊞₂ u) ≤ δ := by
    rw [← submodule_transfer_eq]
    exact key
  calc ((l / epsilon_bound_lo η l : ℝ≥0) : ℝ) * _ ≤ ((l / epsilon_bound_lo η l : ℝ≥0) : ℝ) * δ := mul_le_mul_of_nonneg_left F_a_relation (by positivity)
    _ ≤ 2 * δ := mul_le_mul_of_nonneg_right div_inv_bound d0

end renaming_approximation_bounds

theorem main_theorem_lattice_approximation_construction_2 (sum_decomposition : sum_decomposition_by_erase) : renaming_approximation_bounds := by
  intro p _ _ W _ n l θ R t J m η δ e D L q _ c I u hnum embed_extended_into_augmented hq norm_inv_two_rat_le_one hI hnI hu hA he hm disjoint_not_mem i x hx
  have left_kernel_of_one_minus_eps : 1 < J := by nlinarith [hnum.entropy_of_map.2.1, hnum.entropy_of_map.2.2]
  exact ⟨renaming_approximation_bounds.local_to_global_transfer_renaming_approximation_bounds c left_kernel_of_one_minus_eps hq norm_inv_two_rat_le_one hI hnI hu he hm disjoint_not_mem i x hx (renaming_approximation_bounds.positive_scale_bound embed_extended_into_augmented).2,
    renaming_approximation_bounds.low_weight_vanishing L c embed_extended_into_augmented hI hu hA sum_decomposition i x hx⟩

end bounded_height_framework.E.lattice_approximation_construction
