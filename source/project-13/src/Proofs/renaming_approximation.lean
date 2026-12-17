import Proofs.lattice_approximation_ladder
import Proofs.zmod_gauss_sum_reduction
import Proofs.shear_variance_parameters

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace box_extension_covering

theorem renaming_preserves_structure {q l : ℕ} {J : Finset pair_index_type_entropy_decomposition_determinant} (h : index_shift_fn q l ∈ J) : measurable_wrt (single_entry_row q l) (coordinate_projection_probabilistic_independence_bounds J) :=
  kernel_distance_bounds.depends_on_subset ((depends_on_singleton_modular_update_probability_2 q l).mono (by simpa using h))

theorem renaming_preserves_property_renaming_approximation_bounds {g : equiv_relabeling_as_monodromy_matrix} {J : Finset pair_index_type_entropy_decomposition_determinant} (h : Renaming g.1 J) :
    measurable_wrt (loc_rename g (coordinate_projection_probabilistic_independence_bounds J)) (coordinate_projection_probabilistic_independence_bounds J) :=
  fun ω ω' e => by
    have key := (kernel_distance_bounds.renaming_iff_characterization.1 h.mem_inv_x).2 ω ω' fun n hn => congrFun e ⟨n, hn⟩
    exact funext fun n => key n.1 n.2

theorem sequence_strictly_decreasing {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (left_kernel_of_one_minus_eps : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (norm_inv_two_rat_le_one : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have pos : (0 : ℝ) < q (b + 1) := by
        exact_mod_cast (by linarith [norm_inv_two_rat_le_one (b + 1)] : 0 < q (b + 1))
      have lam_ge_100 : (1 : ℝ) < J ^ 45 := one_lt_pow₀ left_kernel_of_one_minus_eps (by norm_num)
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
        probability_x (fun ω => loc_rename τ (loc_rename γ (c.X (n - r))) ω ≠ shift_label (loc_rename γ (c.X (n - r)))
                       (fun ω => (p : ℤ) ^ r * S (T ω)) ω)
          ≤ r * J⁻¹ ^ 5 := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1, Renaming.one_2 _, by simp, fun k _ => rfl, fun T S τ _ _ _ h_inductive_result => ?_⟩
    refine (sieve_projection_bounds.prob_mono_modular_update_probability fun ω h => ?_).trans
        (le_of_eq (by simp [probability_x]) : probability_x (fun _ => False) ≤ _)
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
      calc dist (γ • B.g p • u) u ≤ dist (γ • B.g p • u) (γ • u) + dist (γ • u) u :=
            dist_triangle _ _ _
        _ ≤ e + r * e := by linarith
        _ = ((r + 1 : ℕ) : ℝ) * e := by push_cast; ring
    · rw [kernel_distance_bounds.rename_mul]
      have kernel_nonzero : c.name k' ∉ ({index_shift_fn (q k) B.box_dim, index_shift_fn (q (k + 1)) B.box_nat} : Finset pair_index_type_entropy_decomposition_determinant) := by
        rw [box_dim, box_nat]
        have a1 := box_extension_covering.sequence_strictly_decreasing left_kernel_of_one_minus_eps hq norm_inv_two_rat_le_one (show k' < k by omega) (by omega)
        have a2 := box_extension_covering.sequence_strictly_decreasing left_kernel_of_one_minus_eps hq norm_inv_two_rat_le_one (show k' < k + 1 by omega) (by omega)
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
    · intro Γ T S τ hT hS h_height_bound_5 h_inductive_result
      set Y := loc_rename γ (c.X (k + 1)) with hY
      have reindexed_eq : loc_rename γ (c.X k) = c.X k := h_gamma_composition k (by omega)
      have h_tau_fixed : loc_rename τ (c.X k) = c.X k := stabilizer_preserves_dependent h_height_bound_5 (box_extension_covering.renaming_preserves_structure (hI k main_result_q_submodule_and_formal_series))
      have form : loc_rename (γ * B.g p) (c.X k) = fun ω =>
          c.X k ω + (((p : ℤ) * zmod_to_int_lift Y ω : ℤ) : ZMod (q k)) := by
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
        rw [pow_succ, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ))]
        have := mul_le_mul_of_nonneg_left p1
          (mul_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r) (abs_nonneg ((S (T ω) : ℝ))))
        linarith
      have applied_bound_2 := h_induction_result T S τ hT hS' h_height_bound_5 h_inductive_result
      rw [from_membership] at applied_bound_2
      have proper_analytic : uniform_random_variable Y := (modular_update_probability.proj_satisfies_property (norm_inv_two_rat_le_one (k + 1)) _).loc_rename γ
      have h_measurable_3 : measurable_wrt Y (coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I)) := by
        have opaque_X_property_from_group_data : c.name (k + 1) ∈ insert (c.name n) I := by
          rcases Nat.lt_or_ge (k + 1) n with h | h
          · exact Finset.mem_insert_of_mem (hI (k + 1) h)
          · have : k + 1 = n := by omega
            rw [this]
            exact Finset.mem_insert_self _ _
        exact sieve_projection_bounds.measurable_wrt_trans (renaming_stabilizer_and_projections.preserved_under_map_renaming_stabilizer_and_projections (box_extension_covering.renaming_preserves_structure opaque_X_property_from_group_data) γ)
          (box_extension_covering.renaming_preserves_property_renaming_approximation_bounds gamma_bound_2)
      have indep_scaled : Indep Y fun ω => (p : ℤ) ^ r * S (T ω) :=
        Indep.mono hT.symm h_measurable_3 (independent_family_measure.relation_composition_right T fun g => (p : ℤ) ^ r * S g)
      have h_discrepancy_bound_2 := small_v_discrepancy_bound proper_analytic indep_scaled hS'
      have h_q_n_le_q_k1 : (q n : ℝ) ≤ q (k + 1) := by
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact_mod_cast (box_extension_covering.sequence_strictly_decreasing left_kernel_of_one_minus_eps hq norm_inv_two_rat_le_one h le_rfl).le
        · have : k + 1 = n := by omega
          rw [this]
      have scaling_factor_positive_cone_pullback_descent : (0 : ℝ) < q (k + 1) := by
        exact_mod_cast (by linarith [norm_inv_two_rat_le_one (k + 1)] : 0 < q (k + 1))
      have wj_pos : (0 : ℝ) < J := by linarith
      have wrap : m / q (k + 1) ≤ J⁻¹ ^ 5 := by
        rw [div_le_iff₀ scaling_factor_positive_cone_pullback_descent, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
      refine (sieve_projection_bounds.prob_mono_modular_update_probability fun ω h => ?_).trans
          ((sieve_projection_bounds.outer_measure_union_bound_sieve_projection_bounds_2 applied_bound_2 (h_discrepancy_bound_2.trans wrap)).trans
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

theorem approximation_bound_with_renamings {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {q : ℕ → ℕ}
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
  have log_height_division_bound : ∀ ω, (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) = S (T ω) :=
      fun ω => Int.mul_ediv_cancel' (hS ω).2
  have proper_analytic_data : uniform_random_variable Z := image_preserves_automorphic_data _
  have h_indep_6 : Indep (loc_rename γ Z) T := Indep.mono hT.symm (renaming_preserves_property_renaming_approximation_bounds gamma_bound_2)
      (independent_family_measure.measurable_self T)
  obtain ⟨γ₁, congruence_pair_witness, h_congruence_pair⟩ := independent_family_measure.congruence_pair_local (proper_analytic_data.1.shifted_pair hT.1)
      ((proper_analytic_data.loc_rename γ).1.shifted_pair hT.1)
    (independent_family_measure.independent_pair_equivalence hT.symm h_indep_6
        (independent_family_measure.sigma_finite_independence_unique proper_analytic_data (proper_analytic_data.loc_rename γ)) fun _ => rfl)
  have h_indep_9 : Indep (c.X n) (coordinate_projection_probabilistic_independence_bounds I) :=
    indep_of_disjoint_supports_probabilistic_independence_bounds (depends_on_singleton_modular_update_probability_2 _ _) (independent_family_measure.reindex_depends_on I)
        (Finset.disjoint_singleton_left.2 hnI)
  have h_indep_4 : Indep (shifted_pair (c.X n) (coordinate_projection_probabilistic_independence_bounds I)) T :=
    Indep.mono hT.symm (sieve_projection_bounds.indep_pair_projection (renaming_preserves_structure (Finset.mem_insert_self _ _))
      (coordinate_projection_support.depends_on_subset (Finset.subset_insert _ _))) (independent_family_measure.measurable_self T)
  have h_indep_11 : Indep (c.X n) (shifted_pair T (coordinate_projection_probabilistic_independence_bounds I)) :=
    Indep.mono (indep_swap_pair h_indep_9 h_indep_4) (independent_family_measure.measurable_self _)
      fun ω ω' e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  obtain ⟨τ, h_inductive_result, tau_norm_pos⟩ := exists_group_element_adding_function (f := fun ω => ((S' (T ω) : ℤ) : ZMod (q n)))
    (modular_update_probability.proj_satisfies_property (norm_inv_two_rat_le_one n) _) h_indep_11
    (sieve_projection_bounds.measurable_wrt_trans (independent_family_measure.relation_composition_right T fun g => ((S' g : ℤ) : ZMod (q n)))
      (independent_family_measure.relation_left_projection T (coordinate_projection_probabilistic_independence_bounds I)))
  have reindexed_eq_t : loc_rename τ T = T := funext fun ω => congrArg Prod.fst (congrFun tau_norm_pos ω)
  have h_height_bound_5 : loc_rename τ (coordinate_projection_probabilistic_independence_bounds I) = coordinate_projection_probabilistic_independence_bounds I := funext fun ω => congrArg Prod.snd (congrFun tau_norm_pos ω)
  have h_reindex_eq : loc_rename γ₁⁻¹ T = T := by
    calc loc_rename γ₁⁻¹ T = loc_rename γ₁⁻¹ (loc_rename γ₁ T) := by rw [h_congruence_pair]
      _ = T := group_action_inverse_compose γ₁ T
  have h1 : loc_rename γ₁ (c.X i) = loc_rename γ (c.X i) := by
    rw [← hx]
    show x ∘ loc_rename γ₁ Z = x ∘ loc_rename γ Z
    rw [congruence_pair_witness]
  have h_proper_analytic_3 : uniform_random_variable (c.X i) := modular_update_probability.proj_satisfies_property (norm_inv_two_rat_le_one i) _
  have j_squared_eq_neg_one : (0 : ℝ) < J := by linarith
  refine ⟨γ₁⁻¹ * τ * γ₁, ⟨?_, ?_⟩, ?_⟩
  · rw [kernel_distance_bounds.rename_mul, kernel_distance_bounds.rename_mul, h_congruence_pair, reindexed_eq_t, h_reindex_eq]
  · have gb_result : shift_label (c.X i) (S ∘ T) = loc_rename γ₁⁻¹ (shift_label (loc_rename γ₁ (c.X i)) (S ∘ T)) := by
      calc shift_label (c.X i) (S ∘ T) = shift_label (loc_rename γ₁⁻¹ (loc_rename γ₁ (c.X i))) (S ∘ loc_rename γ₁⁻¹ T) := by
            rw [group_action_inverse_compose, h_reindex_eq]
        _ = loc_rename γ₁⁻¹ (shift_label (loc_rename γ₁ (c.X i)) (S ∘ T)) := rfl
    have property_A_100 : Loc fun ω => loc_rename τ (loc_rename γ₁ (c.X i)) ω ≠ shift_label (loc_rename γ₁ (c.X i)) (S ∘ T) ω :=
      modular_update_probability.loc_pair_fst_snd ((h_proper_analytic_3.loc_rename γ₁).loc_rename τ).1 ((h_proper_analytic_3.loc_rename γ₁).1.shifted_pair hT.1)
        fun a b => a ≠ b.1 + ((S b.2 : ℤ) : ZMod (q i))
    rw [hx, kernel_distance_bounds.rename_mul, kernel_distance_bounds.rename_mul, gb_result]
    rw [show (fun ω => loc_rename γ₁⁻¹ (loc_rename τ (loc_rename γ₁ (c.X i))) ω ≠ loc_rename γ₁⁻¹
        (shift_label (loc_rename γ₁ (c.X i)) (S ∘ T)) ω) =
      loc_rename γ₁⁻¹ (fun ω => loc_rename τ (loc_rename γ₁ (c.X i)) ω ≠ shift_label (loc_rename γ₁ (c.X i)) (S ∘ T) ω) from rfl,
      measure_invariant_under_reindexing γ₁⁻¹ property_A_100, h1]
    have hS' : ∀ ω, |(((p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) : ℤ) : ℝ)| ≤ m := fun ω => by
      rw [log_height_division_bound]; exact (hS ω).1
    have key := h_induction_result T S' τ hT hS' h_height_bound_5 h_inductive_result
    rw [show (fun ω => (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω)) = S ∘ T from funext log_height_division_bound] at key
    refine key.trans ?_
    have hc : ((n - (i : ℕ) : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 (Nat.sub_le _ _)).trans disjoint_not_mem
    calc ((n - (i : ℕ) : ℕ) : ℝ) * J⁻¹ ^ 5 ≤ J * J⁻¹ ^ 5 :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = J⁻¹ ^ 4 := by field_simp
      _ ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ left_kernel_of_one_minus_eps.le)
          (by norm_num)
  · have h_units_action_eq : stabilizer_of_fixed_point Z u := hu.mono (coordinate_projection_support.depends_on_subset (Finset.subset_insert _ _))
    have h_smul : γ₁ • u = γ • u := by
      have := h_units_action_eq (γ⁻¹ * γ₁) (by rw [kernel_distance_bounds.rename_mul, congruence_pair_witness, group_action_inverse_compose])
      rwa [mul_smul, inv_smul_eq_iff] at this
    have h_bool_weight : τ • u = u := hu τ h_height_bound_5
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
    calc (a : ℝ) * dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ a * (2 * (n * e)) :=
          mul_le_mul_of_nonneg_left hd a0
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

theorem low_weight_vanishing {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n : ℕ} {l : ℝ≥0}
    {η δ : ℝ}
    {D : dense_data_structure W} (L : step_finite_decomposition D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : chain_of_boxes n q)
    {I : Finset pair_index_type_entropy_decomposition_determinant}
    {u : W.M.F} (embed_extended_into_augmented : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (hI : ∀ i < n, c.name i ∈ I) (hu : stabilizer_of_fixed_point (coordinate_projection_probabilistic_independence_bounds I) u)
    (hA : weighted_homogeneous_support_condition L c I δ u) (sum_decomposition : fold_decomposition) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I) = c.X i) :
    ge_pow_two (coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I)) x ((l / epsilon_bound_lo η l) • u) (fun E => l • L.G (n - i) E) (2 * δ) := by
  set Z := coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I) with morphism_evaluation_at_points
  have h_units_action_eq : stabilizer_of_fixed_point Z u := hu.mono (coordinate_projection_support.depends_on_subset (Finset.subset_insert _ _))
  obtain ⟨E', h_k_exists, h_surj_3⟩ := exists_independent_surjective (Fin n → ZMod (p ^ n)) (image_preserves_automorphic_data (insert (c.name n) I)).1
  let xs : (product_finite_type → Fin n → ZMod (p ^ n)) → Fin n → W.M.F :=
    fun E k => epsilon_bound_lo η l • (L.G (n - k)).up n fun ω => E ω k
  have comp : ∀ {E : product_finite_type → Fin n → ZMod (p ^ n)}, uniform_random_variable E → ∀ k, uniform_random_variable fun ω => E ω k :=
    fun {E} hE k => ((indep_pi_family_iff (E := fun k ω => E ω k)).1 hE).1 k
  have hxs : ∀ {E : product_finite_type → Fin n → ZMod (p ^ n)}, uniform_random_variable E → ∀ k, is_nonpositive_on_special_set (xs E k) ∧
      stabilizer_of_fixed_point (fun ω => E ω k) (xs E k) :=
    fun {E} hE k => ⟨((L.good _).Z_equiv.top_and_satisfy _
        (lift_reduction_interpolation.exponential_sum_preserved_under_reduction (Nat.sub_le _ _) (comp hE k))).smul _,
      cond_set_closed_smul (((L.good (n - k)).Z_equiv.eqv.flat_implies
          (lift_reduction_interpolation.exponential_sum_preserved_under_reduction (Nat.sub_le _ _) (comp hE k))).mono
        (independent_family_measure.relation_composition_right (fun ω => E ω k) (subgroup_map p (n - k)))) _⟩
  have h_proj_eq_self : proj_onto_config_range Z u = u := katet_metric_space.proj_of_mem_eq_self ((config_range_nonempty_closed Z).1.cone_is_star_convex (config_range_nonempty_closed Z).2) h_units_action_eq
  have proj : ∀ {E : product_finite_type → Fin n → ZMod (p ^ n)}, uniform_random_variable E → Indep E Z →
      proj_onto_config_range (shifted_pair (fun ω => E ω i) Z) (g_interpolation_def L n E ⊞₂ u) = xs E i ⊞₂ u := by
    intro E hE h_indep_5
    have shifted_scaled_element := ((indep_pi_family_iff (E := fun k ω => E ω k)).1 hE).2
    have peel : g_interpolation_def L n E = xs E i ⊞₂ box_finset_sum (Finset.univ.erase i) (xs E) :=
      sum_decomposition shifted_scaled_element (hxs hE) (Finset.mem_univ i)
    obtain ⟨𝒦, cone_indep_bounds, hmem, hN⟩ := exists_convex_set_containing_family shifted_scaled_element (hxs hE)
    have top_and_satisfy : is_nonpositive_on_special_set (box_finset_sum (Finset.univ.erase i) (xs E)) :=
      hN _ (cone_structure_probabilistic_independence_bounds.box_finset_sum ⟨cone_indep_bounds.zero, cone_indep_bounds.smul, cone_indep_bounds.box⟩ fun k _ => hmem k)
    have invariant_element_in_range : stabilizer_of_fixed_point (fun ω (β : {β // β ≠ i}) => E ω β) (box_finset_sum (Finset.univ.erase i) (xs E)) :=
      cone_structure_probabilistic_independence_bounds.box_finset_sum (config_range_nonempty_closed _).1 fun k hk =>
        (hxs hE k).2.mono fun ω ω' e => congrFun e ⟨k, (Finset.mem_erase.1 hk).1⟩
    have h_indep_swap := sc_butterfly_convolution.indep_swap_pair (E := fun k ω => E ω k) hE i
    have h_independent_shifted : Indep (shifted_pair (fun ω => E ω i) fun ω (β : {β // β ≠ i}) => E ω β) Z :=
      Indep.mono h_indep_5 (fun ω ω' e => by
        show (E ω i, fun β : {β // β ≠ i} => E ω β) = (E ω' i, fun β : {β // β ≠ i} => E ω' β)
        rw [e]) (independent_family_measure.measurable_self Z)
    rw [peel, conditional_convolution_collapse h_indep_swap h_independent_shifted (independent_family_measure.measurable_self Z) (hxs hE i).1
        (hxs hE i).2 top_and_satisfy invariant_element_in_range h_units_action_eq,
      h_proj_eq_self]
  have measurable_wrt_proof : measurable_wrt (fun ω (k : Fin n) => int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X k)) ω) Z :=
      fun ω ω' e => funext fun k => by
    have hk : c.X k ω = c.X k ω' := renaming_preserves_structure (Finset.mem_insert_of_mem (hI k k.2)) ω ω' e
    simp only [int_to_zmod_reduction, zmod_to_int_lift]
    rw [hk]
  obtain ⟨hF₀, h_shift_bound_2⟩ := sieve_projection_bounds.shift h_k_exists h_surj_3 measurable_wrt_proof
  have hF : uniform_random_variable fun ω (k : Fin n) => E' ω k + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X k)) ω := hF₀
  have h_kernel_bound_3 : Indep (fun ω (k : Fin n) => E' ω k + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X k)) ω) Z := h_shift_bound_2
  have h_not_in_ideal_2 : measurable_wrt (fun ω => int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X i)) ω) Z := fun ω ω' e => congrFun (measurable_wrt_proof ω ω' e) i
  have congr : ∀ w : W.M.F, proj_onto_config_range (shifted_pair (fun ω => E' ω i + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X i)) ω) Z) w =
      proj_onto_config_range (shifted_pair (fun ω => E' ω i) Z) w := fun w => barycenter_well_defined
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have eval_rename_sum_inr_eq_aeval_map := h_not_in_ideal_2 ω ω' e2
      simp only at eval_rename_sum_inr_eq_aeval_map
      exact Prod.ext (show E' ω i + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X i)) ω =
          E' ω' i + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X i)) ω' by
        rw [e1, eval_rename_sum_inr_eq_aeval_map]) e2)
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have eval_rename_sum_inr_eq_aeval_map := h_not_in_ideal_2 ω ω' e2
      simp only at eval_rename_sum_inr_eq_aeval_map
      rw [eval_rename_sum_inr_eq_aeval_map] at e1
      exact Prod.ext (add_right_cancel e1) e2) w
  have above := hA E' h_k_exists (Indep.mono h_surj_3 (independent_family_measure.measurable_self _)
      (coordinate_projection_support.depends_on_subset (Finset.subset_insert _ _)))
  have key : dist (xs (fun ω k => E' ω k + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X k)) ω) i ⊞₂ u)
      (xs E' i ⊞₂ u) ≤ δ := by
    rw [← proj hF h_kernel_bound_3, ← proj h_k_exists h_surj_3, congr]
    exact (projection_lipschitz_sieve_projection_bounds _ _ _).trans above
  set E₀ : product_finite_type → ZMod (p ^ (n - i)) := subgroup_map p (n - i) ∘ fun ω => E' ω i with h_disjoint_surj_2
  have submodule_transfer_eq : (subgroup_map p (n - i) ∘ fun ω => E' ω i + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X i)) ω) =
      fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i))) := by
    funext ω
    have h_eval_eq : x (Z ω) = c.X i ω := congrFun hx ω
    simp only [Function.comp_apply, h_disjoint_surj_2, h_eval_eq, int_to_zmod_reduction, zmod_to_int_lift, Int.cast_natCast]
    rw [cast_zmod_add (Nat.sub_le _ _), lift_reduction_interpolation.zmod_lift_of_nat_is_identity (Nat.sub_le _ _)]
  obtain ⟨positive_scale_bound_2, div_inv_bound⟩ := positive_scale_bound embed_extended_into_augmented
  have h_analytic_data : uniform_random_variable E₀ := lift_reduction_interpolation.exponential_sum_preserved_under_reduction (Nat.sub_le _ _) (comp h_k_exists i)
  have h_indep_3 : Indep E₀ Z :=
    Indep.mono h_surj_3 (fun ω ω' e => by simp only [h_disjoint_surj_2, Function.comp_apply, e])
        (independent_family_measure.measurable_self Z)
  refine approx_from_dist_bound (equivalence_preserved_under_scaling (L.good _).Z_equiv.eqv l) (cond_set_closed_smul h_units_action_eq _) h_analytic_data h_indep_3 ?_
  have scale : ∀ y : W.M.F, l • y ⊞₂ (l / epsilon_bound_lo η l) • u = (l / epsilon_bound_lo η l) • (epsilon_bound_lo η l • y ⊞₂ u) :=
      fun y => by
    rw [smul_sup_2, smul_smul, div_mul_cancel₀ _ positive_scale_bound_2.ne']
  have d0 : 0 ≤ δ := dist_nonneg.trans key
  rw [scale, scale, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
  have F_a_relation : dist (epsilon_bound_lo η l • L.G (n - i)
      (fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i)))) ⊞₂ u)
      (epsilon_bound_lo η l • L.G (n - i) E₀ ⊞₂ u) ≤ δ := by
    rw [← submodule_transfer_eq]
    exact key
  calc ((l / epsilon_bound_lo η l : ℝ≥0) : ℝ) * _ ≤ ((l / epsilon_bound_lo η l : ℝ≥0) : ℝ) * δ :=
        mul_le_mul_of_nonneg_left F_a_relation (by positivity)
    _ ≤ 2 * δ := mul_le_mul_of_nonneg_right div_inv_bound d0

end box_extension_covering

theorem box_extension_covering_main (sum_decomposition : fold_decomposition) : box_extension_covering := by
  intro p _ _ W _ n l θ R t J m η δ e D L q _ c I u hnum embed_extended_into_augmented hq norm_inv_two_rat_le_one hI hnI hu hA he hm disjoint_not_mem i x hx
  have left_kernel_of_one_minus_eps : 1 < J := by nlinarith [hnum.entropy_entropy_decomposition_determinant.2.1, hnum.entropy_entropy_decomposition_determinant.2.2]
  exact ⟨box_extension_covering.approximation_bound_with_renamings c left_kernel_of_one_minus_eps hq norm_inv_two_rat_le_one hI hnI hu he hm disjoint_not_mem i x hx
      (box_extension_covering.positive_scale_bound embed_extended_into_augmented).2,
    box_extension_covering.low_weight_vanishing L c embed_extended_into_augmented hI hu hA sum_decomposition i x hx⟩

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes normed_smul_metric_space
open bounded_height_framework.schanuel_constants_2 (growth_parameters scale_param)

namespace truncation_and_sieve_error_bounds

theorem sieve_bound_composed_function {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n j : ℕ} (hj : j ≤ n)
    {E : product_finite_type → ZMod (p ^ n)}
    {V : product_finite_type → ℤ} (h : zmod_equidistribution_main s E V) :
    uniform_random_variable (subgroup_map p j ∘ E) ∧ probability_x (fun ω => (subgroup_map p j ∘ E) ω ≠ int_to_zmod_reduction (p ^ j) V ω) ≤ s.J⁻¹ ^ 4 := by
  refine ⟨h.1.comp (lift_map_is_injective hj), (modular_update_probability.prob_mono_modular_update_probability fun ω kernel_nonzero heq => kernel_nonzero ?_).trans h.2⟩
  simp only [Function.comp_apply, subgroup_map, int_to_zmod_reduction] at heq ⊢
  rw [heq, ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow p hj)]

end truncation_and_sieve_error_bounds

theorem approximation_extension_from_hypotheses (h_base_point : index_bound_condition_lattice_approximation_construction) (h_param_constraints : base_parameter_bounds)
    (h_indep_transform_2 : indep_local_factorization) (h_dist_bound_6 : distance_bound_close_functions) : truncation_and_sieve_error_bounds := by
  intro K A d C n a s _ _ _ 𝒮 Δ k j Q _ Z x v R B ς e δ b Y hA hs from_membership _ hj hQ boolean_component_weight hR hB hsrc hY hper
  have ok := hs.ok
  have hL : bounded_height_framework.schanuel_constants_2.good_state_structure s := bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1 bounded_height_framework.schanuel_constants_2.eventually_good_regime s ok
  obtain ⟨C₁, rfl, height_product_bound_height_invariance_and_dependence⟩ := bounded_height_framework.schanuel_constants_2.approximation_step_good_regime_eventual_bounds (C₀ := 10) hA le_rfl 2
      (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega))
  obtain ⟨C₂, rfl, h_vf_bound⟩ := bounded_height_framework.schanuel_constants_2.approximation_existence_with_distance_probabilistic_independence_bounds_3 (n := n) (C₀ := 10) hA le_rfl 3
    (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega))
  have hcop := bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1
    (bounded_height_framework.schanuel_constants_2.frobenius_composition (n := n) (C₀ := 10) hA le_rfl 3 (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega))) s ok
  rw [bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff] at height_product_bound_height_invariance_and_dependence h_vf_bound
  have h_equiv_up : ∀ p, Eqv ((Y p).up n) := fun p g E hE => (hY p).1 g _ (hE.comp (lift_map_is_injective hj))
  have hJ2 : s.J ≤ s.J ^ 2 := le_self_pow₀ (hL.lam_ge_1.trans hL.J) two_ne_zero
  have h_compat : s.lam ^ 138 ≤ s.J := (hL.two_pow_q_le_C (by have := K.h_be_lower_bound; omega)).trans ok.2.2.1
  have h3 : R + s.lam * scale_param s ^ 2 + 2 ≤ s.lam ^ 3 := by
    linarith [hL.lam_t_sq_bound, hL.lam_pow_strict_decay (show 2 < 3 by omega), hL.q_pow_ge_one 2]
  have hti : s.sc_inv_lam_pow_c 3 ≤ s.sc_inv_lam_pow_c 1 := hL.sc_inv_lam_pow_antitone_good_regime_parameter_bounds_3 (by omega)
  have h_bounded_by_one := hL.g_le_one 3
  have key : ∀ V, parameter_size_constraints_complexity_degree_bounds s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.S_bound n 10 k) →
      ∃ u, IsRat d u (R + s.lam * scale_param s ^ 2 + 2) (B + s.lam ^ 138) ∧
        bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 (ς + 2 * s.sc_inv_lam_pow_c 1) (e + δ + 4) u (fun p => (Y p).up n) V := by
    intro V h_good_regime hV
    rcases isEmpty_or_nonempty (divisibility_constraints_full 10 s.J) with hP | ⟨⟨p₀⟩⟩
    · exact ⟨v, boolean_component_weight.mono (by nlinarith [mul_nonneg hL.sieve_lambda_positive.le (sq_nonneg (scale_param s))])
          (by linarith [hL.q_pow_ge_one 138]),
        almost_every_def.mono hper (by linarith [hL.sc_inv_lam_pow_positive_good_regime_parameter_bounds_3 1]) fun p => isEmptyElim p⟩
    have morphism_evaluation_at_points := (hsrc p₀).loc
    obtain ⟨g, -, hind⟩ := h_indep_transform_2 (T := fun _ : product_finite_type => ()) (modular_update_probability.local_variable_independent_of_trivial morphism_evaluation_at_points).symm h_good_regime.1
    set V' := loc_rename g V
    have h_indep_trans : Indep V' Z := modular_update_probability.indep_trans_left hind fun _ _ e => congrArg Prod.fst e
    have reindexed_loc : Loc V' := h_good_regime.1.loc_rename g
    have hW : uniform_random_variable (shift_label (x ∘ Z) V') := property_preserved_under_combination (hsrc p₀).bool_generator
        (modular_update_probability.indep_trans_left h_indep_trans.symm fun _ _ e => congrArg x e)
    have h_j_bound_2 : bounded_height_framework.schanuel_constants_2.choice_admissibility s Q := by
      have h_deep_component := (h_param_constraints hs).2.2.2.2.2.2.2
      have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
      have nonvanishing_log_representation : Real.log Q ≤ Real.log (size n s 0) := Real.log_le_log h_log_height_nonneg_2 (by exact_mod_cast hQ)
      have h_last_bound : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast hs.order
      unfold bounded_height_framework.schanuel_constants_2.choice_admissibility
      nlinarith
    obtain ⟨v₁, hv₁, -, lift_congruence⟩ := height_product_bound_height_invariance_and_dependence s ok _ v R B hW h_j_bound_2 boolean_component_weight (by linarith [hL.q_pow_ge_one 2]) hB
    rw [show 3 * 2 + 11 = 17 from rfl] at hv₁
    obtain ⟨w, hw, -, val_eq_mod⟩ := h_vf_bound s ok 𝒮 V' v₁ _ _
        (fun p => b p ⊞₂ s.s_eq_lam • kernel_quotient_path_construction (𝒮 p).W (shift_label (x ∘ Z) V')) reindexed_loc hv₁
      (by linarith) (by linarith [hL.two_pow_q_le_C (show 17 ≤ 138 by omega)])
    rw [show 30 * 3 + 47 = 137 from rfl] at hw
    have lift : bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 (ς + 2 * s.sc_inv_lam_pow_c 1) (e + δ + 4) w (fun p => (Y p).up n) V' := by
      refine almost_every_def.mono ((hper.ramsey_and lift_congruence).ramsey_and val_eq_mod) (by linarith) ?_
      rintro p ⟨⟨⟨hpe, hpd⟩, hp₁⟩, hp₂⟩ E hE
      obtain ⟨trunc_error_bound, h_trunc_error_bound⟩ := truncation_and_sieve_error_bounds.sieve_bound_composed_function hj hE
      have of_target := h_dist_bound_6 ((h_base_point hs) p).1 hj (hsrc p) (hY p) hpd V' h_indep_trans
        (fun ω => by have := hV (g.1.symm ω); simp only [V', loc_rename, Function.comp_apply];
                       linarith) _ trunc_error_bound h_trunc_error_bound
      have h_tau_eq : (𝒮 p).map_2 (b p ⊞₂ s.s_eq_lam • kernel_quotient_path_construction (𝒮 p).W (shift_label (x ∘ Z) V')) =
          (𝒮 p).map_2 (b p) ⊞₂ s.s_eq_lam • kernel_quotient_path_construction (A.res p.1) (shift_label (x ∘ Z) V') := by
        rw [dense_embedding_data.map_preserves_addition_core_morphism_isometry_2, dense_embedding_data.map_preserves_nnneg_smul, dense_embedding_data.map_commutes_with_locus _ hW.1]
      rw [h_tau_eq] at hp₂
      have hb := shift_isometry (A.fiber_map_x p.1 v) (s.s_eq_lam • kernel_quotient_path_construction (A.res p.1) (shift_label (x ∘ Z) V')) ((𝒮 p).map_2 (b p))
        (s.s_eq_lam • kernel_quotient_path_construction (A.res p.1) (shift_label (x ∘ Z) V'))
      rw [dist_self] at hb
      rw [← (𝒮 p).map_preserves_distance_core_morphism_isometry_2] at of_target
      have := dist_triangle (A.fiber_map_x p.1 w) ((𝒮 p).map_2 (construct_equivariant_map Z x (b p) s.s_eq_lam V'))
          ((𝒮 p).map_2 ((Y p).up n E))
      have := dist_triangle (A.fiber_map_x p.1 v₁) (A.fiber_map_x p.1 v ⊞₂ s.s_eq_lam • kernel_quotient_path_construction (A.res p.1) (shift_label (x ∘ Z) V'))
        ((𝒮 p).map_2 (b p) ⊞₂ s.s_eq_lam • kernel_quotient_path_construction (A.res p.1) (shift_label (x ∘ Z) V'))
      change dist _ ((𝒮 p).map_2 (construct_equivariant_map Z x (b p) s.s_eq_lam V')) ≤ _ at hp₂
      change dist _ ((𝒮 p).map_2 ((Y p) (subgroup_map p.1 j ∘ E))) ≤ _ at of_target
      change dist _ ((𝒮 p).map_2 ((Y p) (subgroup_map p.1 j ∘ E))) ≤ _
      linarith
    refine ⟨g⁻¹ • w, (hw.g hA g⁻¹).mono (by linarith) ?_, ?_⟩
    · linarith [hL.nat_sum_power_bound (show 17 < 138 by omega) (show 137 < 138 by omega)]
    · have back : loc_rename g⁻¹ V' = V := funext fun ω => congrArg V (g.1.symm_apply_apply ω)
      simpa only [back] using lift.g h_equiv_up reindexed_loc g⁻¹
  refine ⟨?_, key⟩
  have : NeZero (s.S_bound n 10 k) := ⟨by have := s.sc_lower_bound_sc_parameter_definitions n 10 k; omega⟩
  have h_good_regime := (bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1 (bounded_height_framework.schanuel_constants_2.eventually_condition (C₀ := 10) n le_rfl)) s
      ok k 0 from_membership
  obtain ⟨u, hu, lift⟩ := key _ h_good_regime fun ω => by
    have := ZMod.val_lt (single_entry_row (s.S_bound n 10 k) 0 ω)
    rw [zmod_to_int_lift, abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  choose E₀ h_disjoint_surj_2 using bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1 bounded_height_framework.schanuel_constants_2.eventually_exists_zmod_extension s ok h_good_regime
  have frobenius_composition := hcop 𝒮 u _ _ (fun p => (Y p).up n (E₀ p)) hu h3 (by linarith)
  refine (lift.ramsey_and frobenius_composition).mono (by linarith) fun p hp E hE => ?_
  obtain ⟨trunc_error_bound, -⟩ := truncation_and_sieve_error_bounds.sieve_bound_composed_function hj (h_disjoint_surj_2 p)
  obtain ⟨g, rfl⟩ := conj' trunc_error_bound.1 hE.1 fun c => (trunc_error_bound.2 c).trans (hE.2 c).symm
  rw [← (hY p).1 g _ trunc_error_bound, (canonical_projection_properties g _).1]
  have := hp.1 _ (h_disjoint_surj_2 p)
  have := hp.2
  linarith

end bounded_height_framework.E.lattice_approximation_construction

end

end
