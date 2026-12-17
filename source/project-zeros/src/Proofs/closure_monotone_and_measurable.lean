module
public import Proofs.tensor_solution_construction
public import Proofs.smoothness_shift_bound
public import Proofs.cone_eval_mod_p
public import Proofs.cone_decomposition_validity
public import Proofs.cone_inner_product_bound
public import Proofs.cone_construction_properties
public import Proofs.cone_set_integrability
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.independence_factorization
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.normed_cone_structure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions.measurable_set_closure_properties

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

theorem membership_monotone_subset {G G' : Set W.M.F} (h : G ⊆ G') {y : W.M.F} (hy : modal_closure_inductive G y) : modal_closure_inductive G' y := by
  induction hy with
  | pt hx => exact modal_closure_inductive.pt (h hx)
  | box _ _ ih₁ ih₂ => exact modal_closure_inductive.box ih₁ ih₂

theorem set_monotone_in_interval {J J' : Set ℝ} (h : J ⊆ J') : solution_set_definition S n Z J ⊆ solution_set_definition S n Z J' := by
  rintro x ⟨t, u, ht, htJ, rfl⟩
  exact ⟨t, u, ht, fun i j μ hμ => htJ i j μ fun h_mem_proof => hμ (h h_mem_proof), rfl⟩

theorem of_member {Γ : Type} {V : product_finite_type → Γ} {G : Set W.M.F} (hG : ∀ x ∈ G, stabilizer_of_coloring V x) {y : W.M.F}
    (hy : modal_closure_inductive G y) : stabilizer_of_coloring V y := by
  induction hy with
  | pt hx => exact hG _ hx
  | box _ _ ih₁ ih₂ => exact cone_closed_under_binary_op ih₁ ih₂

theorem of_measurable_set_closure_properties (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {J : Set ℝ} {y : W.M.F} (hy : modal_closure_inductive (solution_set_definition S n Z J) y) :
    stabilizer_of_coloring Z y :=
  of_member (G := solution_set_definition S n Z J) (fun _ ⟨_, u, ht, _, hx⟩ => hx ▸ cone_eval_is_nonneg S ht one_point_weighted_sum_probabilistic_independence_bounds u) hy

theorem of_union_singleton (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {J : Set ℝ} {q : W.M.F} (hq : global_stabilizer q) {y : W.M.F}
    (hy : modal_closure_inductive (solution_set_definition S n Z J ∪ {q}) y) : stabilizer_of_coloring Z y := by
  refine of_member (fun x hx => ?_) hy
  rcases hx with ⟨_, u, ht, _, hx⟩ | hx
  · exact hx ▸ cone_eval_is_nonneg S ht one_point_weighted_sum_probabilistic_independence_bounds u
  · rw [Set.mem_singleton_iff] at hx
    exact hx ▸ hq.span_implies Z

theorem nonneg_of_positive_semidefinite_form (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {t : mono_data r} (ht : all_satisfy_predicate n t) (u : option_int_type) {Y : W.M.F}
    (hY : stabilizer_of_coloring Z Y) : 0 ≤ inner_product_form (cone_family_by_option_int S n t Z u) Y :=
  cone_eval_pairing_nonneg S ht one_point_weighted_sum_probabilistic_independence_bounds u (hY.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer one_point_weighted_sum_probabilistic_independence_bounds.1)

theorem indicator_constant_measurable {I : Set ℝ} (hI : MeasurableSet I) (c : ℝ≥0) :
    decreasing_truncated_sequence_prop n (truncate_at_j n (I.indicator fun _ => c)) :=
  cone_unit_satisfies (measurable_const.indicator hI)
    ⟨c, fun _ => Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => by positivity)⟩ le_rfl

theorem operator_identity_on_constants (hW : prime_interval_and_condition_prop) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    kernel_quotient_path_construction W Z = cone_module_from_family S n (fun _ => truncate_at_j n 1) Z := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hc : ∀ α, uniform_random_variable fun ω => Z ω α := fun α => ((indep_pi_iff (E := fun α ω => Z ω α)).1 one_point_weighted_sum_probabilistic_independence_bounds).1 α
  rw [indep_conditional_expectation_factorization (e := fun α ω => Z ω α) one_point_weighted_sum_probabilistic_independence_bounds Finset.univ fun ω ω' => by simp [funext_iff]]
  simp only [cone_module_from_family]
  refine finset_sum_congr_modular_pair_constructions fun α _ => ?_
  rw [cone_constant_one_identity S hW le_rfl (hc α)]
  congr 1
  funext ω
  exact (ZMod.natCast_zmod_val _).symm

theorem partition_of_unity_decomposition_cone_support_smoothness (I : Set ℝ) :
    (fun _ : Fin (r + 1) => truncate_at_j n (1 : ℝ → ℝ≥0)) =
      (fun _ => truncate_at_j n (I.indicator fun _ => 1)) + fun _ => truncate_at_j n (Iᶜ.indicator fun _ => 1) := by
  funext α m μ
  simp only [Pi.add_apply, truncate_at_j]
  split_ifs
  · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
  · simp

theorem integral_eq_on_complement_support {I : Set ℝ} {t : mono_data r} (ht : tensor_vanishes_outside_set Iᶜ t) :
    cone_pairing_sum p n (fun _ => truncate_at_j n 1) t = cone_pairing_sum p n (fun _ => truncate_at_j n (Iᶜ.indicator fun _ => 1)) t := by
  unfold cone_pairing_sum cross_sum_p_adic
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m hm => ?_
  have hm' : m < n := Finset.mem_range.1 hm
  unfold inner_product_module_map_teichmuller
  congr 1
  funext μ
  simp only [truncate_at_j, if_pos hm', additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_apply]
  by_cases hμ : μ ∈ I
  · have h0 : t i m μ = 0 := ht i m μ (by simpa using hμ)
    simp [h0]
  · simp only [Set.indicator]
    split_ifs <;> simp_all

theorem sub_add_le_implies_nonpos {F a b Y : W.M.F} (hF : F = a ⊞₂ b) (h : inner_product_form F Y ≤ inner_product_form b Y) : inner_product_form a Y ≤ 0 := by
  have h2 := additive_pairing Y a b
  rw [← hF, inner_symm_normed_cone_structure Y a, inner_symm_normed_cone_structure Y b, inner_symm_normed_cone_structure Y F] at h2
  linarith

theorem bound_complement (hW : prime_interval_and_condition_prop) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {I : Set ℝ} (hI : MeasurableSet I)
    {q : W.M.F} (hq : global_stabilizer q) {Y : W.M.F} (hY : modal_closure_inductive (solution_set_definition S n Z Iᶜ ∪ {q}) Y) :
    inner_product_form (cone_module_from_family S n (fun _ : Fin (r + 1) => truncate_at_j n (I.indicator fun _ => 1)) Z) Y ≤ 0 := by
  have h_b_in_ideal := indicator_constant_measurable (n := n) hI 1
  have h_base_param_eq := indicator_constant_measurable (n := n) hI.compl 1
  have h1 : decreasing_truncated_sequence_prop n (truncate_at_j n (1 : ℝ → ℝ≥0)) :=
    cone_unit_satisfies measurable_const ⟨1, fun _ => le_rfl⟩ le_rfl
  have h_one_in_sup : all_satisfy_predicate n (fun _ : Fin (r + 1) => truncate_at_j n (1 : ℝ → ℝ≥0)) := fun _ => h1
  have twisted_period_cond : all_satisfy_predicate n (fun _ : Fin (r + 1) => truncate_at_j n (Iᶜ.indicator fun _ => (1 : ℝ≥0))) := fun _ => h_base_param_eq
  have hF : kernel_quotient_path_construction W Z = cone_module_from_family S n (fun _ : Fin (r + 1) => truncate_at_j n (I.indicator fun _ => 1)) Z ⊞₂
      cone_module_from_family S n (fun _ : Fin (r + 1) => truncate_at_j n (Iᶜ.indicator fun _ => 1)) Z := by
    rw [operator_identity_on_constants S hW one_point_weighted_sum_probabilistic_independence_bounds, partition_of_unity_decomposition_cone_support_smoothness I]
    exact additive_rational_approximation_construction S (fun _ => h_b_in_ideal) (fun _ => h_base_param_eq) one_point_weighted_sum_probabilistic_independence_bounds
  have key : ∀ {y : W.M.F}, modal_closure_inductive (solution_set_definition S n Z Iᶜ ∪ {q}) y → stabilizer_of_coloring Z y ∧
      inner_product_form (kernel_quotient_path_construction W Z) y ≤ inner_product_form (cone_module_from_family S n (fun _ : Fin (r + 1) => truncate_at_j n (Iᶜ.indicator fun _ => 1)) Z) y := by
    intro y hy
    induction hy with
    | pt hx =>
      rcases hx with ⟨t, u, ht, h_is_integral_3, rfl⟩ | hx
      · refine ⟨cone_eval_is_nonneg S ht one_point_weighted_sum_probabilistic_independence_bounds u, le_of_eq ?_⟩
        rw [operator_identity_on_constants S hW one_point_weighted_sum_probabilistic_independence_bounds, ← cone_eval_constant_poly S h_one_in_sup (fun _ => rfl) one_point_weighted_sum_probabilistic_independence_bounds u,
          ← cone_eval_constant_poly S twisted_period_cond (fun _ => rfl) one_point_weighted_sum_probabilistic_independence_bounds u, cross_eval_same_residue S h_one_in_sup ht one_point_weighted_sum_probabilistic_independence_bounds u, cross_eval_same_residue S twisted_period_cond ht one_point_weighted_sum_probabilistic_independence_bounds u]
        exact integral_eq_on_complement_support h_is_integral_3
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        refine ⟨hq.span_implies Z, ?_⟩
        have hN : inner_product_form (kernel_quotient_path_construction W Z) q ≤ 0 := by
          rw [operator_identity_on_constants S hW one_point_weighted_sum_probabilistic_independence_bounds, ← cone_eval_constant_poly S h_one_in_sup (fun _ => rfl) one_point_weighted_sum_probabilistic_independence_bounds none]
          exact cone_eval_is_integral S h_one_in_sup one_point_weighted_sum_probabilistic_independence_bounds none q hq
        have hP : 0 ≤ inner_product_form (cone_module_from_family S n (fun _ : Fin (r + 1) => truncate_at_j n (Iᶜ.indicator fun _ => 1)) Z) q := by
          rw [← cone_eval_constant_poly S twisted_period_cond (fun _ => rfl) one_point_weighted_sum_probabilistic_independence_bounds none]
          exact nonneg_of_positive_semidefinite_form S one_point_weighted_sum_probabilistic_independence_bounds twisted_period_cond none (hq.span_implies Z)
        linarith
    | box _ _ ih₁ ih₂ =>
      refine ⟨cone_closed_under_binary_op ih₁.1 ih₂.1, ?_⟩
      rw [measure_additive_on_valuation one_point_weighted_sum_probabilistic_independence_bounds ih₁.1 ih₂.1]
      exact (add_le_add ih₁.2 ih₂.2).trans (additive_pairing _ _ _)
  exact sub_add_le_implies_nonpos hF (key hY).2

theorem bound_with_t (hW : prime_interval_and_condition_prop) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {I : Set ℝ} (hI : MeasurableSet I)
    {t : mono_data r} (ht : all_satisfy_predicate n t) (h_is_integral_3 : tensor_vanishes_outside_set I t) (u : option_int_type) {q : W.M.F} (hq : global_stabilizer q) {Y : W.M.F}
    (hY : modal_closure_inductive (solution_set_definition S n Z Iᶜ ∪ {q}) Y) :
    inner_product_form (cone_family_by_option_int S n t Z u) Y ≤ 0 := by
  choose B hB using fun i => (ht i).2.1
  set c : ℝ≥0 := ∑ i, B i with hc
  have hη := indicator_constant_measurable (n := n) hI c
  have hle : ∀ i m μ, t i m μ ≤ truncate_at_j n (I.indicator fun _ => c) m μ := by
    intro i m μ
    simp only [truncate_at_j]
    split_ifs with hm
    · by_cases hμ : μ ∈ I
      · rw [Set.indicator_of_mem hμ]
        exact (hB i m μ).trans (Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_univ i))
      · rw [h_is_integral_3 i m μ hμ]
        positivity
    · simp [(ht i).2.2.2 m (not_lt.1 hm)]
  have stabilizer_shifted := of_union_singleton S one_point_weighted_sum_probabilistic_independence_bounds hq hY
  have h1 := cone_support_smoothness.smoothness_bound_via_cone S one_point_weighted_sum_probabilistic_independence_bounds ht hη hle u one_point_weighted_sum_probabilistic_independence_bounds.1 stabilizer_shifted
  have aeval_homogeneous_scaling_span_integrality_transcendence : cone_module_from_family S n (fun _ : Fin (r + 1) => truncate_at_j n (I.indicator fun _ => c)) Z =
      c • cone_module_from_family S n (fun _ : Fin (r + 1) => truncate_at_j n (I.indicator fun _ => 1)) Z := by
    rw [← smul_rational_approximation_construction S (fun _ => indicator_constant_measurable hI 1) c one_point_weighted_sum_probabilistic_independence_bounds]
    congr 1
    funext α m μ
    simp only [Pi.smul_apply, smul_eq_mul, truncate_at_j]
    split_ifs
    · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
    · simp
  rw [aeval_homogeneous_scaling_span_integrality_transcendence, inner_smul_left_nnreal] at h1
  exact h1.trans (mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
    (bound_complement S hW one_point_weighted_sum_probabilistic_independence_bounds hI hq hY))

theorem associativity_of_boxplus {x y z : W.M.F} (h : inner_product_form x (y ⊞₂ z) ≤ inner_product_form x y + inner_product_form x z) :
    (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hu : norm_from_origin ((x ⊞₂ y) ⊞₂ z) ^ 2 =
      norm_from_origin x ^ 2 + norm_from_origin y ^ 2 + 2 * inner_product_form x y + norm_from_origin z ^ 2 + 2 * inner_product_form (x ⊞₂ y) z := by
    rw [norm_sq_expansion, norm_sq_expansion]
  have boolean_component_weight : norm_from_origin (x ⊞₂ (y ⊞₂ z)) ^ 2 =
      norm_from_origin x ^ 2 + (norm_from_origin y ^ 2 + norm_from_origin z ^ 2 + 2 * inner_product_form y z) + 2 * inner_product_form x (y ⊞₂ z) := by
    rw [norm_sq_expansion, norm_sq_expansion]
  have homogeneous_component_id : ∀ a : W.M.F, inner_product_form a a = norm_from_origin a ^ 2 := fun a => by simp only [normed_smul_metric_space.inner_product_form, dist_self]; ring
  have h1 := additive_pairing ((x ⊞₂ y) ⊞₂ z) x (y ⊞₂ z)
  have h2 := additive_pairing ((x ⊞₂ y) ⊞₂ z) y z
  have h3 := additive_pairing x (x ⊞₂ y) z
  have h_g3_fixed := additive_pairing x x y
  have h4 := additive_pairing y (x ⊞₂ y) z
  have h_a4_ne_zero := additive_pairing y y x
  have h5 := additive_pairing z (x ⊞₂ y) z
  rw [op_commutativity y x] at h_a4_ne_zero
  have hd : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 = norm_from_origin ((x ⊞₂ y) ⊞₂ z) ^ 2 +
      norm_from_origin (x ⊞₂ (y ⊞₂ z)) ^ 2 - 2 * inner_product_form ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) := by
    simp only [normed_smul_metric_space.inner_product_form]; ring
  have hc1 := inner_symm_normed_cone_structure ((x ⊞₂ y) ⊞₂ z) x
  have norm_inv_two_complex_le_one := inner_symm_normed_cone_structure ((x ⊞₂ y) ⊞₂ z) y
  have hc3 := inner_symm_normed_cone_structure ((x ⊞₂ y) ⊞₂ z) z
  have h_c_sq_bound := inner_symm_normed_cone_structure y x
  have h_applied_6 := inner_symm_normed_cone_structure (x ⊞₂ y) z
  have hxx := homogeneous_component_id x
  have h_eval_pair := homogeneous_component_id y
  have z_decomposition := homogeneous_component_id z
  have hle : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 ≤ 0 := by linarith
  have h0 : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)

theorem of_boxsum (hW : prime_interval_and_condition_prop) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {I : Set ℝ} (hI : MeasurableSet I) {x y : W.M.F}
    (hx : x ∈ solution_set_definition S n Z I) (hy : y = 0 ∨ modal_closure_inductive (solution_set_definition S n Z Iᶜ) y) (h_13 : is_nonpositive_on_special_set y) :
    is_nonpositive_on_special_set (x ⊞₂ y) := by
  obtain ⟨t, u, ht, h_is_integral_3, rfl⟩ := hx
  intro q hq
  have hw : modal_closure_inductive (solution_set_definition S n Z Iᶜ ∪ {q}) (y ⊞₂ q) := by
    rcases hy with rfl | hy
    · rw [midpoint_zero_left]
      exact modal_closure_inductive.pt (Set.mem_union_right _ (Set.mem_singleton q))
    · exact modal_closure_inductive.box (membership_monotone_subset Set.subset_union_left hy)
        (modal_closure_inductive.pt (Set.mem_union_right _ (Set.mem_singleton q)))
  have h1 := bound_with_t S hW one_point_weighted_sum_probabilistic_independence_bounds hI ht h_is_integral_3 u hq hw
  have hxq := nonneg_of_positive_semidefinite_form S one_point_weighted_sum_probabilistic_independence_bounds ht u (hq.span_implies Z)
  have hxy : 0 ≤ inner_product_form (cone_family_by_option_int S n t Z u) y := by
    rcases hy with rfl | hy
    · simp
    · exact nonneg_of_positive_semidefinite_form S one_point_weighted_sum_probabilistic_independence_bounds ht u (of_measurable_set_closure_properties S one_point_weighted_sum_probabilistic_independence_bounds hy)
  have fr_implies_property := h_13 q hq
  have h_final_property_2 := associativity_of_boxplus (x := cone_family_by_option_int S n t Z u) (y := y) (z := q) (by linarith)
  have e1 := norm_sq_expansion (cone_family_by_option_int S n t Z u ⊞₂ y) q
  have e2 := norm_sq_expansion (cone_family_by_option_int S n t Z u) (y ⊞₂ q)
  have eval_rename_sum_inr_eq_aeval_map := norm_sq_expansion (cone_family_by_option_int S n t Z u) y
  have bounded_rational_projection_from_linear_map := norm_sq_expansion y q
  rw [h_final_property_2] at e1
  linarith

theorem is_measurable_cone_foldr_summability_2 (a : ℝ) : MeasurableSet (large_mu_set a) := measurableSet_Ici

theorem measurable_set_transform (a : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (exceptional_mu_set a B e) :=
  (hB.diff (is_measurable_cone_foldr_summability_2 a)).inter
    (measurableSet_lt (by fun_prop : Continuous fun μ : ℝ => |a - e * μ|).measurable
      (by fun_prop : Continuous fun μ : ℝ => μ / 3).measurable)

theorem complement_union_sets_measurable (a lo : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (complement_union_sets a lo B) :=
  ((is_measurable_cone_foldr_summability_2 a).union
    (Finset.measurableSet_biUnion _ fun e _ => measurable_set_transform a hB e)).compl

theorem disjoint_measurable_set_closure_properties (a : ℝ) (B : Set ℝ) {e e' : ℕ} (h : e ≠ e') :
    Disjoint (exceptional_mu_set a B e) (exceptional_mu_set a B e') := by
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨-, h2⟩
  simp only [Set.mem_setOf_eq] at h1 h2
  obtain ⟨witness_exists_4, h1b⟩ := abs_lt.1 h1
  obtain ⟨h_abs_bound_3, h2b⟩ := abs_lt.1 h2
  have hμ : 0 < μ := by linarith
  rcases lt_or_gt_of_ne h with h' | h'
  · have h'' : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h'
    nlinarith [mul_le_mul_of_nonneg_right h'' hμ.le]
  · have h'' : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h'
    nlinarith [mul_le_mul_of_nonneg_right h'' hμ.le]

theorem predicate_monotone_sets {I I' : Set ℝ} (h : I ⊆ I') {t : mono_data r} (ht : tensor_vanishes_outside_set I t) : tensor_vanishes_outside_set I' t :=
  fun i j μ hμ => ht i j μ fun h_mu_plus_i_ne_zero => hμ (h h_mu_plus_i_ne_zero)

theorem construction_measurable_set_closure_properties_2 (a : ℝ) (b c : ℕ → ℝ → ℝ≥0) : tensor_vanishes_outside_set (large_mu_set a) (tensor_entry_construction r a b c) := by
  intro i j μ hμ
  simp [tensor_entry_construction, Set.indicator, hμ]

theorem construction_measurable_set_closure_properties_3 (a : ℝ) (c : ℕ → ℝ → ℝ≥0) (integral_closure_level_bounds : ℕ) (B : Set ℝ) (e : ℕ) :
    tensor_vanishes_outside_set (exceptional_mu_set a B e) (indicator_weighted_function r a c integral_closure_level_bounds B e) := by
  intro i j μ hμ
  simp [indicator_weighted_function, Set.indicator, hμ]

theorem auxiliary_measure_equality (a lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ) : tensor_vanishes_outside_set (complement_union_sets a lo B) (complement_indicator_function r a lo b c B) := by
  intro i j μ hμ
  simp [complement_indicator_function, Set.indicator, hμ]

theorem foldr_binary_op_zero_or_predicate {ι : Type} (t : ι → mono_data r) (ht : ∀ k, all_satisfy_predicate n (t k)) (u : ι → option_int_type) (J : Set ℝ)
    (l : List ι) (hl : ∀ k ∈ l, tensor_vanishes_outside_set J (t k)) :
    (l.map fun k => cone_family_by_option_int S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0 = 0 ∨
      modal_closure_inductive (solution_set_definition S n Z J) ((l.map fun k => cone_family_by_option_int S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons k l ih =>
    have hk : cone_family_by_option_int S n (t k) Z (u k) ∈ solution_set_definition S n Z J := ⟨t k, u k, ht k, hl k (by simp), rfl⟩
    right
    simp only [List.map_cons, List.foldr_cons]
    rcases ih fun j hj => hl j (by simp [hj]) with h | h
    · rw [h, op_zero_right]
      exact modal_closure_inductive.pt hk
    · exact modal_closure_inductive.box (modal_closure_inductive.pt hk) h

end spectral_character_approximation.lattice_approximation_constructions.measurable_set_closure_properties
