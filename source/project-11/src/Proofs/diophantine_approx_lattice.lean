import Proofs.exponential_sum_approximation
import Proofs.diophantine_weight_bounds
import Proofs.coefficient_update_bounds
import Proofs.ring_hom_instances
import Proofs.translated_set_distance

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework
open bounded_height_framework.G (partition_block is_norm_on_R2)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

private theorem subadditivity_join {L : Type*} [Lattice L] [valued_lattice L] (a a' b b' : L) :
    valued_lattice.join_meet_val_diff (a ⊔ a') (b ⊔ b') ≤ valued_lattice.join_meet_val_diff a b + valued_lattice.join_meet_val_diff a' b' := by
  have right := valued_lattice.dist_sup_le_dist a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [valued_lattice.triangle_inequality_relation (a ⊔ a') (b ⊔ a') (b ⊔ b'), valued_lattice.dist_sup_le_dist a b a']

private theorem subadditivity_meet {L : Type*} [Lattice L] [valued_lattice L] (a a' b b' : L) :
    valued_lattice.join_meet_val_diff (a ⊓ a') (b ⊓ b') ≤ valued_lattice.join_meet_val_diff a b + valued_lattice.join_meet_val_diff a' b' := by
  have right := valued_lattice.dist_inf_le_dist a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [valued_lattice.triangle_inequality_relation (a ⊓ a') (b ⊓ a') (b ⊓ b'), valued_lattice.dist_inf_le_dist a b a']

private theorem diophantine_approximation_bound_diophantine_approximation_construction {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {K : parameter_data_structure d n}
    (h : K.parameter_constraints_decaying_lambda_parameters) {c c' : ℕ} (hc : c + c' ≤ K.Q ^ 9) :
    2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hc' : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  have pow_gap_exceeds_100 := h.Q_pow_gap_exceeds_100 (i := 9) (j := 20) (by norm_num)
  have hQ := h.Q_pow_positive 60
  have hη : K.level.η * K.μ ≤ K.μ / (K.Q : ℝ) ^ 60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right h.trace.2 h.lattice_mu_nonneg
  have hμ : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ :=
    (le_div_iff₀ hQ).1 (h.sieve_constant.2.2.trans hη)
  have h2 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    nlinarith [h.D0_pos, h.Q_pow_positive 9]
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right h2 hQ.le).trans hμ

namespace construction_data_diophantine_approximation_construction
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : construction_data_diophantine_approximation_construction K dep τ}

theorem bounded_approximation_property_step_approximation_galois.mono (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) {T : A.M.Sub Unit}
    {U : sub_unit_condition A n (is_norm_on_R2 dep)} {ϱ bound_2 : ℝ} {c c' : ℕ} (hT : a.bounded_approximation_property_step_approximation_galois T U ϱ c)
    (h_kernel_cond : ϱ ≤ bound_2) (hc : c ≤ c') : a.bounded_approximation_property_step_approximation_galois T U bound_2 c' := by
  obtain ⟨-, -, -, -, -, -, -, hmono, -⟩ := hypotheses_bundle_holds
  obtain ⟨formal_deriv_coeff, formal_derivative_coeffwise, image_in_domain⟩ := hT
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨formal_deriv_coeff, formal_derivative_coeffwise.trans (mul_le_mul_of_nonneg_right hc' h.D0_pos.le),
    hmono K.level _ _ _ _ image_in_domain (mul_le_mul_of_nonneg_right hc' h.lattice_mu_nonneg)
      fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans h_kernel_cond⟩⟩

private theorem bounded_approximation_property_step_approximation_galois.approximation_join_meet_bound (h : K.parameter_constraints_decaying_lambda_parameters) {T T' : A.M.Sub Unit}
    {U U' : sub_unit_condition A n (is_norm_on_R2 dep)} {ϱ bound_2 : ℝ} {c c' : ℕ} (hT : a.bounded_approximation_property_step_approximation_galois T U ϱ c)
    (hT' : a.bounded_approximation_property_step_approximation_galois T' U' bound_2 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.bounded_approximation_property_step_approximation_galois (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + bound_2 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
      a.bounded_approximation_property_step_approximation_galois (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + bound_2 + 1 / (K.Q : ℝ) ^ 60)
        (c + c' + 1) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, -, hsum, -⟩ := hypotheses_bundle_holds
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := gaussian_prime_sum_bounds.combined_hypotheses_conjunction_implies_main
  obtain ⟨formal_deriv_coeff, formal_derivative_coeffwise, image_in_domain⟩ := hT
  obtain ⟨h_decompose, growth_condition, h_decomp⟩ := hT'
  obtain ⟨-, hi, hi_result, last_component⟩ := hI A d T T' formal_deriv_coeff h_decompose
  have hD := h.D0_pos
  have h_ih_result : ∀ s : Finset Nat.Primes,
      ∑ P ∈ s, A.prime_join_defect P T T' * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * K.D₀ := by
    intro s
    have le : ∑ P ∈ s, Real.log (P : ℕ) * A.prime_join_defect P T T' ≤
        ∑' P : Nat.Primes, Real.log (P : ℕ) * A.prime_join_defect P T T' :=
      (entropy_decomposition_determinant.translated_relation_scaled_measure.prime_log_weighted_summable d formal_deriv_coeff h_decompose).sum_le_tsum s
        fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold gaussian_prime_sum_bounds.full_log_series at hi
    simp only [mul_comm (A.prime_join_defect _ T T')]
    linarith
  have nonconstant_ideal := hsum K.level (fun P => A.prime_join_defect P T T') _ (1 / (K.Q : ℝ) ^ 60)
    (fun _ => ENNReal.toReal_nonneg) (by have := h.Q_pow_positive 60; positivity) h_ih_result
  have h_image_in_domain := hand K.level _ _ _ _ (hand K.level _ _ _ _ image_in_domain h_decomp) nonconstant_ideal
  have h_factorization_4 : (c : ℝ) * K.μ + c' * K.μ + 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast; linarith [diophantine_approximation_bound_diophantine_approximation_construction h hc]
  refine ⟨⟨adelic_structure.vanishing_sup formal_deriv_coeff h_decompose, ?_, hmono K.level _ _ _ _ h_image_in_domain h_factorization_4
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨adelic_structure.vanishing_inter formal_deriv_coeff h_decompose, ?_, hmono K.level _ _ _ _ h_image_in_domain h_factorization_4
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · linarith [(hR A d P T T' formal_deriv_coeff h_decompose).1, subadditivity_join (A.red P T) (A.red P T') (U P E) (U' P E),
      valued_lattice.triangle_inequality_relation (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · linarith [(hR A d P T T' formal_deriv_coeff h_decompose).2, subadditivity_meet (A.red P T) (A.red P T') (U P E) (U' P E),
      valued_lattice.triangle_inequality_relation (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]

theorem bounded_approximation_property_step_approximation_galois.sup_2 (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) {T T' : A.M.Sub Unit}
    {U U' : sub_unit_condition A n (is_norm_on_R2 dep)} {ϱ bound_2 : ℝ} {c c' : ℕ} (hT : a.bounded_approximation_property_step_approximation_galois T U ϱ c)
    (hT' : a.bounded_approximation_property_step_approximation_galois T' U' bound_2 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.bounded_approximation_property_step_approximation_galois (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + bound_2 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) :=
  (hT.approximation_join_meet_bound h hT' hc).1

theorem bounded_approximation_property_step_approximation_galois.combine_x (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) {T T' : A.M.Sub Unit}
    {U U' : sub_unit_condition A n (is_norm_on_R2 dep)} {ϱ bound_2 : ℝ} {c c' : ℕ} (hT : a.bounded_approximation_property_step_approximation_galois T U ϱ c)
    (hT' : a.bounded_approximation_property_step_approximation_galois T' U' bound_2 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.bounded_approximation_property_step_approximation_galois (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + bound_2 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) :=
  (hT.approximation_join_meet_bound h hT' hc).2

private theorem bounded_approximation_property_step_approximation_galois.approximation_finite_support_combination (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → sub_unit_condition A n (is_norm_on_R2 dep)) (ϱ : ℝ) (c : ℕ) (x : boolean_formula α)
    (hx : x.holds_free_lattice_evaluation fun i => a.bounded_approximation_property_step_approximation_galois (f i) (U i) ϱ c) (hw : expression_node_count x * (c + 1) ≤ K.Q ^ 9) :
    a.bounded_approximation_property_step_approximation_galois (x.eval f) (fun P E => x.eval fun i => U i P E)
      (expression_node_count x * ϱ + ((expression_node_count x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (expression_node_count x * (c + 1) - 1) := by
  induction x with
  | atom i => exact bounded_approximation_property_step_approximation_galois.mono h hs hx (by simp [expression_node_count]) (by simp [expression_node_count])
  | sup x y ihx ihy | inf x y ihx ihy =>
    have hwx := Nat.mul_le_mul_right (c + 1) (module_map_teichmuller.unitary_approximation_setup.node_count_at_least_one x)
    have hwy := Nat.mul_le_mul_right (c + 1) (module_map_teichmuller.unitary_approximation_setup.node_count_at_least_one y)
    change (expression_node_count x + expression_node_count y) * (c + 1) ≤ _ at hw
    rw [add_mul] at hw
    have hXY := (ihx hx.1 (by omega)).approximation_join_meet_bound h (ihy hx.2 (by omega)) (by omega)
    first
    | refine hXY.1.mono h hs (le_of_eq ?_) (le_of_eq ?_)
    | refine hXY.2.mono h hs (le_of_eq ?_) (le_of_eq ?_)
    · simp only [expression_node_count]; push_cast; ring
    · simp only [expression_node_count]; rw [add_mul]; omega

theorem bounded_approximation_property_step_approximation_galois.eval (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → sub_unit_condition A n (is_norm_on_R2 dep)) (ϱ : ℝ) (c : ℕ) (x : boolean_formula α)
    (hx : x.holds_free_lattice_evaluation fun i => a.bounded_approximation_property_step_approximation_galois (f i) (U i) ϱ c) (hw : expression_node_count x * (c + 1) ≤ K.Q ^ 9) :
    a.bounded_approximation_property_step_approximation_galois (x.eval f) (fun P E => x.eval fun i => U i P E)
      (expression_node_count x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (expression_node_count x * (c + 1)) := by
  refine (bounded_approximation_property_step_approximation_galois.approximation_finite_support_combination h hs f U ϱ c x hx hw).mono h hs ?_ (Nat.sub_le _ _)
  have : (1 : ℝ) ≤ expression_node_count x := by exact_mod_cast module_map_teichmuller.unitary_approximation_setup.node_count_at_least_one x
  have : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  nlinarith

theorem bounded_approximation_property_step_approximation_galois.distance_triangle_inequality_step_approximation_galois (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ)
    {T T' : A.M.Sub Unit} {U : sub_unit_condition A n (is_norm_on_R2 dep)} {ϱ bound_2 : ℝ} {c c' : ℕ}
    (hT : a.bounded_approximation_property_step_approximation_galois T U ϱ c) (hT' : a.bounded_approximation_property_step_approximation_galois T' U bound_2 c') (hc : c + c' ≤ K.Q ^ 9) :
    valued_lattice.join_meet_val_diff T T' ≤ 2 * (ϱ + bound_2 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨⟨-, -, B₁, hB₁, h₁⟩, ⟨-, -, B₂, hB₂, h₂⟩⟩ := hT.approximation_join_meet_bound h hT' hc
  obtain ⟨B₃, h_b3_exists, h₃⟩ := (parameter_data_structure.level_bound_and_transfer_existence (Z' := a.frame) h 1 a.indexed_family_indep (fun α => (a.size α).2)
    (card_bound_Q15 h hs).2.2).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ :=
    main_hypothesis_holds_multivariate_polynomial_homogeneous_3
  have h2 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have := h.Q_pow_gap_exceeds_100_nat (i := 9) (j := 60) (by norm_num)
    have := h.Q_pow_nat_ge_one 9
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, h_meromorphic_entries, theta_in_nonunits⟩ : ∃ P ∈ K.level.prime_count_in_range, P ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra! kernel_nonzero
    have hcard : (K.level.prime_count_in_range.card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      have := (Finset.card_le_card fun P hP => kernel_nonzero P hP).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      exact_mod_cast this
    linarith [h.lemma_nat_inequality, mul_le_mul_of_nonneg_right h2 h.lattice_mu_nonneg]
  obtain ⟨E, hE⟩ := h₃ P h_meromorphic_entries fun hB => theta_in_nonunits (by simp [hB])
  have h_k_exists := hmono ((P : ℕ) ^ n) a.frame E (10 * K.π) (90 * K.π) hE (by linarith [h.normalized_squared_norm.1])
  have hd₁ := (h₁ P h_meromorphic_entries fun hB => theta_in_nonunits (by simp [hB])).2 E h_k_exists
  have hd₂ := (h₂ P h_meromorphic_entries fun hB => theta_in_nonunits (by simp [hB])).2 E h_k_exists
  simp only [sup_idem, inf_idem] at hd₁ hd₂
  have v₁ := valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_2 (A.red P (T ⊔ T')) (U P E)
  have v₂ := valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_2 (A.red P (T ⊓ T')) (U P E)
  rw [show valued_lattice.val (A.red P (T ⊔ T')) = valued_lattice.val (T ⊔ T') from A.preserves_lattice_configuration_box_element P _, abs_le] at v₁
  rw [show valued_lattice.val (A.red P (T ⊓ T')) = valued_lattice.val (T ⊓ T') from A.preserves_lattice_configuration_box_element P _, abs_le] at v₂
  change valued_lattice.val (T ⊔ T') - valued_lattice.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

private theorem representation_data_step_approximation_galois.representation_hoffman_bound (h : K.parameter_constraints_decaying_lambda_parameters) (V : a.representation_data_step_approximation_galois) {g : exists_renaming_subgroup} {z : ι → ℤ}
    {s t : partition_block dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : disagreement_probability_le (apply_function_to_family g a.frame) (G.step_update dep z a.frame) K.π) :
    K.representative_condition (G.step_update dep z a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1 : ℕ) * K.decaying_lambda 52) 90 1 := by
  have := (((V.rep_spec s t hst).2.1.smul h g a.indexed_family_indep.1).decrease_index_under_perturbation (i := 99) h hoff).mono h
    (h.antitone_constant_q_pow_bounds (by norm_num : 52 ≤ 60)) (by norm_num : 90 ≤ 99) le_rfl
  simpa using this

private theorem representation_data_step_approximation_galois.step_approximation_from_hoffman (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ)
    (V : a.representation_data_step_approximation_galois) {g : exists_renaming_subgroup} {z : ι → ℤ} {s t : partition_block dep → ℝ≥0} (l : ℤ) (hw : nontrivial_scaling s t)
    (hy : K.representative_condition (G.step_update dep z a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1 : ℕ) * K.decaying_lambda 52) 90 1) :
    a.bounded_approximation_property_step_approximation_galois (bilinear_lipschitz_energy.group_action_on_subunit_bilinear_lipschitz_energy A g ((V.rep s t).step l)) (a.build_step_family z s t l) (1 / (K.Q : ℝ)
        ^ 32) 3 :=
  (a.major_step_approximation h hs 1 1 z s t (g • V.rep s t) l l 0 one_pos hw hy (by simp)).mono h hs
    (by simp) le_rfl

theorem representation_data_step_approximation_galois.step_approximation_combined (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (V : a.representation_data_step_approximation_galois)
    (g : exists_renaming_subgroup) (z : ι → ℤ) (s t : partition_block dep → ℝ≥0) (l : ℤ) (hw : nontrivial_scaling s t)
    (hoff : disagreement_probability_le (apply_function_to_family g a.frame) (G.step_update dep z a.frame) K.π) :
    a.bounded_approximation_property_step_approximation_galois (bilinear_lipschitz_energy.group_action_on_subunit_bilinear_lipschitz_energy A g ((V.rep s t).step l)) (a.build_step_family z s t l) (1 / (K.Q : ℝ)
        ^ 32) 3 ∧
      (s ≤ t → a.bounded_approximation_property_step_approximation_galois (bilinear_lipschitz_energy.group_action_on_subunit_bilinear_lipschitz_energy A g ((V.rep s t).step l)) (a.build_step_family 0 s t l)
        (1 / (K.Q : ℝ) ^ 32) 3) := by
  have hy := V.representation_hoffman_bound h hw.1 hoff
  refine ⟨V.step_approximation_from_hoffman h hs l hw hy, fun hle => V.step_approximation_from_hoffman h hs l hw ?_⟩
  exact (parameter_data_structure.shift_preserves_predicate _ 0 s t _ _ _ _ _ fun β => Or.inr rfl).2
    ((parameter_data_structure.shift_preserves_predicate _ z s t _ _ _ _ _ fun β => Or.inl (hle β)).1 hy)

theorem representation_data_step_approximation_galois.representation_evaluation_approximation (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (V : a.representation_data_step_approximation_galois)
    (x : G.step_data_module_map_teichmuller dep (ι → ℤ)) (hx : a.valid_pair_condition_step_approximation_galois x) :
    a.bounded_approximation_property_step_approximation_galois (V.sub_from x) (V.family_from x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      a.bounded_approximation_property_step_approximation_galois (V.sub_from x) (a.build_step_family x.y x.s x.t (x.β * K.sqrt_kappa_prime)) (5 / (K.Q : ℝ) ^ 4)
        3 := by
  have hoff := a.move_image_compatibility x.y hx.1
  refine ⟨(V.step_approximation_combined h hs _ x.y x.s x.t _ hx.2 hoff).1, ?_⟩
  have h_ball_bound := V.sqrt_kappa_level_bound x.s x.t x.β
  have hl : |((V.level x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sqrt_kappa_prime| ≤
      2 * K.decaying_lambda 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [h_ball_bound.1, h_ball_bound.2]
  have hT := a.major_step_approximation h hs 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2
    (V.representation_hoffman_bound h hx.2.1 hoff) hl
  refine hT.mono h hs ?_ le_rfl
  have e : 2 * (2 * K.decaying_lambda 4) / K.lam_constant = 4 / (K.Q : ℝ) ^ 4 := by
    rw [parameter_data_structure.sequence_formula]
    field_simp [h.lam_constant_positive.ne', (h.Q_pow_positive 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (h.Q_pow_positive 4) (h.Q_pow_monotone (by norm_num))
  rw [e]
  linarith [show 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 by ring]

end construction_data_diophantine_approximation_construction

end multivariate_polynomial_homogeneous.scale_params
