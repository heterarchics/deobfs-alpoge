import Proofs.witt_vector_tate_data
import Proofs.height_control_approximation

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space NumberField entropy_decomposition_determinant.measure_minkowski_constructions

structure masking_structure where
  F : Type
  [pair_action_identity : Field F]
  [product_sum_eval : NumberField F]
  A₀ : matroid_structure_entropy_decomposition_determinant_3
  d₀ : entropy_structure A₀
  B : structure_tate_data A₀ F
  dg : degree_function_axioms d₀ B
attribute [instance] masking_structure.pair_action_identity masking_structure.product_sum_eval

namespace masking_structure
variable (A : masking_structure)
abbrev toadmissible_structure_entropy_decomposition_determinant : admissible_structure_entropy_decomposition_determinant A.F := A.B.toadmissible_structure_entropy_decomposition_determinant
abbrev M : finite_strict_complete_distance.{0} A.F := A.B.toadmissible_structure_entropy_decomposition_determinant.M
abbrev multiplicative_action_instance := A.B.toadmissible_structure_entropy_decomposition_determinant.act
abbrev main_hypotheses_bundle_automorphic_transfer_framework_2 : Type := 𝓞 A.F
abbrev e7_structure : Type := Pair A.F
def dim : ℝ := Module.finrank ℚ A.F
abbrev lift_zmod_equidistribution_approximation (P : A.e7_structure) := A.A₀.res P.1
abbrev truncated_composition_in_kernel (P : A.e7_structure) : A.M.Sub Unit →o (A.lift_zmod_equidistribution_approximation P).M.Sub Unit := A.B.red P
abbrev field_map (P : A.e7_structure) (y : A.M.F) : (A.lift_zmod_equidistribution_approximation P).M.F := A.B.field_map P y
abbrev filter_add_step (q : Nat.Primes) : theory_with_continuous_lub (A.M.Sub Unit) := A.B.pl q
abbrev X (q : Nat.Primes) := A.B.X q
abbrev sub_module_closure_inductive (S : A.M.Sub Unit) : Prop := A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S
def finite_step_range_condition (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.sub_module_closure_inductive (y.step a)
abbrev act_on_subgroup (g : exists_renaming_subgroup) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.multiplicative_action_instance.hom g).app Unit T
def degree_2 (S : A.M.Sub Unit) : ℝ := A.dg.deg S
def D (y : A.M.F) : ℝ := -∫ a, A.degree_2 (y.step a)
def epsilon_lift (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := A.degree_2 T + Real.log q * A.B.prime_eval_at_point q T n
def dual_weighted_def (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := A.D y - Real.log q * (A.filter_add_step q).b y n

theorem lift_sum_formula : A.M.lift_sum_formula = 1 := A.B.mass
theorem dim_ge_one : 1 ≤ A.dim := Nat.one_le_cast.2 Module.finrank_pos
theorem preserves_lattice_configuration_box_element (P : A.e7_structure) (S : A.M.Sub Unit) : finite_strict_complete_distance.theta_log_map (M := (A.lift_zmod_equidistribution_approximation P).M) (A.truncated_composition_in_kernel P S) = finite_strict_complete_distance.theta_log_map S := A.B.preserves_lattice_configuration_box_element P S
theorem top_is_top_lattice_configuration_box_element (P : A.e7_structure) : A.truncated_composition_in_kernel P ⊤ = ⊤ := A.B.top_is_top_lattice_configuration_box_element P
theorem commutes_with_action_lattice_configuration_box_element (P : A.e7_structure) (g : exists_renaming_subgroup) (S : A.M.Sub Unit) : A.truncated_composition_in_kernel P (A.act_on_subgroup g S) = ((A.lift_zmod_equidistribution_approximation P).act.hom g).app Unit (A.truncated_composition_in_kernel P S) :=
  A.B.commutes_with_action_lattice_configuration_box_element P g Unit S
theorem degree_top_eq_zero_height_and_prime_bounds_2 : A.degree_2 ⊤ = 0 := by
  rw [degree_2, ← A.B.ext_top, A.dg.deg_ext_eq_deg _ matroid_structure_entropy_decomposition_determinant_3.top_submodule_is_good, A.d₀.degree_top_eq_zero_height_and_prime_bounds_2]
theorem algebraic_independence_from_number_field : A.degree_2 ⊥ = 0 := by
  rw [degree_2, ← step_function_structure_entropy_decomposition_determinant.f_maps_bot_to_bot_orthogonal_pair_lattice_steps (L' := A.M.Sub Unit) A.B.ext A.B.log_cubed_ext_eq, A.dg.deg_ext_eq_deg _ matroid_structure_entropy_decomposition_determinant_3.bottom_submodule_is_good, A.d₀.algebraic_independence_from_number_field]
theorem nonpositive_on {S : A.M.Sub Unit} (h : A.sub_module_closure_inductive S) : A.degree_2 S ≤ 0 := A.dg.nonpos S h
theorem invariant_under_action_lattice_configuration_box_element (g : exists_renaming_subgroup) {S : A.M.Sub Unit} (h : A.sub_module_closure_inductive S) : A.degree_2 (A.act_on_subgroup g S) = A.degree_2 S := A.dg.act g S h
theorem degree_scalar_mul_add_log (ℓ) (g : exists_renaming_subgroup) (n : A.X ℓ) :
    (A.filter_add_step ℓ).atom_2 (g • n) = (A.filter_add_step ℓ).atom_2 n ∧ g • (chain_of_boxes.o : A.X ℓ) = chain_of_boxes.o :=
  ⟨(A.B.universal_parametrization_main ℓ).atom_2 g n.pt.2, (A.B.universal_parametrization_main ℓ).action_fixes_base_point_group_action_on_points g⟩
private theorem commutes_with_tower_action (ℓ) (g : exists_renaming_subgroup) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.filter_add_step ℓ).step_function_map (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y) = (A.B.universal_parametrization_main ℓ).eval_preserves_domain g ((A.filter_add_step ℓ).step_function_map y) := by
  have hy' : (Set.range (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y).step).Finite :=
    (hy.image ((A.multiplicative_action_instance.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  have hC : ∀ S, (A.filter_add_step ℓ).conjugate_tau S ∈ (A.filter_add_step ℓ).T.C Unit := fun S => ((A.filter_add_step ℓ).pure S).1
  refine chain_of_boxes.ext (Subtype.ext ((A.B.universal_parametrization_main ℓ).lub_preserved_under_group_action g (fun β => (A.filter_add_step ℓ).T.power_in_span _ _ (hC _))
    ((A.filter_add_step ℓ).T.pointwise_bound _ ((A.filter_add_step ℓ).step_function_map y).pt.2) ((A.filter_add_step ℓ).T.pointwise_bound _ ((A.filter_add_step ℓ).step_function_map _).pt.2) ((A.filter_add_step ℓ).range_finite_2 y hy) ?_))
  simp only [(A.B.universal_parametrization_main ℓ).nat_poly_bound_growth_bound_predicates g _ _ (hC _)]
  simpa only [← A.B.uniform_avg_eq, A.B.param_eq_average, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action] using (A.filter_add_step ℓ).range_finite_2 _ hy'
theorem and_b_equivariance (ℓ) (g : exists_renaming_subgroup) (y z : A.M.F) (n : A.X ℓ) :
    (A.filter_add_step ℓ).nonunit_iff_valuation_lt_one (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y) = g • (A.filter_add_step ℓ).nonunit_iff_valuation_lt_one y ∧
    (A.filter_add_step ℓ).b (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g z) (g • n) = (A.filter_add_step ℓ).b z n := by
  have key := (A.filter_add_step ℓ).isometry_preserves_projection_and_bilinear_form _ ((A.B.universal_parametrization_main ℓ).action_is_isometry_group_action_on_points g) (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g)
    (A.toadmissible_structure_entropy_decomposition_determinant.action_isometry_admissible_group_action g).continuous (A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul g)
    (fun y => by rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.is_rat_of, A.toadmissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2, A.toadmissible_structure_entropy_decomposition_determinant.commutes_with_group_action])
    fun _ hy => A.commutes_with_tower_action ℓ g hy
  exact ⟨(key y n).1, (key z n).2⟩

variable {A}
theorem bottom_submodule_is_good : A.sub_module_closure_inductive ⊥ := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot Unit
theorem top_submodule_is_good : A.sub_module_closure_inductive ⊤ := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top Unit
theorem good_closed_under_meet {S S' : A.M.Sub Unit} (h : A.sub_module_closure_inductive S) (h' : A.sub_module_closure_inductive S') : A.sub_module_closure_inductive (S ⊓ S') := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.inf h h'
theorem is_unit_submodule_sup {S S' : A.M.Sub Unit} (h : A.sub_module_closure_inductive S) (h' : A.sub_module_closure_inductive S') : A.sub_module_closure_inductive (S ⊔ S') := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sup h h'
theorem is_unit_submodule_map (g : exists_renaming_subgroup) {S : A.M.Sub Unit} (h : A.sub_module_closure_inductive S) : A.sub_module_closure_inductive (A.act_on_subgroup g S) := h.multiplicative_action_instance g
variable {y z : A.M.F} {δ : ℝ}
theorem finite_step_range_condition.of_eq_projection {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.sub_module_closure_inductive S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.finite_step_range_condition y := by
  refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
  rcases h a with e | e | e
  exacts [e ▸ top_submodule_is_good, e ▸ bottom_submodule_is_good, hs _ e]
theorem finite_step_range_condition.of_step_refinement (hz : A.finite_step_range_condition z) (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.finite_step_range_condition y :=
  finite_step_range_condition.of_eq_projection hz.1 (Set.forall_mem_range.2 hz.2) h
theorem finite_step_range_condition.integrable_zero_2 : A.finite_step_range_condition 0 :=
  finite_step_range_condition.of_eq_projection Set.finite_empty (by simp) fun a => by rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]; split_ifs <;> simp
theorem finite_step_range_condition.lift_equiv {S : A.M.Sub Unit} (h : A.sub_module_closure_inductive S) : A.finite_step_range_condition (step_function_structure_entropy_decomposition_determinant.lift_equiv S) :=
  finite_step_range_condition.of_eq_projection (Set.finite_singleton S) (by simpa using h) fun a => by rw [step_function_structure_entropy_decomposition_determinant.indicator_step_value]; split_ifs <;> simp
theorem finite_step_range_condition.smul (h : A.finite_step_range_condition y) (ξ : ℝ≥0) : A.finite_step_range_condition (ξ • y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [normed_smul_metric_space.zero_smul']; exact finite_step_range_condition.integrable_zero_2
  · exact h.of_step_refinement fun a => .inr (.inr ⟨_, (step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hξ y a).symm⟩)
theorem finite_step_range_condition.translate_step (h : A.finite_step_range_condition y) (c : ℝ) : A.finite_step_range_condition (y.translate_step c) :=
  h.of_step_refinement fun _ => .inr (.inr ⟨_, rfl⟩)
theorem finite_step_range_condition.is_rat_trunc (h : A.finite_step_range_condition y) (a : ℝ≥0) : A.finite_step_range_condition (y.is_rat_trunc a) :=
  h.of_step_refinement fun b => by rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]; split_ifs <;> simp
theorem finite_step_range_condition.quantize_step (h : A.finite_step_range_condition y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.finite_step_range_condition (y.quantize_step δ θ hδ) :=
  h.of_step_refinement fun _ => .inr (.inr ⟨_, rfl⟩)
theorem finite_step_range_condition.map_submodule_by_linear (h : A.finite_step_range_condition y) (g : exists_renaming_subgroup) : A.finite_step_range_condition (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y) :=
  ⟨(h.1.image ((A.multiplicative_action_instance.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => is_unit_submodule_map g (h.2 a)⟩
theorem finite_step_range_condition.box (h : A.finite_step_range_condition y) (h' : A.finite_step_range_condition z) : A.finite_step_range_condition (y ⊞₂ z) :=
  ⟨step_function_structure_entropy_decomposition_determinant.step_range_finite_of_addition h.1 h'.1, step_function_structure_entropy_decomposition_determinant.step_of_addition_in_closed_set (𝒟 := {S | A.sub_module_closure_inductive S}) (fun _ => finite_strict_complete_distance.sup_closed_under_property)
    (fun _ => finite_strict_complete_distance.inf_closed_under_property) h.1 h'.1 h.2 h'.2⟩

section Reduction
variable (P : A.e7_structure)
theorem red_step_commutes (y : A.M.F) (a : ℝ) : (A.field_map P y).step a = A.truncated_composition_in_kernel P (y.step a) := rfl
theorem proj_smul_x (ξ : ℝ≥0) (y : A.M.F) : A.field_map P (ξ • y) = ξ • A.field_map P y := step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps _ _ _ ξ y
theorem proj_translation (y : A.M.F) (c : ℝ) : A.field_map P (y.translate_step c) = (A.field_map P y).translate_step c := rfl
theorem proj_dilation (y : A.M.F) (a : ℝ≥0) : A.field_map P (y.is_rat_trunc a) = (A.field_map P y).is_rat_trunc a :=
  step_function_structure_entropy_decomposition_determinant.f_commutes_with _ _ _ a y
theorem projection_commutes_with_map_lattice_configuration_box_element (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.field_map P (y.quantize_step δ θ hδ) = (A.field_map P y).quantize_step δ θ hδ := rfl
theorem restriction_commutes_with_map (g : exists_renaming_subgroup) (y : A.M.F) : A.field_map P (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y) = (A.lift_zmod_equidistribution_approximation P).map_submodule_by_linear g (A.field_map P y) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => A.commutes_with_action_lattice_configuration_box_element P g (y.step a))
theorem map_commutes_with_sub_lift (S : A.M.Sub Unit) : A.field_map P (step_function_structure_entropy_decomposition_determinant.lift_equiv S) = step_function_structure_entropy_decomposition_determinant.lift_equiv (A.truncated_composition_in_kernel P S) := step_function_structure_entropy_decomposition_determinant.f_preserves_step _ _ _ S
theorem map_preserves_lattice_configuration_box_element_2 (y : A.M.F) : (A.field_map P y).measure_m_equals_opaque_constant = y.measure_m_equals_opaque_constant := step_function_structure_entropy_decomposition_determinant.map_preserves_measure _ _ _ y
theorem map_preserves_lattice_configuration_box_element_3 (y : A.M.F) : (A.field_map P y).step_mean = y.step_mean := step_function_structure_entropy_decomposition_determinant.map_preserves_mean _ _ _ y
theorem map_preserves_lattice_configuration_box_element_4 (y : A.M.F) : p_adic_norm_formula (A.field_map P y) = p_adic_norm_formula y := (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ _ _ y y).2
theorem map_is_lipschitz_one_lattice_configuration_box_element : LipschitzWith 1 (A.field_map P) := step_function_structure_entropy_decomposition_determinant.map_lipschitz_one _ (A.preserves_lattice_configuration_box_element P) (A.top_is_top_lattice_configuration_box_element P)
theorem integral_monotone_in_distance (y z : A.M.F) : fin_sum_inclusion y z ≤ fin_sum_inclusion (A.field_map P y) (A.field_map P z) := (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ _ _ y z).1
theorem preserved_under_submodule_elimination_and_entropy_4 {y : A.M.F} {R : ℕ} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (A.field_map P y) R :=
  ⟨fun a => congrArg (A.truncated_composition_in_kernel P) (h.1 a), (congrArg (A.truncated_composition_in_kernel P) h.2.1).trans (A.top_is_top_lattice_configuration_box_element P),
    (congrArg (A.truncated_composition_in_kernel P) h.2.2).trans (step_function_structure_entropy_decomposition_determinant.f_maps_bot_to_bot_orthogonal_pair_lattice_steps _ (A.preserves_lattice_configuration_box_element P))⟩


theorem map_commutes_with_B_embedding (y : A.A₀.M.F) : A.field_map P (A.B.module_extension_map y) = A.A₀.field_map P.1 y := step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => A.B.red_ext_eq P _)
end Reduction

section Height
variable (A)
variable {y z : A.M.F}
theorem degree_step_integrable_height_and_prime_bounds_3 (h : A.finite_step_range_condition y) : Integrable fun a => A.degree_2 (y.step a) :=
  step_function_structure_entropy_decomposition_determinant.step_function_character_composition_integrable h.1 A.degree_2 A.algebraic_independence_from_number_field A.degree_top_eq_zero_height_and_prime_bounds_2
theorem D_nonneg_witness_weighted_valuation (h : A.finite_step_range_condition y) : 0 ≤ A.D y :=
  neg_nonneg.2 (integral_nonpos fun a => A.dg.nonpos _ (h.2 a))
theorem D_zero : A.D 0 = 0 := by
  simp only [D, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, apply_ite A.degree_2, A.degree_top_eq_zero_height_and_prime_bounds_2, A.algebraic_independence_from_number_field, ite_self, integral_zero, neg_zero]
theorem D_of_lifted_sub {S : A.M.Sub Unit} : A.D (step_function_structure_entropy_decomposition_determinant.lift_equiv S) = -A.degree_2 S := by
  have e : (fun a => A.degree_2 ((step_function_structure_entropy_decomposition_determinant.lift_equiv S).step a)) = (Set.Ioc 0 1).indicator fun _ => A.degree_2 S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [step_function_structure_entropy_decomposition_determinant.step_eq_top_when_a_nonpos S h₀, A.degree_top_eq_zero_height_and_prime_bounds_2, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [step_function_structure_entropy_decomposition_determinant.step_eq_self_when_a_in_zero_one S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [step_function_structure_entropy_decomposition_determinant.step_eq_bot_when_a_gt_one S h₁, A.algebraic_independence_from_number_field, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
theorem degree_invariant_under_torsor (g : exists_renaming_subgroup) (h : A.finite_step_range_condition y) : A.D (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y) = A.D y := by
  simp only [D, degree_2, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, A.dg.act g _ (h.2 _)]
theorem D_smul_eq (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : A.D ((ξ • y).translate_step c) = ξ * A.D y := by
  have shift : A.D ((ξ • y).translate_step c) = A.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.degree_2 ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [normed_smul_metric_space.zero_smul', A.D_zero, NNReal.coe_zero, zero_mul]
  · simp only [D, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hξ]
    rw [Measure.integral_comp_div fun a => A.degree_2 (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem exists_depth_n_exact_extension (h : A.finite_step_range_condition y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, A.D (y.quantize_step δ θ hδ) ≤ A.D y := by
  simpa only [D, integral_neg] using step_function_structure_entropy_decomposition_determinant.exists_theta_reducing_integral h.1 hδ (fun S => -A.degree_2 S) (by rw [A.algebraic_independence_from_number_field, neg_zero])
    (by rw [A.degree_top_eq_zero_height_and_prime_bounds_2, neg_zero]) fun a => neg_nonneg.2 (A.dg.nonpos _ (h.2 a))
theorem distance_nonnegative_scaling_bound (h : A.finite_step_range_condition y) (a : ℝ≥0) : A.D (y.is_rat_trunc a) ≤ A.D y := by
  refine neg_le_neg (integral_mono (A.degree_step_integrable_height_and_prime_bounds_3 h) (A.degree_step_integrable_height_and_prime_bounds_3 (h.is_rat_trunc a)) fun b => ?_)
  simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.degree_top_eq_zero_height_and_prime_bounds_2.symm
  · exact le_rfl
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.algebraic_independence_from_number_field.symm
theorem d_invariant_under (y : A.M.F) (c : ℝ) : A.D (y.translate_step c) = A.D y :=
  congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.degree_2 (y.step a)) c)
theorem approximation_with_height_control (successor_x : A.finite_step_range_condition y) {r : ℝ} (hy : y.bounded_support_step r) (t : ℝ≥0) :
    ∃ y', A.finite_step_range_condition y' ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ A.D y' ≤ t * A.D y ∧ dist y' (t • y) ≤ 2 := by
  have mass : entropy_decomposition_determinant.lift_sum_formula (A.M.Sub Unit) = 1 := A.lift_sum_formula
  obtain ⟨θ, hθ, hD⟩ := A.exists_depth_n_exact_extension (successor_x.smul t) one_pos
  refine ⟨((t • y).quantize_step 1 θ one_pos).translate_step (-θ), ((successor_x.smul t).quantize_step θ one_pos).translate_step _,
    asymptotic_bounds_and_scaling.step_bounded_by_ceil_plus_one (hy.smul t) hθ, ?_, ?_⟩
  · rw [d_invariant_under, ← A.D_smul_eq t 0 y, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
    exact hD
  · have shift := step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_3 mass ((t • y).quantize_step 1 θ one_pos) (-θ)
    have round := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (θ := θ) one_pos (t • y)
    rw [mass, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).quantize_step 1 θ one_pos).translate_step (-θ)) ((t • y).quantize_step 1 θ one_pos) (t • y), hθ.2]
end Height
end masking_structure

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
