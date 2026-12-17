import Proofs.witt_vector_tate_data
import Proofs.height_tuple_existence

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space NumberField entropy_decomposition_determinant.measure_minkowski_constructions

structure masking_structure where
  F : Type
  [subfield_gen : Field F]
  [reduction_map_nonvanishing_coefficient : NumberField F]
  A₀ : adelic_structure
  d₀ : entropy_structure A₀
  B : structure_tate_data A₀ F
  dg : degree_function_axioms d₀ B
attribute [instance] masking_structure.subfield_gen masking_structure.reduction_map_nonvanishing_coefficient

namespace masking_structure
variable (A : masking_structure)
abbrev toadmissible_structure_entropy_decomposition_determinant : admissible_structure_entropy_decomposition_determinant A.F := A.B.toadmissible_structure_entropy_decomposition_determinant
abbrev M : finite_strict_complete_distance.{0} A.F := A.B.toadmissible_structure_entropy_decomposition_determinant.M
abbrev H_det_one := A.B.toadmissible_structure_entropy_decomposition_determinant.act
abbrev computable_with_exp_bound : Type := 𝓞 A.F
abbrev homogeneous_prime_annihilator : Type := Pair A.F
def dim : ℝ := Module.finrank ℚ A.F
abbrev project_x (P : A.homogeneous_prime_annihilator) := A.A₀.res P.1
abbrev subgroup_map (P : A.homogeneous_prime_annihilator) : A.M.Sub Unit →o (A.project_x P).M.Sub Unit := A.B.red P
abbrev fiber_map_x (P : A.homogeneous_prime_annihilator) (y : A.M.F) : (A.project_x P).M.F := A.B.fiber_map_x P y
abbrev prime_subgroup (q : Nat.Primes) : surjective_valuation_structure (A.M.Sub Unit) := A.B.pl q
abbrev X (q : Nat.Primes) := A.B.X q
abbrev sub_module_closure_inductive (S : A.M.Sub Unit) : Prop := A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S
def finite_step_range_condition (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.sub_module_closure_inductive (y.step a)
abbrev act_on_subgroup (g : exists_renaming_subgroup) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.H_det_one.hom g).app Unit T
def degree_2 (S : A.M.Sub Unit) : ℝ := A.dg.deg S
def D (y : A.M.F) : ℝ := -∫ a, A.degree_2 (y.step a)
def local_height (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := A.degree_2 T + Real.log q * A.B.prime_eval_at_point q T n
def dual_weighted_def (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := A.D y - Real.log q * (A.prime_subgroup q).b y n

theorem top_val : A.M.top_val = 1 := A.B.mass
theorem dim_ge_one : 1 ≤ A.dim := Nat.one_le_cast.2 Module.finrank_pos
theorem preserves_lattice_configuration_box_element (P : A.homogeneous_prime_annihilator) (S : A.M.Sub Unit) : finite_strict_complete_distance.r_log_bound (M := (A.project_x P).M) (A.subgroup_map P S) = finite_strict_complete_distance.r_log_bound S := A.B.preserves_lattice_configuration_box_element P S
theorem top_is_top_lattice_configuration_box_element (P : A.homogeneous_prime_annihilator) : A.subgroup_map P ⊤ = ⊤ := A.B.top_is_top_lattice_configuration_box_element P
theorem commutes_with_action_lattice_configuration_box_element (P : A.homogeneous_prime_annihilator) (g : exists_renaming_subgroup) (S : A.M.Sub Unit) : A.subgroup_map P (A.act_on_subgroup g S) = ((A.project_x P).act.hom g).app Unit (A.subgroup_map P S) :=
  A.B.commutes_with_action_lattice_configuration_box_element P g Unit S
theorem degree_top_eq_zero_height_and_prime_bounds_2 : A.degree_2 ⊤ = 0 := by
  rw [degree_2, ← A.B.ext_top, A.dg.deg_ext_eq_deg _ adelic_structure.top_vanishing, A.d₀.degree_top_eq_zero_height_and_prime_bounds_2]
theorem degree_bot_eq_zero_height_and_prime_bounds_2 : A.degree_2 ⊥ = 0 := by
  rw [degree_2, ← step_function_structure_entropy_decomposition_determinant.map_bot_is_bot_orthogonal_pair_lattice_steps (L' := A.M.Sub Unit) A.B.ext A.B.log_cubed_ext_eq, A.dg.deg_ext_eq_deg _ adelic_structure.bot_vanishing, A.d₀.degree_bot_eq_zero_height_and_prime_bounds_2]
theorem nonpositive_on {S : A.M.Sub Unit} (h : A.sub_module_closure_inductive S) : A.degree_2 S ≤ 0 := A.dg.nonpos S h
theorem invariant_under_action_lattice_configuration_box_element (g : exists_renaming_subgroup) {S : A.M.Sub Unit} (h : A.sub_module_closure_inductive S) : A.degree_2 (A.act_on_subgroup g S) = A.degree_2 S := A.dg.act g S h
theorem degree_scalar_mult (ℓ) (g : exists_renaming_subgroup) (n : A.X ℓ) :
    (A.prime_subgroup ℓ).atom_2 (g • n) = (A.prime_subgroup ℓ).atom_2 n ∧ g • (chain_of_boxes.o : A.X ℓ) = chain_of_boxes.o :=
  ⟨(A.B.universal_parametrization_main ℓ).atom_2 g n.pt.2, (A.B.universal_parametrization_main ℓ).action_fixes_base_point_group_action_on_points g⟩
private theorem commutes_with_tower_action (ℓ) (g : exists_renaming_subgroup) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.prime_subgroup ℓ).step_function_map (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g y) = (A.B.universal_parametrization_main ℓ).map_X_group_action_on_points g ((A.prime_subgroup ℓ).step_function_map y) := by
  have hy' : (Set.range (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g y).step).Finite :=
    (hy.image ((A.H_det_one.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  have hC : ∀ S, (A.prime_subgroup ℓ).d_minus S ∈ (A.prime_subgroup ℓ).T.C Unit := fun S => ((A.prime_subgroup ℓ).pure S).1
  refine chain_of_boxes.ext (Subtype.ext ((A.B.universal_parametrization_main ℓ).app_commutes_with_lub g (fun β => (A.prime_subgroup ℓ).T.power_in_span _ _ (hC _))
    ((A.prime_subgroup ℓ).T.pointwise_bound _ ((A.prime_subgroup ℓ).step_function_map y).pt.2) ((A.prime_subgroup ℓ).T.pointwise_bound _ ((A.prime_subgroup ℓ).step_function_map _).pt.2) ((A.prime_subgroup ℓ).range_finite_x y hy) ?_))
  simp only [(A.B.universal_parametrization_main ℓ).power_sum_product_bound g _ _ (hC _)]
  simpa only [← A.B.uniform_avg_eq_2, A.B.param_eq_average, admissible_structure_entropy_decomposition_determinant.admissible_smul_step_commutes] using (A.prime_subgroup ℓ).range_finite_x _ hy'
theorem embed_equivariant (ℓ) (g : exists_renaming_subgroup) (y z : A.M.F) (n : A.X ℓ) :
    (A.prime_subgroup ℓ).nonunit_iff_has_zero (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g y) = g • (A.prime_subgroup ℓ).nonunit_iff_has_zero y ∧
    (A.prime_subgroup ℓ).b (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g z) (g • n) = (A.prime_subgroup ℓ).b z n := by
  have key := (A.prime_subgroup ℓ).isometry_equivariance_of_bilinear_form _ ((A.B.universal_parametrization_main ℓ).map_X_isometry g) (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g)
    (A.toadmissible_structure_entropy_decomposition_determinant.action_isometry_admissible_group_action g).continuous (A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul g)
    (fun y => by rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action, A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_translation])
    fun _ hy => A.commutes_with_tower_action ℓ g hy
  exact ⟨(key y n).1, (key z n).2⟩

variable {A}
theorem bot_vanishing : A.sub_module_closure_inductive ⊥ := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot Unit
theorem top_vanishing : A.sub_module_closure_inductive ⊤ := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.top Unit
theorem vanishing_inter {S S' : A.M.Sub Unit} (h : A.sub_module_closure_inductive S) (h' : A.sub_module_closure_inductive S') : A.sub_module_closure_inductive (S ⊓ S') := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.inf h h'
theorem vanishing_sup {S S' : A.M.Sub Unit} (h : A.sub_module_closure_inductive S) (h' : A.sub_module_closure_inductive S') : A.sub_module_closure_inductive (S ⊔ S') := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.sup h h'
theorem act_preserves (g : exists_renaming_subgroup) {S : A.M.Sub Unit} (h : A.sub_module_closure_inductive S) : A.sub_module_closure_inductive (A.act_on_subgroup g S) := h.H_det_one g
variable {y z : A.M.F} {δ : ℝ}
theorem finite_step_range_condition.is_unit_of_finite_step_cover {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.sub_module_closure_inductive S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.finite_step_range_condition y := by
  refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
  rcases h a with e | e | e
  exacts [e ▸ top_vanishing, e ▸ bot_vanishing, hs _ e]
theorem finite_step_range_condition.is_unit_step_domination (hz : A.finite_step_range_condition z) (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.finite_step_range_condition y :=
  finite_step_range_condition.is_unit_of_finite_step_cover hz.1 (Set.forall_mem_range.2 hz.2) h
theorem finite_step_range_condition.zero_2 : A.finite_step_range_condition 0 :=
  finite_step_range_condition.is_unit_of_finite_step_cover Set.finite_empty (by simp) fun a => by rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]; split_ifs <;> simp
theorem finite_step_range_condition.is_unit_of_is_unit_submodule {S : A.M.Sub Unit} (h : A.sub_module_closure_inductive S) : A.finite_step_range_condition (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) :=
  finite_step_range_condition.is_unit_of_finite_step_cover (Set.finite_singleton S) (by simpa using h) fun a => by rw [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite]; split_ifs <;> simp
theorem finite_step_range_condition.smul (h : A.finite_step_range_condition y) (ξ : ℝ≥0) : A.finite_step_range_condition (ξ • y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [normed_smul_metric_space.zero_smul']; exact finite_step_range_condition.zero_2
  · exact h.is_unit_step_domination fun a => .inr (.inr ⟨_, (step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hξ y a).symm⟩)
theorem finite_step_range_condition.is_unit_translation (h : A.finite_step_range_condition y) (c : ℝ) : A.finite_step_range_condition (y.is_unit_translation c) :=
  h.is_unit_step_domination fun _ => .inr (.inr ⟨_, rfl⟩)
theorem finite_step_range_condition.is_unit_dilation (h : A.finite_step_range_condition y) (a : ℝ≥0) : A.finite_step_range_condition (y.is_unit_dilation a) :=
  h.is_unit_step_domination fun b => by rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]; split_ifs <;> simp
theorem finite_step_range_condition.is_unit_modulation (h : A.finite_step_range_condition y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.finite_step_range_condition (y.is_unit_modulation δ θ hδ) :=
  h.is_unit_step_domination fun _ => .inr (.inr ⟨_, rfl⟩)
theorem finite_step_range_condition.sigma_fst_is_type_fn (h : A.finite_step_range_condition y) (g : exists_renaming_subgroup) : A.finite_step_range_condition (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g y) :=
  ⟨(h.1.image ((A.H_det_one.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => act_preserves g (h.2 a)⟩
theorem finite_step_range_condition.box (h : A.finite_step_range_condition y) (h' : A.finite_step_range_condition z) : A.finite_step_range_condition (y ⊞₂ z) :=
  ⟨step_function_structure_entropy_decomposition_determinant.add_preserves_finite_range h.1 h'.1, step_function_structure_entropy_decomposition_determinant.add_preserves_membership_in_closed_set (𝒟 := {S | A.sub_module_closure_inductive S}) (fun _ => finite_strict_complete_distance.sup_of_finite_set_preserves_property)
    (fun _ => finite_strict_complete_distance.inf_of_finite_set_preserves_property) h.1 h'.1 h.2 h'.2⟩

section Reduction
variable (P : A.homogeneous_prime_annihilator)
theorem proj_step_commutes (y : A.M.F) (a : ℝ) : (A.fiber_map_x P y).step a = A.subgroup_map P (y.step a) := rfl
theorem proj_smul_x (ξ : ℝ≥0) (y : A.M.F) : A.fiber_map_x P (ξ • y) = ξ • A.fiber_map_x P y := step_function_structure_entropy_decomposition_determinant.projection_smul _ _ _ ξ y
theorem proj_translation (y : A.M.F) (c : ℝ) : A.fiber_map_x P (y.is_unit_translation c) = (A.fiber_map_x P y).is_unit_translation c := rfl
theorem proj_dilation (y : A.M.F) (a : ℝ≥0) : A.fiber_map_x P (y.is_unit_dilation a) = (A.fiber_map_x P y).is_unit_dilation a :=
  step_function_structure_entropy_decomposition_determinant.map_commutes_with_orthogonal_pair_lattice_steps_4 _ _ _ a y
theorem projection_commutes_with_map_lattice_configuration_box_element (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.fiber_map_x P (y.is_unit_modulation δ θ hδ) = (A.fiber_map_x P y).is_unit_modulation δ θ hδ := rfl
theorem equivariant_under_to (g : exists_renaming_subgroup) (y : A.M.F) : A.fiber_map_x P (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g y) = (A.project_x P).sigma_fst_is_type_fn g (A.fiber_map_x P y) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => A.commutes_with_action_lattice_configuration_box_element P g (y.step a))
theorem map_commutes_with_sub_lift (S : A.M.Sub Unit) : A.fiber_map_x P (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) = step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (A.subgroup_map P S) := step_function_structure_entropy_decomposition_determinant.map_commutes_with_orthogonal_pair_lattice_steps_2 _ _ _ S
theorem map_preserves_lattice_configuration_box_element_2 (y : A.M.F) : (A.fiber_map_x P y).ad_equiv_t_scalar_action = y.ad_equiv_t_scalar_action := step_function_structure_entropy_decomposition_determinant.map_measure_preserved _ _ _ y
theorem map_preserves_lattice_configuration_box_element_3 (y : A.M.F) : (A.fiber_map_x P y).step_mean = y.step_mean := step_function_structure_entropy_decomposition_determinant.map_mean_preserved _ _ _ y
theorem map_preserves_lattice_configuration_box_element_4 (y : A.M.F) : hermitian_norm (A.fiber_map_x P y) = hermitian_norm y := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ y y).2
theorem map_is_lipschitz_one_lattice_configuration_box_element : LipschitzWith 1 (A.fiber_map_x P) := step_function_structure_entropy_decomposition_determinant.projection_lipschitz_one _ (A.preserves_lattice_configuration_box_element P) (A.top_is_top_lattice_configuration_box_element P)
theorem distance_increases_under_map_lattice_configuration_box_element (y z : A.M.F) : inner_product_def y z ≤ inner_product_def (A.fiber_map_x P y) (A.fiber_map_x P z) := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ y z).1
theorem preserved_under_submodule_elimination_and_entropy_2 {y : A.M.F} {R : ℕ} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (A.fiber_map_x P y) R :=
  ⟨fun a => congrArg (A.subgroup_map P) (h.1 a), (congrArg (A.subgroup_map P) h.2.1).trans (A.top_is_top_lattice_configuration_box_element P),
    (congrArg (A.subgroup_map P) h.2.2).trans (step_function_structure_entropy_decomposition_determinant.map_bot_is_bot_orthogonal_pair_lattice_steps _ (A.preserves_lattice_configuration_box_element P))⟩


theorem map_commutes_with_B_embedding (y : A.A₀.M.F) : A.fiber_map_x P (A.B.filter_from_extension y) = A.A₀.fiber_map_x P.1 y := step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => A.B.red_ext_eq P _)
end Reduction

section Height
variable (A)
variable {y z : A.M.F}
theorem degree_step_integrable_height_and_prime_bounds_2 (h : A.finite_step_range_condition y) : Integrable fun a => A.degree_2 (y.step a) :=
  step_function_structure_entropy_decomposition_determinant.step_function_integrable_orthogonal_pair_lattice_steps_2 h.1 A.degree_2 A.degree_bot_eq_zero_height_and_prime_bounds_2 A.degree_top_eq_zero_height_and_prime_bounds_2
theorem depth_nonnegative (h : A.finite_step_range_condition y) : 0 ≤ A.D y :=
  neg_nonneg.2 (integral_nonpos fun a => A.dg.nonpos _ (h.2 a))
theorem D_zero : A.D 0 = 0 := by
  simp only [D, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, apply_ite A.degree_2, A.degree_top_eq_zero_height_and_prime_bounds_2, A.degree_bot_eq_zero_height_and_prime_bounds_2, ite_self, integral_zero, neg_zero]
theorem D_of_lifted_sub {S : A.M.Sub Unit} : A.D (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) = -A.degree_2 S := by
  have e : (fun a => A.degree_2 ((step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S).step a)) = (Set.Ioc 0 1).indicator fun _ => A.degree_2 S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [step_function_structure_entropy_decomposition_determinant.scaling_step_eq_top_nonpos S h₀, A.degree_top_eq_zero_height_and_prime_bounds_2, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [step_function_structure_entropy_decomposition_determinant.scaling_step_eq_self_unit S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [step_function_structure_entropy_decomposition_determinant.scaling_step_eq_bot_gt_one S h₁, A.degree_bot_eq_zero_height_and_prime_bounds_2, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
theorem degree_invariant_under_torsor (g : exists_renaming_subgroup) (h : A.finite_step_range_condition y) : A.D (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g y) = A.D y := by
  simp only [D, degree_2, admissible_structure_entropy_decomposition_determinant.admissible_smul_step_commutes, A.dg.act g _ (h.2 _)]
theorem D_smul_scaling (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : A.D ((ξ • y).is_unit_translation c) = ξ * A.D y := by
  have shift : A.D ((ξ • y).is_unit_translation c) = A.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.degree_2 ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [normed_smul_metric_space.zero_smul', A.D_zero, NNReal.coe_zero, zero_mul]
  · simp only [D, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hξ]
    rw [Measure.integral_comp_div fun a => A.degree_2 (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem extend_metric_to_depth_n (h : A.finite_step_range_condition y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, A.D (y.is_unit_modulation δ θ hδ) ≤ A.D y := by
  simpa only [D, integral_neg] using step_function_structure_entropy_decomposition_determinant.exists_shift_reduces_integral_orthogonal_pair_lattice_steps h.1 hδ (fun S => -A.degree_2 S) (by rw [A.degree_bot_eq_zero_height_and_prime_bounds_2, neg_zero])
    (by rw [A.degree_top_eq_zero_height_and_prime_bounds_2, neg_zero]) fun a => neg_nonneg.2 (A.dg.nonpos _ (h.2 a))
theorem distance_nonnegative_scaling_bound (h : A.finite_step_range_condition y) (a : ℝ≥0) : A.D (y.is_unit_dilation a) ≤ A.D y := by
  refine neg_le_neg (integral_mono (A.degree_step_integrable_height_and_prime_bounds_2 h) (A.degree_step_integrable_height_and_prime_bounds_2 (h.is_unit_dilation a)) fun b => ?_)
  simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.degree_top_eq_zero_height_and_prime_bounds_2.symm
  · exact le_rfl
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.degree_bot_eq_zero_height_and_prime_bounds_2.symm
theorem scaling_preserves_dimension (y : A.M.F) (c : ℝ) : A.D (y.is_unit_translation c) = A.D y :=
  congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.degree_2 (y.step a)) c)
theorem approximate_scalar_multiple_existence (fin_rank_congruence : A.finite_step_range_condition y) {r : ℝ} (hy : y.bounded_support_step r) (t : ℝ≥0) :
    ∃ y', A.finite_step_range_condition y' ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ A.D y' ≤ t * A.D y ∧ dist y' (t • y) ≤ 2 := by
  have mass : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.top_val
  obtain ⟨θ, hθ, hD⟩ := A.extend_metric_to_depth_n (fin_rank_congruence.smul t) one_pos
  refine ⟨((t • y).is_unit_modulation 1 θ one_pos).is_unit_translation (-θ), ((fin_rank_congruence.smul t).is_unit_modulation θ one_pos).is_unit_translation _,
    asymptotic_bounds_and_scaling.scaled_membership_ceil_bound (hy.smul t) hθ, ?_, ?_⟩
  · rw [scaling_preserves_dimension, ← A.D_smul_scaling t 0 y, step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps]
    exact hD
  · have shift := step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_2 mass ((t • y).is_unit_modulation 1 θ one_pos) (-θ)
    have round := step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound (θ := θ) one_pos (t • y)
    rw [mass, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).is_unit_modulation 1 θ one_pos).is_unit_translation (-θ)) ((t • y).is_unit_modulation 1 θ one_pos) (t • y), hθ.2]
end Height
end masking_structure

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
