module

public import Proofs.scaled_metric_witness_valuation
public import Proofs.projection_orth_decomp
import Proofs.lattice_step_functions
import Proofs.asymptotic_big_o_bounds

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.busemann_bundle_construction
open asymptotic_bounds_and_scaling

structure partial_rref_form (A : matroid_structure_entropy_decomposition_determinant_3) : Type 1 where
  P : Type
  [action_end : MetricSpace P]
  [countable_polynomial : katet_metric_space P]
  [coefficient_with_base : MulAction exists_renaming_subgroup P]
  [fintype_instance : IsIsometricSMul exists_renaming_subgroup P]
  o : P
  h_fixes_3 : ∀ g : exists_renaming_subgroup, g • o = o
  ν : A.M.F → P
  b : A.M.F → P → ℝ
attribute [instance] partial_rref_form.action_end partial_rref_form.countable_polynomial partial_rref_form.coefficient_with_base partial_rref_form.fintype_instance

structure partial_rref_form.entropy_admissibility {A : matroid_structure_entropy_decomposition_determinant_3} (T : partial_rref_form A) : Prop where
  nu_equivariant : ∀ (g : exists_renaming_subgroup) y, T.ν (g • y) = g • T.ν y
  lipschitz_2 : ∀ y y', dist (T.ν y) (T.ν y') ≤ dist y y'
  dist_eq_norm_origin : ∀ y, dist (T.ν y) T.o = normed_smul_metric_space.p_adic_norm_formula y.is_rat_of
  bilinear_form_is_continuous : ∀ y, katet_metric_space.midpoint_convex_function (T.b y)
  bilinear_form_vanishes_at_origin : ∀ y, T.b y T.o = 0
  b_scales_linearly : ∀ (t : ℝ≥0) y p, T.b (t • y) p = t * T.b y p
  h_b_invariant : ∀ (g : exists_renaming_subgroup) y p, T.b (g • y) (g • p) = T.b y p
  bilinear_lipschitz_bound : ∀ y y' p q, (T.b y p - T.b y' p) - (T.b y q - T.b y' q) ≤ dist y y' * dist p q
  inner_product_inequality_bound : ∀ y z, normed_smul_metric_space.fin_sum_inclusion y.is_rat_of z.is_rat_of ≤ T.b y (T.ν z)
  dist_sq_bound : ∀ y p, dist p (T.ν y) ^ 2 ≤ dist p T.o ^ 2 + normed_smul_metric_space.p_adic_norm_formula y ^ 2 - 2 * T.b y p

namespace partial_rref_form.entropy_admissibility
variable {A : matroid_structure_entropy_decomposition_determinant_3} {T : partial_rref_form A} (h : T.entropy_admissibility)
include h

theorem measure_zero_is_origin : T.ν 0 = T.o := by
  have e := h.dist_sq_bound 0 T.o
  simp only [dist_self, h.bilinear_form_vanishes_at_origin, normed_smul_metric_space.norm_zero_normed_cone_structure_3] at e
  exact (dist_eq_zero.1 (by nlinarith [dist_nonneg (x := T.o) (y := T.ν 0)])).symm

theorem prime_pl_coeff_zero (p : T.P) : T.b 0 p = 0 := by
  simpa [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] using h.b_scales_linearly 0 0 p

theorem bilipschitz_bilinear_form (y y' : A.M.F) (p q : T.P) :
    |T.b y p - T.b y' q| ≤ dist y y' * dist p T.o + dist y' 0 * dist p q := by
  have e₁ := h.bilinear_lipschitz_bound y y' p T.o
  have e₂ := h.bilinear_lipschitz_bound y' y p T.o
  have e₃ := h.bilinear_lipschitz_bound y' 0 p q
  have e₄ := h.bilinear_lipschitz_bound y' 0 q p
  simp only [h.bilinear_form_vanishes_at_origin, h.prime_pl_coeff_zero, sub_zero, dist_comm y' y, dist_comm q p] at e₁ e₂ e₃ e₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem bilinear_form_bounded_by_norm_times_distance (y : A.M.F) (p : T.P) : |T.b y p| ≤ dist y 0 * dist p T.o := by
  simpa [h.prime_pl_coeff_zero] using h.bilipschitz_bilinear_form y 0 p p

end partial_rref_form.entropy_admissibility

variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R) (T : ℕ → partial_rref_form S.A)

abbrev weighted_l1_space := ultrafilter_bounded_data R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)
abbrev main_hypothesis_bundle_derivation_property_equivalence := ultrafilter_bounded_data R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)
abbrev structure_good_function := ultraproduct_metric_quotient R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)

variable {S T}

theorem main_hypothesis_bundle_derivation_property_equivalence.eventually_bounded_scalar (g : ideal_saturation_main_theorems) (p : main_hypothesis_bundle_derivation_property_equivalence S T) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
      |1 / (S.lam i : ℝ)| * dist (g i • p.val i) (T i).o ≤ C := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨C, hC.mono fun i hi => ?_⟩
  rwa [← (T i).h_fixes_3 (g i), dist_smul]

def main_hypothesis_bundle_derivation_property_equivalence.map_submodule_by_linear (g : ideal_saturation_main_theorems) (p : main_hypothesis_bundle_derivation_property_equivalence S T) : main_hypothesis_bundle_derivation_property_equivalence S T := ⟨fun i => g i • p.val i, p.eventually_bounded_scalar g⟩
def main_hypothesis_bundle_derivation_property_equivalence.lift_to_extended_index : main_hypothesis_bundle_derivation_property_equivalence S T := ⟨fun i => (T i).o, 0, .of_forall fun _ => by rw [dist_self, mul_zero]⟩

theorem well_defined_map_on_quotient (g : ideal_saturation_main_theorems) :
    ∃ F : structure_good_function S T → structure_good_function S T, ∀ p : main_hypothesis_bundle_derivation_property_equivalence S T, F (ultraproduct_metric_quotient.mk p) = ultraproduct_metric_quotient.mk (p.map_submodule_by_linear g) := by
  refine (ultraproduct_metric_quotient.exists_lifted_phi (fun i (x : (T i).P) => g i • x) 1
    (fun i => (isometry_smul _ (g i)).lipschitzWith) ⟨0, .of_forall fun i => ?_⟩).imp
    fun F hF p => hF.2 p (p.map_submodule_by_linear g) fun _ => rfl
  simp [(T i).h_fixes_3]

def map_submodule_by_action (g : ideal_saturation_main_theorems) : structure_good_function S T → structure_good_function S T := (well_defined_map_on_quotient g).choose

theorem group_action_compat_mk (g : ideal_saturation_main_theorems) (p : main_hypothesis_bundle_derivation_property_equivalence S T) : map_submodule_by_action g (ultraproduct_metric_quotient.mk p) = ultraproduct_metric_quotient.mk (p.map_submodule_by_linear g) :=
  (well_defined_map_on_quotient g).choose_spec p

theorem group_action_one_busemann_bundle_construction (p : structure_good_function S T) : map_submodule_by_action 1 p = p := by
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective p
  rw [group_action_compat_mk]
  exact ultraproduct_metric_quotient.mk_eq_of_eventually_eq (.of_forall fun i => one_smul _ (p.val i))

theorem group_action_mul_busemann_bundle_construction (g h : ideal_saturation_main_theorems) (p : structure_good_function S T) : map_submodule_by_action (g * h) p = map_submodule_by_action g (map_submodule_by_action h p) := by
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective p
  rw [group_action_compat_mk, group_action_compat_mk, group_action_compat_mk]
  exact ultraproduct_metric_quotient.mk_eq_of_eventually_eq (.of_forall fun i => mul_smul (g i) (h i) (p.val i))

theorem group_action_is_isometry_busemann_bundle_construction (g : ideal_saturation_main_theorems) : Isometry (map_submodule_by_action g : structure_good_function S T → structure_good_function S T) := by
  refine Isometry.of_dist_eq fun p q => ?_
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective p
  obtain ⟨q, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective q
  rw [group_action_compat_mk, group_action_compat_mk, ultraproduct_metric_quotient.dist_2d_points, ultraproduct_metric_quotient.dist_2d_points]
  congr 1
  funext i
  exact congrArg _ (dist_smul (g i) (p.val i) (q.val i))

instance : MulAction ideal_saturation_main_theorems (structure_good_function S T) where
  smul := map_submodule_by_action
  one_smul := group_action_one_busemann_bundle_construction
  mul_smul := group_action_mul_busemann_bundle_construction
instance : IsIsometricSMul ideal_saturation_main_theorems (structure_good_function S T) := ⟨group_action_is_isometry_busemann_bundle_construction⟩

theorem smul_mk_commutes (g : ideal_saturation_main_theorems) (p : main_hypothesis_bundle_derivation_property_equivalence S T) : g • ultraproduct_metric_quotient.mk p = ultraproduct_metric_quotient.mk (p.map_submodule_by_linear g) := group_action_compat_mk g p

def quotient_bilinear_form (x : S.weighted_l1_ball) (p : structure_good_function S T) : ℝ := ultrafilter_limit_ennreal R.U fun i =>
  (T i).b ((ultraproduct_metric_quotient.ultraproduct_mk_surjective x).choose.val i) ((ultraproduct_metric_quotient.ultraproduct_mk_surjective p).choose.val i) /
    (S.lam i : ℝ) ^ 2

private theorem abs_inv_lam_product_identity (i : ℕ) (a c : ℝ) :
    |1 / (S.lam i : ℝ)| * a * (|1 / (S.lam i : ℝ)| * c) = a * c / (S.lam i : ℝ) ^ 2 := by
  rw [mul_mul_mul_comm, ← sq, sq_abs]
  ring

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).entropy_admissibility)
include H

theorem exists_lipschitz_selection : ∃ F : S.weighted_l1_ball → structure_good_function S T, LipschitzWith 1 F ∧
    (∀ y : weighted_l1_space S, ∃ p : main_hypothesis_bundle_derivation_property_equivalence S T, ∀ i, p.val i = (T i).ν (y.val i)) ∧
    ∀ (y : weighted_l1_space S) (p : main_hypothesis_bundle_derivation_property_equivalence S T),
      (∀ᶠ i in (R.U : Filter ℕ), p.val i = (T i).ν (y.val i)) →
      F (ultraproduct_metric_quotient.mk y) = ultraproduct_metric_quotient.mk p := by
  refine ultraproduct_metric_quotient.lipschitz_map_induced_on_quotient (fun i => (T i).ν) 1 (H.mono fun i hi a b => ?_)
    ⟨0, H.mono fun i hi => ?_⟩
  · rw [NNReal.coe_one, one_mul]
    exact mul_le_mul_of_nonneg_left (hi.lipschitz_2 a b) (abs_nonneg _)
  · simp [hi.measure_zero_is_origin]

def lipschitz_selection_map : S.weighted_l1_ball → structure_good_function S T := (exists_lipschitz_selection H).choose

theorem bounded_distance_from_origin (y : weighted_l1_space S) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
      |1 / (S.lam i : ℝ)| * dist ((T i).ν (y.val i)) (T i).o ≤ C := by
  obtain ⟨C, hC⟩ := y.bdd
  refine ⟨C, (H.and hC).mono fun i hi => le_trans ?_ hi.2⟩
  gcongr
  simpa [hi.1.measure_zero_is_origin] using hi.1.lipschitz_2 (y.val i) 0

def pointwise_nu_selection (y : weighted_l1_space S) : main_hypothesis_bundle_derivation_property_equivalence S T := ⟨fun i => (T i).ν (y.val i), bounded_distance_from_origin H y⟩

theorem lipschitz_map_on_mk (y : weighted_l1_space S) : lipschitz_selection_map H (ultraproduct_metric_quotient.mk y) = ultraproduct_metric_quotient.mk (pointwise_nu_selection H y) :=
  (exists_lipschitz_selection H).choose_spec.2.2 y (pointwise_nu_selection H y) (.of_forall fun _ => rfl)

theorem lipschitz_map_zero_busemann_bundle_construction_3 : lipschitz_selection_map H 0 = ultraproduct_metric_quotient.mk main_hypothesis_bundle_derivation_property_equivalence.lift_to_extended_index := by
  rw [show (0 : S.weighted_l1_ball) = ultraproduct_metric_quotient.mk (⟨fun _ => 0, 0, by simp⟩ : weighted_l1_space S) from rfl, lipschitz_map_on_mk]
  exact ultraproduct_metric_quotient.mk_eq_of_eventually_eq (H.mono fun i hi => hi.measure_zero_is_origin)

theorem bilinear_form_tendsto (y : weighted_l1_space S) (q : main_hypothesis_bundle_derivation_property_equivalence S T) :
    Tendsto (fun i => (T i).b (y.val i) (q.val i) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 (quotient_bilinear_form (ultraproduct_metric_quotient.mk y) (ultraproduct_metric_quotient.mk q))) := by
  obtain ⟨hy, hq⟩ := And.intro (ultraproduct_metric_quotient.ultraproduct_mk_surjective (ultraproduct_metric_quotient.mk y : S.weighted_l1_ball)).choose_spec
    (ultraproduct_metric_quotient.ultraproduct_mk_surjective (ultraproduct_metric_quotient.mk q : structure_good_function S T)).choose_spec
  unfold quotient_bilinear_form
  generalize (ultraproduct_metric_quotient.ultraproduct_mk_surjective (ultraproduct_metric_quotient.mk y : S.weighted_l1_ball)).choose = y' at hy ⊢
  generalize (ultraproduct_metric_quotient.ultraproduct_mk_surjective (ultraproduct_metric_quotient.mk q : structure_good_function S T)).choose = q' at hq ⊢
  let z : weighted_l1_space S := ⟨fun _ => 0, 0, by simp⟩
  have hP := ((ultraproduct_metric_quotient.lift_distance_convergence y' z).mul (ultraproduct_metric_quotient.lift_distance_convergence q' main_hypothesis_bundle_derivation_property_equivalence.lift_to_extended_index)).eventually_le_const
    (lt_add_one _)
  have hlim := ((ultraproduct_metric_quotient.eq_iff_tendsto_zero.1 hy).mul (ultraproduct_metric_quotient.lift_distance_convergence q' main_hypothesis_bundle_derivation_property_equivalence.lift_to_extended_index)).add
    ((ultraproduct_metric_quotient.lift_distance_convergence y z).mul (ultraproduct_metric_quotient.eq_iff_tendsto_zero.1 hq))
  rw [zero_mul, mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_dist
    (tendsto_to_supremum R.U ((H.and hP).mono fun i hi => le_trans ?_ hi.2))
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) (H.mono fun i hi => ?_) hlim)
  · rw [abs_div, abs_of_nonneg (sq_nonneg (S.lam i : ℝ)), abs_inv_lam_product_identity]
    exact div_le_div_of_nonneg_right (hi.1.bilinear_form_bounded_by_norm_times_distance _ _) (sq_nonneg _)
  · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg (S.lam i : ℝ)), abs_inv_lam_product_identity,
      abs_inv_lam_product_identity, ← add_div]
    exact div_le_div_of_nonneg_right (hi.bilipschitz_bilinear_form _ _ _ _) (sq_nonneg _)

def metric_space_construction : S.embedding_data_witness_weighted_valuation_2 := { B := structure_good_function S T, ν := fun x => lipschitz_selection_map H x.1, eval_right_branch := fun x => quotient_bilinear_form x.1 }

end entropy_decomposition_determinant.measure_minkowski_constructions.busemann_bundle_construction
