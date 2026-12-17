module

public import Proofs.scaled_metric_witness
public import Proofs.orthogonal_pair_projection
import Proofs.step_function_structure
import Proofs.ultrafilter_asymptotic_scaling

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.busemann_bundle_construction
open asymptotic_bounds_and_scaling

structure partial_rref_form (A : adelic_structure) : Type 1 where
  P : Type
  [action_end : MetricSpace P]
  [countable_polynomial : katet_metric_space P]
  [coefficient_with_base : MulAction exists_renaming_subgroup P]
  [fintype_instance : IsIsometricSMul exists_renaming_subgroup P]
  o : P
  h_fixes_2 : ∀ g : exists_renaming_subgroup, g • o = o
  ν : A.M.F → P
  b : A.M.F → P → ℝ
attribute [instance] partial_rref_form.action_end partial_rref_form.countable_polynomial partial_rref_form.coefficient_with_base partial_rref_form.fintype_instance

structure partial_rref_form.entropy_admissibility {A : adelic_structure} (T : partial_rref_form A) : Prop where
  nu_equivariant : ∀ (g : exists_renaming_subgroup) y, T.ν (g • y) = g • T.ν y
  lipschitz_2 : ∀ y y', dist (T.ν y) (T.ν y') ≤ dist y y'
  dist_eq_norm_origin : ∀ y, dist (T.ν y) T.o = normed_smul_metric_space.norm_from_origin y.shift_by_neg_mean
  b_is_additive : ∀ y, katet_metric_space.midpoint_convex_function (T.b y)
  b_at_zero_is_zero_restricted_product_l2_action : ∀ y, T.b y T.o = 0
  b_scalar_linearity : ∀ (t : ℝ≥0) y p, T.b (t • y) p = t * T.b y p
  h_b_invariant : ∀ (g : exists_renaming_subgroup) y p, T.b (g • y) (g • p) = T.b y p
  bilinear_form_difference_bound_restricted_product_l2_action : ∀ y y' p q, (T.b y p - T.b y' p) - (T.b y q - T.b y' q) ≤ dist y y' * dist p q
  inner_product_inequality : ∀ y z, normed_smul_metric_space.inner_product_form y.shift_by_neg_mean z.shift_by_neg_mean ≤ T.b y (T.ν z)
  dist_sq_bound : ∀ y p, dist p (T.ν y) ^ 2 ≤ dist p T.o ^ 2 + normed_smul_metric_space.norm_from_origin y ^ 2 - 2 * T.b y p

namespace partial_rref_form.entropy_admissibility
variable {A : adelic_structure} {T : partial_rref_form A} (h : T.entropy_admissibility)
include h

theorem busemann_nu_zero : T.ν 0 = T.o := dist_eq_zero.1 (by rw [h.dist_eq_norm_origin, step_function_structure_entropy_decomposition_determinant.zero_eq_zero_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_zero_normed_cone_structure_2])

theorem busemann_b_zero_left (p : T.P) : T.b 0 p = 0 := by simpa using h.b_scalar_linearity 0 0 p

theorem busemann_b_difference_bound (y y' : A.M.F) (p q : T.P) :
    |T.b y p - T.b y' q| ≤ dist y y' * dist p T.o + dist y' 0 * dist p q := by
  have h₁ := h.bilinear_form_difference_bound_restricted_product_l2_action y y' p T.o
  have h₂ := h.bilinear_form_difference_bound_restricted_product_l2_action y' y p T.o
  have h₃ := h.bilinear_form_difference_bound_restricted_product_l2_action y' 0 p q
  have h₄ := h.bilinear_form_difference_bound_restricted_product_l2_action y' 0 q p
  simp only [h.b_at_zero_is_zero_restricted_product_l2_action, h.busemann_b_zero_left] at h₁ h₂ h₃ h₄
  rw [dist_comm y'] at h₂
  rw [dist_comm q] at h₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem busemann_b_abs_bound (y : A.M.F) (p : T.P) : |T.b y p| ≤ dist y 0 * dist p T.o := by
  simpa [h.busemann_b_zero_left] using h.busemann_b_difference_bound y 0 p p
end partial_rref_form.entropy_admissibility

variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R) (T : ℕ → partial_rref_form S.A)

abbrev weighted_l1_space := ultrafilter_bounded_data R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)
abbrev main_hypothesis_structure_main_estimates_and_descent_3 := ultrafilter_bounded_data R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)
abbrev structure_good_function := ultraproduct_metric_quotient R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)

variable {S T}
theorem main_hypothesis_structure_main_estimates_and_descent_3.busemann_l1_bounded_action (g : ideal_saturation_main_theorems) (p : main_hypothesis_structure_main_estimates_and_descent_3 S T) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist (g i • p.val i) (T i).o ≤ C :=
  p.bdd.imp fun _ h => h.mono fun i hi => by rwa [← (T i).h_fixes_2 (g i), dist_smul]
def main_hypothesis_structure_main_estimates_and_descent_3.map_scalar_mult (g : ideal_saturation_main_theorems) (p : main_hypothesis_structure_main_estimates_and_descent_3 S T) : main_hypothesis_structure_main_estimates_and_descent_3 S T := ⟨fun i => g i • p.val i, p.busemann_l1_bounded_action g⟩
def main_hypothesis_structure_main_estimates_and_descent_3.pair_def : main_hypothesis_structure_main_estimates_and_descent_3 S T := ⟨fun i => (T i).o, 0, .of_forall fun _ => by rw [dist_self, mul_zero]⟩

theorem busemann_linf_action_exists (g : ideal_saturation_main_theorems) : ∃ F : structure_good_function S T → structure_good_function S T, ∀ p : main_hypothesis_structure_main_estimates_and_descent_3 S T, F (ultraproduct_metric_quotient.mk p) = ultraproduct_metric_quotient.mk (p.map_scalar_mult g) :=
  (ultraproduct_metric_quotient.exists_map_indexed (fun i p => g i • p) 1 (fun i => (isometry_smul _ (g i)).lipschitzWith) (main_hypothesis_structure_main_estimates_and_descent_3.pair_def.busemann_l1_bounded_action g)).imp
    fun _ h p => h.2 p _ fun _ => rfl
def busemann_linf_action (g : ideal_saturation_main_theorems) : structure_good_function S T → structure_good_function S T := (busemann_linf_action_exists g).choose
theorem busemann_linf_action_spec (g : ideal_saturation_main_theorems) (p : main_hypothesis_structure_main_estimates_and_descent_3 S T) : busemann_linf_action g (ultraproduct_metric_quotient.mk p) = ultraproduct_metric_quotient.mk (p.map_scalar_mult g) := (busemann_linf_action_exists g).choose_spec p
theorem busemann_linf_action_identity (p : structure_good_function S T) : busemann_linf_action 1 p = p := by
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective p
  exact (busemann_linf_action_spec 1 p).trans (ultraproduct_metric_quotient.eventually_eq_implies_mk_eq (.of_forall fun i => one_smul _ (p.val i)))
theorem mul_smul_action (g h : ideal_saturation_main_theorems) (p : structure_good_function S T) : busemann_linf_action (g * h) p = busemann_linf_action g (busemann_linf_action h p) := by
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective p
  rw [busemann_linf_action_spec, busemann_linf_action_spec, busemann_linf_action_spec]
  exact ultraproduct_metric_quotient.eventually_eq_implies_mk_eq (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem action_is_isometry_busemann_bundle_construction (g : ideal_saturation_main_theorems) : Isometry (busemann_linf_action g : structure_good_function S T → structure_good_function S T) := Isometry.of_dist_eq fun p q => by
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective p
  obtain ⟨q, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective q
  rw [busemann_linf_action_spec, busemann_linf_action_spec, ultraproduct_metric_quotient.dist_formula_2d, ultraproduct_metric_quotient.dist_formula_2d]
  simp only [main_hypothesis_structure_main_estimates_and_descent_3.map_scalar_mult, dist_smul]
instance : MulAction ideal_saturation_main_theorems (structure_good_function S T) where
  smul := busemann_linf_action
  one_smul := busemann_linf_action_identity
  mul_smul := mul_smul_action
instance : IsIsometricSMul ideal_saturation_main_theorems (structure_good_function S T) := ⟨action_is_isometry_busemann_bundle_construction⟩
theorem smul_mk_commutes (g : ideal_saturation_main_theorems) (p : main_hypothesis_structure_main_estimates_and_descent_3 S T) : g • ultraproduct_metric_quotient.mk p = ultraproduct_metric_quotient.mk (p.map_scalar_mult g) := busemann_linf_action_spec g p

def distance_function (x : S.weighted_l1_ball) (p : structure_good_function S T) : ℝ := ultrafilter_limit_ennreal R.U fun i =>
  (T i).b ((ultraproduct_metric_quotient.ultraproduct_mk_surjective x).choose.val i) ((ultraproduct_metric_quotient.ultraproduct_mk_surjective p).choose.val i) / (S.lam i : ℝ) ^ 2

private theorem bound_div_by_lambda_sq {a b c : ℝ} (i : ℕ) (h : a ≤ b * c) :
    a / (S.lam i : ℝ) ^ 2 ≤ |1 / (S.lam i : ℝ)| * b * (|1 / (S.lam i : ℝ)| * c) := by
  rw [inv_lam_mul_eq_div_lam, inv_lam_mul_eq_div_lam, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).entropy_admissibility)
include H

theorem exists_lipschitz_map : ∃ F : S.weighted_l1_ball → structure_good_function S T, LipschitzWith 1 F ∧
    (∀ y : weighted_l1_space S, ∃ p : main_hypothesis_structure_main_estimates_and_descent_3 S T, ∀ i, p.val i = (T i).ν (y.val i)) ∧
    ∀ (y : weighted_l1_space S) (p : main_hypothesis_structure_main_estimates_and_descent_3 S T), (∀ᶠ i in (R.U : Filter ℕ), p.val i = (T i).ν (y.val i)) →
      F (ultraproduct_metric_quotient.mk y) = ultraproduct_metric_quotient.mk p :=
  ultraproduct_metric_quotient.lipschitz_map_on_ultraproduct (fun i => (T i).ν) 1
    (H.mono fun i hi a b => by
      rw [NNReal.coe_one, one_mul]
      exact mul_le_mul_of_nonneg_left (hi.lipschitz_2 a b) (abs_nonneg _))
    ⟨0, H.mono fun i hi => by rw [hi.busemann_nu_zero, dist_self, mul_zero]⟩
def lipschitz_map_choice : S.weighted_l1_ball → structure_good_function S T := (exists_lipschitz_map H).choose
theorem bounded_nu_offset (y : weighted_l1_space S) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist ((T i).ν (y.val i)) (T i).o ≤ C := by
  obtain ⟨p, hp⟩ := (exists_lipschitz_map H).choose_spec.2.1 y
  simpa only [hp] using p.bdd
def nu_point_construction (y : weighted_l1_space S) : main_hypothesis_structure_main_estimates_and_descent_3 S T := ⟨fun i => (T i).ν (y.val i), bounded_nu_offset H y⟩
theorem lipschitz_map_evaluates_nu (y : weighted_l1_space S) : lipschitz_map_choice H (ultraproduct_metric_quotient.mk y) = ultraproduct_metric_quotient.mk (nu_point_construction H y) :=
  (exists_lipschitz_map H).choose_spec.2.2 y _ (.of_forall fun _ => rfl)
theorem lipschitz_map_zero_busemann_bundle_construction_2 : lipschitz_map_choice H 0 = ultraproduct_metric_quotient.mk main_hypothesis_structure_main_estimates_and_descent_3.pair_def :=
  (exists_lipschitz_map H).choose_spec.2.2 _ _ (H.mono fun _ hi => hi.busemann_nu_zero.symm)

theorem tendsto_distance_function (y : weighted_l1_space S) (q : main_hypothesis_structure_main_estimates_and_descent_3 S T) : Tendsto (fun i => (T i).b (y.val i) (q.val i) / (S.lam i : ℝ) ^ 2)
    (R.U : Filter ℕ) (𝓝 (distance_function (ultraproduct_metric_quotient.mk y) (ultraproduct_metric_quotient.mk q))) := by
  set y' := (ultraproduct_metric_quotient.ultraproduct_mk_surjective (ultraproduct_metric_quotient.mk y)).choose
  set q' := (ultraproduct_metric_quotient.ultraproduct_mk_surjective (ultraproduct_metric_quotient.mk q)).choose
  have eval_mv_poly_map : ultraproduct_metric_quotient.mk y' = ultraproduct_metric_quotient.mk y := (ultraproduct_metric_quotient.ultraproduct_mk_surjective (ultraproduct_metric_quotient.mk y)).choose_spec
  have eq : ultraproduct_metric_quotient.mk q' = ultraproduct_metric_quotient.mk q := (ultraproduct_metric_quotient.ultraproduct_mk_surjective (ultraproduct_metric_quotient.mk q)).choose_spec
  obtain ⟨C, hC⟩ := y'.bdd
  obtain ⟨D, hD⟩ := q'.bdd
  have lim : Tendsto (fun i => (T i).b (y'.val i) (q'.val i) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 (distance_function (ultraproduct_metric_quotient.mk y) (ultraproduct_metric_quotient.mk q))) := by
    refine ultrafilter_limit_tendsto_ultrafilter_limit_completeness R.U (C := C * D) ?_
    filter_upwards [H, hC, hD] with i hi h₁ h₂
    rw [abs_div, abs_sq]
    exact (bound_div_by_lambda_sq i (hi.busemann_b_abs_bound _ _)).trans
      (mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁))
  have small := ((ultraproduct_metric_quotient.eq_iff_tendsto_zero.1 eval_mv_poly_map).mul (ultraproduct_metric_quotient.distance_tendsto q' main_hypothesis_structure_main_estimates_and_descent_3.pair_def)).add
    ((ultraproduct_metric_quotient.tendsto_evaluation_at_limit y).mul (ultraproduct_metric_quotient.eq_iff_tendsto_zero.1 eq))
  rw [zero_mul, mul_zero, add_zero] at small
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) (H.mono fun i hi => ?_) small)
  rw [Real.dist_eq, ← sub_div, abs_div, abs_sq]
  refine (div_le_div_of_nonneg_right (hi.busemann_b_difference_bound _ _ _ _) (sq_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add (bound_div_by_lambda_sq i le_rfl) (bound_div_by_lambda_sq i le_rfl)

def metric_space_construction : S.embedding_data_witness_weighted_valuation_2 := { B := structure_good_function S T, ν := fun x => lipschitz_map_choice H x.1, eval_right_branch := fun x => distance_function x.1 }

end entropy_decomposition_determinant.measure_minkowski_constructions.busemann_bundle_construction
