module

public import Proofs.lattice_eval_norm_properties
import Proofs.antitone_step_integral_bound
import Proofs.step_integral_semicontinuity
import Proofs.convex_projection_geometry
import Proofs.katet_metric_midpoint

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]
open normed_smul_metric_space
def quadratic_form_optimality_structure (deg : L → EReal) (h : step_function_structure_entropy_decomposition_determinant L) : Prop :=
  (∀ S, deg S ≤ (inner_product_def (is_unit_of_is_unit_submodule S) h : ℝ)) ∧ ∀ a, deg (h.step a) = (inner_product_def (is_unit_of_is_unit_submodule (h.step a)) h : ℝ)
structure degree_structure (deg : L → EReal) : Prop where
  bot : deg ⊥ = 0
  top : deg ⊤ ≠ ⊥
  ne_top : ∀ a, deg a ≠ ⊤
  sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)
  projection_image_open_perturbation : @UpperSemicontinuous L _ (valued_lattice.metric_space_instance_modular_lattice_metric_2 (L := L)).toUniformSpace.toTopologicalSpace _ deg
private theorem degree_structure.degree_sublattice_existence {deg : L → EReal} (hd : degree_structure deg) : ∃ P : Sublattice L, (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧
    ∀ a ∈ P, ∀ b ∈ P, (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have fin : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := fun a b ha hb =>
    EReal.add_ne_bot_iff.1 (ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (hd.sup a b))
  refine ⟨⟨{S | deg S ≠ ⊥}, fun a ha b hb => (fin a b ha hb).1, fun a ha b hb => (fin a b ha hb).2⟩,
    fun _ => .rfl, fun a ha b hb => ?_⟩
  have := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).1, ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).2] at this
  exact_mod_cast this
private theorem degree_structure.le_of_tendsto_const {deg : L → EReal} (hd : degree_structure deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, valued_lattice.discr_abs_ge_one S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) : (c : EReal) ≤ deg T := by
  let _ := valued_lattice.metric_space_instance_modular_lattice_metric_2 (L := L)
  by_contra! lt
  obtain ⟨c', h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.1 lt
  obtain ⟨δ, hδ, of_target⟩ := Metric.eventually_nhds_iff.1 (hd.projection_image_open_perturbation T c' h₁)
  obtain ⟨S, h₃, h₄⟩ := h (min δ (c - c')) (lt_min hδ (sub_pos.2 (EReal.coe_lt_coe_iff.1 h₂)))
  have := EReal.coe_lt_coe_iff.1 (h₄.trans (of_target (h₃.trans_le (min_le_left _ _))))
  linarith [min_le_right δ (c - c')]
theorem degree_structure.degree_step_existence_main {deg : L → EReal} (hd : degree_structure deg) (B : ℝ) (hB : ∀ x : step_function_structure_entropy_decomposition_determinant L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → degree_integral_orthogonal_pair_lattice_steps (fun S => (deg S).toReal) x ≤ B * hermitian_norm x) :
    ∃ h : step_function_structure_entropy_decomposition_determinant L, quadratic_form_optimality_structure deg h ∧ hermitian_norm h ≤ |B| := by
  obtain ⟨P, mem, sup⟩ := hd.degree_sublattice_existence
  have coe : ∀ S ∈ P, ((deg S).toReal : EReal) = deg S := fun S hS => EReal.coe_toReal (hd.ne_top S) ((mem S).1 hS)
  have hB' : ∀ x : step_function_structure_entropy_decomposition_determinant L, (Set.range x.step).Finite → (∀ a, x.step a ∈ P) →
      degree_integral_orthogonal_pair_lattice_steps (fun S => (deg S).toReal) x ≤ B * hermitian_norm x := fun x hx hx' => hB x hx fun a => (mem _).1 (hx' a)
  have bot : ⊥ ∈ P := (mem _).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (mem _).2 hd.top
  have h0 : (deg ⊥).toReal = 0 := by simp [hd.bot]
  have real : step_integral_minimizer.good_sublattice_structure P fun S => (deg S).toReal := by
    refine ⟨bot, top, h0, sup, fun T c of_target => ?_, |B| * √(top_val L), fun S hS => ?_⟩
    · have le : (c : EReal) ≤ deg T := hd.le_of_tendsto_const fun ε hε =>
        let ⟨S, hS, h₁, h₂⟩ := of_target ε hε
        ⟨S, h₁, (EReal.coe_lt_coe_iff.2 h₂).trans_eq (coe S hS)⟩
      have hT : T ∈ P := (mem T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) le)
      exact ⟨hT, EReal.coe_le_coe_iff.1 (le.trans_eq (coe T hT).symm)⟩
    · exact (step_integral_minimizer.d_le_B_sqrt_val h0 bot top hB' hS).trans (mul_le_mul (le_abs_self B)
        (Real.sqrt_le_sqrt (val_le_top S)) (Real.sqrt_nonneg _) (abs_nonneg B))
  obtain ⟨h, le, eq, norm⟩ := real.exists_g_matching_F_H hB'
  refine ⟨h, ⟨fun S => ?_, fun a => by rw [← (eq a).2, coe _ (eq a).1]⟩, norm⟩
  rcases eq_or_ne (deg S) ⊥ with e | e
  · rw [e]; exact bot_le
  · exact (coe S ((mem S).2 e)).ge.trans (EReal.coe_le_coe_iff.2 (le S ((mem S).2 e)))
private theorem finset_real_sum_coe_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]
theorem degree_step_existence_main (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (projection_image_open_perturbation : @UpperSemicontinuous L _ (valued_lattice.metric_space_instance_modular_lattice_metric_2 (L := L)).toUniformSpace.toTopologicalSpace _ deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L), Antitone S →
      (∀ z, inner_product_def z x = ∑ i, w i * inner_product_def z (is_unit_of_is_unit_submodule (S i)) - c * z.step_mean) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * hermitian_norm x : ℝ)) :
    ∃ h : step_function_structure_entropy_decomposition_determinant L, quadratic_form_optimality_structure deg h := by
  refine (degree_structure.degree_step_existence_main ⟨h0, h1, hT, sup, projection_image_open_perturbation⟩ B fun x fin hx => ?_).imp fun _ => And.left
  obtain ⟨n, β, hβ, top, chain⟩ := step_range_finite_decomposition fin
  let w : Fin (n + 1) → ℝ≥0 := Fin.cons (β 0).toNNReal fun i => (β i.succ - β i.castSucc).toNNReal
  have sum : ∀ f : L → ℝ, f ⊥ = 0 →
      degree_integral_orthogonal_pair_lattice_steps f x = ∑ i, w i * f (x.step (β i)) - (-β 0).toNNReal * f ⊤ := fun f hf => by
    rw [step_integral_minimizer.integral_step_function_partition_formula hβ top chain fin hf, Fin.sum_univ_succ, top]
    simp only [w, Fin.cons_zero, Fin.cons_succ, Real.coe_toNNReal',
      fun i : Fin n => max_eq_left (sub_nonneg.2 (hβ i.castSucc_lt_succ).le)]
    linear_combination -f ⊤ * max_zero_sub_max_neg_zero_eq_self (β 0)
  have key := hB (n + 1) (fun i => x.step (β i)) w (-β 0).toNNReal x (x.anti.comp_monotone hβ.monotone) fun z => by
    rw [dist_symm_normed_cone_structure, eval_as_supremum, sum _ (step_integral_minimizer.eval_bot_is_zero z), inner_top_eq]
    simp only [dist_symm_normed_cone_structure z]
  rw [sum _ (by simp [h0]), ← EReal.coe_le_coe_iff]
  refine le_of_eq_of_le ?_ key
  rw [EReal.coe_sub, ← finset_real_sum_coe_ereal, EReal.coe_mul, EReal.coe_toReal (hT _) h1]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, EReal.coe_toReal (hT _) (hx _)])
def codimension_irreducible_component_dimension_3 (deg : L → EReal) (h x : step_function_structure_entropy_decomposition_determinant L) : ℝ≥0∞ :=
  ∫⁻ a, (((inner_product_def (is_unit_of_is_unit_submodule (x.step a)) h : ℝ) : EReal) - deg (x.step a)).toENNReal
variable {deg truncation_totalDegree_bound : L → EReal} {h h' : step_function_structure_entropy_decomposition_determinant L}
theorem quadratic_form_optimality_structure.F_image_has_zero_mean (H : quadratic_form_optimality_structure deg h)
    (projection_image_open_perturbation : @UpperSemicontinuous L _ (valued_lattice.metric_space_instance_modular_lattice_metric_2 (L := L)).toUniformSpace.toTopologicalSpace _ deg) :
    deg ⊤ = (h.step_mean : ℝ) := by
  let _ := valued_lattice.metric_space_instance_modular_lattice_metric_2 (L := L)
  refine le_antisymm (inner_top_eq h ▸ H.1 ⊤) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  have d1 : Tendsto (fun n : ℕ => valued_lattice.discr_abs_ge_one (h.step (-n)) ⊤) atTop (𝓝 0) := by
    simpa only [valued_lattice.dist_eq_rank_sub le_top, top_val, sub_self] using (val_step_neg_tendsto_top h).const_sub (top_val L)
  have lim : Tendsto (fun n : ℕ => inner_product_def (is_unit_of_is_unit_submodule (h.step (-n))) h) atTop (𝓝 h.step_mean) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => inner_top_eq h ▸ eval_lipschitz_bound_orthogonal_pair_lattice_steps_2 (h.step (-n)) ⊤ h) ?_)
    simpa using d1.sqrt.const_mul (hermitian_norm h)
  refine le_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp lim) ?_
  filter_upwards [(tendsto_iff_dist_tendsto_zero.2 d1).eventually (projection_image_open_perturbation ⊤ c hc)] with n hn
  exact (H.2 _).ge.trans hn.le
private theorem ereal_sub_to_ennreal_le_iff {e : ℝ} {g : EReal} {r : ℝ} (hr : 0 ≤ r) :
    ((e : EReal) - g).toENNReal ≤ ENNReal.ofReal r ↔ ((e - r : ℝ) : EReal) ≤ g := by
  induction g with
  | bot => simp [-EReal.coe_sub]
  | top => simp
  | coe g => rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ENNReal.ofReal_le_ofReal_iff hr, EReal.coe_le_coe_iff,
      sub_le_comm]
private theorem quadratic_form_optimality_structure.degree_integral_integrable (hd : degree_structure deg) (H : quadratic_form_optimality_structure deg h) :
    step_integral_minimizer.lower_semicontinuous_envelope fun S => (((inner_product_def (is_unit_of_is_unit_submodule S) h : ℝ) : EReal) - deg S).toENNReal := by
  refine ⟨by simp [step_integral_minimizer.eval_bot_is_zero, hd.bot], by simp [H.F_image_has_zero_mean hd.projection_image_open_perturbation, inner_top_eq], ?_⟩
  let _ := valued_lattice.metric_space_instance_modular_lattice_metric_2 (L := L)
  have cont : Continuous fun S : L => inner_product_def (is_unit_of_is_unit_submodule S) h := continuous_iff_continuousAt.2 fun T => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun S => eval_lipschitz_bound_orthogonal_pair_lattice_steps_2 S T h) ?_)
    have lim : Tendsto (fun S => valued_lattice.discr_abs_ge_one S T) (𝓝 T) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
    simpa using lim.sqrt.const_mul (hermitian_norm h)
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => ?_
  induction c with
  | top => simp
  | coe r =>
    convert (upperSemicontinuous_iff_IsClosed_hypograph.1 hd.projection_image_open_perturbation).preimage
      (continuous_id.prodMk (continuous_coe_real_ereal.comp (cont.sub (continuous_const (y := (r : ℝ)))))) using 1
    ext S
    simpa using ereal_sub_to_ennreal_le_iff r.coe_nonneg
theorem quadratic_form_optimality_structure.degree_integral_lower_semicontinuous (hd : degree_structure deg) (H : quadratic_form_optimality_structure deg h) : LowerSemicontinuous (codimension_irreducible_component_dimension_3 deg h) :=
  (H.degree_integral_integrable hd).step_integral_lower_semicontinuous
theorem quadratic_form_optimality_structure.degree_integral_approximation (hd : degree_structure deg) (H : quadratic_form_optimality_structure deg h) (x : step_function_structure_entropy_decomposition_determinant L) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : step_function_structure_entropy_decomposition_determinant L, (Set.range y.step).Finite ∧ (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < ε ∧ codimension_irreducible_component_dimension_3 deg h y ≤ codimension_irreducible_component_dimension_3 deg h x := (H.degree_integral_integrable hd).approx_by_finite_steps x hε
end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
