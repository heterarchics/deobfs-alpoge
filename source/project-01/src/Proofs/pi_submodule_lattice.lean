module

public import Proofs.step_function_matrix_poly
import Proofs.path_step_valuation
import Proofs.telescoping_integral_bounds
import Proofs.submodule_rank_invariance
import Proofs.integer_valued_step_function

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
theorem step_function_props.bounded_monotone_is_lipschitz {L : Type*} [valued_complete_lattice L] {f : ℝ → L} (anti : Antitone f)
    (left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, f s = f a) (low : ∃ a, f a = ⊤) (high : ∃ a, f a = ⊥) :
    step_function_props f := by
  obtain ⟨a, ha⟩ := low
  obtain ⟨b, hb⟩ := high
  have int := step_function_structure_entropy_decomposition_determinant.integrability_of_antitone_step anti (R := max (-a) b)
    (fun c hc => top_unique (ha.ge.trans (anti (by linarith [le_max_left (-a) b]))))
    (fun c hc => bot_unique ((anti ((le_max_right _ _).trans hc.le)).trans hb.le))
  refine ⟨anti, fun c => le_antisymm (le_iInf₂ fun d hd => anti (le_of_lt hd)) ?_,
    top_unique (le_iSup_of_le a ha.ge), bot_unique (iInf_le_of_le b hb.le), int.1, int.2⟩
  obtain ⟨ε, hε, const⟩ := left c
  exact iInf₂_le_of_le (c - ε / 2) (sub_lt_self c (half_pos hε)) (const _ ⟨by linarith, by linarith⟩).le

namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section
variable {J : Type} [Fintype J]
theorem pi_sub_mem_iff (A : J → M.Sub Unit) (x : J → M.W) : x ∈ (singletons_iInf A).1 ↔ ∀ j, (fun _ => x j) ∈ (A j).1 :=
  finite_strict_complete_distance.mem_iinf_iff_forall.trans (forall_congr' fun j => matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_of_linearMap_mem (f := fun _ : Unit => j))
theorem rank_iSup_family (A : J → M.Sub Unit) : finite_strict_complete_distance.r_log_bound (singletons_iInf A) = ∑ j, finite_strict_complete_distance.r_log_bound (A j) := by
  have e : singletons_iInf A = (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod A).reindex_T (if_then_pick K (Equiv.uniqueProd J Unit)) := matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => by
    rw [pi_sub_mem_iff, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup]
    rfl
  rw [e, finite_strict_complete_distance.rank_invariant_under_permutation_matrix, finite_strict_complete_distance.entropy_pi_eq_sum]
theorem pi_submodule_inf_eq_inf (A B : J → M.Sub Unit) : singletons_iInf A ⊓ singletons_iInf B = singletons_iInf fun j => A j ⊓ B j := matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x =>
  ((and_congr (pi_sub_mem_iff A x) (pi_sub_mem_iff B x)).trans forall_and.symm).trans (pi_sub_mem_iff (fun j => A j ⊓ B j) x).symm
theorem pi_submodule_mono {A B : J → M.Sub Unit} (h : ∀ j, A j ≤ B j) : singletons_iInf A ≤ singletons_iInf B :=
  fun x hx => (pi_sub_mem_iff B x).2 fun j => h j ((pi_sub_mem_iff A x).1 hx j)
theorem pi_submodule_top_eq_top : singletons_iInf (fun _ : J => (⊤ : M.Sub Unit)) = ⊤ :=
  top_unique fun x _ => (pi_sub_mem_iff _ x).2 fun _ => trivial
theorem map_bot_family_eq_bot : singletons_iInf (fun _ : J => (⊥ : M.Sub Unit)) = ⊥ :=
  bot_unique fun x hx => funext fun j => congrFun ((pi_sub_mem_iff _ x).1 hx j) ()
theorem pi_submodule_exists (x : J → M.F) : step_function_props fun a => singletons_iInf fun j => (x j).step a :=
  step_function_structure_entropy_decomposition_determinant.submodular_composition_integrable (f := singletons_iInf) (fun _ _ => pi_submodule_mono) pi_submodule_top_eq_top map_bot_family_eq_bot
    (fun U V _ => by simp only [finite_strict_complete_distance.val_unfold, rank_iSup_family, Finset.sum_sub_distrib, le_refl]) x
def pi_submodule (x : J → M.F) : step_function_structure_entropy_decomposition_determinant (M.Sub J) := (pi_submodule_exists x).to_module_map
private theorem pi_submodule_step (x : J → M.F) (a : ℝ) : (pi_submodule x).step a = singletons_iInf fun j => (x j).step a := rfl
private theorem pi_submodule_inner_eq_sum (x y : J → M.F) : step_function_structure_entropy_decomposition_determinant.joint_step_measure (pi_submodule x) (pi_submodule y) = ∑ j, step_function_structure_entropy_decomposition_determinant.joint_step_measure (x j) (y j) :=
  step_function_structure_entropy_decomposition_determinant.pair_measure_unique _ _ fun a b => by
    rw [pi_submodule_step, pi_submodule_step, pi_submodule_inf_eq_inf, finite_strict_complete_distance.val_unfold, rank_iSup_family, Measure.real, Measure.finsetSum_apply,
      ENNReal.toReal_sum fun j _ => measure_ne_top _ _]
    exact Finset.sum_congr rfl fun j _ => step_function_structure_entropy_decomposition_determinant.pair_measure_quadrant_formula (x j) (y j) a b
private theorem norm_sum_eq_sum_norm (x : J → M.F) : (pi_submodule x).step_mean = ∑ j, (x j).step_mean := by
  simp only [fun j => step_function_structure_entropy_decomposition_determinant.x_mean_via_measure (x j) (x j), step_function_structure_entropy_decomposition_determinant.x_mean_via_measure (pi_submodule x) (pi_submodule x), pi_submodule_inner_eq_sum]
  exact integral_finsetSum_measure fun j _ => step_function_structure_entropy_decomposition_determinant.pair_fst_integrable _ _
theorem pi_submodule_dist_eq_sum (x y : J → M.F) : inner_product_def (pi_submodule x) (pi_submodule y) = ∑ j, inner_product_def (x j) (y j) := by
  simp only [step_function_structure_entropy_decomposition_determinant.up_n_eq_low_iff, pi_submodule_inner_eq_sum]
  exact integral_finsetSum_measure fun j _ => step_function_structure_entropy_decomposition_determinant.product_coord_integrable _ _
theorem pi_submodule_add (x y : J → M.F) : pi_submodule x ⊞₂ pi_submodule y = pi_submodule fun j => x j ⊞₂ y j := by
  refine step_function_structure_entropy_decomposition_determinant.binary_op_characterization (fun a b => ?_) ?_
  · rw [pi_submodule_step, pi_submodule_step, pi_submodule_inf_eq_inf]
    exact pi_submodule_mono fun j => step_function_structure_entropy_decomposition_determinant.step_infimum_bounded_by_sum_step _ _ a b
  · simp only [norm_sum_eq_sum_norm, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, Finset.sum_add_distrib, le_refl]
theorem pi_submodule_smul (c : ℝ≥0) (x : J → M.F) : c • pi_submodule x = pi_submodule fun j => c • x j := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  simp only [pi_submodule_step, step_function_structure_entropy_decomposition_determinant.admissible_smul_unfold, step_function_structure_entropy_decomposition_determinant.scale_step_eq_div, step_function_structure_entropy_decomposition_determinant.const_step_eq_ite]
  split_ifs
  exacts [pi_submodule_top_eq_top.symm, map_bot_family_eq_bot.symm, rfl]
end

private theorem is_step_function_matrix_step_filtration_foundations.computable_list_range_computable_function_closure_5 {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) : z.bounded_support_step R := integer_valued_step_convolution.step_is_integer_valued.exists_bounded h.1 h.2.1 h.2.2
private theorem real_rank_le_implies_nat_rank {z : M.F} {R : ℕ} (h : integer_valued_step_convolution.step_is_integer_valued z) {r : ℝ} (hr : z.bounded_support_step r) (le : r ≤ R) :
    is_step_function_matrix_step_filtration_foundations z R := ⟨h, hr.low _ (neg_le_neg le), hr.high _ (by linarith)⟩
private theorem truncated_step_explicit (R : ℕ) (z : M.F) (a : ℝ) : (step_function_truncate R z).step a = (z.is_unit_dilation R).step (⌈a⌉ : ℤ) := by
  simp only [step_function_truncate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, sub_zero, div_one, one_mul, zero_add]
theorem exists_bounded_of_nat (R : ℕ) (z : M.F) : is_step_function_matrix_step_filtration_foundations (step_function_truncate R z) R := by
  have range := step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support z R
  refine ⟨fun a => by rw [truncated_step_explicit, truncated_step_explicit, Int.ceil_intCast], ?_, ?_⟩ <;> rw [truncated_step_explicit]
  · exact range.low _ (by simp [Int.ceil_neg])
  · exact range.high _ (by simp)
theorem is_step_function_matrix_step_filtration_foundations.step_function_truncate {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) : step_function_truncate R z = z :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by rw [truncated_step_explicit, step_function_structure_entropy_decomposition_determinant.bounded_support_step.scale_by_idempotent (R := R) h.computable_list_range_computable_function_closure_5, ← h.1 a])
theorem is_step_function_matrix_step_filtration_foundations.mono {z : M.F} {R R' : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) (hR : R ≤ R') : is_step_function_matrix_step_filtration_foundations z R' :=
  real_rank_le_implies_nat_rank h.1 h.computable_list_range_computable_function_closure_5 (Nat.cast_le.2 hR)
theorem is_step_function_matrix_step_filtration_foundations.zero_2 : is_step_function_matrix_step_filtration_foundations (0 : M.F) 0 :=
  ⟨integer_valued_step_convolution.step_is_integer_valued.zero_2, step_function_structure_entropy_decomposition_determinant.const_step_eq_top_le (by simp), step_function_structure_entropy_decomposition_determinant.const_step_eq_bot_gt (by simp)⟩
theorem is_step_function_matrix_step_filtration_foundations.box {z z' : M.F} {R R' : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) (h' : is_step_function_matrix_step_filtration_foundations z' R') : is_step_function_matrix_step_filtration_foundations (z ⊞₂ z') (R + R') :=
  real_rank_le_implies_nat_rank (integer_valued_step_convolution.step_is_integer_valued.box h.1 h'.1) (integer_valued_step_convolution.add_support_bound h.computable_list_range_computable_function_closure_5 h'.computable_list_range_computable_function_closure_5) (Nat.cast_add R R').ge
theorem is_step_function_matrix_step_filtration_foundations.add_step {z z' : M.F} {R R' : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) (h' : is_step_function_matrix_step_filtration_foundations z' R') (c : ℤ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (c - a : ℤ) := by
  rw [integer_valued_step_convolution.step_is_integer_valued.add_step h.1 h'.1, Int.ceil_intCast]
theorem is_step_function_matrix_step_filtration_foundations.smul {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) (n : ℕ) : is_step_function_matrix_step_filtration_foundations ((n : ℝ≥0) • z) (n * R) :=
  real_rank_le_implies_nat_rank (integer_valued_step_convolution.step_is_integer_valued.smul h.1 n) (h.computable_list_range_computable_function_closure_5.smul n) (by simp)
theorem is_step_function_matrix_step_filtration_foundations.is_unit_translation {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) (q : ℤ) : is_step_function_matrix_step_filtration_foundations (z.is_unit_translation q) (R + q.natAbs) := by
  have abs : ((q.natAbs : ℕ) : ℝ) = |(q : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  refine ⟨integer_valued_step_convolution.step_is_integer_valued.is_unit_translation h.1 q, h.computable_list_range_computable_function_closure_5.low _ ?_, h.computable_list_range_computable_function_closure_5.high _ ?_⟩ <;> rw [Nat.cast_add, abs]
  · linarith [neg_abs_le (q : ℝ)]
  · linarith [le_abs_self (q : ℝ)]
theorem is_step_function_matrix_step_filtration_foundations.F_image_has_zero_mean {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) :
    z.step_mean + R * M.top_val = ∑ i ∈ Finset.range (2 * R), finite_strict_complete_distance.r_log_bound (z.step (R - i)) :=
  integer_valued_step_convolution.step_is_integer_valued.F_image_has_zero_mean h.1 h.computable_list_range_computable_function_closure_5
theorem is_step_function_matrix_step_filtration_foundations.rep_norm_squared {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) :
    hermitian_norm z ^ 2 = R ^ 2 * M.top_val + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * finite_strict_complete_distance.r_log_bound (z.step (R - i)) :=
  integer_valued_step_convolution.step_is_integer_valued.rep_norm_squared h.1 h.computable_list_range_computable_function_closure_5
theorem is_step_function_matrix_step_filtration_foundations.meet_sum_expansion {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) (S : M.Sub Unit) :
    inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) z + R * finite_strict_complete_distance.r_log_bound S = ∑ i ∈ Finset.range (2 * R), finite_strict_complete_distance.r_log_bound (M := M) (S ⊓ z.step (R - i)) :=
  integer_valued_step_convolution.step_is_integer_valued.meet_sum_expansion h.1 h.computable_list_range_computable_function_closure_5 S

end matrix_step_filtration_foundations
end entropy_decomposition_determinant
