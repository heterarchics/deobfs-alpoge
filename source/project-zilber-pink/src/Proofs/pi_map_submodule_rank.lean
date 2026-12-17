module
public import Proofs.step_function_matrix_poly
import Proofs.step_function_integral_3
import Proofs.riemann_sum_norm_bounds
import Proofs.submodule_rank_reindex
import Proofs.step_convolution_sup

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
theorem step_function_props.monotone_bounded_in_class {L : Type*} [valued_complete_lattice L] {f : ℝ → L} (anti : Antitone f)
    (left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, f s = f a) (low : ∃ a, f a = ⊤) (high : ∃ a, f a = ⊥) :
    step_function_props f := by
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := And.intro low high
  have hlo : ∀ a ≤ -(|a₀| + |b₀|), f a = ⊤ := fun a ha =>
    top_le_iff.1 (ha₀ ▸ anti (by linarith [neg_abs_le a₀, abs_nonneg b₀]))
  have hhi : ∀ a > |a₀| + |b₀|, f a = ⊥ := fun a ha =>
    le_bot_iff.1 (hb₀ ▸ anti (by linarith [le_abs_self b₀, abs_nonneg a₀]))
  have int_interval_list := step_function_structure_entropy_decomposition_determinant.integrability_of_step_weighted anti hlo hhi
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti hb.le) ?_,
    top_le_iff.1 (le_iSup_of_le _ (hlo _ le_rfl).ge),
    le_bot_iff.1 (iInf_le_of_le _ (hhi _ (lt_add_one _)).le), int_interval_list.1, int_interval_list.2⟩
  obtain ⟨ε, hε, hs⟩ := left a
  exact iInf₂_le_of_le (a - ε / 2) (by simpa)
    (hs _ ⟨by linarith, by linarith⟩).le

namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section
variable {J : Type} [Fintype J]
theorem pi_mem_iff_forall (A : J → M.Sub Unit) (x : J → M.W) : x ∈ (singletons_iInf A).1 ↔ ∀ j, (fun _ => x j) ∈ (A j).1 := by
  unfold singletons_iInf
  rw [finite_strict_complete_distance.mem_iInf_submodule_iff_matroid_filtration_valuation]
  refine forall_congr' fun j => Iff.of_eq ?_
  change (multiplicative_action_instance M.W _ x ∈ (A j).1) = _
  congr 1
  funext u
  exact (mulVec_apply_x _ x u).trans (by classical simp)
theorem card_pi_unit_eq_sum (A : J → M.Sub Unit) : finite_strict_complete_distance.theta_log_map (singletons_iInf A) = ∑ j, finite_strict_complete_distance.theta_log_map (A j) := by
  have e : singletons_iInf A = (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A).preimage_2 (ite_choice K (Equiv.punitProd J)) := matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by
    rw [pi_mem_iff_forall, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup]
    rfl
  rw [e, finite_strict_complete_distance.rank_eq_of_equiv_reindex, finite_strict_complete_distance.rank_of_pi_sub_eq_sum_rank]
theorem pi_map_inf (A B : J → M.Sub Unit) : singletons_iInf A ⊓ singletons_iInf B = singletons_iInf fun j => A j ⊓ B j :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, Submodule.mem_inf, pi_mem_iff_forall, forall_and]
theorem pi_map_mono {A B : J → M.Sub Unit} (h : ∀ j, A j ≤ B j) : singletons_iInf A ≤ singletons_iInf B :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun x hx => (pi_mem_iff_forall B x).2 fun j => h j ((pi_mem_iff_forall A x).1 hx j)
theorem pi_map_top : singletons_iInf (fun _ : J => (⊤ : M.Sub Unit)) = ⊤ :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by simp [pi_mem_iff_forall]
theorem pi_bot_x : singletons_iInf (fun _ : J => (⊥ : M.Sub Unit)) = ⊥ :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by simp [pi_mem_iff_forall, funext_iff]
theorem pi_map_step_mem (x : J → M.F) : step_function_props fun a => singletons_iInf fun j => (x j).step a :=
  step_function_structure_entropy_decomposition_determinant.monotone_map_preserves_continuity (f := singletons_iInf) (fun _ _ h => pi_map_mono h) pi_map_top pi_bot_x
    (fun U V _ => by simp [finite_strict_complete_distance.val_unfold, card_pi_unit_eq_sum]) x
def pi_submodule (x : J → M.F) : step_function_structure_entropy_decomposition_determinant (M.Sub J) := (pi_map_step_mem x).to_module_map
private theorem pi_map_step_eq (x : J → M.F) (a : ℝ) :
    (pi_submodule x).step a = singletons_iInf fun j => (x j).step a := rfl
private theorem pi_map_inner_eq_sum (x y : J → M.F) :
    step_function_structure_entropy_decomposition_determinant.joint_step_measure (pi_submodule x) (pi_submodule y) = ∑ j, step_function_structure_entropy_decomposition_determinant.joint_step_measure (x j) (y j) := by
  refine step_function_structure_entropy_decomposition_determinant.joint_measure_uniqueness _ _ fun a b => ?_
  rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
    ENNReal.toReal_sum fun j _ => measure_ne_top _ _, pi_map_step_eq, pi_map_step_eq, pi_map_inf]
  exact (Finset.sum_congr rfl fun j _ => step_function_structure_entropy_decomposition_determinant.joint_cdf_quadrant_formula _ _ a b).trans (card_pi_unit_eq_sum _).symm
theorem pi_map_norm_sq_eq_sum (x y : J → M.F) : fin_sum_inclusion (pi_submodule x) (pi_submodule y) = ∑ j, fin_sum_inclusion (x j) (y j) := by
  simp only [step_function_structure_entropy_decomposition_determinant.invariant_2]
  rw [pi_map_inner_eq_sum, integral_finsetSum_measure (f := fun p : ℝ × ℝ => p.1 * p.2)
    fun j _ => (step_function_structure_entropy_decomposition_determinant.fst_memLp_two_product_measure _ _).integrable_mul (step_function_structure_entropy_decomposition_determinant.snd_memLp_two_product_measure _ _)]
private theorem pi_map_dist_sq_eq_sum (x y : J → M.F) :
    dist (pi_submodule x) (pi_submodule y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, pi_map_norm_sq_eq_sum]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
theorem pi_map_smul (c : ℝ≥0) (x : J → M.F) : c • pi_submodule x = pi_submodule fun j => c • x j := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, pi_map_step_eq, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
    split_ifs <;> simp [pi_map_top, pi_bot_x]
  · simp only [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hc, pi_map_step_eq]
theorem pi_map_add (x y : J → M.F) : pi_submodule x ⊞₂ pi_submodule y = pi_submodule fun j => x j ⊞₂ y j := by
  have indexed_family_evaluation : ∀ {c : ℝ} (u v : J → M.F), 0 ≤ c → (∀ j, dist (u j) (v j) = c * dist (x j) (y j)) →
      dist (pi_submodule u) (pi_submodule v) = c * dist (pi_submodule x) (pi_submodule y) := fun u v hc h => by
    rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg hc dist_nonneg), mul_pow, pi_map_dist_sq_eq_sum, pi_map_dist_sq_eq_sum,
      Finset.mul_sum]
    simp only [h, mul_pow]
  have unit_factor_two : (1 / 2 : ℝ≥0) • (pi_submodule fun j => x j ⊞₂ y j) = pi_submodule fun j => mid (x j) (y j) := by
    simp only [pi_map_smul, midpoint_eq_half_midpoint_sum]
  have e : (1 / 2 : ℝ≥0) • (pi_submodule fun j => x j ⊞₂ y j) = mid (pi_submodule x) (pi_submodule y) := by
    refine geodesic_uniqueness (t := 1 / 2) (by norm_num) ?_ ?_ <;> rw [unit_factor_two]
    · exact (indexed_family_evaluation _ _ (by norm_num) fun j => geodesic_distance_property _ _ (by norm_num)).le
    · exact (indexed_family_evaluation _ _ (by norm_num) fun j => geodesic_dist_to_endpoint _ _ (by norm_num)).le
  change (2 : ℝ≥0) • mid (pi_submodule x) (pi_submodule y) = _
  rw [← e, ← mul_smul]
  norm_num
end

private theorem is_step_function_matrix_step_filtration_foundations.nat_finite_imp_finite {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) : z.bounded_support_step R :=
  integer_valued_step_convolution.step_is_integer_valued.scaled_component_has h.1 h.2.1 h.2.2
private theorem real_le_nat_finite {z : M.F} {R : ℕ} (h : integer_valued_step_convolution.step_is_integer_valued z) {r : ℝ}
    (hr : z.bounded_support_step r) (le : r ≤ R) : is_step_function_matrix_step_filtration_foundations z R :=
  ⟨h, (hr.mono le).low _ le_rfl, (hr.mono le).high _ (by linarith)⟩
private theorem trunc_step_eq_ceil (R : ℕ) (z : M.F) (a : ℝ) :
    (trunc_id_of_bounded R z).step a = (z.is_rat_trunc R).step (⌈a⌉ : ℤ) := by
  simp [trunc_id_of_bounded]
theorem trunc_satisfies_bound (R : ℕ) (z : M.F) : is_step_function_matrix_step_filtration_foundations (trunc_id_of_bounded R z) R := by
  refine ⟨fun a => by simp [trunc_step_eq_ceil], ?_, ?_⟩
  · simp [trunc_step_eq_ceil, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, Int.ceil_neg]
  · rw [trunc_step_eq_ceil]
    exact (step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps z R).high _ (by simp)
theorem is_step_function_matrix_step_filtration_foundations.trunc_id_of_bounded {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) : trunc_id_of_bounded R z = z := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [trunc_step_eq_ceil, step_function_structure_entropy_decomposition_determinant.bounded_support_step.norm_bound_idempotent (by simpa using h.nat_finite_imp_finite)]
  exact (h.1 a).symm
theorem is_step_function_matrix_step_filtration_foundations.mono {z : M.F} {R R' : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) (hR : R ≤ R') : is_step_function_matrix_step_filtration_foundations z R' :=
  real_le_nat_finite h.1 h.nat_finite_imp_finite (by exact_mod_cast hR)
theorem is_step_function_matrix_step_filtration_foundations.integrable_zero_2 : is_step_function_matrix_step_filtration_foundations (0 : M.F) 0 :=
  ⟨integer_valued_step_convolution.step_is_integer_valued.integrable_zero_2, by simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset], by simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]⟩
theorem is_step_function_matrix_step_filtration_foundations.box {z z' : M.F} {R R' : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) (h' : is_step_function_matrix_step_filtration_foundations z' R') : is_step_function_matrix_step_filtration_foundations (z ⊞₂ z') (R + R') :=
  real_le_nat_finite (integer_valued_step_convolution.step_is_integer_valued.box h.1 h'.1) (integer_valued_step_convolution.bounded_of_sup_convolution h.nat_finite_imp_finite h'.nat_finite_imp_finite)
    (by simp)
theorem is_step_function_matrix_step_filtration_foundations.add_step_in_D {z z' : M.F} {R R' : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) (h' : is_step_function_matrix_step_filtration_foundations z' R') (c : ℤ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (c - a : ℤ) := by
  rw [integer_valued_step_convolution.step_is_integer_valued.add_step_in_D h.1 h'.1, Int.ceil_intCast]
theorem is_step_function_matrix_step_filtration_foundations.smul {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) (n : ℕ) : is_step_function_matrix_step_filtration_foundations ((n : ℝ≥0) • z) (n * R) :=
  real_le_nat_finite (integer_valued_step_convolution.step_is_integer_valued.smul h.1 n) (h.nat_finite_imp_finite.smul n) (by simp)
theorem is_step_function_matrix_step_filtration_foundations.translate_step {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) (q : ℤ) : is_step_function_matrix_step_filtration_foundations (z.translate_step q) (R + q.natAbs) := by
  have := abs_le.1 (le_refl |(q : ℝ)|)
  refine real_le_nat_finite (integer_valued_step_convolution.step_is_integer_valued.translate_step h.1 q) (r := R + |(q : ℝ)|)
    ⟨fun a ha => h.nat_finite_imp_finite.low _ (by linarith), fun a ha => h.nat_finite_imp_finite.high _ (by linarith)⟩
    (by simp)
theorem is_step_function_matrix_step_filtration_foundations.eq_integral_step {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) :
    z.step_mean + R * M.lift_sum_formula = ∑ i ∈ Finset.range (2 * R), finite_strict_complete_distance.theta_log_map (z.step (R - i)) :=
  integer_valued_step_convolution.step_is_integer_valued.eq_integral_step h.1 h.nat_finite_imp_finite
theorem is_step_function_matrix_step_filtration_foundations.norm_sq_of_G_eq_j_times_v {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) :
    p_adic_norm_formula z ^ 2 = R ^ 2 * M.lift_sum_formula + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * finite_strict_complete_distance.theta_log_map (z.step (R - i)) :=
  integer_valued_step_convolution.step_is_integer_valued.norm_sq_of_G_eq_j_times_v h.1 h.nat_finite_imp_finite
theorem is_step_function_matrix_step_filtration_foundations.meet_val_sum_identity {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) (S : M.Sub Unit) :
    fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv S) z + R * finite_strict_complete_distance.theta_log_map S = ∑ i ∈ Finset.range (2 * R), finite_strict_complete_distance.theta_log_map (M := M) (S ⊓ z.step (R - i)) :=
  integer_valued_step_convolution.step_is_integer_valued.meet_val_sum_identity h.1 h.nat_finite_imp_finite S

end matrix_step_filtration_foundations
end entropy_decomposition_determinant
