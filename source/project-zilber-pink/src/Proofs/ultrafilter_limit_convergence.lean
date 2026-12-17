module
public import Proofs.module_map_filtration_bounds
public import Proofs.pi_submodule_lattice
public import Proofs.lattice_step_truncation_bounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_step_filtration_foundations
open normed_smul_metric_space
variable {K : Type} [Field K] {I : Type} {𝒰 : Ultrafilter I} {M : I → finite_strict_complete_distance.{0} K} {M' : finite_strict_complete_distance.{0} K}
  {U : finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M M'} {C : ℝ}
theorem step_infimum_characterization {x : ∀ i, (M i).F} {y : M'.F} :
    limit_structure U x y ↔ ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.zmod_char_group_homomorphism fun i => (x i).step b := by
  refine ⟨fun h a => h (fun b => matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_algebraic_endomorphism_submodule fun i => (x i).step b) (fun _ _ => matroid_structure_entropy_decomposition_determinant_4.mem_pi_submodule_iff_algebraic_endomorphism_submodule_3) a, fun h A hA a => ?_⟩
  rw [h a]
  exact iInf_congr fun b => iInf_congr fun _ => congrArg (U.hom.app Unit)
    (matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun w => matroid_structure_entropy_decomposition_determinant_4.mem_pi_submodule_iff_algebraic_endomorphism_submodule_3.trans (hA b w).symm)
theorem limit_structure.lift_ae_eq_implies_eq {x : ∀ i, (M i).F} {y y' : M'.F} (h : limit_structure U x y) (h' : limit_structure U x y') : y = y' :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (step_infimum_characterization.1 h a).trans (step_infimum_characterization.1 h' a).symm)
theorem bounded_implies_convergent {x : ∀ i, (M i).F} {R : ℝ≥0} (h : ∀ i, (x i).bounded_support_step R) : ultrafilter_approximable 𝒰 x :=
  step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.monotone_bounded_in_class R (.of_forall fun i => (h i).norm_bound_idempotent)
theorem finite_family_approximation_matrix_step_filtration_foundations_3 {J : Type} (s : Finset J) {x : J → ∀ i, (M i).F} (h : ∀ j ∈ s, ultrafilter_approximable 𝒰 (x j)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ j ∈ s, dist (x j i) ((x j i).is_rat_trunc A) ≤ ε := by
  choose! A hA using fun j (hj : j ∈ s) => h j hj (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun j hj => (hA j hj).mono fun i hi => ?_⟩
  exact (step_function_structure_entropy_decomposition_determinant.dist_truncation_monotone_ratio _ (Finset.le_sup hj)).trans (by linarith)
theorem ultrafilter_approximable.pair_height_add {x y : ∀ i, (M i).F} (hx : ultrafilter_approximable 𝒰 x) (hy : ultrafilter_approximable 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).is_rat_trunc A) ≤ ε ∧ dist (y i) ((y i).is_rat_trunc A) ≤ ε := by
  obtain ⟨A, hA⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨max A B, (hA.and hB).mono fun i hi => ⟨?_, ?_⟩⟩
  · exact (step_function_structure_entropy_decomposition_determinant.dist_truncation_monotone_ratio _ (le_max_left A B)).trans (by linarith [hi.1])
  · exact (step_function_structure_entropy_decomposition_determinant.dist_truncation_monotone_ratio _ (le_max_right A B)).trans (by linarith [hi.2])
theorem ultrafilter_approximable.ball_bounds (hC : ∀ i, (M i).lift_sum_formula ≤ C) {x : ∀ i, (M i).F} (hx : ultrafilter_approximable 𝒰 x) :
    ∃ B, ∀ᶠ i in (𝒰 : Filter I), p_adic_norm_formula (x i) ≤ B := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨1 + A * √(max C 0), hA.mono fun i hi => ?_⟩
  have hm : entropy_decomposition_determinant.lift_sum_formula ((M i).Sub Unit) ≤ max C 0 := by
    rw [finite_strict_complete_distance.entropy_sub_fintype_card, Fintype.card_unit, Nat.cast_one, one_mul]
    exact (hC i).trans (le_max_left _ _)
  have h₁ := ((step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps (x i) A).norm_bound_by_radius_times_sqrt_dim A.2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) A.2)
  have h₂ : dist (x i) 0 ≤ dist (x i) ((x i).is_rat_trunc A) + dist ((x i).is_rat_trunc A) 0 := dist_triangle _ _ _
  exact h₂.trans (by unfold p_adic_norm_formula at h₁; linarith)
private theorem limit_eq_of_agreement (hC : ∀ i, (M i).lift_sum_formula ≤ C) {x : ∀ i, (M i).F} (hx : ultrafilter_approximable 𝒰 x) {y : M'.F}
    (h : limit_structure U x y) : y = (U.bounded_lattice_hom_construction hC).ultralimit x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (step_infimum_characterization.1 h a).trans ((U.bounded_lattice_hom_construction hC).ultralimit_step_eq hx a).symm)
theorem ultrafilter_approximable.convergent_has_limit (U : finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M M') (hC : ∀ i, (M i).lift_sum_formula ≤ C) {x : ∀ i, (M i).F} (hx : ultrafilter_approximable 𝒰 x) :
    ∃ y, limit_structure U x y :=
  ⟨(U.bounded_lattice_hom_construction hC).ultralimit x, step_infimum_characterization.2 fun a => (U.bounded_lattice_hom_construction hC).ultralimit_step_eq hx a⟩
theorem limit_structure.binary_op_continuous (hC : ∀ i, (M i).lift_sum_formula ≤ C) {x x' : ∀ i, (M i).F} (hx : ultrafilter_approximable 𝒰 x) (hx' : ultrafilter_approximable 𝒰 x')
    {y y' : M'.F} (h : limit_structure U x y) (h' : limit_structure U x' y') :
    Tendsto (fun i => fin_sum_inclusion (x i) (x' i)) 𝒰 (𝓝 (fin_sum_inclusion y y')) := by
  rw [limit_eq_of_agreement hC hx h, limit_eq_of_agreement hC hx' h']
  exact (U.bounded_lattice_hom_construction hC).binary_op_continuous hx hx'
theorem limit_structure.limit_is_lipschitz (hC : ∀ i, (M i).lift_sum_formula ≤ C) {x x' : ∀ i, (M i).F} (hx : ultrafilter_approximable 𝒰 x) (hx' : ultrafilter_approximable 𝒰 x')
    {y y' : M'.F} (h : limit_structure U x y) (h' : limit_structure U x' y') {ε : ℝ}
    (hε : ∀ᶠ i in (𝒰 : Filter I), dist (x i) (x' i) ≤ ε) : dist y y' ≤ ε := by
  rw [limit_eq_of_agreement hC hx h, limit_eq_of_agreement hC hx' h']
  exact le_of_tendsto ((U.bounded_lattice_hom_construction hC).lift_distance_convergence hx hx') hε
theorem limit_structure.smul {x : ∀ i, (M i).F} {y : M'.F} (h : limit_structure U x y) {c : ℝ≥0} (hc : c ≠ 0) :
    limit_structure U (fun i => c • x i) (c • y) := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  refine step_infimum_characterization.2 fun a => ?_
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hc, step_infimum_characterization.1 h]
  simp only [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hc]
  refine le_antisymm (le_iInf₂ fun b hb => ?_) (le_iInf₂ fun b hb => ?_)
  · exact biInf_le (fun b => U.zmod_char_group_homomorphism fun i => (x i).step b) (Set.mem_Iio.2 (div_lt_div_of_pos_right hb hc'))
  · refine (biInf_le (fun b => U.zmod_char_group_homomorphism fun i => (x i).step (b / c))
      (Set.mem_Iio.2 ((lt_div_iff₀ hc').1 hb))).trans_eq ?_
    simp only [mul_div_cancel_right₀ _ hc'.ne']
theorem step_congruence_implies_limit {x : ∀ i, (M i).F} {y : M'.F} (h : ∀ a, (U.zmod_char_group_homomorphism fun i => (x i).step a) = y.step a) :
    limit_structure U x y :=
  step_infimum_characterization.2 fun a => by simp only [h]; exact y.left a
theorem limit_structure.step_of_ultralimit_formula {x : ∀ i, (M i).F} {y : M'.F} (h : limit_structure U x y) {R : ℕ} (hx : ∀ i, is_step_function_matrix_step_filtration_foundations (x i) R) (a : ℝ) :
    (U.zmod_char_group_homomorphism fun i => (x i).step a) = y.step a := by
  rw [step_infimum_characterization.1 h a]
  refine le_antisymm (le_iInf₂ fun b hb => U.ultraproduct_monotone fun i => (x i).anti hb.le) ?_
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.le_ceil a
  have hb : ((⌈a⌉ : ℝ) - 1 + a) / 2 < a := by linarith
  have hc : ⌈((⌈a⌉ : ℝ) - 1 + a) / 2⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  refine (biInf_le (fun b => U.zmod_char_group_homomorphism fun i => (x i).step b)
    (Set.mem_Iio.2 hb)).trans_eq (congrArg U.zmod_char_group_homomorphism (funext fun i => ?_))
  rw [(hx i).1, hc, ← (hx i).1]
theorem limit_structure.eval_point_bounded_by_kR {x : ∀ i, (M i).F} {y : M'.F} (h : limit_structure U x y) {R : ℕ} (hx : ∀ i, is_step_function_matrix_step_filtration_foundations (x i) R) :
    is_step_function_matrix_step_filtration_foundations y R := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [← h.step_of_ultralimit_formula hx]
  · exact congrArg U.zmod_char_group_homomorphism (funext fun i => (hx i).1 a)
  · exact (congrArg U.zmod_char_group_homomorphism (funext fun i => (hx i).2.1)).trans U.ultraproduct_cls_top
  · exact (congrArg U.zmod_char_group_homomorphism (funext fun i => (hx i).2.2)).trans U.ultraproduct_cls_bot
private theorem step_of_eval_map_decomposition [Infinite K] {N : finite_strict_complete_distance.{0} K} {k : ℕ} (E : matrix_step_function_data_structure N k) {p : K × K} (hp : p ≠ 0)
    (a : ℝ) : (E.prime_power_vanishing.box_sum_over_finite_set p).step a = (E.full_convolution_bound (E.property_R_monotone_with_params a) (E.property_R_monotone_with_params a)).map (row_vector_from_pair p _) := by
  rw [step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set, step_function_props.step_eval_eq]
  exact E.div_pow_map_eq_map _ hp
section evaluation_continuity_factorization
variable {k : ℕ} {D : ∀ i, matrix_step_function_data_structure (M i) k} {D' : matrix_step_function_data_structure M' k} (hg : ∀ i, (D i).g = D'.g) (hR : ∀ i, (D i).R = D'.R)
  (hz : ∀ v a, (U.zmod_char_group_homomorphism fun i => ((D i).z v).step a) = (D'.z v).step a)
theorem ultrafilter_commutes_with_finite_sum_matrix_step_filtration_foundations_3 {J : Type} [Fintype J] (A : J → ∀ i, (M i).Sub Unit) :
    (U.zmod_char_group_homomorphism fun i => singletons_iInf fun j => A j i) = singletons_iInf fun j => U.zmod_char_group_homomorphism (A j) := by
  simp only [singletons_iInf]
  rw [U.U_commutes_with_iInf]
  exact iInf_congr fun j => U.ultraproduct_map_commutes_with_preimage _ _
include hg hR hz
theorem degree_truncation_commutes_with_limit (e : ℕ) : (U.zmod_char_group_homomorphism fun i => (D i).atom_collection e) = D'.atom_collection e := by
  simp only [matrix_step_function_data_structure.atom_collection, hg, hR]
  rw [U.U_commutes_with_iInf]
  refine iInf_congr fun v => ?_
  rw [U.ultraproduct_map_commutes_with_linear_map, ultrafilter_commutes_with_finite_sum_matrix_step_filtration_foundations_3]
  exact congrArg _ (congrArg singletons_iInf (funext fun j => hz v _))
theorem ulimita_preserves_matrix_step_filtration_foundations_2 (e e' : ℕ) : (U.zmod_char_group_homomorphism fun i => (D i).shifted_supremum_submodule e e') = D'.shifted_supremum_submodule e e' := by
  simp only [matrix_step_function_data_structure.shifted_supremum_submodule]
  rw [U.U_commutes_with_iSup]
  exact iSup_congr fun j => by rw [U.ultraproduct_map_commutes_with_linear_map, degree_truncation_commutes_with_limit hg hR hz]
theorem ulimita_preserves_matrix_step_filtration_foundations_3 (e e' : ℕ) : (U.zmod_char_group_homomorphism fun i => (D i).full_convolution_bound e e') = D'.full_convolution_bound e e' := by
  have h_matrix_eq : ∀ i, (D i).is_real_vector = D'.is_real_vector := fun i => by simp only [matrix_step_function_data_structure.is_real_vector, hR]
  have hl : ∀ i, (D i).product_degree_multiplicative = D'.product_degree_multiplicative := fun i => by simp only [matrix_step_function_data_structure.product_degree_multiplicative, hg, hR]
  have h : ∀ i, (D i).full_convolution_bound e e' = ((D i).shifted_supremum_submodule (min e (2 * D'.is_real_vector + 1)) (e' + 2 * D'.is_real_vector)).preimage_2
      (poly_coeff_matrix_matrix_step_filtration_foundations D'.product_degree_multiplicative e' (e' + 2 * D'.is_real_vector)) := fun i => by simp only [matrix_step_function_data_structure.full_convolution_bound]; rw [hl i, h_matrix_eq i]
  rw [funext h, U.ultraproduct_map_commutes_with_preimage, ulimita_preserves_matrix_step_filtration_foundations_2 hg hR hz]; rfl
theorem ulimita_preserves_step [Infinite K] {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    (U.zmod_char_group_homomorphism fun i => ((D i).prime_power_vanishing.box_sum_over_finite_set p).step a) = (D'.prime_power_vanishing.box_sum_over_finite_set p).step a := by
  have hidx : ∀ i, (D i).property_R_monotone_with_params a = D'.property_R_monotone_with_params a := fun i => by simp only [matrix_step_function_data_structure.property_R_monotone_with_params, matrix_step_function_data_structure.is_real_vector, hR]
  have h : ∀ i, ((D i).prime_power_vanishing.box_sum_over_finite_set p).step a = ((D i).full_convolution_bound (D'.property_R_monotone_with_params a) (D'.property_R_monotone_with_params a)).map (row_vector_from_pair p _) :=
    fun i => by rw [step_of_eval_map_decomposition _ hp, hidx]
  rw [funext h, U.ultraproduct_map_commutes_with_linear_map, ulimita_preserves_matrix_step_filtration_foundations_3 hg hR hz, step_of_eval_map_decomposition _ hp]
end evaluation_continuity_factorization
end entropy_decomposition_determinant.matrix_step_filtration_foundations
