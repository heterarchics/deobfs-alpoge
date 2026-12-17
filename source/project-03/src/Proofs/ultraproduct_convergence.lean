module

public import Proofs.submodule_morphism_bounds
public import Proofs.pi_submodule_lattice_2
public import Proofs.monotone_map_step_bounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_step_filtration_foundations
open normed_smul_metric_space
variable {K : Type} [Field K] {I : Type} {𝒰 : Ultrafilter I} {M : I → finite_strict_complete_distance.{0} K} {M' : finite_strict_complete_distance.{0} K}
  {U : finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 M M'} {C : ℝ}

theorem ultraproduct_step_characterization {x : ∀ i, (M i).F} {y : M'.F} :
    limit_structure U x y ↔ ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.mk_word fun i => (x i).step b := by
  refine ⟨fun h => h (fun b => matroid_structure_entropy_decomposition_determinant_2.pi_submodule_bundle fun i => (x i).step b) fun _ _ => matroid_structure_entropy_decomposition_determinant_2.mem_pi_submodule_bundle_iff, fun h A hA a => ?_⟩
  obtain rfl : A = fun b => matroid_structure_entropy_decomposition_determinant_2.pi_submodule_bundle (M := fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_2) fun i => (x i).step b :=
    funext fun b => matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun w => (hA b w).trans matroid_structure_entropy_decomposition_determinant_2.mem_pi_submodule_bundle_iff.symm
  exact h a

theorem limit_structure.unique_2 {x : ∀ i, (M i).F} {y y' : M'.F} (h : limit_structure U x y) (h' : limit_structure U x y') : y = y' :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (ultraproduct_step_characterization.1 h a).trans (ultraproduct_step_characterization.1 h' a).symm)

theorem bounded_implies_ultracoherent {x : ∀ i, (M i).F} {R : ℝ≥0} (h : ∀ i, (x i).bounded_support_step R) : ultrafilter_approximable 𝒰 x :=
  fun _ hε => ⟨R, .of_forall fun i => by rw [(h i).scale_by_idempotent, dist_self]; exact hε.le⟩

theorem finite_family_approximation_matrix_step_filtration_foundations_2 {J : Type} (s : Finset J) {x : J → ∀ i, (M i).F} (h : ∀ j ∈ s, ultrafilter_approximable 𝒰 (x j)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ j ∈ s, dist (x j i) ((x j i).truncate_step A) ≤ ε := by
  choose! A hA using fun j hj => h j hj (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun j hj => (hA j hj).mono fun i hi => ?_⟩
  linarith [step_function_structure_entropy_decomposition_determinant.dist_truncation_monotone (x j i) (Finset.le_sup (f := A) hj)]

theorem ultrafilter_approximable.computable_pair_computable_function_closure_5_2 {x y : ∀ i, (M i).F} (hx : ultrafilter_approximable 𝒰 x) (hy : ultrafilter_approximable 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate_step A) ≤ ε ∧ dist (y i) ((y i).truncate_step A) ≤ ε := by
  obtain ⟨A, hA⟩ := finite_family_approximation_matrix_step_filtration_foundations_2 Finset.univ (x := fun b : Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy, hx]) hε
  exact ⟨A, hA.mono fun i hi => ⟨hi true (Finset.mem_univ _), hi false (Finset.mem_univ _)⟩⟩

theorem ultrafilter_approximable.bounded_z_le_R (hC : ∀ i, (M i).top_val ≤ C) {x : ∀ i, (M i).F} (hx : ultrafilter_approximable 𝒰 x) :
    ∃ B, ∀ᶠ i in (𝒰 : Filter I), norm_from_origin (x i) ≤ B := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨1 + A * √C, hA.mono fun i hi => (dist_triangle _ ((x i).truncate_step A) _).trans (add_le_add hi ?_)⟩
  exact ((step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support (x i) A).width_le_r_times_sqrt A.2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC i)) A.2)

theorem ultrafilter_approximable.exists_limit_point (U : finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 M M') (hC : ∀ i, (M i).top_val ≤ C) {x : ∀ i, (M i).F} (hx : ultrafilter_approximable 𝒰 x) :
    ∃ y, limit_structure U x y := by
  obtain ⟨lim, h⟩ := (U.bounded_sublattice_instance hC).exists_g_matching_F_H C hC
  exact ⟨lim x, ultraproduct_step_characterization.2 (h x x (hx.computable_pair_computable_function_closure_5_2 hx)).2.2⟩

theorem limit_structure.inner_product_tendsto (hC : ∀ i, (M i).top_val ≤ C) {x x' : ∀ i, (M i).F} (hx : ultrafilter_approximable 𝒰 x) (hx' : ultrafilter_approximable 𝒰 x')
    {y y' : M'.F} (h : limit_structure U x y) (h' : limit_structure U x' y') :
    Tendsto (fun i => inner_product_form (x i) (x' i)) 𝒰 (𝓝 (inner_product_form y y')) := by
  obtain ⟨lim, hlim⟩ := (U.bounded_sublattice_instance hC).exists_g_matching_F_H C hC
  rw [h.unique_2 (ultraproduct_step_characterization.2 (hlim x x (hx.computable_pair_computable_function_closure_5_2 hx)).2.2), h'.unique_2 (ultraproduct_step_characterization.2 (hlim x' x' (hx'.computable_pair_computable_function_closure_5_2 hx')).2.2),
    (hlim x x' (hx.computable_pair_computable_function_closure_5_2 hx')).1]
  obtain ⟨B, hB⟩ := hx.bounded_z_le_R hC
  obtain ⟨B', hB'⟩ := hx'.bounded_z_le_R hC
  refine ultrafilter_limit_tendsto_ultrafilter_limit_completeness 𝒰 (C := B * B') ((hB.and hB').mono fun i hi => (inner_le_norm_mul_norm_normed_cone_structure_2 _ _).trans ?_)
  exact mul_le_mul hi.1 hi.2 (norm_nonneg_normed_cone_structure_2 _) ((norm_nonneg_normed_cone_structure_2 _).trans hi.1)

theorem limit_structure.tree_dist_le_step_dist (hC : ∀ i, (M i).top_val ≤ C) {x x' : ∀ i, (M i).F} (hx : ultrafilter_approximable 𝒰 x) (hx' : ultrafilter_approximable 𝒰 x')
    {y y' : M'.F} (h : limit_structure U x y) (h' : limit_structure U x' y') {ε : ℝ}
    (hε : ∀ᶠ i in (𝒰 : Filter I), dist (x i) (x' i) ≤ ε) : dist y y' ≤ ε := by
  have lim := (((h.inner_product_tendsto hC hx hx h).add (h'.inner_product_tendsto hC hx' hx' h')).sub
    ((h.inner_product_tendsto hC hx hx' h').const_mul 2)).sqrt
  simp only [dist_self_eq_norm_sq, ← dist_sq_formula_geodesic_square_embedding, Real.sqrt_sq dist_nonneg] at lim
  exact le_of_tendsto lim hε

theorem limit_structure.smul {x : ∀ i, (M i).F} {y : M'.F} (h : limit_structure U x y) {c : ℝ≥0} (hc : c ≠ 0) :
    limit_structure U (fun i => c • x i) (c • y) := by
  have hc' : (0 : ℝ) < c := by positivity
  refine ultraproduct_step_characterization.2 fun a => ?_
  simp only [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hc]
  rw [ultraproduct_step_characterization.1 h]
  refine le_antisymm (le_iInf₂ fun b hb => ?_) (le_iInf₂ fun b hb => ?_)
  · have hb' : b / c ∈ Set.Iio (a / c) := div_lt_div_of_pos_right hb hc'
    exact iInf₂_le_of_le (b / c) hb' le_rfl
  · have hb' : b * c ∈ Set.Iio a := (lt_div_iff₀ hc').1 hb
    refine iInf₂_le_of_le (b * c) hb' ?_
    rw [mul_div_cancel_right₀ _ hc'.ne']

theorem limit_from_step_agreement {x : ∀ i, (M i).F} {y : M'.F} (h : ∀ a, (U.mk_word fun i => (x i).step a) = y.step a) :
    limit_structure U x y := ultraproduct_step_characterization.2 fun a => by simpa only [h] using y.left a

theorem limit_structure.limit_step_equality {x : ∀ i, (M i).F} {y : M'.F} (h : limit_structure U x y) {R : ℕ} (hx : ∀ i, is_step_function_matrix_step_filtration_foundations (x i) R) (a : ℝ) :
    (U.mk_word fun i => (x i).step a) = y.step a := by
  rw [ultraproduct_step_characterization.1 h]
  refine le_antisymm (le_iInf₂ fun b hb => U.limit_submodule_monotone fun i => (x i).anti (le_of_lt hb)) ?_
  have lt : ((⌈a⌉ - 1 : ℤ) : ℝ) < a := by
    push_cast
    linarith [Int.ceil_lt_add_one a]
  obtain ⟨b, hb, hba⟩ := exists_between lt
  have e : ⌈b⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by exact_mod_cast hb, hba.le.trans (Int.le_ceil a)⟩
  refine iInf₂_le_of_le b hba (U.limit_submodule_monotone fun i => ?_)
  rw [(hx i).1 b, (hx i).1 a, e]

theorem limit_structure.scaling_preserves_degree {x : ∀ i, (M i).F} {y : M'.F} (h : limit_structure U x y) {R : ℕ} (hx : ∀ i, is_step_function_matrix_step_filtration_foundations (x i) R) :
    is_step_function_matrix_step_filtration_foundations y R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [← h.limit_step_equality hx, ← h.limit_step_equality hx]
    exact congrArg U.mk_word (funext fun i => (hx i).1 a)
  · rw [← h.limit_step_equality hx, ← U.cls_top_eq_top]
    exact congrArg U.mk_word (funext fun i => (hx i).2.1)
  · rw [← h.limit_step_equality hx, ← U.cls_bot_eq_bot]
    exact congrArg U.mk_word (funext fun i => (hx i).2.2)

section evaluation_continuity_factorization
variable {k : ℕ} {D : ∀ i, matrix_step_function_data_structure (M i) k} {D' : matrix_step_function_data_structure M' k} (hg : ∀ i, (D i).g = D'.g) (hR : ∀ i, (D i).R = D'.R)
  (hz : ∀ v a, (U.mk_word fun i => ((D i).z v).step a) = (D'.z v).step a)

theorem ultrafilter_commutes_with_finite_sum_matrix_step_filtration_foundations_2 {J : Type} [Fintype J] (A : J → ∀ i, (M i).Sub Unit) :
    (U.mk_word fun i => singletons_iInf fun j => A j i) = singletons_iInf fun j => U.mk_word (A j) := by
  simp only [singletons_iInf, U.lattice_hom_preserves_infi]
  exact iInf_congr fun j => U.ultralimit_map_commutes_with_matrix_comap _ (A j)

include hg hR hz
theorem ultrafilter_preserves_derivative_e (e : ℕ) : (U.mk_word fun i => (D i).atom_collection e) = D'.atom_collection e := by
  simp only [matrix_step_function_data_structure.atom_collection, hg, hR, U.lattice_hom_preserves_infi, U.ultralimit_map_commutes_with_matrix_map, ultrafilter_commutes_with_finite_sum_matrix_step_filtration_foundations_2, hz]
theorem ultrafilter_preserves_bilinear_e_eprime (e e' : ℕ) : (U.mk_word fun i => (D i).depth_height_bound e e') = D'.depth_height_bound e e' := by
  simp only [matrix_step_function_data_structure.depth_height_bound, U.lattice_hom_preserves_sup, U.ultralimit_map_commutes_with_matrix_map, ultrafilter_preserves_derivative_e hg hR hz]
theorem ultrafilter_preserves_trilinear_e_eprime (e e' : ℕ) : (U.mk_word fun i => (D i).bounded_submodule_family e e') = D'.bounded_submodule_family e e' := by
  have key : ∀ i, (D i).bounded_submodule_family e e' = ((D i).depth_height_bound (min e (2 * D'.total_rank_sum + 1)) (e' + 2 * D'.total_rank_sum)).reindex_T
      (poly_shift_matrix D'.polynomial_product_over_places e' (e' + 2 * D'.total_rank_sum)) := fun i => by
    have h₁ : (D i).total_rank_sum = D'.total_rank_sum := by rw [matrix_step_function_data_structure.total_rank_sum, hR, matrix_step_function_data_structure.total_rank_sum]
    have h₂ : (D i).polynomial_product_over_places = D'.polynomial_product_over_places := by rw [matrix_step_function_data_structure.polynomial_product_over_places, hg, hR, matrix_step_function_data_structure.polynomial_product_over_places]
    rw [matrix_step_function_data_structure.bounded_submodule_family, h₂, h₁]
  simp only [key, U.ultralimit_map_commutes_with_matrix_comap, ultrafilter_preserves_bilinear_e_eprime hg hR hz]
  rfl
theorem ultrafilter_preserves_step_on_pair [Infinite K] {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    (U.mk_word fun i => ((D i).mk_step_function_data.ef p).step a) = (D'.mk_step_function_data.ef p).step a := by
  have idx : ∀ i, (D i).top_index a = D'.top_index a := fun i => by rw [matrix_step_function_data_structure.top_index, matrix_step_function_data_structure.total_rank_sum, hR, matrix_step_function_data_structure.top_index, matrix_step_function_data_structure.total_rank_sum]
  simp only [matrix_step_function_data_structure.step_commutes_with_scaling_step_submodule_rank_defects, idx, matrix_step_function_data_structure.bound_element_eval_nonzero_point _ _ hp, U.ultralimit_map_commutes_with_matrix_map, ultrafilter_preserves_trilinear_e_eprime hg hR hz]
end evaluation_continuity_factorization

end entropy_decomposition_determinant.matrix_step_filtration_foundations
