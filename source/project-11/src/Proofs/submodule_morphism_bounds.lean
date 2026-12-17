module

public import Proofs.step_filtration_morphism
import Proofs.submodule_interval_map
import Proofs.indicator_matrix_submodule
import Proofs.distance_integral_bounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K}

structure sub_module_morphism_matrix_step_filtration_foundations (M N : finite_strict_complete_distance.{0} K) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  hom_map_sup_hom_submodule_lattice_action_2 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), app ι (A ⊔ B) = app ι A ⊔ app ι B
  graded_component_homomorphism_compat : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι), app κ (A.map t) = (app ι A).map t
  realized_L_lipschitz : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, B ≤ A → finite_strict_complete_distance.log_cubed_bound (app ι A) - finite_strict_complete_distance.log_cubed_bound (app ι B) ≤ finite_strict_complete_distance.log_cubed_bound A - finite_strict_complete_distance.log_cubed_bound B
  hom_map_bot_hom_submodule_lattice_action_2 : ∀ ι [Fintype ι], app ι ⊥ = ⊥
theorem sub_module_morphism_matrix_step_filtration_foundations.app_commutes_with_map_le (π : sub_module_morphism_matrix_step_filtration_foundations M N) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    π.app ι (B.reindex_T t) ≤ (π.app κ B).reindex_T t :=
  matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap.1 ((π.graded_component_homomorphism_compat t _).ge.trans ((π.app κ).mono (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_map_le_submodule_lattice_operations t B)))
private theorem sub_module_morphism_matrix_step_filtration_foundations.app_iSup (π : sub_module_morphism_matrix_step_filtration_foundations M N) {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι) :
    π.app ι (⨆ j, A j) = ⨆ j, π.app ι (A j) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact Finset.apply_sup_eq_sup_comp (π.app ι) π.hom_map_sup_hom_submodule_lattice_action_2 (π.hom_map_bot_hom_submodule_lattice_action_2 ι)
private theorem sub_module_morphism_matrix_step_filtration_foundations.app_le_of_pointwise_le (π : sub_module_morphism_matrix_step_filtration_foundations M N) {J : Type} [Fintype J] {A : J → M.Sub Unit} {A' : J → N.Sub Unit}
    (h : ∀ j, π.app Unit (A j) ≤ A' j) : π.app J (singletons_iInf A) ≤ singletons_iInf A' :=
  le_iInf fun j => ((π.app J).mono (iInf_le _ j)).trans ((π.app_commutes_with_map_le _ _).trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_mono _ (h j)))
private theorem sub_module_morphism_matrix_step_filtration_foundations.app_le_diagonal_entry (π : sub_module_morphism_matrix_step_filtration_foundations M N) {k : ℕ} {D : matrix_step_function_data_structure M k} {D' : matrix_step_function_data_structure N k} (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) (e e' : ℕ) :
    π.app _ (D.bounded_submodule_family e e') ≤ D'.bounded_submodule_family e e' := by
  have indicator_nnreal_module_map_teichmuller : ∀ e, π.app _ (D.step_infimum_submodule e) ≤ D'.step_infimum_submodule e := fun e => le_iInf fun v => by
    refine ((π.app _).mono (iInf_le _ v)).trans ((π.graded_component_homomorphism_compat _ _).trans_le ?_)
    rw [hg, hR]
    exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (π.app_le_of_pointwise_le fun j => hz v _)
  have shifted_submodule_eq : ∀ e e', π.app _ (D.depth_height_bound e e') ≤ D'.depth_height_bound e e' := fun e e' =>
    (π.app_iSup _).trans_le (iSup_mono fun i => (π.graded_component_homomorphism_compat _ _).trans_le (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (indicator_nnreal_module_map_teichmuller e)))
  have h_matrix_eq : D'.total_rank_sum = D.total_rank_sum := by rw [matrix_step_function_data_structure.total_rank_sum, matrix_step_function_data_structure.total_rank_sum, hR]
  have hl : D'.polynomial_product_over_places = D.polynomial_product_over_places := by rw [matrix_step_function_data_structure.polynomial_product_over_places, matrix_step_function_data_structure.polynomial_product_over_places, hg, hR]
  rw [matrix_step_function_data_structure.bounded_submodule_family, matrix_step_function_data_structure.bounded_submodule_family, h_matrix_eq, hl]
  exact (π.app_commutes_with_map_le _ _).trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_mono _ (shifted_submodule_eq _ _))
private theorem exists_extend_R [Infinite K] {k : ℕ} (D : matrix_step_function_data_structure M k) {R : Fin k → ℕ} (hR : ∀ v, D.R v ≤ R v) :
    ∃ D' : matrix_step_function_data_structure M k, D'.g = D.g ∧ D'.z = D.z ∧ D'.R = R ∧ ∀ p, D'.mk_step_function_data.support_pair p = D.mk_step_function_data.support_pair p := by
  refine ⟨{ D with R := R, int := fun v => (D.int v).mono (hR v) }, rfl, rfl, rfl, fun p => ?_⟩
  simpa using scaling_under_embedding_shift D { D with R := R, int := fun v => (D.int v).mono (hR v) } (Function.Embedding.refl _) 0
    (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp) (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
theorem sub_module_morphism_matrix_step_filtration_foundations.app_le_step_of_nonzero_pair [Infinite K] (π : sub_module_morphism_matrix_step_filtration_foundations M N) {k : ℕ} (D : matrix_step_function_data_structure M k) (D' : matrix_step_function_data_structure N k) (hg : D'.g = D.g)
    (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    π.app Unit ((D.mk_step_function_data.support_pair p).step a) ≤ (D'.mk_step_function_data.support_pair p).step a := by
  obtain ⟨E, eval_permuted_u_factorization, good_homomorphism_data, h_extend_r, extend_r_exists⟩ := exists_extend_R D (R := D.R ⊔ D'.R) fun v => le_sup_left
  obtain ⟨E', h_extend, h_extend_r_2, h_extend_2, h_extend_result⟩ := exists_extend_R D' (R := D.R ⊔ D'.R) fun v => le_sup_right
  have hR : E'.R = E.R := h_extend_2.trans h_extend_r.symm
  have idx : E'.top_index a = E.top_index a := by rw [matrix_step_function_data_structure.top_index, matrix_step_function_data_structure.top_index, matrix_step_function_data_structure.total_rank_sum, matrix_step_function_data_structure.total_rank_sum, hR]
  rw [← extend_r_exists, ← h_extend_result, matrix_step_function_data_structure.step_commutes_with_scaling_step_submodule_rank_defects, matrix_step_function_data_structure.step_commutes_with_scaling_step_submodule_rank_defects, idx, matrix_step_function_data_structure.bound_element_eval_nonzero_point _ _ hp, matrix_step_function_data_structure.bound_element_eval_nonzero_point _ _ hp, π.graded_component_homomorphism_compat]
  exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (π.app_le_diagonal_entry (by rw [eval_permuted_u_factorization, h_extend, hg]) hR (by rwa [good_homomorphism_data, h_extend_r_2]) _ _)

abbrev product_matroid (A B : M.Sub Unit) (h : B ≤ A) : finite_strict_complete_distance.{0} K := M.tostrict_complete_distance.product_matroid A B h (finite_strict_complete_distance.rank_relation_finite _ _)
private theorem const_family_eq_pow (ι : Type) [Fintype ι] (A : M.Sub Unit) : (singletons_iInf fun _ : ι => A) = A.pow ι :=
  matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => (pi_sub_mem_iff _ x).trans matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_pow.symm
private theorem mem_iff_matrix_step_filtration_foundations {A B : M.Sub Unit} (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit → M.W) : x ∈ matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule A B (finite_strict_complete_distance.quotient_subspace_map h ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ singletons_iInf fun _ => A) ⊔ singletons_iInf fun _ => B).1 := by
  rw [const_family_eq_pow, const_family_eq_pow, ← interval_module_maps.closure_of_restrict_eq_meet_join (h := h), interval_module_maps.submodule_interval_map_mem_iff]
  rfl
theorem exists_map_embedding (A B : M.Sub Unit) (h : B ≤ A) : ∃ r : ∀ (ι : Type) [Fintype ι], M.Sub ι →o (product_matroid A B h).Sub ι,
    ∀ ι [Fintype ι] (S : M.Sub ι) (x : ι × Unit → M.W), x ∈ matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule A B (r ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ singletons_iInf fun _ => A) ⊔ singletons_iInf fun _ => B).1 :=
  ⟨finite_strict_complete_distance.quotient_subspace_map h, fun _ _ => mem_iff_matrix_step_filtration_foundations h⟩
def project_x (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : M.Sub ι →o (product_matroid A B h).Sub ι :=
  (exists_map_embedding A B h).choose ι
theorem pullback_eq_of_val_le_one (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : project_x A B h ι = finite_strict_complete_distance.quotient_subspace_map h ι :=
  OrderHom.ext _ _ (funext fun S => strict_complete_distance.lift_p_m_injective (matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x =>
    ((exists_map_embedding A B h).choose_spec ι S x).trans (mem_iff_matrix_step_filtration_foundations h S x).symm))
theorem measure_of_step_eq_measure_inf_diff (A B : M.Sub Unit) (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι) : finite_strict_complete_distance.log_cubed_bound (project_x A B h ι S) =
    finite_strict_complete_distance.log_cubed_bound (M := M) (S ⊓ singletons_iInf fun _ => A) - finite_strict_complete_distance.log_cubed_bound (M := M) (S ⊓ singletons_iInf fun _ => B) := by
  rw [pullback_eq_of_val_le_one, const_family_eq_pow, const_family_eq_pow]
  exact finite_strict_complete_distance.rank_subtraction_formula_matroid_filtration_valuation_2 h S
theorem step_map_surjective_matrix_step_filtration_foundations (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] :
    Function.Surjective (project_x A B h ι) := by
  rw [pullback_eq_of_val_le_one]
  exact finite_strict_complete_distance.lift_surjective_matroid_filtration_valuation h
theorem step_function_exists (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : step_function_props fun a => project_x A B h Unit (x.step a) := by
  rw [pullback_eq_of_val_le_one]
  exact (finite_strict_complete_distance.lattice_homomorphism_construction h x).step_props_of_structure
def step_projection (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : (product_matroid A B h).F := (step_function_exists A B h x).to_module_map
theorem step_projection_eq (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : step_projection A B h x = finite_strict_complete_distance.lattice_homomorphism_construction h x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => congrArg (fun r => r (x.step a)) (pullback_eq_of_val_le_one A B h Unit))
theorem step_projection_value_eq_diff (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) :
    (step_projection A B h x).step_mean = inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero A) x - inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero B) x := by
  have : Fact (B ≤ A) := ⟨h⟩
  rw [step_projection_eq, ← step_function_structure_entropy_decomposition_determinant.val_apply_subtraction]
  exact (congrArg step_function_structure_entropy_decomposition_determinant.step_mean (interval_module_maps.factorization_through_interval_equiv x)).trans (step_function_structure_entropy_decomposition_determinant.map_mean_preserved _ _ _ _)
theorem step_projection_lipschitz (A B : M.Sub Unit) (h : B ≤ A) (x y : M.F) :
    dist (step_projection A B h x) (step_projection A B h y) ≤ dist x y := by
  rw [step_projection_eq, step_projection_eq]
  exact ((finite_strict_complete_distance.lift_lipschitz_one h).dist_le_mul x y).trans_eq (by simp)
theorem exists_natural_transformation_top_B (B : M.Sub Unit) :
    ∃ π : sub_module_morphism_matrix_step_filtration_foundations M (product_matroid ⊤ B le_top), ∀ ι [Fintype ι], π.app ι = project_x ⊤ B le_top ι := by
  refine ⟨{
    app := finite_strict_complete_distance.quotient_subspace_map le_top
    hom_map_sup_hom_submodule_lattice_action_2 S T := finite_strict_complete_distance.lift_sup_of_le_a_pow le_top (le_top.trans matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_top.ge)
    graded_component_homomorphism_compat t S := finite_strict_complete_distance.lift_map_matrix_equality le_top t (le_top.trans matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_top.ge)
    realized_L_lipschitz {ι} _ S T l := ?_
    hom_map_bot_hom_submodule_lattice_action_2 := finite_strict_complete_distance.map_preserves_bot_matroid_filtration_valuation le_top }, fun ι _ => (pullback_eq_of_val_le_one ⊤ B le_top ι).symm⟩
  have mono : finite_strict_complete_distance.log_cubed_bound (M := M) (T ⊓ B.pow ι) ≤ finite_strict_complete_distance.log_cubed_bound (M := M) (S ⊓ B.pow ι) :=
    finite_strict_complete_distance.val_strictMono_x.monotone (inf_le_inf_right _ l)
  refine (congrArg₂ (· - ·) (finite_strict_complete_distance.rank_subtraction_formula_matroid_filtration_valuation_2 le_top S) (finite_strict_complete_distance.rank_subtraction_formula_matroid_filtration_valuation_2 le_top T)).trans_le ?_
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_top, inf_top_eq, inf_top_eq]
  linarith
theorem exists_natural_transformation_A_bot (A : M.Sub Unit) : ∃ π : sub_module_morphism_matrix_step_filtration_foundations (product_matroid A ⊥ bot_le) M,
    ∀ ι [Fintype ι] (S : M.Sub ι), π.app ι (project_x A ⊥ bot_le ι S) = S ⊓ singletons_iInf fun _ => A := by
  have above : ∀ ι [Fintype ι] (S : M.Sub ι), interval_module_maps.gen_set_at_j (finite_strict_complete_distance.quotient_subspace_map (bot_le : ⊥ ≤ A) ι S) = S ⊓ A.pow ι :=
    fun ι _ S => by rw [interval_module_maps.closure_of_restrict_eq_meet_join, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_bot, sup_bot_eq]
  have len : ∀ ι [Fintype ι] (T : (M.quotient_module_matroid_filtration_valuation ⊥ A bot_le).Sub ι), finite_strict_complete_distance.log_cubed_bound (interval_module_maps.gen_set_at_j T) = finite_strict_complete_distance.log_cubed_bound T := fun ι _ T => by
    obtain ⟨S, rfl⟩ := finite_strict_complete_distance.lift_surjective_matroid_filtration_valuation bot_le T
    rw [above, finite_strict_complete_distance.rank_subtraction_formula_matroid_filtration_valuation_2, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_bot, inf_bot_eq, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, sub_zero]
  refine ⟨{
    app ι _ := ⟨interval_module_maps.gen_set_at_j (h := bot_le), fun _ _ => interval_module_maps.lift_sub_le_iff.2⟩
    hom_map_sup_hom_submodule_lattice_action_2 := interval_module_maps.lift_sub_sup
    graded_component_homomorphism_compat t S := (interval_module_maps.closure_map_matrix t S).trans (by rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_bot, sup_bot_eq]; rfl)
    realized_L_lipschitz {ι} _ S T _ := (congrArg₂ (· - ·) (len ι S) (len ι T)).le
    hom_map_bot_hom_submodule_lattice_action_2 ι _ := ?_ }, fun ι _ S => ?_⟩
  · exact (congrArg interval_module_maps.gen_set_at_j (finite_strict_complete_distance.map_preserves_bot_matroid_filtration_valuation bot_le ι).symm).trans ((above ι ⊥).trans (bot_inf_eq _))
  · rw [pullback_eq_of_val_le_one, const_family_eq_pow]
    exact above ι S
private theorem step_projection_distance_preserved (A B : M.Sub Unit) [h : Fact (B ≤ A)] (x y : M.F) :
    dist (step_projection A B h.out x) (step_projection A B h.out y) = dist (step_function_structure_entropy_decomposition_determinant.project_x B A x) (step_function_structure_entropy_decomposition_determinant.project_x B A y) := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [step_projection_eq, step_projection_eq, step_function_structure_entropy_decomposition_determinant.rep_distance_squared (step_function_structure_entropy_decomposition_determinant.project_x B A x), ← finite_strict_complete_distance.fact_b_le_a_instance_matroid_filtration_valuation_2 h.out]
  exact step_function_structure_entropy_decomposition_determinant.rep_distance_squared _ _
theorem approximation_distance_bound_matrix_step_filtration_foundations (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound O ≤ δ →
    dist x y ≤ dist (step_projection ⊤ O le_top x) (step_projection ⊤ O le_top y) + ε := by
  obtain ⟨δ, hδ, h⟩ := distance_integral_bounds.dist_approx_by_truncation x y hε
  exact ⟨δ, hδ, fun O hO => (h O hO).trans_eq (by rw [← step_projection_distance_preserved])⟩
theorem step_projection_homogeneous (A B : M.Sub Unit) (h : B ≤ A) (c : ℝ≥0) (x : M.F) : step_projection A B h (c • x) = c • step_projection A B h x := by
  rw [step_projection_eq, step_projection_eq]
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  change finite_strict_complete_distance.quotient_subspace_map h Unit ((c • x).step a) = (c • finite_strict_complete_distance.lattice_homomorphism_construction h x).step a
  simp only [step_function_structure_entropy_decomposition_determinant.admissible_smul_unfold, step_function_structure_entropy_decomposition_determinant.scale_step_eq_div, step_function_structure_entropy_decomposition_determinant.const_step_eq_ite, apply_ite (finite_strict_complete_distance.quotient_subspace_map h Unit), finite_strict_complete_distance.map_preserves_top_matroid_filtration_valuation,
    finite_strict_complete_distance.map_preserves_bot_matroid_filtration_valuation, finite_strict_complete_distance.step_commutes_with_lift]
theorem step_projection_additive_approx (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound O ≤ δ →
    dist (step_projection ⊤ O le_top (x ⊞₂ y)) (step_projection ⊤ O le_top x ⊞₂ step_projection ⊤ O le_top y) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := approximation_distance_bound_matrix_step_filtration_foundations x y (ε := ε ^ 2 / (2 * dist x y + 1)) (by positivity)
  refine ⟨δ, hδ, fun O hO => (abs_le_of_sq_le_sq' ?_ hε.le).2⟩
  refine (distance_integral_bounds.midpoint_image_distance_bound (step_projection_lipschitz ⊤ O le_top) (step_projection_homogeneous ⊤ O le_top) x y).trans ?_
  have of_target := h O hO
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)] at of_target
  have short := sub_nonneg.2 (step_projection_lipschitz ⊤ O le_top x y)
  nlinarith [mul_nonneg short short]

def ultrafilter_approximable {I : Type} (𝒰 : Ultrafilter I) {M : I → finite_strict_complete_distance.{0} K} (x : ∀ i, (M i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate_step A) ≤ ε
def limit_structure {I : Type} {𝒰 : Ultrafilter I} {M : I → finite_strict_complete_distance.{0} K} {N : finite_strict_complete_distance.{0} K} (U : finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 M N)
    (x : ∀ i, (M i).F) (y : N.F) : Prop :=
  ∀ A : ℝ → (matroid_structure_entropy_decomposition_determinant_2.Sub_prod fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_2).Sub Unit,
    (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
    ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.hom.app Unit (A b)
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
