module
public import Proofs.step_function_transforms
import Proofs.interval_submodule_maps
import Proofs.indicator_matrix_lattice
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
  hom_map_sup_hom_submodule_lattice_action_3 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), app ι (A ⊔ B) = app ι A ⊔ app ι B
  eval_map_commutes_group_action_estimates : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι), app κ (A.map t) = (app ι A).map t
  minimizer_stability : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, B ≤ A → finite_strict_complete_distance.theta_log_map (app ι A) - finite_strict_complete_distance.theta_log_map (app ι B) ≤ finite_strict_complete_distance.theta_log_map A - finite_strict_complete_distance.theta_log_map B
  hom_map_bot_hom_submodule_lattice_action_3 : ∀ ι [Fintype ι], app ι ⊥ = ⊥
theorem sub_module_morphism_matrix_step_filtration_foundations.module_map_commutes_with_span (π : sub_module_morphism_matrix_step_filtration_foundations M N) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    π.app ι (B.preimage_2 t) ≤ (π.app κ B).preimage_2 t :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 ((π.eval_map_commutes_group_action_estimates t _).symm.trans_le ((π.app κ).mono (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_preimage_map_le t B)))
private theorem sub_module_morphism_matrix_step_filtration_foundations.phi_app_iSup (π : sub_module_morphism_matrix_step_filtration_foundations M N) {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι) :
    π.app ι (⨆ j, A j) = ⨆ j, π.app ι (A j) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  refine Finset.induction_on Finset.univ (by rw [Finset.sup_empty, Finset.sup_empty, π.hom_map_bot_hom_submodule_lattice_action_3]) ?_
  intro j s _ ih
  rw [Finset.sup_insert, Finset.sup_insert, π.hom_map_sup_hom_submodule_lattice_action_3, ih]
private theorem sub_module_morphism_matrix_step_filtration_foundations.module_map_sup_of_le (π : sub_module_morphism_matrix_step_filtration_foundations M N) {J : Type} [Fintype J] {A : J → M.Sub Unit} {A' : J → N.Sub Unit}
    (h : ∀ j, π.app Unit (A j) ≤ A' j) : π.app J (singletons_iInf A) ≤ singletons_iInf A' := by
  unfold singletons_iInf
  exact le_iInf fun j => ((π.app J).mono (iInf_le _ j)).trans
    ((π.module_map_commutes_with_span _ _).trans (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ (h j)))
private theorem sub_module_morphism_matrix_step_filtration_foundations.module_map_preserves_diophantine_form (π : sub_module_morphism_matrix_step_filtration_foundations M N) {k : ℕ} {D : matrix_step_function_data_structure M k} {D' : matrix_step_function_data_structure N k} (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) (e e' : ℕ) :
    π.app _ (D.full_convolution_bound e e') ≤ D'.full_convolution_bound e e' := by
  have hl : D'.product_degree_multiplicative = D.product_degree_multiplicative := by simp only [matrix_step_function_data_structure.product_degree_multiplicative, hg, hR]
  have h_matrix_eq : D'.is_real_vector = D.is_real_vector := by simp only [matrix_step_function_data_structure.is_real_vector, hR]
  unfold matrix_step_function_data_structure.full_convolution_bound
  rw [hl, h_matrix_eq]
  refine (π.module_map_commutes_with_span _ _).trans (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ ?_)
  unfold matrix_step_function_data_structure.shifted_supremum_submodule
  rw [π.phi_app_iSup]
  refine iSup_mono fun i => ?_
  rw [π.eval_map_commutes_group_action_estimates]
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ ?_
  unfold matrix_step_function_data_structure.atom_collection
  refine le_iInf fun v => ((π.app _).mono (iInf_le _ v)).trans ?_
  rw [π.eval_map_commutes_group_action_estimates, hg, hR]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (π.module_map_sup_of_le fun j => hz v _)
private theorem extend_rank_function [Infinite K] {k : ℕ} (D : matrix_step_function_data_structure M k) {R : Fin k → ℕ} (hR : ∀ v, D.R v ≤ R v) :
    ∃ D' : matrix_step_function_data_structure M k, D'.g = D.g ∧ D'.z = D.z ∧ D'.R = R ∧ ∀ p, D'.prime_power_vanishing.box_sum_over_finite_set p = D.prime_power_vanishing.box_sum_over_finite_set p := by
  have hi : ∀ v, is_step_function_matrix_step_filtration_foundations (D.z v) (R v) := fun v => ⟨(D.int v).1,
    top_unique ((D.int v).2.1.ge.trans ((D.z v).anti (by simp [hR v]))),
    eq_bot_iff.2 (((D.z v).anti (by simp [hR v])).trans (D.int v).2.2.le)⟩
  refine ⟨⟨D.g, D.det, D.reduced_matrix_construction, D.z, R, hi⟩, rfl, rfl, rfl, fun p => ?_⟩
  have e := shift_under_embedding D ⟨D.g, D.det, D.reduced_matrix_construction, D.z, R, hi⟩ (Function.Embedding.refl _) 0
    (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by simp))
    (fun w hw => (hw ⟨w, rfl⟩).elim) p 1 one_ne_zero
  rw [one_smul] at e
  rw [e]
  exact step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by simp)
theorem sub_module_morphism_matrix_step_filtration_foundations.module_map_preserves_step_bound [Infinite K] (π : sub_module_morphism_matrix_step_filtration_foundations M N) {k : ℕ} (D : matrix_step_function_data_structure M k) (D' : matrix_step_function_data_structure N k) (hg : D'.g = D.g)
    (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    π.app Unit ((D.prime_power_vanishing.box_sum_over_finite_set p).step a) ≤ (D'.prime_power_vanishing.box_sum_over_finite_set p).step a := by
  obtain ⟨D₁, g₁, z₁, R₁, f₁⟩ := extend_rank_function D (R := fun v => max (D.R v) (D'.R v)) fun v => le_max_left _ _
  obtain ⟨D₂, g₂, z₂, R₂, f₂⟩ := extend_rank_function D' (R := fun v => max (D.R v) (D'.R v)) fun v => le_max_right _ _
  have hi : D₂.property_R_monotone_with_params a = D₁.property_R_monotone_with_params a := by simp only [matrix_step_function_data_structure.property_R_monotone_with_params, matrix_step_function_data_structure.is_real_vector, R₁, R₂]
  rw [← f₁, ← f₂, matrix_step_function_data_structure.step_of_eval_map_decomposition, matrix_step_function_data_structure.step_of_eval_map_decomposition, matrix_step_function_data_structure.div_pow_map_eq_map _ _ hp, matrix_step_function_data_structure.div_pow_map_eq_map _ _ hp, hi,
    π.eval_map_commutes_group_action_estimates]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (π.module_map_preserves_diophantine_form (by rw [g₁, g₂, hg]) (R₂.trans R₁.symm)
    (by simp only [z₁, z₂]; exact hz) _ _)

private theorem sup_of_constant_family_is_pow (ι : Type) [Fintype ι] (A : M.Sub Unit) : (singletons_iInf fun _ : ι => A) = A.pow ι :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => (pi_mem_iff_forall _ x).trans matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow.symm

abbrev e_is_idempotent (A B : M.Sub Unit) (h : B ≤ A) : finite_strict_complete_distance.{0} K := M.tostrict_complete_distance.e_is_idempotent A B h (finite_strict_complete_distance.rel_C_L_finite _ _)
private theorem membership_in_meet_join_decomposition {A B : M.Sub Unit} (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit → M.W) : x ∈ matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule A B (finite_strict_complete_distance.interval_submodule_map h ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ singletons_iInf fun _ => A) ⊔ singletons_iInf fun _ => B).1 := by
  rw [sup_of_constant_family_is_pow, sup_of_constant_family_is_pow]
  exact (congrArg (x ∈ ·.1) (interval_module_maps.proj_interval_up h S)).to_iff.trans interval_module_maps.mem_up_iff
theorem basis_reindex_existence (A B : M.Sub Unit) (h : B ≤ A) : ∃ r : ∀ (ι : Type) [Fintype ι], M.Sub ι →o (e_is_idempotent A B h).Sub ι,
    ∀ ι [Fintype ι] (S : M.Sub ι) (x : ι × Unit → M.W), x ∈ matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule A B (r ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ singletons_iInf fun _ => A) ⊔ singletons_iInf fun _ => B).1 :=
  ⟨fun ι _ => finite_strict_complete_distance.interval_submodule_map h ι, fun _ _ S x => membership_in_meet_join_decomposition h S x⟩
def lift_zmod_equidistribution_approximation (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : M.Sub ι →o (e_is_idempotent A B h).Sub ι :=
  (basis_reindex_existence A B h).choose ι
theorem reindex_eq_standard (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : lift_zmod_equidistribution_approximation A B h ι = finite_strict_complete_distance.interval_submodule_map h ι :=
  OrderHom.ext _ _ <| funext fun S => strict_complete_distance.lift_injective_product_matroid_lift <| matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x =>
    ((basis_reindex_existence A B h).choose_spec ι S x).trans (membership_in_meet_join_decomposition h S x).symm
theorem unit_sub_map_rank_formula (A B : M.Sub Unit) (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι) : finite_strict_complete_distance.theta_log_map (lift_zmod_equidistribution_approximation A B h ι S) =
    finite_strict_complete_distance.theta_log_map (M := M) (S ⊓ singletons_iInf fun _ => A) - finite_strict_complete_distance.theta_log_map (M := M) (S ⊓ singletons_iInf fun _ => B) := by
  rw [reindex_eq_standard]
  exact (finite_strict_complete_distance.interval_rank_subtraction h S).trans (by rw [sup_of_constant_family_is_pow, sup_of_constant_family_is_pow])
theorem reindex_surjective_matrix_step_filtration_foundations (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] :
    Function.Surjective (lift_zmod_equidistribution_approximation A B h ι) :=
  reindex_eq_standard A B h ι ▸ finite_strict_complete_distance.map_is_surjective_matroid_filtration_valuation h
theorem step_function_exists (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : step_function_props fun a => lift_zmod_equidistribution_approximation A B h Unit (x.step a) := by
  rw [reindex_eq_standard]
  exact (finite_strict_complete_distance.lattice_homomorphism_construction h x).step_preserves_path_property
def step_projection (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : (e_is_idempotent A B h).F := (step_function_exists A B h x).to_module_map
theorem quotient_map_eq_standard (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : step_projection A B h x = finite_strict_complete_distance.lattice_homomorphism_construction h x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by rw [step_projection, step_function_props.step_eval_eq, reindex_eq_standard]; rfl)
theorem quotient_norm_decomposition_matrix_step_filtration_foundations (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) :
    (step_projection A B h x).step_mean = fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv A) x - fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv B) x := by
  have : Fact (B ≤ A) := ⟨h⟩
  rw [quotient_map_eq_standard]
  exact (congrArg step_function_structure_entropy_decomposition_determinant.step_mean (interval_module_maps.rel_via_interval_sub_equiv x)).trans
    ((step_function_structure_entropy_decomposition_determinant.map_preserves_mean _ _ _ _).trans (step_function_structure_entropy_decomposition_determinant.val_apply_subtraction B A x))
private theorem quotient_map_isometry (A B : M.Sub Unit) [h : Fact (B ≤ A)] (x y : M.F) :
    dist (step_projection A B h.out x) (step_projection A B h.out y) = dist (step_function_structure_entropy_decomposition_determinant.lift_zmod_equidistribution_approximation B A x) (step_function_structure_entropy_decomposition_determinant.lift_zmod_equidistribution_approximation B A y) := by
  rw [quotient_map_eq_standard, quotient_map_eq_standard]
  exact (congrArg₂ dist (interval_module_maps.rel_via_interval_sub_equiv x) (interval_module_maps.rel_via_interval_sub_equiv y)).trans
    (step_function_structure_entropy_decomposition_determinant.map_preserves_distance_orthogonal_pair_lattice_steps_3 _ _ _ (interval_module_maps.interval_sub_equiv h.out).map_inf _ _)
theorem step_projection_lipschitz (A B : M.Sub Unit) (h : B ≤ A) (x y : M.F) :
    dist (step_projection A B h x) (step_projection A B h y) ≤ dist x y := by
  rw [quotient_map_eq_standard, quotient_map_eq_standard]
  exact ((finite_strict_complete_distance.map_is_lipschitz_matroid_filtration_valuation h).dist_le_mul x y).trans_eq (by simp)
theorem top_quotient_nat_trans_exists (B : M.Sub Unit) :
    ∃ π : sub_module_morphism_matrix_step_filtration_foundations M (e_is_idempotent ⊤ B le_top), ∀ ι [Fintype ι], π.app ι = lift_zmod_equidistribution_approximation ⊤ B le_top ι := by
  have top : ∀ {ι : Type} [Fintype ι] (S : M.Sub ι), S ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.pow ι ⊤ := fun S => by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.pow_top_eq_top_submodule_rank_relation_3]
    exact le_top
  refine ⟨⟨fun ι _ => lift_zmod_equidistribution_approximation ⊤ B le_top ι, fun S T => ?_, fun t S => ?_, fun {ι} _ _ _ hST => ?_, fun ι _ => ?_⟩,
    fun _ _ => rfl⟩
  · simp only [reindex_eq_standard]
    exact finite_strict_complete_distance.map_preserves_join_matroid_filtration_valuation _ (top T)
  · simp only [reindex_eq_standard]
    exact finite_strict_complete_distance.map_map_eq_map _ t (top S)
  · simp only [unit_sub_map_rank_formula, sup_of_constant_family_is_pow, matroid_structure_entropy_decomposition_determinant_4.Sub.pow_top_eq_top_submodule_rank_relation_3, inf_top_eq]
    linarith [finite_strict_complete_distance.rank_monotone_in_naturals (inf_le_inf_right (matroid_structure_entropy_decomposition_determinant_4.Sub.pow ι B) hST)]
  · simp only [reindex_eq_standard]
    exact finite_strict_complete_distance.interval_map_preserves_bot _ ι
theorem bottom_quotient_nat_trans_exists (A : M.Sub Unit) : ∃ π : sub_module_morphism_matrix_step_filtration_foundations (e_is_idempotent A ⊥ bot_le) M,
    ∀ ι [Fintype ι] (S : M.Sub ι), π.app ι (lift_zmod_equidistribution_approximation A ⊥ bot_le ι S) = S ⊓ singletons_iInf fun _ => A := by
  have closure_length_subtraction : ∀ {ι : Type} [Fintype ι] (T : (e_is_idempotent A ⊥ bot_le).Sub ι),
      finite_strict_complete_distance.theta_log_map (interval_module_maps.gen_set_at_j (h := bot_le) T) = finite_strict_complete_distance.theta_log_map T := fun T => by
    conv_rhs => rw [← interval_module_maps.submodule_interval_inverse_left_inv T]
    refine Eq.symm ((finite_strict_complete_distance.interval_rank_subtraction _ _).trans ?_)
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.bot_pow_eq_bot, inf_bot_eq, finite_strict_complete_distance.rank_bot_zero, sub_zero, inf_eq_left.2 (interval_module_maps.val_le_pow_upper T)]
  refine ⟨⟨fun ι _ => ⟨interval_module_maps.gen_set_at_j (h := bot_le), fun _ _ => interval_module_maps.lift_sub_le_iff.2⟩,
    fun S T => interval_module_maps.lift_sub_sup S T, fun t S => ?_, fun _ => ?_, fun ι _ => ?_⟩, fun ι _ S => ?_⟩
  · exact (interval_module_maps.map_matrix_interval_module_maps t S).trans (by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.bot_pow_eq_bot, sup_bot_eq]; rfl)
  · exact (congrArg₂ (· - ·) (closure_length_subtraction _) (closure_length_subtraction _)).le
  · have e := interval_module_maps.of_interval_module_maps (h := (bot_le : (⊥ : M.Sub Unit) ≤ A)) (⊥ : M.Sub ι)
    rwa [finite_strict_complete_distance.interval_map_preserves_bot, bot_inf_eq, matroid_structure_entropy_decomposition_determinant_4.Sub.bot_pow_eq_bot, sup_bot_eq] at e
  · rw [reindex_eq_standard]
    exact (interval_module_maps.of_interval_module_maps _).trans (by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.bot_pow_eq_bot, sup_bot_eq, sup_of_constant_family_is_pow])
theorem quotient_approximates_distance (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, finite_strict_complete_distance.theta_log_map O ≤ δ →
    dist x y ≤ dist (step_projection ⊤ O le_top x) (step_projection ⊤ O le_top y) + ε := by
  obtain ⟨δ, hδ, h⟩ := distance_integral_bounds.approx_truncation_distance x y hε
  refine ⟨δ, hδ, fun O hO => ?_⟩
  have : Fact (O ≤ ⊤) := ⟨le_top⟩
  rw [quotient_map_isometry]
  exact h O ((finite_strict_complete_distance.val_unfold O).trans_le hO)
theorem quotient_map_smul (A B : M.Sub Unit) (h : B ≤ A) (c : ℝ≥0) (x : M.F) : step_projection A B h (c • x) = c • step_projection A B h x :=
  step_function_structure_entropy_decomposition_determinant.ext <| funext fun a => by
    simp only [step_projection, step_function_props.step_eval_eq, step_function_structure_entropy_decomposition_determinant.smul_eq_smul_def, step_function_structure_entropy_decomposition_determinant.scale_step_eq_div]
    split_ifs
    · simp only [step_function_structure_entropy_decomposition_determinant.const_step_eq_ite]
      split_ifs <;> simp only [reindex_eq_standard] <;>
        first | exact finite_strict_complete_distance.interval_map_preserves_top h Unit | exact finite_strict_complete_distance.interval_map_preserves_bot h Unit
    · rfl
theorem quotient_map_approx_addition (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, finite_strict_complete_distance.theta_log_map O ≤ δ →
    dist (step_projection ⊤ O le_top (x ⊞₂ y)) (step_projection ⊤ O le_top x ⊞₂ step_projection ⊤ O le_top y) ≤ ε := by
  have hd : 0 < 2 * dist x y + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := quotient_approximates_distance x y (div_pos (pow_pos hε 2) hd)
  refine ⟨δ, hδ, fun O hO => (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  have hb := distance_integral_bounds.nonexpansive_map_bipyramid_inequality (step_projection_lipschitz ⊤ O le_top) (quotient_map_smul ⊤ O le_top) x y
  have h1 := h O hO
  have h2 := step_projection_lipschitz ⊤ O le_top x y
  have h4 := div_mul_cancel₀ (ε ^ 2) hd.ne'
  nlinarith [mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.2 h1 : _ ≤ ε ^ 2 / _)
    (add_nonneg dist_nonneg dist_nonneg : 0 ≤ dist x y + dist (step_projection ⊤ O le_top x) (step_projection ⊤ O le_top y)),
    div_pos (pow_pos hε 2) hd]

def ultrafilter_approximable {I : Type} (𝒰 : Ultrafilter I) {M : I → finite_strict_complete_distance.{0} K} (x : ∀ i, (M i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).is_rat_trunc A) ≤ ε
def limit_structure {I : Type} {𝒰 : Ultrafilter I} {M : I → finite_strict_complete_distance.{0} K} {N : finite_strict_complete_distance.{0} K} (U : finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M N)
    (x : ∀ i, (M i).F) (y : N.F) : Prop :=
  ∀ A : ℝ → (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_4).Sub Unit,
    (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
    ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.hom.app Unit (A b)
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
