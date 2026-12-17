module

public import Proofs.step_norm_seminorm
public import Proofs.cover_quotient_matroid
public import Proofs.empty_module_7
public import Proofs.sign_function_integral

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_4
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Sub.monotone_in_sub_submodule_rank_support (f : M.algEndoSubalgebra) {A B : M.Sub ι} (h : A ≤ B) : A.sub_map_by_endomorphism f ≤ B.sub_map_by_endomorphism f :=
  Submodule.map_mono (f := LinearMap.compLeft f.1 ι) h

def Sub.filter_structure_shift_lift_convexity (f : Module.End R M.W) (S : M.Sub ι) : Prop := ∀ x ∈ S.1, (fun i => f (x i)) ∈ S.1

omit [Fintype κ] in
theorem matrix_vector_commutes_with_endomorphism (f : Module.End R M.W) (t : Matrix κ ι R) (x : ι → M.W) :
    multiplicative_action_instance M.W t (fun i => f (x i)) = fun k => f (multiplicative_action_instance M.W t x k) := by
  funext k
  simp [mulVec_apply_x, map_sum, map_smul]

theorem sub_module_closure_inductive.u_range_countable {𝒰 : Set (M.Sub Unit)} {f : Module.End R M.W} (h : ∀ U ∈ 𝒰, U.filter_structure_shift_lift_convexity f)
    {S : M.Sub ι} (hS : sub_module_closure_inductive 𝒰 ι S) : S.filter_structure_shift_lift_convexity f := by
  induction hS with
  | gen hU => exact h _ hU
  | bot ι => simp_all [Sub.filter_structure_shift_lift_convexity, Submodule.mem_bot, funext_iff]
  | inf _ _ hA hB => exact fun x hx => ⟨hA x hx.1, hB x hx.2⟩
  | sup _ _ hA hB =>
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    simpa [Pi.add_def] using Submodule.add_mem_sup (hA a ha) (hB b hb)
  | map t _ hA => exact fun _ ⟨y, hy, e⟩ => e ▸ ⟨_, hA y hy, matrix_vector_commutes_with_endomorphism f t y⟩
  | comap t _ hB => exact fun x hx => by simpa [matrix_vector_commutes_with_endomorphism] using hB _ hx

theorem Sub.idempotent_decomposition_iff_invariant {e : M.algEndoSubalgebra} (he : e * e = e) (S : M.Sub ι) :
    S = (S ⊓ Sub.sub_map_by_endomorphism e ⊤) ⊔ (S ⊓ Sub.sub_map_by_endomorphism (1 - e) ⊤) ↔ S.filter_structure_shift_lift_convexity e.1 := by
  rw [← idempotent_decomposition_of_submodule he S]
  exact ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hy⟩ => hy ▸ h x hx⟩
end matroid_structure_entropy_decomposition_determinant_4

namespace finite_strict_complete_distance
open normed_smul_metric_space matroid_structure_entropy_decomposition_determinant_4
variable {R : Type} [CommRing R] {M N : finite_strict_complete_distance.{u} R} {ι : Type} [Fintype ι]

theorem rank_preserved_under_injective_map_matroid_filtration_valuation_3 {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (hf : Function.Injective f.1) (S : M.Sub Unit) :
    theta_log_map (S.sub_map_by_endomorphism f : M.Sub Unit) = theta_log_map S := by
  have hk : matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_by_endomorphism f (⊥ : M.Sub Unit) = ⊥ := by
    ext x
    simp [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_comap_algEndo, funext_iff, map_eq_zero_iff _ hf, Submodule.mem_bot]
  rw [rank_decompose_via_hom f S, hk, inf_bot_eq, rank_bot_zero, add_zero]

private theorem isometry_fixed_points_characterization {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : preserves_length φ)
    (happ : ∀ A : M.Sub Unit, φ.app Unit A = A.sub_map_by_endomorphism f) (y : M.F) :
    lift_filter_from_submodule φ (hφ Unit) y = y ↔ ∀ a, (y.step a).filter_structure_shift_lift_convexity f.1 := by
  constructor
  · intro hy a x hx
    rw [← hy, isometry_step_commutes, happ]
    exact ⟨x, hx, rfl⟩
  · refine fun H => step_function_structure_entropy_decomposition_determinant.step_eq_on_dense_implies_eq dense_univ fun a _ => ?_
    rw [isometry_step_commutes, happ]
    exact eq_of_le_of_not_lt (fun _ ⟨x, hx, hy⟩ => hy ▸ H a x hx) fun hlt =>
      (val_strictMono_x hlt).ne (happ _ ▸ hφ Unit _)

private theorem inverse_linear_map_of_bijective {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (hf : Function.Bijective f.1) :
    M.tomatroid_structure_entropy_decomposition_determinant_4.graph_of_linear_map_algebraic_endomorphism_submodule (LinearEquiv.ofBijective f.1 hf).symm.toLinearMap := by
  refine ⟨((matroid_structure_entropy_decomposition_determinant_4.section_agrees_on_neighborhood f).preimage_2 (ite_choice R Sum.swap)).1, ((matroid_structure_entropy_decomposition_determinant_4.section_agrees_on_neighborhood f).preimage_2 (ite_choice R Sum.swap)).2,
    fun x => ?_⟩
  change multiplicative_action_instance M.W (ite_choice R Sum.swap) x ∈ (matroid_structure_entropy_decomposition_determinant_4.section_agrees_on_neighborhood f).1 ↔ _
  rw [matroid_structure_entropy_decomposition_determinant_4.mem_affine_chart_iff, reindex_map_apply_eq_comp]
  simp [LinearEquiv.eq_symm_apply, eq_comm]

private def unit_of_bijective_linear_map {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (hf : Function.Bijective f.1) : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ where
  val := f
  inv := ⟨_, inverse_linear_map_of_bijective hf⟩
  val_inv := Subtype.ext (LinearMap.ext (LinearEquiv.ofBijective f.1 hf).apply_symm_apply)
  inv_val := Subtype.ext (LinearMap.ext (LinearEquiv.ofBijective f.1 hf).symm_apply_apply)

theorem exists_isometry_with_fixed_points {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (hf : Function.Bijective f.1) :
    ∃ φ : M.F → M.F, Isometry φ ∧ ∀ y, φ y = y ↔ ∀ a, (y.step a).filter_structure_shift_lift_convexity f.1 := by
  obtain ⟨φ, hφ, happ⟩ := finite_strict_complete_distance.exists_hom_extending_unit_action (unit_of_bijective_linear_map hf)
  exact ⟨lift_filter_from_submodule φ (hφ Unit), map_is_isometry_matroid_filtration_valuation _ _, isometry_fixed_points_characterization hφ (happ Unit)⟩

private theorem span_preserved_under_hom {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)} {φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4}
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : sub_module_closure_inductive 𝒰 ι S) : sub_module_closure_inductive 𝒱 ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact sub_module_closure_inductive.gen (h _ hU)
  | bot κ => exact map_bot (φ.app κ) ▸ sub_module_closure_inductive.bot κ
  | inf _ _ hA hB => simpa only [InfHomClass.map_inf] using sub_module_closure_inductive.inf hA hB
  | sup _ _ hA hB => simpa only [SupHomClass.map_sup] using sub_module_closure_inductive.sup hA hB
  | map t _ hA => exact φ.eval_map_commutes_group_action_estimates t _ ▸ sub_module_closure_inductive.map t hA
  | comap t _ hB => exact φ.reindex_t_app t _ ▸ sub_module_closure_inductive.comap t hB

private theorem hom_fixes_generated_submodule {𝒰 : Set (M.Sub Unit)} {φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4}
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U)
    {S : M.Sub ι} (hS : sub_module_closure_inductive 𝒰 ι S) : φ.app ι S = S := by
  induction hS with
  | gen hU => exact h _ hU
  | bot κ => exact (φ.app κ).map_bot'
  | inf _ _ hA hB => simp [hA, hB]
  | sup _ _ hA hB => simp [hA, hB]
  | map t _ hA => exact (φ.eval_map_commutes_group_action_estimates t _).trans (congrArg _ hA)
  | comap t _ hB => exact (φ.reindex_t_app t _).trans (congrArg _ hB)

section compatible_subring_structure
variable {𝒰 𝒰' : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}

theorem generated_submodule_in_closure_matroid_filtration_valuation_3 {S : M.Sub ι} (h : sub_module_closure_inductive 𝒰 ι S) : S ∈ M.compatible_subring_structure 𝒰 ι := cover_membership_implies_cover_op h

theorem approximation_implies_closure_membership {S : M.Sub ι} (h : ∀ ε > 0, ∃ T ∈ M.compatible_subring_structure 𝒰 ι, valued_lattice.D1_lt_d S T < ε) : S ∈ M.compatible_subring_structure 𝒰 ι :=
  compatible_subring_structure.root_map_closed_map h

theorem mulSet_mono (h : 𝒰 ⊆ 𝒰') : M.compatible_subring_structure 𝒰 ι ⊆ M.compatible_subring_structure 𝒰' ι :=
  compatible_subring_structure.mono fun _ hU => cover_membership_implies_cover_op (sub_module_closure_inductive.gen (h hU))

variable {φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : ∀ S : M.Sub ι, theta_log_map (M := N) (φ.app ι S) = theta_log_map S)
include hφ

theorem hom_distance_nonexpanding (S T : M.Sub ι) :
    valued_lattice.D1_lt_d (L := N.Sub ι) (φ.app ι S) (φ.app ι T) ≤ valued_lattice.D1_lt_d S T := by
  simp only [valued_lattice.D1_lt_d, val_unfold, ← map_sup (φ.app ι), ← map_inf (φ.app ι), hφ, le_refl]

theorem hom_maps_closure_to_closure (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : S ∈ M.compatible_subring_structure 𝒰 ι) :
    φ.app ι S ∈ N.compatible_subring_structure 𝒱 ι := by
  intro ε hε
  obtain ⟨B, hB, hd⟩ := hS ε hε
  exact ⟨_, span_preserved_under_hom h hB, (hom_distance_nonexpanding hφ S B).trans_lt hd⟩
end compatible_subring_structure

theorem hom_fixes_closure_element {𝒰 : Set (M.Sub Unit)} {φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4}
    (hφ : ∀ S : M.Sub ι, theta_log_map (φ.app ι S) = theta_log_map S)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : S ∈ M.compatible_subring_structure 𝒰 ι) : φ.app ι S = S := by
  refine valued_lattice.edist_eq_zero_implies_eq
    (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (valued_lattice.dist_nonneg_modular_lattice_metric _ _))
  obtain ⟨B, hB, hd⟩ := hS (ε / 2) (by positivity)
  have h1 := hom_fixes_generated_submodule h hB ▸ hom_distance_nonexpanding hφ S B
  linarith [valued_lattice.edist_triangle_inequality (φ.app ι S) B S, valued_lattice.dist_comm_modular_lattice_metric_3 B S]

private theorem approximation_implies_exact_decomposition {A B S : M.Sub ι}
    (h : ∀ ε > 0, ∃ T : M.Sub ι, T = (T ⊓ A) ⊔ (T ⊓ B) ∧ valued_lattice.D1_lt_d S T < ε) :
    S = (S ⊓ A) ⊔ (S ⊓ B) := by
  refine valued_lattice.edist_eq_zero_implies_eq
    (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (valued_lattice.dist_nonneg_modular_lattice_metric _ _))
  obtain ⟨T, hT, hd⟩ := h (ε / 3) (by positivity)
  have k := hT.symm ▸ valued_lattice.four_element_inequality (S ⊓ A) (T ⊓ A) (S ⊓ B) (T ⊓ B)
  linarith [valued_lattice.dist_nonneg_modular_lattice_metric (S ⊓ A ⊓ (S ⊓ B)) (T ⊓ A ⊓ (T ⊓ B)), valued_lattice.dist_inf_le S T A,
    valued_lattice.dist_inf_le S T B, valued_lattice.edist_triangle_inequality S T ((S ⊓ A) ⊔ (S ⊓ B)),
    valued_lattice.dist_comm_modular_lattice_metric_3 T ((S ⊓ A) ⊔ (S ⊓ B))]

section good_matrix_predicate
variable {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (hm : x.step_mean = 0)
include h hm

theorem le_characterization_by_edges : ∃ E : Set M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra, (∀ e ∈ E, e * e = e) ∧
    ∀ S : M.Sub Unit, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' S ↔ ∀ e ∈ E, S.filter_structure_shift_lift_convexity e.1 := by
  refine ⟨Set.range fun p : {a // x.measure_m_equals_opaque_constant {a} = 0} => (idempotent_step_decomposition h p.1 p.2).choose,
    Set.forall_mem_range.2 fun p => (idempotent_step_decomposition h p.1 p.2).choose_spec.1, fun S => ?_⟩
  rw [bilinear_form_tau_equivalence h hm S, Set.forall_mem_range, Subtype.forall]
  refine forall₂_congr fun a ha => ?_
  obtain ⟨he, h1, h2⟩ := (idempotent_step_decomposition h a ha).choose_spec
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.idempotent_decomposition_iff_invariant he, h1, h2]

theorem relation_closed_under_generated_sub {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' U)
    {S : M.Sub Unit} (hS : S ∈ M.compatible_subring_structure 𝒰 Unit) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' S := by
  rw [bilinear_form_tau_equivalence h hm]
  intro a ha
  refine approximation_implies_exact_decomposition fun ε hε => ?_
  obtain ⟨B, hB, hd⟩ := hS ε hε
  have hk := le_from_cover h h𝒰 hB
  rw [coe_unit_id, coe_unit_id] at hk
  exact ⟨B, (bilinear_form_tau_equivalence h hm B).1 hk a ha, hd⟩
end good_matrix_predicate

private theorem idempotent_linear_product_identity {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {e : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}
    (he : e * e = e) {a b : K} (h : a + b + a * b = 0) : (1 + a • e) * (1 + b • e) = 1 := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul, he]
  linear_combination (norm := module) h • e

private def unit_from_idempotent {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} (e : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (he : e * e = e)
    {α : K} (h₀ : α ≠ 0) : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ where
  val := 1 + (α - 1) • e
  inv := 1 + (α⁻¹ - 1) • e
  val_inv := idempotent_linear_product_identity he (by field_simp; ring)
  inv_val := idempotent_linear_product_identity he (by field_simp; ring)

private theorem unit_scaling_preserves_membership_matroid_filtration_valuation {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {e : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}
    (he : e * e = e) {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1) (S : M.Sub Unit) :
    S.filter_structure_shift_lift_convexity (unit_from_idempotent e he h₀).1.1 ↔ S.filter_structure_shift_lift_convexity e.1 := by
  refine forall₂_congr fun x hx => Iff.trans ?_
    ((S.1.add_mem_iff_right hx).trans (S.1.smul_mem_iff (sub_ne_zero.2 h₁)))
  convert Iff.rfl using 2
  ext
  simp [unit_from_idempotent]

theorem proj_preserves_relation {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1)
    {n n' m m' y : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hn : n.step_mean = 0) (hm : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair m m')
    (km : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' m) (h_orthogonal_all_2 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' m')
    (period_domain_implies_product_expansion : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' y) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (katet_metric_space.proj {z | valid_params_probabilistic_independence_bounds m m' z} y) := by
  obtain ⟨E, hE, desc_factor⟩ := le_characterization_by_edges h hn
  have hK := relation_set_is_compact hm
  refine fun a => (desc_factor _).2 fun e he => ?_
  obtain ⟨φ, hφ, happ⟩ := finite_strict_complete_distance.exists_hom_extending_unit_action (unit_from_idempotent e (hE e he) h₀)
  have fix : ∀ z : M.F, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' z → lift_filter_from_submodule φ (hφ Unit) z = z := fun z hz =>
    (isometry_fixed_points_characterization hφ (happ Unit) z).2 fun b =>
      (unit_scaling_preserves_membership_matroid_filtration_valuation (hE e he) h₀ h₁ _).2 ((desc_factor _).1 (hz b) e he)
  have transcendence_rank_axioms_bundle : lift_filter_from_submodule φ (hφ Unit) (katet_metric_space.proj {z | valid_params_probabilistic_independence_bounds m m' z} y) ∈ {z | valid_params_probabilistic_independence_bounds m m' z} := by
    show fin_sum_inclusion _ m + fin_sum_inclusion _ m' = 0
    rw [← fix m km, ← fix m' h_orthogonal_all_2, map_preserves_distance_matroid_filtration_valuation, map_preserves_distance_matroid_filtration_valuation, fix m km, fix m' h_orthogonal_all_2]
    exact katet_metric_space.proj_mem hK y
  have d := fix y period_domain_implies_product_expansion ▸ (map_is_isometry_matroid_filtration_valuation φ (hφ Unit)).dist_eq y (katet_metric_space.proj {z | valid_params_probabilistic_independence_bounds m m' z} y)
  exact (unit_scaling_preserves_membership_matroid_filtration_valuation (hE e he) h₀ h₁ _).1 <|
    ((isometry_fixed_points_characterization hφ (happ Unit)) _).1 (katet_metric_space.proj_unique_by_distance hK transcendence_rank_axioms_bundle d.le) a
end finite_strict_complete_distance

end entropy_decomposition_determinant
