module

public import Proofs.filtration_distance_decomposition
public import Proofs.product_module_homomorphism

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u
open normed_smul_metric_space

theorem step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.dist_equiv {L : Type*} [valued_complete_lattice L] {x x' : step_function_structure_entropy_decomposition_determinant L} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (A : ℝ≥0) :
    dist x' (x'.is_unit_dilation A) = dist x (x.is_unit_dilation A) := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [step_function_structure_entropy_decomposition_determinant.clamp_operator_dist_sq, step_function_structure_entropy_decomposition_determinant.clamp_operator_dist_sq, h.C_measure_equals, integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_neg]

section Lattice
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, valued_complete_lattice (L i)] {N : Type u} [valued_complete_lattice N]
  {x x' : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)}

theorem step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.H_dominates_image (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (h : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (x i) (x' i)) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x' := fun ε hε =>
  (hx ε hε).imp fun A e => e.mono fun i hi => ((h i).dist_equiv A).trans_le hi

theorem step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.ultrafilter_limit_eq_limit (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) :
    step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x' := .approximable_implies_cauchy fun _ hε =>
  ⟨x, hx, (h.eventually_le_const hε).mono fun _ hi => (dist_comm _ _).trans_le hi⟩

namespace valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation
variable (U : valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 L N)
theorem ultrafilter_limit_congr_ultraproduct_limit_completeness_3 (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) :
    U.limit_of_bounded_antitone x = U.limit_of_bounded_antitone x' :=
  dist_eq_zero.1 (tendsto_nhds_unique (U.distance_tendsto hx (hx.ultrafilter_limit_eq_limit h)) h)

theorem limit_respects_relation (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (h : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (x i) (x' i)) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (U.limit_of_bounded_antitone x) (U.limit_of_bounded_antitone x') := by
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, ← (U.ultrafilter_limit_add hx (hx.H_dominates_image h)).2, U.ultrafilter_limit_congr_ultraproduct_limit_completeness_2 (y := fun _ => step_function_structure_entropy_decomposition_determinant.const 0) (.of_forall h),
    (U.ultraprod_const_real 0).2, step_function_structure_entropy_decomposition_determinant.ultrametric_quotient_zero_mk]

theorem limit_respects_submodule_containment (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (hx' : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x') {S : ∀ i, L i}
    (h : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (x i) (x' i) (S i)) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (U.limit_of_bounded_antitone x) (U.limit_of_bounded_antitone x') (U.cls S) := by
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, ← (U.ultraprod_const_map_cls S).2]
  exact tendsto_nhds_unique ((U.inner_product_tendsto (U.ultraprod_const_map_cls S).1 hx).add (U.inner_product_tendsto (U.ultraprod_const_map_cls S).1 hx'))
    (tendsto_const_nhds.congr fun i => Eq.symm (h i))
end valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation
end Lattice

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]

theorem ultraproduct_scalar_commutes {M : finite_strict_complete_distance.{u} R} (x : M.F) (A : ℝ≥0) : (sub_module_finite_indexed ι x).is_unit_dilation A = sub_module_finite_indexed ι (x.is_unit_dilation A) := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, sub_module_step_eq_pow_step, apply_ite (matroid_structure_entropy_decomposition_determinant_2.Sub.pow ι), matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_top, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_bot]

theorem ultraproduct_inf_commutes {M : finite_strict_complete_distance.{u} R} {J : Sort*} (U : J → M.Sub Unit) :
    ((⨅ j, U j).pow ι : M.Sub ι) = ⨅ j, ((U j).pow ι : M.Sub ι) := by
  refine le_antisymm (le_iInf fun j => matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_mono (iInf_le U j)) ?_
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_eq_inf_map]
  refine Finset.le_inf fun i _ => ?_
  rw [comap_iInf_x]
  exact iInf_mono fun j => by rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_eq_inf_map]; exact Finset.inf_le (Finset.mem_univ i)

section Pow
variable {I : Type} {𝒰 : Ultrafilter I} {P : I → finite_strict_complete_distance.{u} R} {N : finite_strict_complete_distance.{u} R} {x : ∀ i, (P i).F}
theorem ultraproduct_preserves_cauchy (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 fun i => sub_module_finite_indexed ι (x i) := fun ε hε => by
  have pos : 0 < √(Fintype.card ι : ℝ) + 1 := by positivity
  obtain ⟨A, hA⟩ := hx (ε / (√(Fintype.card ι : ℝ) + 1)) (by positivity)
  refine ⟨A, hA.mono fun i hi => ?_⟩
  rw [ultraproduct_scalar_commutes]
  refine (step_function_structure_entropy_decomposition_determinant.dist_lipschitz_sqrt_C _ _ _ _ _ _ _).trans ?_
  rw [le_div_iff₀ pos] at hi
  linarith [dist_nonneg (x := x i) (y := (x i).is_unit_dilation A)]

theorem ultrafilter_limit_structure_matroid_filtration_valuation.ultraproduct_limit_commutes (U : ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 P N) (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) :
    sub_module_finite_indexed ι (U.limit_of_bounded_antitone x) = (U.limit_submodule_lattice_hom ι).limit_of_bounded_antitone fun i => sub_module_finite_indexed ι (x i) := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [sub_module_step_eq_pow_step, valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation.ultrafilter_limit_step_eq_iInf _ hx, valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation.ultrafilter_limit_step_eq_iInf _ (ultraproduct_preserves_cauchy hx)]
  simp only [ultraproduct_inf_commutes, ultrafilter_limit_structure_matroid_filtration_valuation.limit_submodule_cls_apply, sub_module_step_eq_pow_step, U.card_scaling]
end Pow

theorem submodule_morphism.ultraproduct_distance_inequality {M N : finite_strict_complete_distance.{u} R} {d : submodule_morphism M N} {V : M.F} {V' : N.F} (H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map V) V')
    (step_bound_transfer : ∀ x, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (d.to_module_map V) V' (d.to_module_map x)) (up_n_eq_low_iff : ∀ x, inner_product_form (d.to_module_map x) (d.to_module_map V) = inner_product_form x V) (x y : M.F)
    (t : ℝ≥0) : dist (d.to_module_map x) (d.to_module_map y) ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  have box : ∀ z, d.to_module_map (z ⊞₂ t • V) = d.to_module_map z ⊞₂ t • d.to_module_map V := fun z => by
    rw [d.smul_preserves_sup, d.group_action_smul_linear]
    rw [d.group_action_smul_linear, bregman_smul_right, bregman_smul_right, up_n_eq_low_iff]
  rw [← (H_dominates_image.smul t).shift_isometry (H_dominates_image.mirror_smul_pair (step_bound_transfer x) t) (H_dominates_image.mirror_smul_pair (step_bound_transfer y) t), ← box, ← box]
  simpa using d.projection_is_lipschitz_one.dist_le_mul _ _

theorem translation_distance_tendsto_inf {M : finite_strict_complete_distance.{u} R} (V x y : M.F) : Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y))
    atTop (𝓝 (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V))) := by
  simp only [add2_comm _ x, add2_comm _ y]
  exact tendsto_atTop_ciInf (dist_translation_antitone V x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

section Limit
variable {M N : finite_strict_complete_distance.{u} R} {I : Type} {𝒰 : Ultrafilter I} {C : I → M.filtration_x} (U : ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 (fun i => (C i).full_step_window_sub) N)
  {V : M.F} {v : ∀ i, Fin (C i).n → ℝ}
  (of_target : Tendsto (fun i => dist ((C i).step_chart_map V) ((C i).stepFunction_of_vec (v i))) 𝒰 (𝓝 0))
include of_target

theorem cauchy_of_coordinate_selection : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 fun i => (C i).stepFunction_of_vec (v i) :=
  (ultrafilter_limit_structure_matroid_filtration_valuation.product_of_module_elements_is_bounded (fun i => (C i).map_gen_x) V).ultrafilter_limit_eq_limit of_target

theorem cauchy_of_negated_coordinate_selection : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 fun i => (C i).stepFunction_of_vec fun j => -v i j :=
  (cauchy_of_coordinate_selection of_target).H_dominates_image fun i => (C i).stepFunction_neg_pair (v i)

theorem ultrafilter_limit_structure_matroid_filtration_valuation.ultraproduct_limit_vector_identity : (U.map_gen_x fun i => (C i).map_gen_x).to_module_map V = U.limit_of_bounded_antitone fun i => (C i).stepFunction_of_vec (v i) :=
  (U.to_submodule_morphism_coe _ V).trans ((U.limit_submodule_lattice_hom Unit).ultrafilter_limit_congr_ultraproduct_limit_completeness_3 (ultrafilter_limit_structure_matroid_filtration_valuation.product_of_module_elements_is_bounded _ V) of_target)

theorem ultrafilter_limit_structure_matroid_filtration_valuation.ultraproduct_submodule_containment_pair (S : M.Sub ι) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (sub_module_finite_indexed ι ((U.map_gen_x fun i => (C i).map_gen_x).to_module_map V))
    (sub_module_finite_indexed ι (U.limit_of_bounded_antitone fun i => (C i).stepFunction_of_vec fun j => -v i j)) ((U.map_gen_x fun i => (C i).map_gen_x).full_step_window_sub ι S) := by
  rw [U.ultraproduct_limit_vector_identity of_target, U.ultraproduct_limit_commutes (cauchy_of_coordinate_selection of_target), U.ultraproduct_limit_commutes (cauchy_of_negated_coordinate_selection of_target)]
  exact (U.limit_submodule_lattice_hom ι).limit_respects_submodule_containment (ultraproduct_preserves_cauchy (cauchy_of_coordinate_selection of_target)) (ultraproduct_preserves_cauchy (cauchy_of_negated_coordinate_selection of_target))
    fun i => (C i).symmetric_pair_satisfies_property (v i) S

theorem ultrafilter_limit_structure_matroid_filtration_valuation.step_function_property (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) :
    isometric_submodule_morphism (U.map_gen_x fun i => (C i).map_gen_x) V (U.limit_of_bounded_antitone fun i => (C i).stepFunction_of_vec fun j => -v i j) := by
  have membership_implies_cauchy := ultrafilter_limit_structure_matroid_filtration_valuation.product_of_module_elements_is_bounded (𝒰 := 𝒰) fun i => (C i).map_gen_x
  have H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((U.map_gen_x fun i => (C i).map_gen_x).to_module_map V) (U.limit_of_bounded_antitone fun i => (C i).stepFunction_of_vec fun j => -v i j) := by
    rw [U.ultraproduct_limit_vector_identity of_target]
    exact (U.limit_submodule_lattice_hom Unit).limit_respects_relation (cauchy_of_coordinate_selection of_target) fun i => (C i).stepFunction_neg_pair (v i)
  have step_bound_transfer : ∀ x, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate ((U.map_gen_x fun i => (C i).map_gen_x).to_module_map V) (U.limit_of_bounded_antitone fun i => (C i).stepFunction_of_vec fun j => -v i j)
      ((U.map_gen_x fun i => (C i).map_gen_x).to_module_map x) := fun x a => by
    rw [U.ultraproduct_limit_vector_identity of_target]
    exact (U.limit_submodule_lattice_hom Unit).limit_respects_submodule_containment (cauchy_of_coordinate_selection of_target) (cauchy_of_negated_coordinate_selection of_target)
      fun i => (C i).symmetric_pair_satisfies_property_unit (v i) (x.step a)
  have up_n_eq_low_iff : ∀ x, inner_product_form ((U.map_gen_x fun i => (C i).map_gen_x).to_module_map x) ((U.map_gen_x fun i => (C i).map_gen_x).to_module_map V) = inner_product_form x V :=
    fun x => by
      rw [U.to_submodule_morphism_coe, U.to_submodule_morphism_coe]
      exact tendsto_nhds_unique ((U.limit_submodule_lattice_hom Unit).inner_product_tendsto (membership_implies_cauchy x) (membership_implies_cauchy V))
        (tendsto_const_nhds.congr fun i => ((C i).distance_invariant_under_filtration_projection (hC i) x).symm)
  refine ⟨H_dominates_image, step_bound_transfer, up_n_eq_low_iff, fun x y => ?_⟩
  convert translation_distance_tendsto_inf V x y using 2
  refine le_antisymm (le_ciInf (submodule_morphism.ultraproduct_distance_inequality H_dominates_image step_bound_transfer up_n_eq_low_iff x y)) ?_
  rw [U.to_submodule_morphism_coe, U.to_submodule_morphism_coe]
  exact ge_of_tendsto' ((U.limit_submodule_lattice_hom Unit).distance_tendsto (membership_implies_cauchy x) (membership_implies_cauchy y)) fun i => (C i).inf_dist_le_proj_dist (hC i) x y
end Limit

theorem invariant_vector_ultraproduct_existence (M : finite_strict_complete_distance.{u} R) (V : M.F) {G : Type} [Group G] (a : group_action_on_matroid G M)
    (hV : ∀ g, a.to_module_map g V = V) : ∃ (C : ℕ → M.filtration_x) (𝒰 : Ultrafilter ℕ) (N : finite_strict_complete_distance.{u} R)
      (U : ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 (fun i => (C i).full_step_window_sub) N) (V' : N.F) (b : group_action_on_matroid G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      isometric_submodule_morphism (U.map_gen_x fun i => (C i).map_gen_x) V V' ∧ (U.map_gen_x fun i => (C i).map_gen_x).equivariant_submodule_morphism a b ∧
      (∀ g, b.to_module_map g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (sub_module_finite_indexed ι ((U.map_gen_x fun i => (C i).map_gen_x).to_module_map V)) (sub_module_finite_indexed ι V')
        ((U.map_gen_x fun i => (C i).map_gen_x).full_step_window_sub ι S) := by
  choose C v hC lt using fun i : ℕ => approx_by_chain_vector V (Nat.one_div_pos_of_nat (α := ℝ) (n := i))
  have le : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have of_target : Tendsto (fun i => dist ((C i).step_chart_map V) ((C i).stepFunction_of_vec (v i))) (hyperfilter ℕ) (𝓝 0) :=
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (lt i).le) tendsto_one_div_add_atTop_nhds_zero_nat).mono_left le
  obtain ⟨N, ⟨U⟩⟩ := exists_nonempty_module_structure (hyperfilter ℕ) (fun i => (C i).full_step_window_sub) M.top_val fun i => (C i).map_gen_x.top_val.le
  have fix : ∀ i g j, (a.hom g).app Unit ((C i).c j) = (C i).c j := fun i g j => by
    rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [(a.hom g).hom_map_top_hom_submodule_lattice_action_2, (a.hom g).hom_map_bot_hom_submodule_lattice_action_2, congrArg (·.step t) (hV g)]
  choose b r_equivariance_under_sl2z lift using fun i => (C i).exists_action_lift a (fix i)
  obtain ⟨β, hβ⟩ := U.exists_group_action_lift_single b
  refine ⟨C, hyperfilter ℕ, N, U, _, β, hC, le, U.step_function_property of_target hC, U.group_action_compat_with_product_hom _ r_equivariance_under_sl2z hβ, fun g => ?_,
    fun ι _ => U.ultraproduct_submodule_containment_pair of_target⟩
  rw [U.map_commutes_with_ultrafilter_limit (fun i => (b i).hom_is_group_hom g) (hβ g Unit) (cauchy_of_negated_coordinate_selection of_target)]
  exact congrArg U.limit_of_bounded_antitone (funext fun i => (C i).group_action_fixes_transformed_vector (fix i) (lift i) g _)
end finite_strict_complete_distance

end entropy_decomposition_determinant
