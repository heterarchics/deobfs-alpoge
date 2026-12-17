module

public import Proofs.quotient_chain_approx
public import Proofs.ultrapower_hom_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u
open normed_smul_metric_space

theorem step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.trunc_dist_sq_bound {L : Type*} [valued_complete_lattice L] {x x' : step_function_structure_entropy_decomposition_determinant L} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (A : ℝ≥0) :
    dist x' (x'.is_rat_trunc A) = dist x (x.is_rat_trunc A) := by
  have e : ∀ z : step_function_structure_entropy_decomposition_determinant L, dist z (z.is_rat_trunc A) = √(∫ a, (max (|a| - A) 0) ^ 2 ∂z.measure_m_equals_opaque_constant) := fun z => by
    rw [← step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared, Real.sqrt_sq dist_nonneg]
  rw [e, e, h.measure_m_equals_opaque_constant, integral_map measurable_neg.aemeasurable (by fun_prop)]
  simp [abs_neg]

section Lattice
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, valued_complete_lattice (L i)] {N : Type u} [valued_complete_lattice N]
  {x x' : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)}

theorem step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.weight_inverse_exists (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (h : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (x i) (x' i)) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x' :=
  fun ε hε => (hx ε hε).imp fun _ hA => hA.mono fun i hi => by rwa [(h i).trunc_dist_sq_bound]

theorem step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.cauchy_of_tendsto_zero_dist (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x)
    (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x' :=
  step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.bounded_of_approximable fun _ hε =>
    ⟨x, hx, (h.eventually (ge_mem_nhds hε)).mono fun _ hi => by rwa [dist_comm]⟩

namespace valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation
variable (U : valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 L N)

theorem limit_eq_under_tendsto_zero (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x)
    (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) : U.ultralimit x = U.ultralimit x' :=
  dist_eq_zero.1 (tendsto_nhds_unique (U.lift_distance_convergence hx (hx.cauchy_of_tendsto_zero_dist h)) h)

theorem ultrapower_respects_relation (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (h : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (x i) (x' i)) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (U.ultralimit x) (U.ultralimit x') := by
  have e := (U.lim_add_x hx (hx.weight_inverse_exists h)).2
  rw [show (fun i => x i ⊞₂ x' i) = fun i => (step_function_structure_entropy_decomposition_determinant.const 0 : step_function_structure_entropy_decomposition_determinant (L i)) from
    funext fun i => (h i).trans step_function_structure_entropy_decomposition_determinant.zero_eq_const_zero, (U.constant_seq_converges 0).2, ← step_function_structure_entropy_decomposition_determinant.zero_eq_const_zero] at e
  exact e.symm

theorem relation_preserved_by_limit (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (hx' : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x') {S : ∀ i, L i}
    (h : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (x i) (x' i) (S i)) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (U.ultralimit x) (U.ultralimit x') (U.cls S) := by
  obtain ⟨hS, hS'⟩ := U.ultrafilter_limit_of_constant_family S
  have t := (U.binary_op_continuous hS hx).add (U.binary_op_continuous hS hx')
  rw [hS'] at t
  exact tendsto_nhds_unique t (tendsto_const_nhds.congr fun i => Eq.symm (h i))
end valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation
end Lattice

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]

theorem trunc_commutes_with_map {M : finite_strict_complete_distance.{u} R} (x : M.F) (A : ℝ≥0) :
    (rank_of_pow_sub_def ι x).is_rat_trunc A = rank_of_pow_sub_def ι (x.is_rat_trunc A) :=
  step_function_structure_entropy_decomposition_determinant.step_eq_on_dense_implies_eq dense_univ fun a _ => by
    simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, sub_module_step_eq_pow_step]
    split_ifs <;> simp

theorem infimum_pow_commutes {M : finite_strict_complete_distance.{u} R} {J : Sort*} (U : J → M.Sub Unit) :
    ((⨅ j, U j).pow ι : M.Sub ι) = ⨅ j, ((U j).pow ι : M.Sub ι) := by
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_unit_pow_eq_inf_comap, finite_strict_complete_distance.comap_inf_commutes, Finset.inf_eq_iInf, Finset.mem_univ, iInf_true]
  exact iInf_comm

section Pow
variable {I : Type} {𝒰 : Ultrafilter I} {P : I → finite_strict_complete_distance.{u} R} {N : finite_strict_complete_distance.{u} R} {x : ∀ i, (P i).F}

theorem ultrafilter_limit_pointwise_map (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 fun i => rank_of_pow_sub_def ι (x i) := by
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (√(Fintype.card ι) + 1)) (div_pos hε (by positivity))
  refine ⟨A, hA.mono fun i hi => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hi
  rw [trunc_commutes_with_map]
  refine (step_function_structure_entropy_decomposition_determinant.dist_lipschitz_sqrt _ _ _ _ _ _ _).trans ?_
  nlinarith [dist_nonneg (x := x i) (y := (x i).is_rat_trunc A)]

theorem ultraproduct_module_structure_matroid_filtration_valuation.ultraproduct_eval_commutes_with_map (U : ultraproduct_module_structure_matroid_filtration_valuation 𝒰 P N) (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) :
    rank_of_pow_sub_def ι (U.ultralimit x) = (U.ultraproduct_submodule_lattice_hom ι).ultralimit fun i => rank_of_pow_sub_def ι (x i) :=
  step_function_structure_entropy_decomposition_determinant.step_eq_on_dense_implies_eq dense_univ fun a _ => by
    simp only [finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation.ultralimit, sub_module_step_eq_pow_step, (U.ultraproduct_submodule_lattice_hom Unit).ultralimit_step_eq hx,
      (U.ultraproduct_submodule_lattice_hom ι).ultralimit_step_eq (ultrafilter_limit_pointwise_map hx), infimum_pow_commutes, ultraproduct_module_structure_matroid_filtration_valuation.limit_submodule_cls_apply, ← U.card_power_lower_bound]
end Pow

theorem chain_transfer_class.dist_ineq_under_dominating_map {M N : finite_strict_complete_distance.{u} R} {d : chain_transfer_class M N} {V : M.F} {V' : N.F}
    (weight_inverse_exists : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map V) V') (transitive_via : ∀ x, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (d.to_module_map V) V' (d.to_module_map x))
    (invariant_2 : ∀ x, fin_sum_inclusion (d.to_module_map x) (d.to_module_map V) = fin_sum_inclusion x V) (x y : M.F) (t : ℝ≥0) :
    dist (d.to_module_map x) (d.to_module_map y) ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  have hb : ∀ z, d.to_module_map (z ⊞₂ t • V) = d.to_module_map z ⊞₂ t • d.to_module_map V := fun z => by
    rw [← d.equivariant_map_smul]
    exact d.equivariant_map_additive (by rw [d.equivariant_map_smul, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, invariant_2])
  rw [← (weight_inverse_exists.smul t).shift_preserves_distance_orthogonal_shift_algebra (weight_inverse_exists.mirror_smul_pair (transitive_via x) t) (weight_inverse_exists.mirror_smul_pair (transitive_via y) t), ← hb,
    ← hb]
  simpa using d.determinant_lipschitz_one.dist_le_mul (x ⊞₂ t • V) (y ⊞₂ t • V)

theorem tendsto_dist_along_ray_to_infimum {M : finite_strict_complete_distance.{u} R} (V x y : M.F) :
    Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y)) atTop
      (𝓝 (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V))) := by
  exact (tendsto_atTop_ciInf (antitone_dist_along_ray_normed_cone_structure V x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩
    ).congr fun r => by rw [op_commutativity x, op_commutativity y]

private theorem ultrafilter_limit_of_evaluations {I : Type} {𝒰 : Ultrafilter I} {M : finite_strict_complete_distance.{u} R} (C : I → M.filtration_x)
    (x : M.F) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 fun i => (C i).chain_module_map x :=
  step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.bounded_of_constant_measure (μ := x.measure_m_equals_opaque_constant) (Eventually.of_forall fun i => by
    rw [← filtration_x.cone_map_eq_cofinite_map]; exact chain_transfer_class.determinant_preserves_first_component _ x)

section Limit
variable {M N : finite_strict_complete_distance.{u} R} {I : Type} {𝒰 : Ultrafilter I} {C : I → M.filtration_x}
  (U : ultraproduct_module_structure_matroid_filtration_valuation 𝒰 (fun i => (C i).to_onnf_abbrev) N) {V : M.F} {v : ∀ i, Fin (C i).n → ℝ}
  (Z_satisfies_relation : Tendsto (fun i => dist ((C i).chain_module_map V) ((C i).step_function_of_vector (v i))) 𝒰 (𝓝 0))
include Z_satisfies_relation

theorem ultrafilter_limit_of_step_values : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 fun i => (C i).step_function_of_vector (v i) :=
  (ultrafilter_limit_of_evaluations C V).cauchy_of_tendsto_zero_dist Z_satisfies_relation

theorem cauchy_of_negated_coordinate_selection : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 fun i => (C i).step_function_of_vector fun j => -v i j :=
  (ultrafilter_limit_of_step_values Z_satisfies_relation).weight_inverse_exists fun i => (C i).step_functions_of_v_and_neg_v_are_complementary (v i)

theorem ultraproduct_module_structure_matroid_filtration_valuation.ultraproduct_eval_of_step_values :
    (U.map_gen_x fun i => (C i).map_gen_x).to_module_map V = U.ultralimit fun i => (C i).step_function_of_vector (v i) := by
  simpa only [U.cone_map_eq_cofinite_map, filtration_x.cone_map_eq_cofinite_map] using
    (U.ultraproduct_submodule_lattice_hom Unit).limit_eq_under_tendsto_zero (ultrafilter_limit_of_evaluations C V) Z_satisfies_relation

theorem ultraproduct_module_structure_matroid_filtration_valuation.ultraproduct_image_in_submodule (S : M.Sub ι) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (rank_of_pow_sub_def ι ((U.map_gen_x fun i => (C i).map_gen_x).to_module_map V))
      (rank_of_pow_sub_def ι (U.ultralimit fun i => (C i).step_function_of_vector fun j => -v i j))
      ((U.map_gen_x fun i => (C i).map_gen_x).to_onnf_abbrev ι S) := by
  have h1 := ultrafilter_limit_of_step_values Z_satisfies_relation
  have h2 := cauchy_of_negated_coordinate_selection Z_satisfies_relation
  rw [U.ultraproduct_eval_of_step_values Z_satisfies_relation, U.ultraproduct_eval_commutes_with_map h1, U.ultraproduct_eval_commutes_with_map h2, U.product_module_hom_apply]
  exact (U.ultraproduct_submodule_lattice_hom ι).relation_preserved_by_limit (ultrafilter_limit_pointwise_map h1) (ultrafilter_limit_pointwise_map h2) fun i =>
    (C i).generalized_step_complement_with_sub (v i) S

theorem ultraproduct_module_structure_matroid_filtration_valuation.ultraproduct_isometry_condition (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) :
    asymptotic_cone_structure (U.map_gen_x fun i => (C i).map_gen_x) V (U.ultralimit fun i => (C i).step_function_of_vector fun j => -v i j) := by
  have h1 := ultrafilter_limit_of_step_values Z_satisfies_relation
  have h2 := cauchy_of_negated_coordinate_selection Z_satisfies_relation
  have weight_inverse_exists : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((U.map_gen_x fun i => (C i).map_gen_x).to_module_map V)
      (U.ultralimit fun i => (C i).step_function_of_vector fun j => -v i j) := by
    rw [U.ultraproduct_eval_of_step_values Z_satisfies_relation]
    exact (U.ultraproduct_submodule_lattice_hom Unit).ultrapower_respects_relation h1 fun i => (C i).step_functions_of_v_and_neg_v_are_complementary (v i)
  have transitive_via : ∀ x, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate ((U.map_gen_x fun i => (C i).map_gen_x).to_module_map V)
      (U.ultralimit fun i => (C i).step_function_of_vector fun j => -v i j) ((U.map_gen_x fun i => (C i).map_gen_x).to_module_map x) :=
    fun x a => by
      rw [U.ultraproduct_eval_of_step_values Z_satisfies_relation, chain_transfer_class.step_eval_eq, U.product_module_hom_apply]
      exact (U.ultraproduct_submodule_lattice_hom Unit).relation_preserved_by_limit h1 h2 fun i => (C i).step_complement_with_sub_unit (v i) (x.step a)
  have invariant_2 : ∀ x, fin_sum_inclusion ((U.map_gen_x fun i => (C i).map_gen_x).to_module_map x)
      ((U.map_gen_x fun i => (C i).map_gen_x).to_module_map V) = fin_sum_inclusion x V := fun x => by
    simp only [U.cone_map_eq_cofinite_map, filtration_x.cone_map_eq_cofinite_map]
    exact tendsto_nhds_unique ((U.ultraproduct_submodule_lattice_hom Unit).binary_op_continuous (ultrafilter_limit_of_evaluations C x) (ultrafilter_limit_of_evaluations C V))
      (tendsto_const_nhds.congr fun i => ((C i).quotient_norm_invariant (hC i) x).symm)
  refine ⟨weight_inverse_exists, transitive_via, invariant_2, fun x y => ?_⟩
  convert tendsto_dist_along_ray_to_infimum V x y using 2
  refine le_antisymm (le_ciInf fun t => chain_transfer_class.dist_ineq_under_dominating_map weight_inverse_exists transitive_via invariant_2 x y t) ?_
  simp only [U.cone_map_eq_cofinite_map, filtration_x.cone_map_eq_cofinite_map]
  exact ge_of_tendsto ((U.ultraproduct_submodule_lattice_hom Unit).lift_distance_convergence (ultrafilter_limit_of_evaluations C x) (ultrafilter_limit_of_evaluations C y))
    (Eventually.of_forall fun i => (C i).dist_inf_bound_filtration_chain_constructions (hC i) x y)
end Limit

theorem fixed_point_implies_ultraproduct_construction (M : finite_strict_complete_distance.{u} R) (V : M.F) {G : Type} [Group G] (a : group_action_on_matroid G M)
    (hV : ∀ g, a.to_module_map g V = V) : ∃ (C : ℕ → M.filtration_x) (𝒰 : Ultrafilter ℕ) (N : finite_strict_complete_distance.{u} R)
      (U : ultraproduct_module_structure_matroid_filtration_valuation 𝒰 (fun i => (C i).to_onnf_abbrev) N) (V' : N.F) (b : group_action_on_matroid G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      asymptotic_cone_structure (U.map_gen_x fun i => (C i).map_gen_x) V V' ∧ (U.map_gen_x fun i => (C i).map_gen_x).cone_group_action_compat a b ∧
      (∀ g, b.to_module_map g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (rank_of_pow_sub_def ι ((U.map_gen_x fun i => (C i).map_gen_x).to_module_map V))
        (rank_of_pow_sub_def ι V') ((U.map_gen_x fun i => (C i).map_gen_x).to_onnf_abbrev ι S) := by
  choose C v hC box_extension_bound using fun n : ℕ =>
    epsilon_approximation_by_chain V (Nat.one_div_pos_of_nat : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have hle : (𝒰 : Filter ℕ) ≤ atTop := hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop
  obtain ⟨N, ⟨U⟩⟩ := ultraproduct_existence 𝒰 (fun i => (C i).to_onnf_abbrev) M.lift_sum_formula fun i => (chain_transfer_class.lift_sum_formula (C i).map_gen_x).le
  have Z_satisfies_relation : Tendsto (fun i => dist ((C i).chain_module_map V) ((C i).step_function_of_vector (v i))) 𝒰 (𝓝 0) :=
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (box_extension_bound n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).mono_left hle
  have fixes_extends_to_complex : ∀ i g j, (a.hom g).app Unit ((C i).c j) = (C i).c j := fun i g j => by
    rcases hC i j with h | h | ⟨t, h⟩ <;> rw [h]
    exacts [map_top _, map_bot _, by simpa using congrArg (fun z : M.F => z.step t) (hV g)]
  choose sign_form hbe hbl using fun i => (C i).pi_group_action_lift a (fixes_extends_to_complex i)
  obtain ⟨B, hB⟩ := U.constant_group_action_lift sign_form
  refine ⟨C, 𝒰, N, U, U.ultralimit fun i => (C i).step_function_of_vector fun j => -v i j, B, hC, hle,
    U.ultraproduct_isometry_condition Z_satisfies_relation hC, U.ultra_limit_morphism_lifts_cocycle _ hbe hB, fun g => ?_, fun ι _ S => U.ultraproduct_image_in_submodule Z_satisfies_relation S⟩
  rw [U.ultra_limit_torsion_action_formula (fun i => (sign_form i).hom_is_group_hom g) (fun S => hB g Unit S) (cauchy_of_negated_coordinate_selection Z_satisfies_relation)]
  exact congrArg U.ultralimit (funext fun i => (C i).group_action_fixes_step_function (fixes_extends_to_complex i) (hbl i) g _)
end finite_strict_complete_distance

end entropy_decomposition_determinant
