module

public import Proofs.trilinear_form_properties
public import Proofs.kernel_equivariance_local

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions
export _root_.entropy_decomposition_determinant.measure_minkowski_constructions (four_point_trilinear_inequality)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions.scaled_sum_independence
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
variable {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (l : ℝ≥0) {q : ℕ} [NeZero q]

theorem scaled_sum_eq_smul {Γ : Type} (Z : saturation_set → Γ) : scaled_ker_projection W l Z = l • gamma_condition W Z := rfl
omit [Field K] in
theorem additive_map_preserves_independence {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ]
    {E : saturation_set → Γ} (h : proper_analytic_action_data E) (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b)
    (surj_onto_image : Function.Surjective f) : proper_analytic_action_data fun ω => f (E ω) :=
  h.comp (surjective_add_hom_is_measurable (AddMonoidHom.mk' f add) surj_onto_image)
section height_data_structure_ultrafilter_limit_independence
variable {U V : saturation_set → ZMod q}

theorem scaled_sum_variance (h : proper_analytic_action_data U) : normed_smul_metric_space.p_adic_norm_formula (scaled_ker_projection W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [weight_squared_formula_measure_minkowski_constructions W l h.1, h.H, ZMod.card]
omit [Field K] in
theorem pairwise_indep_sum (h : proper_analytic_action_data (pair_height_add U V)) : proper_analytic_action_data (U + V) :=
  additive_map_preserves_independence h (fun x => x.1 + x.2) (fun a b => add_add_add_comm a.1 b.1 a.2 b.2)
    fun c => ⟨(c, 0), add_zero c⟩
theorem scaled_sum_additivity (h : proper_analytic_action_data (pair_height_add U V)) : scaled_ker_projection W l U ⊞₂ scaled_ker_projection W l V = scaled_ker_projection W l (pair_height_add U V) := by
  rw [scaled_sum_eq_smul, scaled_sum_eq_smul, scaled_sum_eq_smul, (indep_pair_map_add_and_orthogonal (indep_pair_iff_probabilistic_independence_bounds_3.1 h).2.2).1, box_equivariant]
theorem scaled_sum_diff_plus_sum (ho : Odd q) (h : proper_analytic_action_data (pair_height_add U V)) :
    scaled_ker_projection W l (U - V) ⊞₂ scaled_ker_projection W l (U + V) = scaled_ker_projection W l U ⊞₂ scaled_ker_projection W l V := by
  have two : IsUnit (2 : ZMod q) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 q).2 ho.coprime_two_left
  have inj : Function.Injective fun x : ZMod q × ZMod q => (x.1 - x.2, x.1 + x.2) := fun x y e => by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (two.mul_left_cancel (by linear_combination e.1 + e.2))
      (two.mul_left_cancel (by linear_combination e.2 - e.1))
  have h' : proper_analytic_action_data (pair_height_add (U - V) (U + V)) := additive_map_preserves_independence h _ (fun _ _ => by ext <;> simp <;> abel)
    (Finite.injective_iff_surjective.1 inj)
  rw [scaled_sum_additivity W l h, scaled_sum_additivity W l h', scaled_ker_projection, scaled_ker_projection]
  congr 3
  exact Setoid.ext fun x y => inj.eq_iff (a := pair_height_add U V x) (b := pair_height_add U V y)
variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem triple_independence_invariance {U' V' : saturation_set → ZMod q} (h : proper_analytic_action_data (pair_height_add U V)) (h' : proper_analytic_action_data (pair_height_add U' V')) :
    normed_smul_metric_space.p_adic_norm_formula (three_way_shifted_sum p (scaled_ker_projection W l U') (scaled_ker_projection W l (U' + V')) (scaled_ker_projection W l V')) =
      normed_smul_metric_space.p_adic_norm_formula (three_way_shifted_sum p (scaled_ker_projection W l U) (scaled_ker_projection W l (U + V)) (scaled_ker_projection W l V)) := by
  obtain ⟨g, rfl, rfl⟩ :=
    independent_family_measure.exists_equiv_pair h.1 h'.1 (independent_family_measure.independent_implies h h')
  rw [show loc_action g U + loc_action g V = loc_action g (U + V) from rfl, ← equiv_pair_smul_commute W g l (pairwise_indep_sum h).1,
    ← equiv_pair_smul_commute W g l (independent_family_measure.joint_valid_implies_component_valid h).1,
    ← equiv_pair_smul_commute W g l (independent_family_measure.pairwise_indep_proj_right h).1, ← trilinear_form_scalar_compatibility, normed_smul_metric_space.p_adic_norm_formula, normed_smul_metric_space.p_adic_norm_formula]
  exact (congrArg (dist _) (smul_zero_eq_zero_indexed_family_kernel_3 g).symm).trans (dist_smul g _ 0)
end height_data_structure_ultrafilter_limit_independence

section permutation_encoding_structure
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
theorem scaled_sum_of (a : ℕ) : gamma_condition W (submodule_finite_support_basis q a) = W.F (path_x.F (submodule_family_from_aux {trace_JAJA q a})) := by
  rw [gamma_condition, independent_family_measure.is_iff_ker_eq_independent_family_measure_3.1 (is_probabilistic_independence_bounds_3 hq a)]
theorem orthogonality_transform_algebra_and_cross_product_2 (a : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (scaled_ker_projection W l (submodule_finite_support_basis q a)) (l • indexed_module_construction W {trace_JAJA q a}) := by
  rw [scaled_sum_eq_smul, scaled_sum_of hq]
  exact (W.F_partition_orthogonality _).smul l
private theorem orthogonality_transform_algebra_and_cross_product_3 {a b : ℕ} (h : a ≠ b) :
    normed_smul_metric_space.fin_sum_inclusion (scaled_ker_projection W l (submodule_finite_support_basis q a)) (scaled_ker_projection W l (submodule_finite_support_basis q b)) = 0 := by
  rw [scaled_sum_eq_smul, scaled_sum_eq_smul, scaled_sum_of hq, scaled_sum_of hq, bracket_group_invariant, W.F_orthogonal_disjoint_support (path_x.map_F_preserves_support le_rfl)
    (path_x.map_F_preserves_support le_rfl) (Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)), mul_zero]
theorem triple_orthogonality {a b : ℕ} (h : a ≠ b) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (scaled_ker_projection W l (submodule_finite_support_basis q a)) (l • indexed_module_construction W {trace_JAJA q a}) (scaled_ker_projection W l (submodule_finite_support_basis q b)) := by
  rw [(orthogonality_transform_algebra_and_cross_product_2 l hq a).bilinear_form_tau_equivalence, orthogonality_transform_algebra_and_cross_product_3 l hq h.symm, scaled_sum_eq_smul, scaled_sum_of hq, bracket_group_invariant, indexed_module_construction,
    W.F_orthogonal_disjoint_support (path_x.map_F_preserves_support le_rfl) (path_x.map_preserves_support_admissible_path_inner_product le_top)
      (Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e).symm), mul_zero, zero_add]
end permutation_encoding_structure

def four_point_cayley_matrix (X Y Z : saturation_set → ZMod q) : Fin 4 → Fin 4 → saturation_set → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z],
    ![Y - X, Y + Z, X + Z, 0]]

omit [NeZero q] in
theorem four_point_cayley_matrix_symmetric (X Y Z : saturation_set → ZMod q) (i j : Fin 4) : four_point_cayley_matrix X Y Z i j = four_point_cayley_matrix X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl
variable [Infinite K] [CharP K 2] [PerfectRing K 2]
theorem squared_sum_bound_odd_modulus (hq : 2 ≤ q) (ho : Odd q) {U V : saturation_set → ZMod q} (h : proper_analytic_action_data (pair_height_add U V)) :
    normed_smul_metric_space.p_adic_norm_formula (three_way_shifted_sum 2 (scaled_ker_projection W l U) (scaled_ker_projection W l (U + V)) (scaled_ker_projection W l V)) ^ 2 ≤
      9 / 2 * (l ^ 2 * Real.log q) := by
  have hT : proper_analytic_action_data fun ω (α : Fin 3) => ![submodule_finite_support_basis q 0, submodule_finite_support_basis q 1, submodule_finite_support_basis q 2] α ω := by
    convert slice_preserves_validity hq (Fin.valEmbedding (n := 3)) using 1
    funext ω α
    fin_cases α <;> rfl
  have R := norm_squared_pairwise_sum_identity 2 (orthogonality_transform_algebra_and_cross_product_2 (W := W) l hq 0) (orthogonality_transform_algebra_and_cross_product_2 l hq 1) (orthogonality_transform_algebra_and_cross_product_2 l hq 2)
    (triple_orthogonality l hq (by decide : 1 ≠ 0)) (triple_orthogonality l hq (by decide : 2 ≠ 0))
    (triple_orthogonality l hq (by decide : 2 ≠ 1)) (orthogonality_transform_algebra_and_cross_product_3 l hq (by decide : 0 ≠ 1))
    (orthogonality_transform_algebra_and_cross_product_3 l hq (by decide : 2 ≠ 0)) (orthogonality_transform_algebra_and_cross_product_3 l hq (by decide : 2 ≠ 1))
  have y_sum_var_2 := orthogonality_transform_algebra_and_cross_product_3 (W := W) l hq (by decide : 0 ≠ 1)
  have orthogonality_result := orthogonality_transform_algebra_and_cross_product_3 (W := W) l hq (by decide : 0 ≠ 2)
  have i₁₂ := orthogonality_transform_algebra_and_cross_product_3 (W := W) l hq (by decide : 1 ≠ 2)
  generalize submodule_finite_support_basis q 0 = X at *
  generalize submodule_finite_support_basis q 1 = Y at *
  generalize submodule_finite_support_basis q 2 = Z at *
  have P₀ : proper_analytic_action_data (pair_height_add (X - Z) (Y - X)) := additive_map_preserves_independence hT (fun v => (v 0 - v 2, v 1 - v 0))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![0, c.2, -c.1], by ext <;> simp⟩
  have P₁ : proper_analytic_action_data (pair_height_add (X - Z) (Y + Z)) := additive_map_preserves_independence hT (fun v => (v 0 - v 2, v 1 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![c.1, c.2, 0], by ext <;> simp⟩
  have P₂ : proper_analytic_action_data (pair_height_add (Y - Z) (X + Z)) := additive_map_preserves_independence hT (fun v => (v 1 - v 2, v 0 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![c.2, c.1, 0], by ext <;> simp⟩
  have P₃ : proper_analytic_action_data (pair_height_add (Y - X) (X + Z)) := additive_map_preserves_independence hT (fun v => (v 1 - v 0, v 0 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![0, c.1, c.2], by ext <;> simp⟩
  have A : proper_analytic_action_data (pair_height_add X Z) := additive_map_preserves_independence hT (fun v => (v 0, v 2)) (fun _ _ => rfl)
    fun c => ⟨![c.1, 0, c.2], rfl⟩
  have B : proper_analytic_action_data (pair_height_add Y Z) := additive_map_preserves_independence hT (fun v => (v 1, v 2)) (fun _ _ => rfl)
    fun c => ⟨![0, c.1, c.2], rfl⟩
  have C : proper_analytic_action_data (pair_height_add Y X) := additive_map_preserves_independence hT (fun v => (v 1, v 0)) (fun _ _ => rfl)
    fun c => ⟨![c.2, c.1, 0], rfl⟩
  have e₀ := triple_independence_invariance W l 2 h P₀
  have e₁ := triple_independence_invariance W l 2 h P₁
  have e₂ := triple_independence_invariance W l 2 h P₂
  have e₃ := triple_independence_invariance W l 2 h P₃
  rw [show X - Z + (Y - X) = Y - Z by abel] at e₀
  rw [show X - Z + (Y + Z) = Y + X by abel] at e₁
  rw [show Y - Z + (X + Z) = Y + X by abel] at e₂
  rw [show Y - X + (X + Z) = Y + Z by abel] at e₃
  have c := four_point_trilinear_inequality W.mass (fun i j => scaled_ker_projection W l (four_point_cayley_matrix X Y Z i j))
    fun i j => congrArg (scaled_ker_projection W l) (four_point_cayley_matrix_symmetric X Y Z i j)
  simp only [four_point_cayley_matrix, Matrix.cons_val] at c
  rw [scaled_sum_diff_plus_sum W l ho A, scaled_sum_diff_plus_sum W l ho B, scaled_sum_diff_plus_sum W l ho C,
    op_commutativity (scaled_ker_projection W l Y) (scaled_ker_projection W l X), R, e₀, e₁, e₂, e₃] at c
  have n := fun {E : saturation_set → ZMod q} (hE : proper_analytic_action_data E) => scaled_sum_variance W l hE
  linarith [norm_sq_expansion (scaled_ker_projection W l X) (scaled_ker_projection W l Z), norm_sq_expansion (scaled_ker_projection W l Y) (scaled_ker_projection W l Z),
    norm_sq_expansion (scaled_ker_projection W l X) (scaled_ker_projection W l Y), n (independent_family_measure.joint_valid_implies_component_valid A),
    n (independent_family_measure.pairwise_indep_proj_right A), n (independent_family_measure.joint_valid_implies_component_valid B),
    n (independent_family_measure.joint_valid_implies_component_valid P₀), n (independent_family_measure.pairwise_indep_proj_right P₀),
    n (independent_family_measure.pairwise_indep_proj_right P₁), n (independent_family_measure.joint_valid_implies_component_valid P₂),
    n (independent_family_measure.pairwise_indep_proj_right P₂), n (pairwise_indep_sum C)]
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions.scaled_sum_independence
