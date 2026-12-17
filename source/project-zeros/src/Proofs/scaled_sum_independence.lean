module

public import Proofs.trilinear_form_properties
public import Proofs.kernel_equivariance_local

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.scaled_sum_independence
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (l : ℝ≥0) {q : ℕ} [NeZero q]

theorem scaled_sum_eq_smul {Γ : Type} (Z : product_finite_type → Γ) : approximation_step_frobenius_approximation_convergence W l Z = l • kernel_quotient_path_construction W Z := rfl
omit [Field K] in
theorem indep_map_bijective {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ]
    {E : product_finite_type → Γ} (h : uniform_random_variable E) (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b)
    (curry_factorizes_through_a : Function.Surjective f) : uniform_random_variable fun ω => f (E ω) :=
  h.comp (surjective_add_hom_is_measurable (AddMonoidHom.mk' f add) curry_factorizes_through_a)
section pair_with_membership
variable {U V : product_finite_type → ZMod q}

theorem scaled_sum_variance (h : uniform_random_variable U) : normed_smul_metric_space.norm_from_origin (approximation_step_frobenius_approximation_convergence W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [weight_squared_formula_measure_minkowski_constructions W l h.1, h.H, ZMod.card]
omit [Field K] in
theorem pairwise_indep_sum (h : uniform_random_variable (shifted_pair U V)) : uniform_random_variable (U + V) :=
  indep_map_bijective h (fun x => x.1 + x.2) (fun a b => add_add_add_comm a.1 b.1 a.2 b.2)
    fun c => ⟨(c, 0), add_zero c⟩
theorem scaled_sum_additivity (h : uniform_random_variable (shifted_pair U V)) : approximation_step_frobenius_approximation_convergence W l U ⊞₂ approximation_step_frobenius_approximation_convergence W l V = approximation_step_frobenius_approximation_convergence W l (shifted_pair U V) := by
  rw [scaled_sum_eq_smul, scaled_sum_eq_smul, scaled_sum_eq_smul, (indep_pair_map_add_and_orthogonal (indep_pair_iff_probabilistic_independence_bounds_3.1 h).2.2).1, smul_dist_add]
theorem scaled_sum_diff_plus_sum (ho : Odd q) (h : uniform_random_variable (shifted_pair U V)) :
    approximation_step_frobenius_approximation_convergence W l (U - V) ⊞₂ approximation_step_frobenius_approximation_convergence W l (U + V) = approximation_step_frobenius_approximation_convergence W l U ⊞₂ approximation_step_frobenius_approximation_convergence W l V := by
  have two : IsUnit (2 : ZMod q) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 q).2 ho.coprime_two_left
  have inj : Function.Injective fun x : ZMod q × ZMod q => (x.1 - x.2, x.1 + x.2) := fun x y e => by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (two.mul_left_cancel (by linear_combination e.1 + e.2))
      (two.mul_left_cancel (by linear_combination e.2 - e.1))
  have h' : uniform_random_variable (shifted_pair (U - V) (U + V)) := indep_map_bijective h _ (fun _ _ => by ext <;> simp <;> abel)
    (Finite.injective_iff_surjective.1 inj)
  rw [scaled_sum_additivity W l h, scaled_sum_additivity W l h', approximation_step_frobenius_approximation_convergence, approximation_step_frobenius_approximation_convergence]
  congr 3
  exact Setoid.ext fun x y => inj.eq_iff (a := shifted_pair U V x) (b := shifted_pair U V y)
variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem triple_independence_invariance {U' V' : product_finite_type → ZMod q} (h : uniform_random_variable (shifted_pair U V)) (h' : uniform_random_variable (shifted_pair U' V')) :
    normed_smul_metric_space.norm_from_origin (partial_unit_update p (approximation_step_frobenius_approximation_convergence W l U') (approximation_step_frobenius_approximation_convergence W l (U' + V')) (approximation_step_frobenius_approximation_convergence W l V')) =
      normed_smul_metric_space.norm_from_origin (partial_unit_update p (approximation_step_frobenius_approximation_convergence W l U) (approximation_step_frobenius_approximation_convergence W l (U + V)) (approximation_step_frobenius_approximation_convergence W l V)) := by
  obtain ⟨g, rfl, rfl⟩ :=
    independent_family_measure.conj_pair_local h.1 h'.1 (independent_family_measure.independent_implies_2 h h')
  rw [show loc_action g U + loc_action g V = loc_action g (U + V) from rfl, ← scaling_commutation W g l (pairwise_indep_sum h).1,
    ← scaling_commutation W g l (independent_family_measure.indep_fst h).1,
    ← scaling_commutation W g l (independent_family_measure.pair_independent_snd h).1, ← trilinear_form_scalar_compatibility, normed_smul_metric_space.norm_from_origin, normed_smul_metric_space.norm_from_origin]
  exact (congrArg (dist _) (smul_zero_eq_zero_indexed_family_kernel_3 g).symm).trans (dist_smul g _ 0)
end pair_with_membership

section permutation_encoding_structure
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
theorem scaled_sum_of (a : ℕ) : kernel_quotient_path_construction W (crt_push_filter q a) = W.F (path_x.F (rescaled_eta {index_split q a})) := by
  rw [kernel_quotient_path_construction, independent_family_measure.is_iff_ker_eq_independent_family_measure_3.1 (is_probabilistic_independence_bounds_3 hq a)]
theorem orthogonality_transform_algebra_and_cross_product_2 (a : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (approximation_step_frobenius_approximation_convergence W l (crt_push_filter q a)) (l • indexed_module_construction W {index_split q a}) := by
  rw [scaled_sum_eq_smul, scaled_sum_of hq]
  exact (W.F_partition_orthogonality _).smul l
private theorem orthogonality_transform_algebra_and_cross_product_3 {a b : ℕ} (h : a ≠ b) :
    normed_smul_metric_space.inner_product_form (approximation_step_frobenius_approximation_convergence W l (crt_push_filter q a)) (approximation_step_frobenius_approximation_convergence W l (crt_push_filter q b)) = 0 := by
  rw [scaled_sum_eq_smul, scaled_sum_eq_smul, scaled_sum_of hq, scaled_sum_of hq, smul_invariant_dist, W.F_orthogonal_disjoint_support (path_x.map_F_preserves_support le_rfl)
    (path_x.map_F_preserves_support le_rfl) (Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)), mul_zero]
theorem triple_orthogonality {a b : ℕ} (h : a ≠ b) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (approximation_step_frobenius_approximation_convergence W l (crt_push_filter q a)) (l • indexed_module_construction W {index_split q a}) (approximation_step_frobenius_approximation_convergence W l (crt_push_filter q b)) := by
  rw [(orthogonality_transform_algebra_and_cross_product_2 l hq a).step_partition_characterization, orthogonality_transform_algebra_and_cross_product_3 l hq h.symm, scaled_sum_eq_smul, scaled_sum_of hq, smul_invariant_dist, indexed_module_construction,
    W.F_orthogonal_disjoint_support (path_x.map_F_preserves_support le_rfl) (path_x.map_preserves_support_admissible_path_inner_product le_top)
      (Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e).symm), mul_zero, zero_add]
end permutation_encoding_structure

def submodule_x (X Y Z : product_finite_type → ZMod q) : Fin 4 → Fin 4 → product_finite_type → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z],
    ![Y - X, Y + Z, X + Z, 0]]

omit [NeZero q] in
theorem four_point_cayley_matrix_symmetric (X Y Z : product_finite_type → ZMod q) (i j : Fin 4) : submodule_x X Y Z i j = submodule_x X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl
variable [Infinite K] [CharP K 2] [PerfectRing K 2]
theorem squared_sum_bound_odd_modulus (hq : 2 ≤ q) (ho : Odd q) {U V : product_finite_type → ZMod q} (h : uniform_random_variable (shifted_pair U V)) :
    normed_smul_metric_space.norm_from_origin (partial_unit_update 2 (approximation_step_frobenius_approximation_convergence W l U) (approximation_step_frobenius_approximation_convergence W l (U + V)) (approximation_step_frobenius_approximation_convergence W l V)) ^ 2 ≤
      9 / 2 * (l ^ 2 * Real.log q) := by
  have hT : uniform_random_variable fun ω (α : Fin 3) => ![crt_push_filter q 0, crt_push_filter q 1, crt_push_filter q 2] α ω := by
    convert a_measurable hq (Fin.valEmbedding (n := 3)) using 1
    funext ω α
    fin_cases α <;> rfl
  have R := norm_squared_pairwise_sum_identity 2 (orthogonality_transform_algebra_and_cross_product_2 (W := W) l hq 0) (orthogonality_transform_algebra_and_cross_product_2 l hq 1) (orthogonality_transform_algebra_and_cross_product_2 l hq 2)
    (triple_orthogonality l hq (by decide : 1 ≠ 0)) (triple_orthogonality l hq (by decide : 2 ≠ 0))
    (triple_orthogonality l hq (by decide : 2 ≠ 1)) (orthogonality_transform_algebra_and_cross_product_3 l hq (by decide : 0 ≠ 1))
    (orthogonality_transform_algebra_and_cross_product_3 l hq (by decide : 2 ≠ 0)) (orthogonality_transform_algebra_and_cross_product_3 l hq (by decide : 2 ≠ 1))
  have y_sum_var_2 := orthogonality_transform_algebra_and_cross_product_3 (W := W) l hq (by decide : 0 ≠ 1)
  have orthogonality_result := orthogonality_transform_algebra_and_cross_product_3 (W := W) l hq (by decide : 0 ≠ 2)
  have i₁₂ := orthogonality_transform_algebra_and_cross_product_3 (W := W) l hq (by decide : 1 ≠ 2)
  generalize crt_push_filter q 0 = X at *
  generalize crt_push_filter q 1 = Y at *
  generalize crt_push_filter q 2 = Z at *
  have P₀ : uniform_random_variable (shifted_pair (X - Z) (Y - X)) := indep_map_bijective hT (fun v => (v 0 - v 2, v 1 - v 0))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![0, c.2, -c.1], by ext <;> simp⟩
  have P₁ : uniform_random_variable (shifted_pair (X - Z) (Y + Z)) := indep_map_bijective hT (fun v => (v 0 - v 2, v 1 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![c.1, c.2, 0], by ext <;> simp⟩
  have P₂ : uniform_random_variable (shifted_pair (Y - Z) (X + Z)) := indep_map_bijective hT (fun v => (v 1 - v 2, v 0 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![c.2, c.1, 0], by ext <;> simp⟩
  have P₃ : uniform_random_variable (shifted_pair (Y - X) (X + Z)) := indep_map_bijective hT (fun v => (v 1 - v 0, v 0 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![0, c.1, c.2], by ext <;> simp⟩
  have A : uniform_random_variable (shifted_pair X Z) := indep_map_bijective hT (fun v => (v 0, v 2)) (fun _ _ => rfl)
    fun c => ⟨![c.1, 0, c.2], rfl⟩
  have B : uniform_random_variable (shifted_pair Y Z) := indep_map_bijective hT (fun v => (v 1, v 2)) (fun _ _ => rfl)
    fun c => ⟨![0, c.1, c.2], rfl⟩
  have C : uniform_random_variable (shifted_pair Y X) := indep_map_bijective hT (fun v => (v 1, v 0)) (fun _ _ => rfl)
    fun c => ⟨![c.2, c.1, 0], rfl⟩
  have e₀ := triple_independence_invariance W l 2 h P₀
  have e₁ := triple_independence_invariance W l 2 h P₁
  have e₂ := triple_independence_invariance W l 2 h P₂
  have e₃ := triple_independence_invariance W l 2 h P₃
  rw [show X - Z + (Y - X) = Y - Z by abel] at e₀
  rw [show X - Z + (Y + Z) = Y + X by abel] at e₁
  rw [show Y - Z + (X + Z) = Y + X by abel] at e₂
  rw [show Y - X + (X + Z) = Y + Z by abel] at e₃
  have c := four_point_trilinear_inequality W.mass (fun i j => approximation_step_frobenius_approximation_convergence W l (submodule_x X Y Z i j))
    fun i j => congrArg (approximation_step_frobenius_approximation_convergence W l) (four_point_cayley_matrix_symmetric X Y Z i j)
  simp only [submodule_x, Matrix.cons_val] at c
  rw [scaled_sum_diff_plus_sum W l ho A, scaled_sum_diff_plus_sum W l ho B, scaled_sum_diff_plus_sum W l ho C,
    op_commutativity (approximation_step_frobenius_approximation_convergence W l Y) (approximation_step_frobenius_approximation_convergence W l X), R, e₀, e₁, e₂, e₃] at c
  have n := fun {E : product_finite_type → ZMod q} (hE : uniform_random_variable E) => scaled_sum_variance W l hE
  linarith [norm_sq_expansion (approximation_step_frobenius_approximation_convergence W l X) (approximation_step_frobenius_approximation_convergence W l Z), norm_sq_expansion (approximation_step_frobenius_approximation_convergence W l Y) (approximation_step_frobenius_approximation_convergence W l Z),
    norm_sq_expansion (approximation_step_frobenius_approximation_convergence W l X) (approximation_step_frobenius_approximation_convergence W l Y), n (independent_family_measure.indep_fst A),
    n (independent_family_measure.pair_independent_snd A), n (independent_family_measure.indep_fst B),
    n (independent_family_measure.indep_fst P₀), n (independent_family_measure.pair_independent_snd P₀),
    n (independent_family_measure.pair_independent_snd P₁), n (independent_family_measure.indep_fst P₂),
    n (independent_family_measure.pair_independent_snd P₂), n (pairwise_indep_sum C)]
end entropy_decomposition_determinant.measure_minkowski_constructions.scaled_sum_independence
