module

public import Proofs.rational_approximation_bounds
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.projection_orth_decomp
import Proofs.step_function_convolution_2
import Proofs.riemann_sum_norm_bounds

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.field_lifting_and_implicit_function
open normed_smul_metric_space katet_metric_space

section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {𝒦 : Set X}
theorem projection_norm_decomposition (h : convex_cone_with_addition 𝒦) (hc : IsClosed 𝒦) (z : X) :
    norm_from_origin (proj 𝒦 z) ^ 2 = norm_from_origin z ^ 2 - dist z (proj 𝒦 z) ^ 2 := by
  have e := (projection_properties_probabilistic_independence_bounds_3 h hc z).2.1
  rw [normed_smul_metric_space.inner_product_form] at e
  linarith
theorem proj_norm_monotone (h : convex_cone_with_addition 𝒦) (hc : IsClosed 𝒦) (z : X) : norm_from_origin (proj 𝒦 z) ≤ norm_from_origin z :=
  by nlinarith [projection_norm_decomposition h hc z, norm_nonneg_normed_cone_structure_3 z, norm_nonneg_normed_cone_structure_3 (proj 𝒦 z)]
omit [katet_metric_space X] in
theorem norm_triangle_ineq_norm_group_action_properties (x y : X) : norm_from_origin x ≤ norm_from_origin y + dist x y := by
  unfold normed_smul_metric_space.norm_from_origin
  linarith [dist_triangle x y 0]
theorem norm_subadditive_norm_group_action_properties (x y : X) : norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y :=
  by nlinarith [norm_sq_expansion x y, (abs_le.1 (inner_le_norm_mul_norm_normed_cone_structure_3 x y)).2, norm_nonneg_normed_cone_structure_3 x, norm_nonneg_normed_cone_structure_3 y]
theorem projection_fundamental_inequality (h : convex_cone_with_addition 𝒦) (hc : IsClosed 𝒦) {u g : X} (hg : g ∈ 𝒦) {ϱ κ : ℝ}
    (h_kernel_cond : 0 ≤ ϱ) (hκ : 0 ≤ κ) (low : ϱ * norm_from_origin g ^ 2 - κ * norm_from_origin g ≤ inner_product_form u g) :
    ϱ ^ 2 * norm_from_origin g ^ 2 - 2 * κ * ϱ * norm_from_origin g ≤ norm_from_origin (proj 𝒦 u) ^ 2 := by
  have l := low.trans (((projection_properties_probabilistic_independence_bounds_3 h hc u).2.2.1 g hg).trans
    (abs_le.1 (inner_le_norm_mul_norm_normed_cone_structure_3 (proj 𝒦 u) g)).2)
  nlinarith [mul_le_mul_of_nonneg_left l h_kernel_cond, sq_nonneg (norm_from_origin (proj 𝒦 u) - ϱ * norm_from_origin g)]

end Cone

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ : Type}
theorem sub_unit_trivial (W : admissible_structure_entropy_decomposition_determinant K) : top_val (W.M.Sub Unit) = 1 := W.mass
theorem dist_eq_abs_val (x : W.M.F) : dist x.is_rat_of x = |x.step_mean| := by
  have e := step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps (sub_unit_trivial W) x.is_rat_of x
  rw [step_function_structure_entropy_decomposition_determinant.valuation_idempotent (sub_unit_trivial W), dist_self, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero (sub_unit_trivial W)] at e
  exact (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs]; nlinarith)
theorem map_is_lipschitz_projection_norm_quasirandom_bounds (Z : product_finite_type → Γ) (x y : W.M.F) : dist (preserves_truncation Z x) (preserves_truncation Z y) ≤ dist x y := by
  simpa [preserves_truncation] using (proj_is_lipschitz_one ((fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2)).dist_le_mul x y
theorem holds_for_shifted (Z : product_finite_type → Γ) (x : W.M.F) : stabilizer_of_coloring Z (preserves_truncation Z x) :=
  (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed Z).1 (fixed_set_of_cocycle_nonempty_closed Z).2 x).1
theorem zero_component_preserved (Z : product_finite_type → Γ) {x : W.M.F} (hx : x.step_mean = 0) : (preserves_truncation Z x).step_mean = 0 := by
  have hm := sub_unit_trivial W
  have fix : stabilizer_of_coloring Z (preserves_truncation Z x).is_rat_of := fun g hg =>
    congrArg (fun y : W.M.F => y.translate_step (-(preserves_truncation Z x).step_mean)) (holds_for_shifted Z x g hg)
  have e₁ := step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps hm x (preserves_truncation Z x)
  have e₂ := step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps hm x (preserves_truncation Z x).is_rat_of
  rw [step_function_structure_entropy_decomposition_determinant.valuation_idempotent hm, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm] at e₂
  have d : dist x (preserves_truncation Z x).is_rat_of ≤ dist x (preserves_truncation Z x) := (abs_le_of_sq_le_sq'
    (by rw [e₁, e₂, hx]; nlinarith [sq_nonneg (preserves_truncation Z x).step_mean]) dist_nonneg).2
  have e : (preserves_truncation Z x).is_rat_of = preserves_truncation Z x := proj_unique_by_distance ((fixed_set_of_cocycle_nonempty_closed Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2) fix d
  rw [← e]
  exact step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm _
theorem norm_of_projection_le_self {A : matroid_structure_entropy_decomposition_determinant_3} (u : A.M.F) : norm_from_origin (proj_onto_set u) ≤ |u.step_mean| := by
  have hm := sub_unit_trivial A.toadmissible_structure_entropy_decomposition_determinant
  obtain ⟨mem, self, -⟩ := projection_properties_probabilistic_independence_bounds_3 (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := A.M.F)).1 special_set_nonempty_closed_probabilistic_independence_bounds_3.2 u
  change inner_product_form u (proj_onto_set u) = norm_from_origin (proj_onto_set u) ^ 2 at self
  have c : (proj_onto_set u).is_rat_of = 0 := A.invariant_element_is_zero _ fun g => mem g
  have n := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm (proj_onto_set u)
  have i := step_function_structure_entropy_decomposition_determinant.proj_mul_sub hm u (proj_onto_set u)
  rw [c, normed_smul_metric_space.norm_zero_normed_cone_structure_3] at n
  rw [c, inner_zero_right_normed_cone_structure_3] at i
  have a := (pow_left_inj₀ (abs_nonneg (proj_onto_set u).step_mean) (norm_nonneg_normed_cone_structure_3 (proj_onto_set u)) two_ne_zero).1
    (by rw [sq_abs]; linarith)
  nlinarith [abs_mul u.step_mean (proj_onto_set u).step_mean, le_abs_self (u.step_mean * (proj_onto_set u).step_mean), norm_nonneg_normed_cone_structure_3 (proj_onto_set u),
    abs_nonneg u.step_mean]

end entropy_decomposition_determinant.probabilistic_independence_bounds.field_lifting_and_implicit_function
