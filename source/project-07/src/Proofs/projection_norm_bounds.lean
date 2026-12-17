module

public import Proofs.rational_approximation
public import Proofs.orthogonal_invariant_preservation
public import Proofs.orthogonal_pair_projection
import Proofs.step_function_infimum
import Proofs.telescoping_integral_bounds

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.field_lifting_and_implicit_function
open normed_smul_metric_space katet_metric_space

section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {𝒦 : Set X}

theorem pythagorean_projection_identity_projection_norm_quasirandom_bounds (h : cone_structure_probabilistic_independence_bounds 𝒦) (hc : IsClosed 𝒦) (z : X) :
    norm_from_origin (proj 𝒦 z) ^ 2 = norm_from_origin z ^ 2 - dist z (proj 𝒦 z) ^ 2 := by
  rw [dist_sq_formula_geodesic_square_embedding, (projection_properties_probabilistic_independence_bounds_2 h hc z).2.1]
  ring

theorem projection_norm_leq (h : cone_structure_probabilistic_independence_bounds 𝒦) (hc : IsClosed 𝒦) (z : X) : norm_from_origin (proj 𝒦 z) ≤ norm_from_origin z :=
  (sq_le_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 (by rw [pythagorean_projection_identity_projection_norm_quasirandom_bounds h hc]; exact sub_le_self _ (sq_nonneg _))

omit [katet_metric_space X] in
theorem norm_triangle_inequality_metric_norm_inequalities (x y : X) : norm_from_origin x ≤ norm_from_origin y + dist x y := (dist_triangle x y 0).trans_eq (add_comm _ _)

theorem norm_subadditive_sieve_projection_bounds (x y : X) : norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  simpa [norm_from_origin] using shift_isometry x y 0 0

theorem projection_lower_bound (h : cone_structure_probabilistic_independence_bounds 𝒦) (hc : IsClosed 𝒦) {u g : X} (hg : g ∈ 𝒦) {ϱ κ : ℝ} (h_kernel_cond : 0 ≤ ϱ) (hκ : 0 ≤ κ)
    (low : ϱ * norm_from_origin g ^ 2 - κ * norm_from_origin g ≤ inner_product_form u g) : ϱ ^ 2 * norm_from_origin g ^ 2 - 2 * κ * ϱ * norm_from_origin g ≤ norm_from_origin (proj 𝒦 u) ^ 2 := by
  have up : inner_product_form u g ≤ norm_from_origin (proj 𝒦 u) * norm_from_origin g :=
    ((projection_properties_probabilistic_independence_bounds_2 h hc u).2.2.1 g hg).trans ((le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_2 _ _))
  rcases (norm_nonneg_normed_cone_structure_2 g).eq_or_lt with h₀ | pos
  · simp [← h₀, sq_nonneg]
  have lin : ϱ * norm_from_origin g - κ ≤ norm_from_origin (proj 𝒦 u) := le_of_mul_le_mul_right (by linarith) pos
  have : 0 ≤ ϱ * norm_from_origin g := by positivity
  rcases le_total (ϱ * norm_from_origin g) κ with hle | hle
  · nlinarith [sq_nonneg (norm_from_origin (proj 𝒦 u))]
  · nlinarith [sq_nonneg κ, pow_le_pow_left₀ (sub_nonneg.2 hle) lin 2]
end Cone

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ : Type}

theorem sub_unit_has_trivial_valuation (W : admissible_structure_entropy_decomposition_determinant K) : top_val (W.M.Sub Unit) = 1 := W.mass

theorem dist_self_eq_abs (x : W.M.F) : dist x.shift_by_neg_mean x = |x.step_mean| := by
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_2 (sub_unit_has_trivial_valuation W), abs_neg]

theorem map_lipschitz (Z : product_finite_type → Γ) (x y : W.M.F) : dist (proj_onto_config_range Z x) (proj_onto_config_range Z y) ≤ dist x y := by
  simpa [proj_onto_config_range] using (proj_lipschitz_one_convex_geometry_busemann ((config_range_nonempty_closed Z).1.cone_is_star_convex (config_range_nonempty_closed Z).2)).dist_le_mul x y

theorem projection_is_fixed_point (Z : product_finite_type → Γ) (x : W.M.F) : stabilizer_of_fixed_point Z (proj_onto_config_range Z x) := (projection_properties_probabilistic_independence_bounds_2 (config_range_nonempty_closed Z).1 (config_range_nonempty_closed Z).2 x).1

theorem zero_coordinate_preserved (Z : product_finite_type → Γ) {x : W.M.F} (hx : x.step_mean = 0) : (proj_onto_config_range Z x).step_mean = 0 := by
  have fix : stabilizer_of_fixed_point Z (proj_onto_config_range Z x).shift_by_neg_mean := fun g hg => by
    rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, W.admissible_smul_unfold, W.action_commutes_with_translation, ← W.admissible_smul_unfold, projection_is_fixed_point Z x g hg]
  have of_target : dist x (proj_onto_config_range Z x).shift_by_neg_mean ≤ dist x (proj_onto_config_range Z x) := by
    rw [dist_comm, dist_comm x]
    exact (proj_distance_le_distance (sub_unit_has_trivial_valuation W) _ hx).1
  have e : (proj_onto_config_range Z x).shift_by_neg_mean = proj_onto_config_range Z x := proj_uniqueness ((config_range_nonempty_closed Z).1.cone_is_star_convex (config_range_nonempty_closed Z).2) fix of_target
  rw [← e, step_function_structure_entropy_decomposition_determinant.vanishes_orthogonal_pair_lattice_steps (sub_unit_has_trivial_valuation W)]

theorem norm_of_map_bounded {A : adelic_structure} (u : A.M.F) : norm_from_origin (proj_onto_special_set u) ≤ |u.step_mean| := by
  obtain ⟨inv, self, -⟩ := projection_properties_probabilistic_independence_bounds_2 (X := A.M.F) special_set_nonempty_closed_probabilistic_independence_bounds_2.1 special_set_nonempty_closed_probabilistic_independence_bounds_2.2 u
  change inner_product_form u (proj_onto_special_set u) = norm_from_origin (proj_onto_special_set u) ^ 2 at self
  have shift_by_neg_mean : inner_product_form u.shift_by_neg_mean (proj_onto_special_set u) ≤ 0 := mean_zero_implies (step_function_structure_entropy_decomposition_determinant.vanishes_orthogonal_pair_lattice_steps (sub_unit_has_trivial_valuation _) u) _ inv
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.pairing_add_const_right, self] at shift_by_neg_mean
  have mean : u.step_mean * (proj_onto_special_set u).step_mean ≤ |u.step_mean| * norm_from_origin (proj_onto_special_set u) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (step_function_structure_entropy_decomposition_determinant.value_bounded_by_norm (sub_unit_has_trivial_valuation _) _) (abs_nonneg _)
  rcases (norm_nonneg_normed_cone_structure_2 (proj_onto_special_set u)).eq_or_lt with h₀ | pos
  · exact h₀ ▸ abs_nonneg _
  · exact le_of_mul_le_mul_right (by linarith) pos

end entropy_decomposition_determinant.probabilistic_independence_bounds.field_lifting_and_implicit_function
