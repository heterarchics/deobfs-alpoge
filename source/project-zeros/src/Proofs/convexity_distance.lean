module

public import Proofs.flow_val_entropy_growth
public import Auxiliary.catron_midpoint_inequality

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace valuation_class_entropy_decomposition_determinant_3
variable {P : Type} (F : valuation_class_entropy_decomposition_determinant_3 P)

theorem spec {V : Type} [Fintype V] [DecidableEq V] [Inhabited V] (y : V → P) :
    place_type_measure_minkowski_constructions.Spec ℚ V fun u v => F.d (y u) (y v) := by
  have h0 : 0 < F.g y + 1 := by linarith [F.g_is_nonneg y]
  refine subset_closure ⟨V, inferInstance, inferInstance, inferInstance, F.exp_kernel_def y (F.g y + 1),
    F.g y + 1, id, F.exponential_metric_is_valid y (by linarith) h0, h0, ?_⟩
  simp [F.exponential_metric_distance y h0, mul_div_cancel₀ _ h0.ne']

theorem count_ones {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) :
    F.d c z ^ 2 ≤ (1 - r) * F.d x z ^ 2 + r * F.d v z ^ 2 - r * (1 - r) * F.d x v ^ 2 := by
  simpa using cat0_metric_geometry.injective_bool_fin_structure.cat (F.spec ![x, v, c, z]) (x := 0) (v := 1) (c := 2) hr
    (by simp [place_type_measure_minkowski_constructions.M.lattice_integral_closure, h₁, h₂]) 3

theorem product_upper_set (a b c e : P) :
    F.d a c ^ 2 + F.d b e ^ 2 ≤ F.d a b ^ 2 + F.d b c ^ 2 + F.d c e ^ 2 + F.d e a ^ 2 := by
  simpa [F.distance_symmetric_cone_color_count c b, F.distance_symmetric_cone_color_count a e] using place_type_measure_minkowski_constructions.four_point_distance_inequality_multilinear_expansion_and_weighted_bounds_3 (F.spec ![a, b, c, e]) 0 1 2 3

end valuation_class_entropy_decomposition_determinant_3

end entropy_decomposition_determinant
