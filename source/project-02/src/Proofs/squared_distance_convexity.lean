module

public import Proofs.entropy_valuation_growth
public import Auxiliary.cat0_geodesic_embedding

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace valuation_class_entropy_decomposition_determinant_2
variable {P : Type} (F : valuation_class_entropy_decomposition_determinant_2 P)

theorem spec {V : Type} [Fintype V] [DecidableEq V] [Inhabited V] (y : V → P) :
    place_type_measure_minkowski_constructions.Spec ℚ V fun u v => F.d (y u) (y v) := by
  have h0 : 0 < F.g y + 1 := by linarith [F.g_nonneg_cone_color_count y]
  refine subset_closure ⟨V, inferInstance, inferInstance, inferInstance, F.exp_kernel_def y (F.g y + 1), F.g y + 1, id,
    F.exp_kernel_is_psd y (by linarith) h0, h0, ?_⟩
  ext u v
  rw [id, id, F.exp_kernel_d_formula y h0, mul_div_cancel₀ _ h0.ne']

theorem count_ones {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) :
    F.d c z ^ 2 ≤ (1 - r) * F.d x z ^ 2 + r * F.d v z ^ 2 - r * (1 - r) * F.d x v ^ 2 :=
  cat0_metric_geometry.main_structure_unitary_approximation_setup.cat (F.spec ![x, v, c, z]) (x := 0) (v := 1) (c := 2) hr ⟨h₁, h₂⟩ 3

theorem quadratic_poly_def (a b c e : P) :
    F.d a c ^ 2 + F.d b e ^ 2 ≤ F.d a b ^ 2 + F.d b c ^ 2 + F.d c e ^ 2 + F.d e a ^ 2 := by
  have := place_type_measure_minkowski_constructions.four_point_distance_inequality_multilinear_expansion_and_weighted_bounds_2 (F.spec ![a, b, c, e]) 0 1 2 3
  rw [F.d_symm b c, F.d_symm e a]
  exact this

end valuation_class_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
