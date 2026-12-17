module

public import Proofs.shear_matrix_equidistribution
public import Proofs.norm_lattice_join
public import Proofs.finset_sum_pair_ops

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.cross_modular_distance

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {Γ Δ : Type} {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ}

theorem independent_random_variables_orthogonal (h : Indep Z Z') {x u : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_coloring Z x) (hu : stabilizer_of_coloring Z' u) :
    inner_product_form x u = 0 := by
  have := modular_pair_constructions.indep_add_left_cancels h hN hx ((fixed_set_of_cocycle_nonempty_closed Z').1.zero) hu
  rwa [op_zero_right, zero_cone_shift_subtraction_properties] at this

theorem indep_addition_associative (h : Indep Z Z') {x y z : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z' y)
    (hz : stabilizer_of_coloring Z' z) : (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hxz := independent_random_variables_orthogonal h hN hx hz
  have hxy := independent_random_variables_orthogonal h hN hx hy
  have h_indep_orthogonal := independent_random_variables_orthogonal h hN hx ((fixed_set_of_cocycle_nonempty_closed Z').1.box _ hz _ hy)
  have hzxy : inner_product_form z (x ⊞₂ y) = inner_product_form z y := by
    rw [inner_symm_normed_cone_structure, modular_pair_constructions.indep_add_left_cancels h hN hx hy hz, inner_symm_normed_cone_structure]
  rw [op_commutativity (x ⊞₂ y) z, Top.lattice_swap_under_triangle_inequality (by rw [hzxy, inner_symm_normed_cone_structure z x, hxz, zero_add])
    (by rw [h_indep_orthogonal, hxz, hxy, add_zero]), op_commutativity z y]

end spectral_character_approximation.zmod_equidistribution_main.cross_modular_distance
