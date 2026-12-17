module

public import Proofs.witt_vector_teichmuller_axioms
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities

@[expose] public section

open scoped NNReal
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space spectral_character_approximation.witt_vector_p_adic_framework

namespace elementary_row_addition

def elementary_row_addition_matrix {R σ : Type} [CommRing R] [DecidableEq σ] (α γ : σ) (c : R) : Matrix σ σ R :=
  (1 : Matrix σ σ R).updateRow α (Pi.single α (1 : R) + c • (Pi.single γ (1 : R) : σ → R))

theorem elementary_row_addition_det_eq_one {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (c : R) :
    (elementary_row_addition_matrix α γ c).det = 1 := by
  have height_bound_bilinear : ∀ k : σ, (Pi.single k (1 : R) : σ → R) = (1 : Matrix σ σ R) k := by
    intro k
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  unfold elementary_row_addition_matrix
  rw [height_bound_bilinear α, height_bound_bilinear γ, Matrix.det_updateRow_add_smul_self _ h, Matrix.det_one]

theorem row_addition_as_matrix_mul {R σ A : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (w : Matrix σ A R)
    (α γ : σ) (c : R) : w.updateRow α (w α + c • w γ) = elementary_row_addition_matrix α γ c * w := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [elementary_row_addition_matrix, Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply, Finset.sum_add_distrib,
      add_mul]
  · simp [elementary_row_addition_matrix, Matrix.mul_apply, Matrix.updateRow_ne hk, Matrix.one_apply]

end elementary_row_addition

theorem witt_vector_row_operation_property_witt_vector_teichmuller_main_properties : elementary_row_addition := by
  intro hN h_intro_14 hSB p _ _ W n ζ ξ κ hn hp hex h_sum_filter hT hU A σ _ _ _ _ Z w a α γ i χ kernel_nonzero_2 one_point_weighted_sum_probabilistic_independence_bounds hw h_pos_zero_two
  rw [elementary_row_addition.row_addition_as_matrix_mul]
  refine h_intro_14 hN p W n ζ ξ κ hn hp hex h_sum_filter hT (elementary_row_addition.elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i * χ)) a ?_ ?_ Z w one_point_weighted_sum_probabilistic_independence_bounds hw
  · rw [elementary_row_addition.elementary_row_addition_det_eq_one kernel_nonzero_2]
    exact isUnit_one
  · intro E hE
    exact hSB hN p W n ζ ξ κ hn hp hex h_sum_filter hT hU E a α γ i χ kernel_nonzero_2 hE h_pos_zero_two

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
