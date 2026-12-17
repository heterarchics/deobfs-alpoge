import Proofs.bounded_complex_properties
import Proofs.matrix_rank_degree_bound

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.matrix_degree_bounds_and_growth
open Matrix MvPolynomial
theorem matrix_vector_degree_bound {k σ μ ν : Type} [Field k] [Fintype σ] [Fintype ν] {R b : ℕ} {M : Matrix μ ν (MvPolynomial σ k)} (l : 16 ≤ R)
    (h1 : Fintype.card σ ≤ R) (h2 : finite_gen_and_algebraic_trivial R M) (h3 : ∀ i j, (M i j).totalDegree ≤ R) (e : ack 5 R ≤ b) :
    (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span (MvPolynomial σ k) {y | M *ᵥ y = 0 ∧ ∀ j, (y j).totalDegree ≤ b}) ∧
    ∀ x d, (∀ i, ((M *ᵥ x) i).totalDegree ≤ d) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j, (y j).totalDegree ≤ b * (d + 1) :=
  have o := (hb_bounded_by_ackermann5 h1 le_rfl l).trans e
  (kernel_span_and_degree_reduction h1 h2 h3).imp (fun h x z => Submodule.span_mono (fun _ y => And.intro y.1 fun j => (y.2 j).trans o) (h x z))
    fun h x d z => (h x d z).imp fun _ y => ⟨y.1, fun j => (y.2 j).trans (Nat.mul_le_mul_right _ o)⟩
theorem is_K : K.matrix_kernel_degree_bound_bounded_complex_field_properties := fun _ _ _ _ _ _ _ R M b h1 h2 h3 =>
  matrix_vector_degree_bound (le_trans (by norm_num) b) h1 (matrix_rank_bound_by_cols h2 M) h3 (ack_mono_left R (by norm_num : 5 ≤ 6))

end fast_growing_bounds_algebraic.matrix_degree_bounds_and_growth
