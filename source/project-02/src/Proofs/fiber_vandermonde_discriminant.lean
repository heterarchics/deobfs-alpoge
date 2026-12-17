import Proofs.hahn_series_algebra
import Proofs.polynomial_growth_bound_3

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {k : ℕ} {A : Subalgebra ℂ ℂ⸨X⸩} {φ : A}

theorem dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.inverse_bounded {b : Fin k → A} (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) (h : A) (β : ℂ) (ρ : ℝ) :
    ∃ M : ℝ, ∀ x : A →ₐ[ℂ] ℂ, x φ ∈ ball β ρ → ‖x h‖ ≤ M := by
  obtain ⟨C, N, hC, hM⟩ := hb.function_growth_bounds h
  refine ⟨C * (1 + (‖β‖ + ρ) ^ 2) ^ N, fun x hx => (hM x).trans ?_⟩
  have h₁ : ‖x φ‖ ≤ ‖β‖ + ρ := norm_le_of_mem_closedBall (ball_subset_closedBall hx)
  gcongr

theorem fiber_cardinality_equals_degree_discriminant_fiber_algebra_2 {f : A} {T : ℂ} {p : ℂ[X]} (hp : p.Separable) (hk : p.natDegree = k)
    (hb : BijOn (fun x => x f) (adjoin_element_of_sequence φ T) (p.rootSet ℂ)) : (adjoin_element_of_sequence φ T).ncard = k := by
  rw [← hb.injOn.ncard_image, hb.image_eq, ← hk,
    ← card_rootSet_eq_natDegree (K := ℂ) hp (IsAlgClosed.splits _), ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]

theorem vandermonde_determinant_identity_discriminant_fiber_algebra {f : A} {T : ℂ} {p : ℂ[X]} (hp : p.Separable)
    (hb : BijOn (fun x => x f) (adjoin_element_of_sequence φ T) (p.rootSet ℂ)) (h : Fin k → A) (v : ℂ → Fin k → ℂ)
    (frame_derivative_formula : ∀ x ∈ adjoin_element_of_sequence φ T, ∀ a, v (x f) a = x (h a)) :
    (Matrix.of fun a a' => (p.roots.map fun Y => v Y a * v Y a').sum).det = vandermonde_moment_matrix φ h T := by
  classical
  refine congrArg Matrix.det (Matrix.ext fun a a' => ?_)
  rw [Matrix.of_apply, Matrix.of_apply, finsum_mem_eq_of_bijOn (g := fun Y => v Y a * v Y a') _ hb
    fun x hx => by rw [frame_derivative_formula x hx, frame_derivative_formula x hx], rootSet_def, finsum_mem_coe_finset, aroots_def, Algebra.algebraMap_self,
    Polynomial.map_id, Finset.sum_eq_multiset_sum, Multiset.toFinset_val, (nodup_roots hp).dedup]

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
