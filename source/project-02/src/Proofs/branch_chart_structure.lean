import Proofs.good_parametrization_discriminant

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ}

structure extended_cell_structure (φ f : B) (b : Fin k → B) (u : integral_data k d) (Δ : MvPolynomial (Fin 1) ℂ)
    (x : ℂ × ℂ → B →ₐ[ℂ] ℂ) : Prop extends good_parametrization_structure φ f b u x where
  lift_to_QD : (convex_hull_of_map u Δ).valid_branch_chart
  lifted_data_construction : discriminant_separability_characterization u Δ
  regular : ∀ h : ℂ × ℂ → ℂ, (∃ y, ∀ z ∈ u.def_X univ, h z = x z y) ↔ is_integral_over_adjoin u Δ h

structure branch_chart_data (u : integral_data k d) (Δ : MvPolynomial (Fin 1) ℂ) (β : ℂ) {ι : Type} [Fintype ι] (e : ι → ℕ)
    (σ : ι → ℂ → ℂ × ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  index_pos : ∀ i, 0 < e i
  sum : ∑ i, e i = k
  mem : ∀ i, ∀ s ∈ punctured_disk (e i) r, σ i s ∈ u.def_X univ ∧ (σ i s).1 = β + s ^ e i
  unique : ∀ z ∈ u.def_X (ball β r), ∃! p : ι × ℂ, p.2 ∈ punctured_disk (e p.1) r ∧ σ p.1 p.2 = z
  V_smoothness_transfer : ∀ h, (convex_hull_of_map u Δ).monodromy_around_circle h → ∀ i, DifferentiableOn ℂ (h ∘ σ i) (punctured_disk (e i) r)

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
