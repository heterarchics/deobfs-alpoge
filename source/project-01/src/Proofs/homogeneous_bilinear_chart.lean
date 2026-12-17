import Proofs.fisher_metric_correction
import Proofs.analytic_inverse_homogeneous

set_option autoImplicit false

open MvPolynomial Filter Topology
open Matrix hiding vec
open scoped ComplexOrder
open derivation_frame_existence

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace torsion_bound_explicit
variable {n N : ℕ}

theorem nz {p : E n → E N} {y : E n} (h : nondegenerate_analytic_point p y) : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by simp [z])).1

theorem nonzero_self_pair_nonzero {x : E N} (h : x ≠ 0) : inner_product_def x x ≠ 0 := fun z => h (dotProduct_star_self_eq_zero.1 z)

theorem ae_proportional {x z : E N} (hx : x ≠ 0) (e : proj_comp_distrib x = proj_comp_distrib z) : ∃ t : ℂ, x = t • z := by
  refine ⟨inner_product_def z x / inner_product_def z z, _root_.funext fun i => ?_⟩
  have k : ∀ u : E N, ∑ j, proj_comp_distrib u i j * x j = inner_product_def u x / inner_product_def u u * u i := fun u => by
    show ∑ j, u i * star (u j) / inner_product_def u u * x j = (∑ j, star (u j) * x j) / inner_product_def u u * u i
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have := k x
  rw [e, k z, div_self (nonzero_self_pair_nonzero hx), one_mul] at this
  exact this.symm

theorem homogeneous_bilinear_scalar_pullout {J : Type} {G : J → hermitian_complex_structure N} {d : ℕ} (hg : ∀ j, (G j).IsHomogeneous d) (r : ℂ) (z w : E N) :
    polynomial_evaluation_pairing G (r • z) w = r ^ (d - 1) • polynomial_evaluation_pairing G z w := by
  refine _root_.funext fun j => ?_
  show ∑ i, _ = r ^ (d - 1) * ∑ i, _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [loc_scale (hg j).pderiv, mul_assoc]

end torsion_bound_explicit
open torsion_bound_explicit

theorem chart_transition_homogeneous_holds : chart_transition_homogeneous := by
  intro n N d J M _ G ε c c' p p' x
  refine ⟨fun h => ⟨⟨h.1, h.2.mono fun y q => ⟨q.1, q.2.2.1⟩⟩, ?_⟩, fun h h' => ?_⟩
  · filter_upwards [c.open_target.mem_nhds (c.map_source h.1), h.2.eventually_nhds] with y m q
    refine ⟨c.map_target m, ?_⟩
    rw [c.right_inv m]
    exact q
  have s1 : ContinuousAt c.symm (c x) := c.continuousAt_symm (c.map_source h.1)
  have li := c.left_inv h.1
  have matrix_product_identity_with_ratios : ContinuousAt (c' ∘ c.symm) (c x) := ContinuousAt.comp_of_eq (c'.continuousAt h'.1) s1 li
  have t0 : (c' ∘ c.symm) (c x) = c' x := congrArg c' li
  have tt : Tendsto (c' ∘ c.symm) (𝓝 (c x)) (𝓝 (c' x)) := by
    rw [← t0]
    exact matrix_product_identity_with_ratios
  have sr : ∀ᶠ y in 𝓝 (c x), c.symm y ∈ c'.source := s1.eventually_mem (by
    rw [li]
    exact c'.open_source.mem_nhds h'.1)
  have i0 := h.2.self_of_nhds.1
  have choice_I2_lower_bound := (tt.eventually h'.2).self_of_nhds.1
  obtain ⟨a, r, b, poly_f, e⟩ := index_type_constructor (τ := c' ∘ c.symm) i0.1 (nz i0) choice_I2_lower_bound.1 choice_I2_lower_bound.2 matrix_product_identity_with_ratios (by
    filter_upwards [h.2, tt.eventually h'.2, sr] with y q q' m
    exact ae_proportional (nz q.1) (q.2.trans ((congrArg ε (c'.left_inv m).symm).trans q'.2.symm)))
  refine ⟨fun hg k => ⟨h.1, ?_⟩, a, fun y => (r y)⁻¹, b.inv poly_f, ?_⟩
  · filter_upwards [h.2, tt.eventually k.2, a.eventually_analyticAt, b.eventually_analyticAt, e.eventually_nhds,
      b.continuousAt.eventually_ne poly_f] with y q q' a' b' e' n0
    have e0 := e'.self_of_nhds
    refine ⟨q.1, ⟨nz q.1, fun j => by rw [e0, loc_scale (hg j), q'.2.1.2 j, mul_zero]⟩, q.2, fun w => ?_⟩
    rw [← matrix_image q.1.2 q'.1.1 a' b' n0 e' w, ← q'.2.2.2 w, e0, homogeneous_bilinear_scalar_pullout hg, smul_eq_zero_iff_right (pow_ne_zero _ n0)]
  · filter_upwards [e, b.continuousAt.eventually_ne poly_f] with y e' n0
    refine ⟨inv_ne_zero n0, ?_⟩
    rw [e', smul_smul, inv_mul_cancel₀ n0, one_smul]
    rfl

end ideal_saturation_main_theorems.spectral_sl2_analytic
