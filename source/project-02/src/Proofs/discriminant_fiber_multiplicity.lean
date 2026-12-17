import Proofs.branch_chart_structure
import Proofs.fiber_bijection_interpolation

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : integral_data k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}


theorem existence_of_witness_tuple_discriminant_fiber_algebra (hL : entropy_admissibility) (hF : discriminant_and_separability) (hG : analytic_characterization_of_fibers) {γ : ℕ} (hB : order_gap_property B γ) (hk : 0 < k)
    (hφ : leading_term_at_k k φ.1) (hf : leading_term_at_k (k + 1) f.1) (he : denominator_2 u.1 φ f = 0) (hN : IsIntegrallyClosed B)
    (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) : ∃ (Δ : MvPolynomial (Fin 1) ℂ) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ), extended_cell_structure φ f b u Δ x := by
  obtain ⟨Δ, x, hs, total_coeff_degree, hx, -, hreg⟩ := hG B γ k d φ f u hB hk hφ hf he hN
  have H := interpolation_property_with_conditions hF hB hk hφ hf he hb hx
  refine ⟨Δ, x, H, hs, fun ξ => ⟨fun h => ?_, fun h => ?_⟩, hreg⟩
  · have hn := (hL.lintegral_tsum_ite_eq_change_of_vars 1 _ _ hs).2.1 ξ h
    rw [eval_single_variable_mvpoly, total_coeff_degree] at hn
    obtain ⟨z, hz⟩ := nonempty_of_ncard_ne_zero (hn.trans_gt hk).ne'
    exact hz.1 ▸ hz.2.1
  · obtain ⟨w, hw⟩ := nonempty_of_ncard_ne_zero ((H.branch_cardinality_equality h).trans_gt hk).ne'
    obtain ⟨z, hz, -⟩ := (H.bijection_on_separable_fiber h).surjOn hw
    have hz' : z ∈ (convex_hull_of_map u Δ).fiber_of_p ξ := eval_single_variable_mvpoly u Δ ξ ▸ hz
    exact hz'.2 ▸ hs.2.1 z hz'.1

theorem extended_cell_structure.degree_2 (H : extended_cell_structure φ f b u Δ x) (hL : entropy_admissibility) : (convex_hull_of_map u Δ).degree_2 = k := by
  obtain ⟨T, hT⟩ := H.cofinite.exists
  rw [← (hL.lintegral_tsum_ite_eq_change_of_vars 1 _ _ H.lift_to_QD).2.1 (fun _ => T) ((H.lifted_data_construction _).2 hT), eval_single_variable_mvpoly, (H.bijection_on_separable_fiber hT).ncard_eq,
    H.branch_cardinality_equality hT]

private theorem extended_cell_structure.fiber_card_bound_at_root (H : extended_cell_structure φ f b u Δ x) (hE : fiber_count_bound_height_bound_conjectures_3) {l : ℕ}
    {β' : Fin l → Option ℂ} {e : Fin l → ℕ} {σ : Fin l → ℂ → ℂ × ℂ} {r : ℝ} (h : (convex_hull_of_map u Δ).chart_parametrization_condition β' e σ r) (β : ℂ) :
    u.local_component_count β (if MvPolynomial.eval (fun _ => β) Δ = 0 then Finset.card {i | β' i = some β} else k) := by
  refine hE k d u _ (convex_hull_of_map u Δ) Prod.snd l β' e σ r H.pos H.lift_to_QD h continuousOn_snd
    (H.cofinite.mono fun T hT => ?_) β
  rw [eval_single_variable_mvpoly]
  exact ((H.bijOn T hT).comp (H.bijection_on_separable_fiber hT)).congr fun z hz => (H.point z ⟨mem_univ _, hz.2⟩).2

private theorem fiber_membership_from_ball {X ι : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} {β' : ι → Option ℂ} {e : ι → ℕ}
    {σ : ι → ℂ → X} {r : ℝ} (h : C.chart_parametrization_condition β' e σ r) {β : ℂ} (hβ : MvPolynomial.eval (fun _ => β) C.Δ = 0) {i : ι}
    {s : ℂ} (hs : s ∈ punctured_disk (e i) r) (hz : C.p (σ i s) 0 ∈ ball β r) : β' i = some β := by
  obtain ⟨-, hb, -, hp⟩ := h.2.2.1 i
  rw [(hp s hs).2, mem_ball_iff_norm] at hz
  obtain ⟨h₁, h₂⟩ := h.2.1 β hβ
  cases hi : β' i with
  | none =>
    rw [hi] at hz
    have h₃ : r⁻¹ < ‖(s ^ e i)⁻¹‖ := by
      rw [norm_inv, norm_pow]
      exact inv_strictAnti₀ (pow_pos (norm_pos_iff.2 hs.1) _) hs.2
    simp only [branch_map, Option.elim] at hz
    linarith [norm_le_norm_add_norm_sub' (s ^ e i)⁻¹ β]
  | some c =>
    rw [hi] at hz
    by_contra kernel_nonzero
    have h₃ := h₂ c (hb c hi) fun h => kernel_nonzero (congrArg some h)
    have h₄ := norm_sub_le (c + s ^ e i - β) (s ^ e i)
    rw [add_sub_right_comm, add_sub_cancel_right, ← add_sub_right_comm, norm_pow] at h₄
    simp only [branch_map, Option.elim] at hz
    linarith [hs.2]

theorem extended_cell_structure.separable_fiber_multiplicity_k (H : extended_cell_structure φ f b u Δ x) (hL : entropy_admissibility) (hE : fiber_count_bound_height_bound_conjectures_3) {β : ℂ}
    (hβ : (u.F β).Separable) : u.local_component_count β k := by
  obtain ⟨l, β', e, σ, r, h⟩ := hL.two_element_finset _ _ H.lift_to_QD
  simpa only [ite_eq_right ((H.lifted_data_construction fun _ => β).2 hβ)] using H.fiber_card_bound_at_root hE h β

private theorem extended_cell_structure.nonseparable_fiber_covering_data (H : extended_cell_structure φ f b u Δ x) (hL : entropy_admissibility) {l : ℕ} {β' : Fin l → Option ℂ}
    {e : Fin l → ℕ} {σ : Fin l → ℂ → ℂ × ℂ} {r : ℝ} (h : (convex_hull_of_map u Δ).chart_parametrization_condition β' e σ r) {β : ℂ}
    (h0 : MvPolynomial.eval (fun _ => β) Δ = 0) :
    branch_chart_data u Δ β (fun i : {i // β' i = some β} => e i) (fun i => σ i) r where
  pos := h.1
  index_pos i := (h.2.2.1 i).1
  sum := by
    rw [← H.degree_2 hL, ← (hL.one_dim_chart_analytic _ _ l β' e σ r H.lift_to_QD h).2.2.2.2.2.1 (some β) fun c hc => Option.some.inj hc ▸ h0]
    exact (Finset.sum_subtype _ (by simp) e).symm
  mem i s hs := by
    have := (h.2.2.1 i).2.2.2 s hs
    rwa [i.2] at this
  unique z hz := by
    obtain ⟨⟨i, s⟩, ⟨hs, rfl⟩, hu⟩ := h.2.2.2 z ⟨mem_univ _, hz.2⟩ (Or.inr ⟨β, h0, mem_ball_iff_norm.1 hz.1⟩)
    refine ⟨(⟨i, fiber_membership_from_ball h h0 hs hz.1⟩, s), ⟨hs, rfl⟩, fun p hp => ?_⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hu (p.1.1, p.2) hp)
    exact Prod.ext (Subtype.ext h₁) h₂
  V_smoothness_transfer F hF i := (hL.one_dim_chart_analytic _ _ l β' e σ r H.lift_to_QD h).1 F i hF

theorem extended_cell_structure.nonseparable_fiber_multiplicity_bound (H : extended_cell_structure φ f b u Δ x) (hL : entropy_admissibility) (hE : fiber_count_bound_height_bound_conjectures_3) {β : ℂ}
    (hβ : ¬ (u.F β).Separable) : ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ) (σ : ι → ℂ → ℂ × ℂ) (r : ℝ),
      branch_chart_data u Δ β e σ r ∧ u.local_component_count β (Fintype.card ι) := by
  obtain ⟨l, β', e, σ, r, h⟩ := hL.two_element_finset _ _ H.lift_to_QD
  have h0 : MvPolynomial.eval (fun _ => β) Δ = 0 := by_contra fun h0 => hβ ((H.lifted_data_construction fun _ => β).1 h0)
  refine ⟨_, _, _, _, r, H.nonseparable_fiber_covering_data hL h h0, ?_⟩
  have := H.fiber_card_bound_at_root hE h β
  rwa [ite_eq_left h0, ← Fintype.card_subtype] at this

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
