import Proofs.polynomial_sheet_covering

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

open covering_sheets_mobius_maps

private theorem root_separation_uniqueness {Δ : MvPolynomial (Fin 1) ℂ} {r : ℝ}
    (hr : ∀ b : ℂ, MvPolynomial.eval (fun _ => b) Δ = 0 → ‖b‖ + r < r⁻¹ ∧
      ∀ b' : ℂ, MvPolynomial.eval (fun _ => b') Δ = 0 → b' ≠ b → 2 * r < ‖b' - b‖)
    {b b' : Option ℂ} (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) Δ = 0)
    (hb' : ∀ c, b' = some c → MvPolynomial.eval (fun _ => c) Δ = 0) {z : ℂ} (h : embed_option_sigma b z ∈ punctured_disk 1 r)
    (h' : embed_option_sigma b' z ∈ punctured_disk 1 r) : b = b' := by
  have key : ∀ c, MvPolynomial.eval (fun _ => c) Δ = 0 → embed_option_sigma none z ∈ punctured_disk 1 r →
      embed_option_sigma (some c) z ∉ punctured_disk 1 r := fun c hc h₁ h₂ => by
    have hz : 0 < ‖z‖ := norm_pos_iff.2 fun e => h₁.1 (by simp [embed_option_sigma, e])
    have h₃ : ‖z‖⁻¹ < r := by simpa [embed_option_sigma] using h₁.2
    have h₄ : ‖z - c‖ < r := by simpa [embed_option_sigma] using h₂.2
    linarith [inv_lt_of_inv_lt₀ hz h₃, norm_sub_norm_le z c, (hr c hc).1]
  cases b with
  | none =>
    cases b' with
    | none => rfl
    | some c' => exact absurd h' (key c' (hb' c' rfl) h)
  | some c =>
    cases b' with
    | none => exact absurd h (key c (hb c rfl) h')
    | some c' =>
      by_contra kernel_nonzero
      have h₁ : ‖z - c‖ < r := by simpa [embed_option_sigma] using h.2
      have h₂ : ‖z - c'‖ < r := by simpa [embed_option_sigma] using h'.2
      have h₃ := (hr c (hb c rfl)).2 c' (hb' c' rfl) fun e => kernel_nonzero (e ▸ rfl)
      have h₄ : c' - c = z - c - (z - c') := by ring
      linarith [norm_sub_le (z - c) (z - c'), h₄ ▸ h₃]

theorem branched_cover_chart_parametrizable : local_branched_cover_implies_chart_parametrizable := by
  intro pd X _ C hC
  have morphism_evaluation_at_points := punctured_disk_root_topology.nonzero_univariate_poly_finite_roots hC.1
  obtain ⟨r, hr, hsep⟩ := finite_set_separation_bound morphism_evaluation_at_points
  let B : Set (Option ℂ) := {b | ∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0}
  have hB : B.Finite := ((morphism_evaluation_at_points.image some).insert none).subset fun b hb => by
    cases b with
    | none => exact mem_insert _ _
    | some c => exact mem_insert_of_mem _ ⟨c, hb c rfl, rfl⟩
  have := hB.to_subtype
  choose k e σ he hx using fun b : B =>
    unique_covering_by_sheets pd hC b.1 hr fun t ht => eval_nonzero_on_sphere_for_univariate hsep b.2 ht
  have h : C.chart_parametrization_condition (fun i : Σ b, Fin (k b) => i.1.1) (fun i => e i.1 i.2) (fun i => σ i.1 i.2) r := by
    refine ⟨hr, hsep, fun i => ⟨(he i.1 i.2).1, i.1.2, (he i.1 i.2).2⟩, fun x h_sub_eq box_extension_bound => ?_⟩
    have hΔ : MvPolynomial.eval (fun _ => C.p x 0) C.Δ ≠ 0 := by
      rw [punctured_disk_root_topology.singleton_funext]
      exact hC.2.1 x h_sub_eq
    obtain ⟨b, hb⟩ : ∃ b : B, embed_option_sigma b.1 (C.p x 0) ∈ punctured_disk 1 r := by
      rcases box_extension_bound with hz | ⟨c, hc, hz⟩
      · have hpos := (inv_pos.2 hr).trans hz
        refine ⟨⟨none, fun _ h => absurd h (by simp)⟩, inv_ne_zero (norm_pos_iff.1 hpos), ?_⟩
        simpa [embed_option_sigma] using inv_lt_of_inv_lt₀ hr hz
      · refine ⟨⟨some c, fun _ h => Option.some.inj h ▸ hc⟩, sub_ne_zero.2 fun h => hΔ (h ▸ hc), ?_⟩
        simpa [embed_option_sigma] using hz
    obtain ⟨z, hz, huniq⟩ := hx b x h_sub_eq hb
    refine ⟨(⟨b, z.1⟩, z.2), hz, ?_⟩
    rintro ⟨⟨b', i⟩, s⟩ ⟨hs, hsx⟩
    have hb' : embed_option_sigma b'.1 (C.p x 0) ∈ punctured_disk 1 r := by
      rw [(mobius_or_shift_power_eq_iff_branch_map b'.1 (e b' i) _ s).2 (hsx ▸ ((he b' i).2.2 s hs).2)]
      exact ⟨pow_ne_zero _ hs.1, by simpa using hs.2⟩
    obtain rfl : b' = b := Subtype.ext (root_separation_uniqueness hsep b'.2 b.2 hb' hb)
    rw [← huniq (i, s) ⟨hs, hsx⟩]
  exact ⟨_, _, _, _, r, covering_invariant_under_equiv h (Finite.equivFin _).symm⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
