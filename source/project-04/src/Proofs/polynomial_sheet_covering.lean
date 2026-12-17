import Proofs.covering_map_branch_inversion

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.covering_sheets_mobius_maps
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1}

theorem eval_nonzero_on_sphere_for_univariate {Δ : MvPolynomial (Fin 1) ℂ} {r : ℝ}
    (hr : ∀ b : ℂ, MvPolynomial.eval (fun _ => b) Δ = 0 → ‖b‖ + r < r⁻¹ ∧
      ∀ b' : ℂ, MvPolynomial.eval (fun _ => b') Δ = 0 → b' ≠ b → 2 * r < ‖b' - b‖)
    {b : Option ℂ} (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) Δ = 0) {t : ℂ} (ht : t ∈ punctured_disk 1 r) :
    MvPolynomial.eval (fun _ => branch_map b 1 t) Δ ≠ 0 := by
  intro h0
  obtain ⟨height_of_finite_family_nonneg, ht⟩ := ht
  rw [pow_one] at ht
  have hpos := norm_pos_iff.2 height_of_finite_family_nonneg
  cases b with
  | none =>
    have h1 := (hr _ h0).1
    simp only [branch_map, Option.elim, pow_one, norm_inv] at h1
    have h2 := inv_strictAnti₀ hpos ht
    linarith
  | some c =>
    have h1 := (hr c (hb c rfl)).2 _ h0 (by simpa [branch_map] using height_of_finite_family_nonneg)
    simp only [branch_map, Option.elim, pow_one, add_sub_cancel_left] at h1
    linarith

theorem unique_covering_by_sheets (pd : factor_through_subvariety) (hC : C.valid_branch_chart) (b : Option ℂ) {r : ℝ} (hr : 0 < r)
    (hΔ : ∀ t ∈ punctured_disk 1 r, MvPolynomial.eval (fun _ => branch_map b 1 t) C.Δ ≠ 0) :
    ∃ (k : ℕ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X), (∀ i, 0 < e i ∧ ContinuousOn (σ i) (punctured_disk (e i) r) ∧
      ∀ s ∈ punctured_disk (e i) r, σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = branch_map b (e i) s) ∧
      ∀ x ∈ C.Ω, embed_option_sigma b (C.p x 0) ∈ punctured_disk 1 r →
        ∃! z : Fin k × ℂ, z.2 ∈ punctured_disk (e z.1) r ∧ σ z.1 z.2 = x := by
  have hd : punctured_disk 1 r = ball 0 r \ {0} := by
    ext t
    simp [punctured_disk, and_comm]
  obtain ⟨k, e, σ, h1, h2⟩ := pd C.Ω (fun x => embed_option_sigma b (C.p x 0)) r hr (covering_map_on_punctured_ball hC b hΔ)
    fun t _ => by
      refine Finite.of_finite_image ((hC.2.2.2 fun _ => branch_map b 1 t).subset ?_) Subtype.val_injective.injOn
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨x.2, ?_⟩
      rw [mem_preimage, mem_singleton_iff, ← punctured_disk_root_topology.singleton_funext (C.p x),
        (mobius_or_shift_power_eq_iff_branch_map b 1 _ t).1 (hx.trans (pow_one t).symm)]
  refine ⟨k, e, fun i s => σ i s, fun i => ⟨(h1 i).1, continuous_subtype_val.comp_continuousOn (h1 i).2.1,
    fun s hs => ⟨(σ i s).2, (mobius_or_shift_power_eq_iff_branch_map b _ _ s).1 ((h1 i).2.2 s hs)⟩⟩, fun x hx hc => ?_⟩
  simpa only [Subtype.ext_iff] using h2 ⟨x, hx⟩ (hd ▸ hc)

theorem covering_invariant_under_equiv {ι κ : Type} {β : ι → Option ℂ} {e : ι → ℕ} {σ : ι → ℂ → X} {r : ℝ}
    (h : C.chart_parametrization_condition β e σ r) (ε : κ ≃ ι) : C.chart_parametrization_condition (β ∘ ε) (e ∘ ε) (σ ∘ ε) r := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, h1, fun i => h2 (ε i), fun x hx hc => ?_⟩
  exact ((ε.prodCongr (Equiv.refl ℂ)).existsUnique_congr fun _ => Iff.rfl).2 (h3 x hx hc)

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.covering_sheets_mobius_maps
