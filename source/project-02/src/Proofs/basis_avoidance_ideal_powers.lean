import Proofs.alg_indep_field_bound

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem surj_units_and_elements (valuation_to_absolute_value_valuation_norm_height_bounds : basis_element_not_in_span) {ι A : Type} [CommRing A] [Algebra ℂ A] [Countable ι] (e : Module.Basis ι ℂ A)
    (ψ : A) (hψ : ∀ y : A, ∃ p : ℂ[X][X], p.Monic ∧ p.eval₂ (aeval ψ : ℂ[X] →ₐ[ℂ] A).toRingHom y = 0)
    (s : Finset ι) (i₀ : ι) : ∃ a : s → ℂ, ∀ (x x' : A →ₐ[ℂ] ℂ) (m n δ : ℕ),
      Module.rank ℂ (A ⧸ RingHom.ker x ^ m * RingHom.ker x' ^ n) = (δ + 1 : ℕ) → ({x, x'} : Set _).ncard < δ →
      Subalgebra.toSubmodule (fiber_marginal_sum (RingHom.ker x ^ m * RingHom.ker x' ^ n)) ⊔ Submodule.span ℂ (e '' s) = ⊤ →
      ∀ β : ℂ, e i₀ + ∑ i : s, a i • e i - algebraMap ℂ A β ∉ RingHom.ker x ^ m * RingHom.ker x' ^ n := by
  obtain ⟨K₀, hK, h₁, hm, hS⟩ := existence_of_countable_base_field_with_trdeg_bound e ψ hψ
  obtain ⟨a, ha⟩ := exists_algebraic_independent_family_over_countable_subfield K₀ hK s
  refine ⟨a, fun x x' m n δ hr hδ hsup β hβ => ?_⟩
  obtain ⟨K₁, pred_trace, hx⟩ := hS {x, x'} (toFinite _)
  have hle : ∀ y, coeffs_in_subfield_discriminant_fiber_algebra e K₀ y → coeffs_in_subfield_discriminant_fiber_algebra e K₁.toSubfield y := fun y hy i => K₁.algebraMap_mem ⟨_, hy i⟩
  have h_deformation := integral_closure_span_complement (hle _ h₁) (integral_closure_ker_powers_mul (hle _ h₁) (fun i j => hle _ (hm i j))
    x x' (hx x (by simp)) (hx x' (by simp)) m n)
  refine valuation_to_absolute_value_valuation_norm_height_bounds ι A e K₀ K₁ {w | w ∈ fiber_marginal_sum (RingHom.ker x ^ m * RingHom.ker x' ^ n) ∧ coeffs_in_subfield_discriminant_fiber_algebra e K₁.toSubfield w}
    s i₀ a δ ha (fun w hw => hw.2) (pred_trace.trans_lt (by exact_mod_cast hδ))
    (by rw [h_deformation, rank_quotient_complement_subalgebra hr]) (by rw [h_deformation, hsup]) ?_
  rw [h_deformation]
  exact subalgebra_complement_mem_iff.2 ⟨β, hβ⟩

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
