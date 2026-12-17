import Proofs.shift_compat_discriminant
import Proofs.domain_complex_embedding

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem existence_separable_shift (cl : conjecture_bundle_reduced_basis_valuation) (product_gaussian_measure : subalgebra_genus_properties) (pf : uniform_discriminant_family) (nm : integrally_closed_characterization) (sf : existence_large_cardinality_element)
    {g k d : ℕ} {C : step_function_structure_matrix_step_filtration_foundations ℂ g} (hC : C.good_hypotheses) (hn : IsIntegrallyClosed C.ring) (hg : 2 * g + 6 ≤ k)
    (hd : d + 1 = 2 * g + k) : ∃ a : Fin k → ℤ, ∀ (a' : Fin (k + 1) → ℂ) (u : integral_data k d),
      shift_compatibility_discriminant_fiber_algebra C (fun j => (a j : ℂ)) a' u → (pad_with_N u.2).Separable := by
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  obtain ⟨φ, hφ, hβ⟩ := sf g k C hC hn hg
  obtain ⟨a, ha⟩ := ((cl g ℂ C hC).2.2.2.1 k hg' φ.1).1 ⟨φ.2, hφ⟩
  obtain ⟨f, hf, -⟩ := cl.existence_shifted_curve hC (hg'.trans k.le_succ) 0
  obtain ⟨w, -, -, -, hw⟩ := pf g k d Unit ⊤ C.cardinality_delta_norm_bounds (fun _ => C) (fun _ => a) (fun _ => 0) hk hg' hd
    (fun _ => ⟨hC, rfl⟩) (fun _ _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  have cone_satisfaction := (nm C.ring g k d φ f (w ()) (product_gaussian_measure.1 g C hC) hk ((hw () φ f ha hf _).2 rfl)).2.2 hn hβ
  obtain ⟨Q, hQ⟩ := separability_polynomial_criterion cl pf hC hk hg' hd
  have hQa := (hQ a 0 (w ()) fun φ f hφ hf => (hw () φ f hφ hf _).2 rfl).1 cone_satisfaction.2
  obtain ⟨b, hb⟩ := nonzero_mv_poly_has_integer_point (Q := Q) fun h => hQa (by rw [h, map_zero])
  exact ⟨b, fun a' u hu => (hQ _ a' u hu).2 hb⟩

theorem separability_iff_nonzero_ring_hom (cl : conjecture_bundle_reduced_basis_valuation) (valuation_subalgebra_mul_closed : discriminant_universal_over_ring) {g k d : ℕ} {R : Type} [CommRing R]
    {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    (a : Fin k → ℤ) : ∃ h : R, ∀ (ρ : R →+* ℂ) (φ f : (C.map ρ).ring), φ.1 = shift (C.map ρ) k (fun j => a j) →
      f.1 = shift (C.map ρ) (k + 1) 0 → ∃ u : integral_data k d, quadratic_extension_data φ f u ∧ ((pad_with_N u.2).Separable ↔ ρ h ≠ 0) := by
  obtain ⟨c, hc, H⟩ := valuation_subalgebra_mul_closed g k d hk hd
  obtain ⟨φ, hφ, hφ'⟩ := cl.existence_shifted_curve hC hg fun j => (a j : R)
  obtain ⟨f, hf, hf'⟩ := cl.existence_shifted_curve hC (hg.trans k.le_succ) 0
  obtain ⟨e, D, hD⟩ := H R C φ.1 f.1 hC φ.2 f.2 hφ' hf'
  obtain ⟨h, hh⟩ := discriminant_characterizes_separability D d
  refine ⟨h, fun ρ φ' f' h₁ h₂ => ?_⟩
  obtain ⟨u, hu, -, hu'⟩ := hD ρ φ' f' (by simp only [h₁, hφ, ← shift_commutes_with_ring_map, map_intCast])
    (by rw [h₂, hf, shift_zero_is_id, shift_zero_is_id]; rfl)
  exact ⟨u, hu, hh ρ c _ (Int.cast_ne_zero.2 hc) (coeff_vec_monic _) (interp_poly_degree _) hu'⟩

theorem arithmetic_specialization_injectivity_discriminant_fiber_algebra : aux_prop := by
  intro cl product_gaussian_measure dl valuation_subalgebra_mul_closed pf nm sf g k d R _ _ _ _ C hC hS hg hd
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hV : ∀ ρ : R →+* ℂ, (C.map ρ).good_hypotheses := fun ρ => ((cl g R C hC).2.2.2.2 ℂ ρ).1
  obtain ⟨ι, hι⟩ := countable_domain_embeds_into_complex R
  obtain ⟨a, ha⟩ := existence_separable_shift cl product_gaussian_measure pf nm sf (hV ι) (hS ℂ ι hι) hg hd
  obtain ⟨h, hh⟩ := separability_iff_nonzero_ring_hom cl valuation_subalgebra_mul_closed hC hk hg' hd a
  refine ⟨a, h, ?_, fun ρ φ f u hρ hφ hu => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := cl.existence_shifted_curve (hV ι) hg' fun j => (a j : ℂ)
    obtain ⟨f, hf, -⟩ := cl.existence_shifted_curve (hV ι) (hg'.trans k.le_succ) 0
    obtain ⟨u, hu, hs⟩ := hh ι φ f hφ hf
    have kernel_nonzero := hs.1 (ha 0 u fun φ' f' h₁ h₂ => by
      rwa [Subtype.ext (h₁.trans hφ.symm), Subtype.ext (h₂.trans hf.symm)])
    exact fun h0 => kernel_nonzero (by rw [h0, map_zero])
  · obtain ⟨f', hf', -⟩ := cl.existence_shifted_curve (hV ρ) (hg'.trans k.le_succ) 0
    obtain ⟨v, frame_derivative_formula, hs⟩ := hh ρ φ f' hφ hf'
    have hA := product_gaussian_measure.1 g _ (hV ρ)
    have huv : pad_with_N u.2 = pad_with_N v.2 := (dl _ g k φ f hA hk hu.1 hu.2.1).1.unique
      ⟨coeff_vec_monic _, hu.2.2.2⟩ ⟨coeff_vec_monic _, frame_derivative_formula.2.2.2⟩
    exact (nm _ g k d φ f u hA hk hu).2.1 (huv ▸ hs.2 hρ)

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
