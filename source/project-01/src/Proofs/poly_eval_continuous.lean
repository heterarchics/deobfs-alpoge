import Proofs.bounded_homogeneous_matrix_bounds
import Proofs.theta_frame_nonvanishing

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.extended_scheme_height_properties
open bounded_height_framework_2.gaussian_theta_transformations MvPolynomial

theorem polynomial_evaluation_continuity {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => eval_poly_at_point_gaussian_theta_transformations F p.1 p.2 := by
  simp only [eval_poly_at_point_gaussian_theta_transformations, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finset_sum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

theorem opaque_prop_a_implication_instance : implication_prop_a_matrix_quadratic_form_bounds := by
  intro c_prime_is_valid κ _ P h n A hP hA pred_trace nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat h_pred_trace_3 x hx hxh
  obtain ⟨d, 𝒢, hG⟩ := main_theorem_gaussian_theta_transformations_13 κ P hP h fun hh => hxh (hx h hh)
  obtain ⟨g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, -, auxiliary_lie_divisor_coefficient_bound, main_hypotheses_implication_lie_lattice_entry_bounds, secondary_hypotheses_implication, esymm_small_valuation_identity_gaussian_sum_period_domain⟩ := id hG
  have h_free_eval : A ⊆ zeroLocus ℂ P := fun a ha p hp => by rw [← hA] at hp; exact hp a ha
  have hd : d ≤ n := by
    by_contra hc
    have hle : n + 1 ≤ d := by omega
    obtain ⟨R, hR, hm⟩ := pred_trace fun i => 𝒢.coord (Fin.castLE hle i)
    refine analytic_zeta_polynomial_dependence_result (rename (Fin.castLE hle) R) (fun h0 => hR ?_) (by rw [aeval_rename]; exact hm)
    exact rename_injective _ (Fin.castLE_injective hle) (by rw [h0, map_zero])
  have hconn : IsPreconnected (zeroLocus ℂ P ∩ {x | eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ≠ 0}) := by
    have h1 := (combined_geometry_main_result nonvanishing_locus_connected_gaussian_theta_transformations_3 bounded_holomorphic_extension_main
      d 𝒢.eqn 𝒢.field_sum_sq_bound g1 g2 eta2_over_eta3_cubed esymm_small_valuation_identity_gaussian_sum_period_domain).isPreconnected.image
      (fun p i => eval_poly_at_point_gaussian_theta_transformations (𝒢.index_zero_index_type_constructors_3 i) p.1 p.2 / eval p.1 𝒢.field_sum_sq_bound)
      (continuousOn_pi.2 fun i => (polynomial_evaluation_continuity _).continuousOn.div
        ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1)
    have hinv : ∀ y ∈ zeroLocus ℂ P, eval (𝒢.coord_change_map y) 𝒢.field_sum_sq_bound ≠ 0 →
        (fun i => eval_poly_at_point_gaussian_theta_transformations (𝒢.index_zero_index_type_constructors_3 i) (𝒢.coord_change_map y) (eval y 𝒢.sep) / eval (𝒢.coord_change_map y) 𝒢.field_sum_sq_bound) = y :=
      fun y hy h0 => funext fun i => by rw [← (main_hypotheses_implication_lie_lattice_entry_bounds y hy h0).2 i, mul_div_cancel_left₀ _ h0]
    convert h1 using 1
    ext y
    constructor
    · rintro ⟨hy, h0⟩
      exact ⟨(𝒢.coord_change_map y, eval y 𝒢.sep), ⟨h0, auxiliary_lie_divisor_coefficient_bound y hy⟩, hinv y hy h0⟩
    · rintro ⟨⟨s, u⟩, ⟨h0, hu⟩, rfl⟩
      obtain ⟨y, hy, rfl, rfl⟩ := secondary_hypotheses_implication s u h0 hu
      simp only [hinv y hy h0]
      exact ⟨hy, h0⟩
  have hopen : ∀ y ∈ A, eval (𝒢.coord_change_map y) 𝒢.field_sum_sq_bound ≠ 0 → y ∈ interior (A ∪ (zeroLocus ℂ P)ᶜ) := by
    intro y hy h0
    obtain ⟨Φ, r, hr, rfl, hΦ, hinj, hm⟩ := h_pred_trace_3 y hy (main_hypotheses_implication_lie_lattice_entry_bounds y (h_free_eval hy) h0).1
    obtain ⟨O, hO, hsub⟩ := local_parametrization_property_result κ P h d 𝒢 hG (Fin n → ℂ) (by simpa using hd) Φ _ 0
      Metric.isOpen_ball (Metric.mem_ball_self hr) (c_prime_is_valid n κ Φ _ Metric.isOpen_ball hΦ) hinj
      (fun w hw => h_free_eval (hm w hw)) h0
    refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hO fun z hz => ?_)
    by_cases hz' : z ∈ zeroLocus ℂ P
    · obtain ⟨w, hw, rfl⟩ := hsub ⟨hz', hz⟩
      exact Or.inl (hm w hw)
    · exact Or.inr hz'
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ A, eval (𝒢.coord_change_map a) 𝒢.field_sum_sq_bound ≠ 0 := by
    by_contra hc
    push Not at hc
    refine analytic_zeta_polynomial_dependence_result 𝒢.field_sum_sq_bound eta2_over_eta3_cubed ?_
    rw [← hA]
    intro a ha
    rw [← hc a ha, ← AlgHom.comp_apply, comp_aeval]
    rfl
  have hsub : zeroLocus ℂ P ∩ {x | eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ≠ 0} ⊆ closure A := by
    intro y hy
    by_contra hc
    obtain ⟨z, hz, term_one_x, total_scale⟩ := hconn _ (closure A)ᶜ isOpen_interior isClosed_closure.isOpen_compl
      (fun z hz => by
        by_cases hz' : z ∈ closure A
        · exact Or.inl (hopen z (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat z hz' (main_hypotheses_implication_lie_lattice_entry_bounds z hz.1 hz.2).1) hz.2)
        · exact Or.inr hz')
      ⟨a, ⟨h_free_eval ha, ha0⟩, hopen a ha ha0⟩ ⟨y, hy, hc⟩
    exact total_scale (subset_closure ((interior_subset term_one_x).resolve_right fun hn => hn hz.1))
  exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat x (closure_minimal hsub isClosed_closure (zero_locus_density_property_instance κ P h d 𝒢 hP hG hx)) hxh

end matrix_quadratic_form_bounds.extended_scheme_height_properties
