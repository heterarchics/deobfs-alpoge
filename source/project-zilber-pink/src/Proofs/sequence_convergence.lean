import Proofs.uniform_growth_lower_bound
import Proofs.zariski_closure_analytic

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.Z.spectral_gap_data
open Matrix MvPolynomial Filter Topology almost_complex_lattice_automorphic.H
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C proportional_entries_from)
open theta_series_lie_algebra (limit_point_condition)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (minimal_height_height_bounds_and_theta_series_approximation normalized_log_discriminant_height_bounds_and_theta_series_approximation)
open Module (finrank)
section
variable {κ κ' : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x x' : ℕ → κ → ℂ} {ξ : κ → ℂ}
theorem eval_map_eq_ev (u : κ → ℂ) (Q : MvPolynomial κ K) : eval u (MvPolynomial.map (algebraMap K ℂ) Q) = aeval u Q :=
  (eval_map _ _ _).trans (aeval_def _ _).symm
theorem convergence_iff_vanishing_polynomials : limit_point_condition K 𝒰 x ξ ↔ ∀ Q : MvPolynomial κ K, aeval ξ Q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), aeval (x m) Q = 0 := by
  refine ⟨fun h Q => ?_, fun h P hP => ?_⟩
  · simpa only [eval_map_eq_ev] using h _ (theta_series_lie_algebra.galois_finite_fiber_bound.over_subfield_iff_liftable.2 ⟨Q, rfl⟩)
  · obtain ⟨Q, rfl⟩ := theta_series_lie_algebra.galois_finite_fiber_bound.over_subfield_iff_liftable.1 hP
    simpa only [eval_map_eq_ev] using h Q
theorem aeval_sub_2 (u : κ → ℂ) (P Q : MvPolynomial κ K) : aeval u (P - Q) = aeval u P - aeval u Q :=
  (aeval u : MvPolynomial κ K →ₐ[K] ℂ).toRingHom.map_sub P Q
variable (h : limit_point_condition K 𝒰 x ξ)
include h
theorem convergence_compose_index_map (π : κ' → κ) : limit_point_condition K 𝒰 (fun m => x m ∘ π) (ξ ∘ π) := convergence_iff_vanishing_polynomials.2 fun Q => by
  simpa only [aeval_rename] using convergence_iff_vanishing_polynomials.1 h (rename π Q)
theorem algebraMap_id (i j : κ) : ξ i = ξ j ↔ ∀ᶠ m in (𝒰 : Filter ℕ), x m i = x m j := by
  have e : ∀ u : κ → ℂ, aeval u (X i - X j : MvPolynomial κ K) = 0 ↔ u i = u j := fun u =>
    (Eq.congr_left ((aeval_sub_2 u _ _).trans (congrArg₂ (· - ·) (aeval_X u i) (aeval_X u j)))).trans sub_eq_zero
  exact (e ξ).symm.trans ((convergence_iff_vanishing_polynomials.1 h _).trans (eventually_congr (.of_forall fun m => e (x m))))
theorem limit_coordinate_one (i : κ) : ξ i = 1 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), x m i = 1 := by
  have e : ∀ u : κ → ℂ, aeval u (X i - 1 : MvPolynomial κ K) = 0 ↔ u i = 1 := fun u =>
    (Eq.congr_left ((aeval_sub_2 u _ _).trans (congrArg₂ (· - ·) (aeval_X u i) (map_one _)))).trans sub_eq_zero
  exact (e ξ).symm.trans ((convergence_iff_vanishing_polynomials.1 h _).trans (eventually_congr (.of_forall fun m => e (x m))))
theorem bounded_finprod (T : Finset κ') (π : κ' → κ) : ∏ i ∈ T, ξ (π i) ≠ 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), ∏ i ∈ T, x m (π i) ≠ 0 := by
  have := convergence_iff_vanishing_polynomials.1 h (∏ i ∈ T, X (π i))
  simp only [map_prod, aeval_X] at this
  exact (not_congr this).trans Ultrafilter.eventually_not.symm
theorem convergence_eventually_eq (e : ∀ᶠ m in (𝒰 : Filter ℕ), x m = x' m) : limit_point_condition K 𝒰 x' ξ := fun P hP =>
  (h P hP).trans (eventually_congr (e.mono fun m a => by rw [a]))
end

end almost_complex_lattice_automorphic.Z.spectral_gap_data
