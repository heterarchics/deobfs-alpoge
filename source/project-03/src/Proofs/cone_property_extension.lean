module
public import Proofs.cone_extension_bound
public import Proofs.cone_extension_construction

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Fintype

variable {g M s : ℕ} (T : ConeData g M) (f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (Δ : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (hf : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.action_2 d)
  (hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f))
  (h_separation_5 : ∀ α i, T.cone.eqn α i ∈ Set.range f)
  (hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α)
  (h_det_formula : ∀ α, (Matrix.of fun i j : T.cone.bound α =>
    pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ α)
  (h_deformation : ∀ α j, Δ α * f j ∈ Ideal.span (Set.range (T.cone.eqn α)))

theorem cone_property_transfer_simultaneous_vanishing_lift
    (h_t_mem_invariant : ∀ F ∈ T.cone.I, ∃ a : ℕ, s.factorial ^ a • F ∈ Ideal.span (Set.range f))
    (hn : ∀ α, ∃ n a : ℕ, n ∣ s.factorial ^ a ∧ T.cone.Δ α = n • Δ α) {e b p₀ : ℕ} (hs : s ≤ p₀)
    (h : T.cone.cone_witt_vector_condition g e b fun _ => p₀) :
    (cone_extension_by_span T f Δ hf hq h_separation_5 hΔ h_det_formula h_deformation).cone_witt_vector_condition g e b fun _ => p₀ := by
  intro d p _ hp x hx
  have hps : ¬ p ∣ s.factorial := fun hdvd =>
    absurd ((Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp hdvd) (not_le.mpr (hs.trans_lt hp))
  have h_point_eq : ∀ (S : Type) [CommRing S] [Algebra (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
      (y : entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.tree_truncation_data p (T.cone.θ ⊕ T.cone.η) S),
      (cone_extension_by_span T f Δ hf hq h_separation_5 hΔ h_det_formula h_deformation).cone_good_point y → T.cone.cone_good_point y := by
    intro S _ _ y ⟨hy, α, hα⟩
    refine ⟨fun F hF => ?_, α, ?_⟩
    · obtain ⟨a, ha⟩ := h_t_mem_invariant F hF
      refine equal_sums_powers_main.aeval_vanishing_mod_prime_power (N := s.factorial) (n := a) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hps hy ?_
      show (s.factorial : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) ^ a * F ∈ Ideal.span (Set.range f)
      rwa [← Nat.cast_pow, ← nsmul_eq_mul]
    · obtain ⟨n, a, hna, he⟩ := hn α
      have hpn : ¬ p ∣ n := fun hdvd =>
        hps ((Nat.Prime.prime (Fact.out : p.Prime)).dvd_of_dvd_pow (hdvd.trans hna))
      have hu := (equal_sums_powers_main.witt_vector_unit_of_coprime_graded_kernel_cone (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S hpn).map
        (WittVector.constantCoeff (p := p) (R := S))
      rw [he, nsmul_eq_mul, map_mul, map_natCast, ← WittVector.constantCoeff_apply, map_mul]
      rw [← WittVector.constantCoeff_apply] at hα
      exact hu.mul hα
  obtain ⟨P, total_coeff_degree, kernel_nonzero, analyticity_hyp_2⟩ := h d p hp x fun j => h_point_eq _ _ (hx j)
  exact ⟨P, total_coeff_degree, kernel_nonzero, fun S _ _ y hy => analyticity_hyp_2 S y (h_point_eq S y hy)⟩

theorem convex_combination_toward_point : cone_extension_property_simultaneous_vanishing_lift := by
  intro g M s T e b p₀ hT hs h
  obtain ⟨f, hf, h_t_mem_invariant, hqb, hch⟩ := hT.mk_coordinate_ring_data
  have h_second_component_5 := fun α => (hch α).2
  choose n Δ hna h_delta_bound iterate_sum_bound_2 h_det_formula h_deformation using h_second_component_5
  have hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f) :=
    fun y => (hqb y).imp fun _ h => ⟨h.1, h.2.2⟩
  have hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α :=
    fun α => ⟨n α, (hna α).elim fun a ha => ne_zero_of_dvd_ne_zero
      (pow_ne_zero a (Nat.factorial_ne_zero s)) ha, h_delta_bound α⟩
  exact ⟨cone_extension_by_span T f Δ (fun j => (hf j).2.2) hq (fun α => (hch α).1) hΔ h_det_formula h_deformation,
    cone_extension_evaluation T f Δ _ hq _ hΔ h_det_formula h_deformation fun j => (hf j).1,
    cone_extension_main_bound T f Δ _ hq _ hΔ h_det_formula h_deformation hT (fun j => (hf j).2.1) iterate_sum_bound_2 hqb,
    cone_property_transfer_simultaneous_vanishing_lift T f Δ _ hq _ hΔ h_det_formula h_deformation h_t_mem_invariant
      (fun α => (hna α).elim fun a ha => ⟨n α, a, ha, h_delta_bound α⟩) hs h⟩

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
