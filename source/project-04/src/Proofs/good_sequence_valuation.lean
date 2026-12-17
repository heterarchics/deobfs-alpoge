import Proofs.multiplicity_chart_invariance

noncomputable section

open MeasureTheory Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def good_sequence_definition (U : structure_with_polynomial_data X (n + 1)) (Λ : X → ℝ) (μ : ℕ) {r : ℕ} (ξ : Fin r → complex_vector_main_multivariable_approximation (n + 1)) : Prop :=
  ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧ ∃ σ ∈ U.cauchy_bounded_distance ((k : ℝ) • Λ),
    (∀ x ∈ U.fiber_of_p (ξ i), σ x ≠ 0) ∧ ∀ j < i, U.witt_vanishing_criterion σ (ξ j) (k * μ)

omit [TopologicalSpace X] in
private lemma growth_implies_vanishing {U : structure_with_polynomial_data X (n + 1)} {σ : X → ℂ} {ξ : complex_vector_main_multivariable_approximation (n + 1)} {m : ℕ}
    (h : U.witt_vanishing_criterion σ ξ m) (hm : 0 < m) : ∀ x ∈ U.fiber_of_p ξ, σ x = 0 := by
  obtain ⟨C, hC⟩ := h
  intro x hx
  have := hC.self_of_nhds x hx
  rw [sub_self, norm_zero, zero_pow hm.ne', mul_zero] at this
  exact norm_le_zero_iff.mp this

private lemma good_sequence_snoc_extension {U : structure_with_polynomial_data X (n + 1)} {Λ : X → ℝ} {μ r : ℕ} {ξ : Fin r → complex_vector_main_multivariable_approximation (n + 1)}
    (hξ : good_sequence_definition U Λ μ ξ) {η : complex_vector_main_multivariable_approximation (n + 1)} (hη : MvPolynomial.eval η U.Δ ≠ 0) {k : ℕ} (hk : 0 < k)
    {σ : X → ℂ} (hσ : σ ∈ U.cauchy_bounded_distance ((k : ℝ) • Λ)) (kernel_nonzero : ∀ x ∈ U.fiber_of_p η, σ x ≠ 0)
    (h_homogeneous_in_set : ∀ j, U.witt_vanishing_criterion σ (ξ j) (k * μ)) :
    good_sequence_definition U Λ μ (Fin.snoc ξ η : Fin (r + 1) → complex_vector_main_multivariable_approximation (n + 1)) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    refine ⟨hη, k, hk, σ, hσ, kernel_nonzero, fun j hj => ?_⟩
    induction j using Fin.lastCases with
    | last => exact absurd hj (lt_irrefl _)
    | cast j => simpa only [Fin.snoc_castSucc] using h_homogeneous_in_set j
  | cast i =>
    obtain ⟨hi, k', hk', σ', hσ', hne', witt_vector_prop⟩ := hξ i
    simp only [Fin.snoc_castSucc]
    refine ⟨hi, k', hk', σ', hσ', hne', fun j hj => ?_⟩
    induction j using Fin.lastCases with
    | last => exact absurd hj (not_lt.mpr (Fin.castSucc_lt_last i).le)
    | cast j => simpa only [Fin.snoc_castSucc] using witt_vector_prop j (Fin.castSucc_lt_castSucc_iff.mp hj)

theorem main_theorem_prop_o : prop_o_transcendence_height_bounds_3 := by
  intro l _ theta_in_nonunits n μ X _ U Λ hU hΛ hμ
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have threshold_bound_2 := l.lintegral_tsum_ite_eq_change_of_vars (n + 1) X U hU.1
  have h_eval_ne_zero_4 : MvPolynomial.eval (U.p x₀) U.Δ ≠ 0 := hU.1.2.1 x₀ hx₀
  have total_coeff_degree : 0 < U.max_fiber_cardinality := by
    rw [← threshold_bound_2.2.1 _ h_eval_ne_zero_4]
    exact (Set.ncard_pos (hU.1.2.2.2 _)).mpr ⟨x₀, hx₀, rfl⟩
  have last_component_3 : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.fiber_of_p ξ).Nonempty := fun ξ hξ =>
    Set.nonempty_of_ncard_ne_zero (by rw [threshold_bound_2.2.1 ξ hξ]; exact total_coeff_degree.ne')
  have h_rho_short : ∀ r (ξ : Fin r → complex_vector_main_multivariable_approximation (n + 1)), good_sequence_definition U Λ μ ξ →
      r ≤ ⌈U.atom_2 (Λ + (μ : ℝ) • U.α)⌉₊ := by
    intro r ξ h
    have h1 := theta_in_nonunits n μ r X U Λ ξ hU hΛ h
    have hpos : (1 : ℝ) ≤ U.max_fiber_cardinality * μ ^ (n + 1) := by
      have : 1 ≤ U.max_fiber_cardinality * μ ^ (n + 1) :=
        Nat.one_le_iff_ne_zero.mpr (mul_ne_zero total_coeff_degree.ne' (pow_ne_zero _ hμ.ne'))
      exact_mod_cast this
    have : (r : ℝ) ≤ ⌈U.atom_2 (Λ + (μ : ℝ) • U.α)⌉₊ :=
      calc (r : ℝ) = r * 1 := (mul_one _).symm
        _ ≤ r * (U.max_fiber_cardinality * μ ^ (n + 1)) := by gcongr
        _ = r * U.max_fiber_cardinality * μ ^ (n + 1) := by ring
        _ ≤ U.atom_2 (Λ + (μ : ℝ) • U.α) := h1
        _ ≤ ⌈U.atom_2 (Λ + (μ : ℝ) • U.α)⌉₊ := Nat.le_ceil _
    exact_mod_cast this
  let S := {r : ℕ | ∃ ξ : Fin r → complex_vector_main_multivariable_approximation (n + 1), good_sequence_definition U Λ μ ξ}
  have hS0 : 0 ∈ S := ⟨Fin.elim0, fun i => i.elim0⟩
  have h_exists_bound : BddAbove S := ⟨_, fun r ⟨ξ, h⟩ => h_rho_short r ξ h⟩
  obtain ⟨ξ, hξ⟩ := Nat.sSup_mem ⟨0, hS0⟩ h_exists_bound
  refine ⟨sSup S, ξ, ?_, fun i => (hξ i).1, theta_in_nonunits n μ _ X U Λ ξ hU hΛ hξ, ?_⟩
  · have key : ∀ i j, i < j → ξ i ≠ ξ j := by
      intro i j h hij
      obtain ⟨hΔ, k, hk, σ, -, hσ, fatou_component⟩ := hξ j
      obtain ⟨x, hx⟩ := last_component_3 _ hΔ
      exact hσ x hx (growth_implies_vanishing (fatou_component i h) (Nat.mul_pos hk hμ) x (hij ▸ hx))
    intro i j hij
    by_contra kernel_nonzero
    rcases lt_or_gt_of_ne kernel_nonzero with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · intro k hk σ hσ h_homogeneous_in_set
    by_contra h_sigma_exists_2
    have hsupp : ∃ x ∈ U.Ω, σ x ≠ 0 := by
      by_contra cubic_diophantine_bound_for_helper_fn
      push Not at cubic_diophantine_bound_for_helper_fn
      apply h_sigma_exists_2
      funext x
      by_cases hx : x ∈ U.Ω
      · exact cubic_diophantine_bound_for_helper_fn x hx
      · exact hσ.2.1 x hx
    have h_ideal_membership_3 := (threshold_bound_2.2.2.2.2.2.2.1 hU.2.isPreconnected σ hσ.1 hsupp).2
    have hO : IsOpen {η : complex_vector_main_multivariable_approximation (n + 1) | MvPolynomial.eval η U.Δ ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
    have measure_ne_zero_2 := (hO.measure_pos volume ⟨U.p x₀, h_eval_ne_zero_4⟩).ne'
    obtain ⟨η, h_eta_cond, h_eta_support⟩ : ({η : complex_vector_main_multivariable_approximation (n + 1) | MvPolynomial.eval η U.Δ ≠ 0} \
        U.p '' {x ∈ U.Ω | σ x = 0}).Nonempty :=
      nonempty_of_measure_ne_zero (by rwa [measure_sdiff_null h_ideal_membership_3])
    have group_morphism_eq_of_hom_eq := good_sequence_snoc_extension hξ h_eta_cond hk hσ (fun x hx h0 => h_eta_support ⟨x, ⟨hx.1, h0⟩, hx.2⟩) h_homogeneous_in_set
    have := le_csSup h_exists_bound ⟨_, group_morphism_eq_of_hom_eq⟩
    omega

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
