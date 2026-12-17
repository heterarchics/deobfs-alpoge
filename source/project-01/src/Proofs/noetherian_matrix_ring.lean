module
public import Proofs.theta_quotient_local_ring
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.Localization.Submodule

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Filter Asymptotics Topology

variable {g : ℕ}

private theorem noetherian_ring_from_matrix (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : derivation_rank_kernel_structure g M) : IsNoetherianRing (quotient_adjoin_algebra M τ b) := by
  classical
  refine isNoetherianRing_of_fg ⟨Finset.univ.image (quotient_function M τ b), ?_⟩
  simp [quotient_adjoin_algebra]

private theorem continuity_of_ring_element (hθ : extended_ideal_properties) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) {b : derivation_rank_kernel_structure g M}
    (a : quotient_adjoin_algebra M τ b) : Continuous (a : nonvanishing_set M τ b → ℂ) := by
  have hcont : ∀ c : derivation_rank_kernel_structure g M, Continuous fun z : Fin g → ℂ => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c :=
    fun c => continuousOn_univ.mp (hθ g M τ hτ c).continuousOn
  obtain ⟨a, ha⟩ := a
  change Continuous a
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ((hcont c).comp continuous_subtype_val).div ((hcont b).comp continuous_subtype_val)
      fun z => z.2
  | algebraMap r => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

private theorem divisibility_from_adic_approximation {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (x y : R)
    (h : ∀ k : ℕ, ∃ a : R, x - y * a ∈ IsLocalRing.maximalIdeal R ^ k) : ∃ c : R, x = y * c := by
  let J : Ideal R := Ideal.span {y}
  have hmem : ∀ k : ℕ, (Submodule.Quotient.mk x : R ⧸ J) ∈
      (IsLocalRing.maximalIdeal R ^ k • ⊤ : Submodule R (R ⧸ J)) := by
    intro k
    obtain ⟨a, ha⟩ := h k
    have hx : x = (x - y * a) * 1 + y * a := by ring
    rw [hx, Submodule.Quotient.mk_add,
      (Submodule.Quotient.mk_eq_zero J).mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)),
      add_zero, ← smul_eq_mul, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ J)
    (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have house_zero_eq_zero_house_function_and_theta_polynomials : (Submodule.Quotient.mk x : R ⧸ J) = 0 := by
    rw [← Submodule.mem_bot R, ← hbot, Submodule.mem_iInf]
    exact hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero J).mp house_zero_eq_zero_house_function_and_theta_polynomials)
  exact ⟨c, by rw [← hc, mul_comm]⟩

private theorem localization_at_prime_cleares_denominator {A : Type*} [CommRing A] (p : Ideal A)
    [p.IsPrime] (x y : A) (c : Localization.AtPrime p)
    (hc : algebraMap A (Localization.AtPrime p) x = algebraMap A (Localization.AtPrime p) y * c) :
    ∃ u v : A, u ∉ p ∧ x * u = y * v := by
  obtain ⟨⟨v, u⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl c
  dsimp only at hc
  have hrel : algebraMap A (Localization.AtPrime p) (x * u) =
      algebraMap A (Localization.AtPrime p) (y * v) := by
    rw [map_mul, map_mul, hc, mul_assoc, IsLocalization.mk'_spec]
  obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists p.primeCompl _).mp hrel
  refine ⟨u * w, v * w, fun hmem => ?_, by linear_combination hw⟩
  rcases ‹p.IsPrime›.mem_or_mem hmem with hu | hw'
  · exact u.2 hu
  · exact w.2 hw'

theorem analytic_structure_implies_division_gaussian_theta_transformations_3 : analytic_structure_implies_division_gaussian_theta_transformations_2 := by
  intro hθ g M τ hτ b z₀ h_sum_eq_6 s t ⟨H, hH, q_exists⟩
  have := noetherian_ring_from_matrix M τ b
  have t_in_o : (fun z : nonvanishing_set M τ b => (t : nonvanishing_set M τ b → ℂ) z) =O[𝓝 z₀]
      (fun _ => (1 : ℝ)) :=
    ((continuity_of_ring_element hθ hτ t).tendsto z₀).isBigO_one ℝ
  have reduce_polynomial_identity_to_S : ∀ k : ℕ, ∃ a : local_ring_at_point M τ b z₀,
      algebraMap (quotient_adjoin_algebra M τ b) (local_ring_at_point M τ b z₀) s -
        algebraMap (quotient_adjoin_algebra M τ b) (local_ring_at_point M τ b z₀) t * a ∈
        IsLocalRing.maximalIdeal (local_ring_at_point M τ b z₀) ^ k := by
    intro k
    obtain ⟨a, ha⟩ := h_sum_eq_6.2 H hH k
    have h_det_norm_lower_bound : (fun z : nonvanishing_set M τ b => ((s - t * a : quotient_adjoin_algebra M τ b) :
        nonvanishing_set M τ b → ℂ) z) =O[𝓝 z₀]
        (fun z : nonvanishing_set M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k) := by
      have H_product_rule := t_in_o.mul ha
      simp only [one_mul] at H_product_rule
      refine H_product_rule.congr' ?_ (Eventually.of_forall fun _ => rfl)
      filter_upwards [q_exists] with z hz
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Pi.sub_apply, Pi.mul_apply, hz]
      ring
    refine ⟨algebraMap (quotient_adjoin_algebra M τ b) (local_ring_at_point M τ b z₀) a, ?_⟩
    rw [← map_mul, ← map_sub]
    exact h_sum_eq_6.1 k (s - t * a) h_det_norm_lower_bound
  obtain ⟨c, hc⟩ := divisibility_from_adic_approximation _ _ reduce_polynomial_identity_to_S
  obtain ⟨u, v, hu, huv⟩ := localization_at_prime_cleares_denominator _ s t c hc
  exact ⟨u, v, fun h => hu (RingHom.mem_ker.mpr h), huv⟩

end bounded_height_framework_2.gaussian_theta_transformations
