import Proofs.valuation_approximation_hierarchy
import Proofs.ultraproduct_reduction_compat

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V Module IntermediateField Filter KaehlerDifferential
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data ultraproduct_valuation_hierarchy

namespace ultrafilter_limit_derivation_fraction

theorem ultrafilter_limit_commutes_with_division {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : ultraproduct_ring_homomorphism 𝒰 ℓ) (a b : ∀ k, L k) : ℓ a / ℓ b = ℓ (a / b) := by
  by_cases z : ℓ b = 0
  · rw [z, div_zero, eq_comm, h.2]
    exact ((h.2 b).1 z).mono fun k e => by rw [Pi.div_apply, e, div_zero]
  · rw [div_eq_iff z, ← map_mul, ultraproduct_reduction_compatibility.map_eq_iff_x h]
    rw [h.2, ← Ultrafilter.eventually_not] at z
    exact z.mono fun k e => (div_mul_cancel₀ _ e).symm

theorem exists_nonsingular_restriction {K Ω : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field Ω] [Algebra K Ω]
    (δ : Derivation K Ω Ω) (M : IntermediateField K Ω) [transcendence_cone_data K M] (t : M) (tt : Transcendental K t) :
    ∃ d : Derivation K M M, ∀ z : M, δ z = δ t * d z := by
  have f2 := transcendental_finite_dimensional_valuation_derivation_degree tt
  have bij := (pole_instance.conjecture_main_props K M ⟨t, tt, f2⟩).2.2 t ⟨tt, inferInstance⟩
  let ε := LinearEquiv.ofBijective (LinearMap.toSpanSingleton M _ (D K M t)) bij
  refine ⟨ε.symm.toLinearMap.compDer (D K M), fun z => ?_⟩
  have := congrArg (δ.compAlgebraMap M).liftKaehlerDifferential (ε.apply_symm_apply (D K M z))
  rw [show ∀ c, ε c = c • D K M t from fun _ => rfl, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at this
  exact this.symm.trans (mul_comm _ _)

theorem loc_scale {Ω : Type} [Field Ω] {μ ν v c a b : Ω} {k : ℕ} (m : μ ≠ 0) (n : ν ≠ 0) :
    (v / c) ^ k * b / a = (μ * v / c) ^ k * (ν * b) / (μ ^ k * ν * a) := by
  rw [← mul_div_mul_left ((v / c) ^ k * b) a (mul_ne_zero (pow_ne_zero k m) n), mul_div_assoc μ, mul_pow]
  ring

end ultrafilter_limit_derivation_fraction

open ultrafilter_limit_derivation_fraction ultraproduct_reduction_compatibility in
theorem implies_main_result_valuation_approximation_hierarchy (h : prop_level_17) : valuation_approximation_hierarchy.core_derivation_lift := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hψ _ _ _ _ g _ M Φ d S core top
  obtain ⟨δ, hδ⟩ := h.derivation_lift 𝒰 E L K Ω e ℓ he hl hψ d
  obtain ⟨T, lim, A_component, auxiliary_expr_a23⟩ := h.derivation_solution_lift 𝒰 E L K Ω e ℓ he hl hψ Φ d δ S hδ
  obtain ⟨O, u, N, h_aeval_in_o, hO⟩ := h.entropy_structure_2 Φ _ T.smooth
  obtain ⟨x, x1, x0, -, s, n0_cubed_le_n, delta_le_v0_times_2T⟩ := hO K Ω δ T h_aeval_in_o
  obtain ⟨x, rfl⟩ := hl.1 x
  have xM : ℓ x ∈ M := core.bounded N x (by
    filter_upwards [(lim.1 O).1 h_aeval_in_o, (lim.2 _ _).1 x1] with n a b
    obtain ⟨y, parameter_y_at_least_one, y2, h_zero_set_cover, -⟩ := hO _ _ _ (S n) a
    obtain rfl := floor_div_unique b parameter_y_at_least_one
    rw [transcendental_negative_degree (h.h_factor _ _ _ _ y2).1, Nat.cast_le]
    exact (h_zero_set_cover (top n)).2)
  have := core.fn
  obtain ⟨d₀, hd⟩ := exists_nonsingular_restriction δ M ⟨_, xM⟩
    ((transcendental_algebraMap_iff (algebraMap M Ω).injective).1 (h.h_factor K Ω δ _ x0).1)
  have sM : (s : Set Ω) ⊆ M := fun z hz => core.closed z ((delta_le_v0_times_2T z hz).ringHom_of_comp_eq
    (inclusion (adjoin_simple_le_iff.2 xM)).toRingHom (RingHom.id Ω) (RingHom.injective _) rfl)
  obtain ⟨R, ν, n0, valuation_module, growth_factor_expr⟩ := h.dual_extension K Ω Φ δ T M d₀ _ (n0_cubed_le_n.trans (adjoin_le_iff.2 sM)) hd
  refine ⟨d₀, R, fun i => ⟨?_, fun j v c v' c' frame_derivative_formula hc => ?_⟩⟩
  · rw [Ultrafilter.eventually_not, ← hl.2, ← A_component, valuation_module]
    simp [x0, n0]
  · push_cast
    rw [loc_scale x0 n0, ← hd, ← valuation_module, ← growth_factor_expr, A_component, auxiliary_expr_a23, frame_derivative_formula, hc, hδ, ultrafilter_limit_commutes_with_division hl, ← map_pow, ← map_mul, ultrafilter_limit_commutes_with_division hl]
    rfl

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
