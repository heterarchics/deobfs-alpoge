import Proofs.tensor_decomposition_cover
import Proofs.finite_solution_homogeneous

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.schneider_transcendence_height bounded_height_framework.schneider_transcendence_height.kahler_differential_homogenization

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

variable {k K : Type} [Field k] [Field K] [Algebra k K] {s d : ℕ}

def construct_homogeneous_tuple (Y : presentation_data_descent_data_frobenius_lifting k K) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k) (hg : ∀ l, (g l).IsHomogeneous d)
    (h : ∃ l, aeval Y.x (g l) ≠ 0) : delta_structure Y :=
  ⟨1, s, fun _ => g, fun _ => d, 1, fun _ => 0, one_pos, fun _ => hg, fun _ => h⟩

theorem homogeneous_tuple_valuation_property (Y : presentation_data_descent_data_frobenius_lifting k K) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k)
    (hg : ∀ l, (g l).IsHomogeneous d) (h : ∃ l, aeval Y.x (g l) ≠ 0) (O : ValuationSubring K) {p m : ℕ}
    {ω : tensor_exterior_power k K p m} (hω : tensor_decomposition_cone_bound_implication_chain g d Y.x O ω) : (construct_homogeneous_tuple Y g hg h).delta_decomposition_property O ω := by
  obtain ⟨t, c, z, hc, hz, hsum⟩ := hω
  by_cases hoff : bounded_evaluation_condition_cone_bound_implication_chain g d Y.x O
  · refine ⟨t, c, z, fun _ _ _ => none, fun a e i => (hz a e i).2 hoff, fun a => ?_, hsum⟩
    simpa [construct_homogeneous_tuple] using hc a
  · simp only [bounded_evaluation_condition_cone_bound_implication_chain, not_forall, not_exists, not_le] at hoff
    obtain ⟨b, -, hb, hlt⟩ := hoff
    obtain ⟨l₀, -⟩ := id h
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (aeval Y.x (g l)))
      ⟨l₀, Finset.mem_univ _⟩
    refine ⟨t, c, z, fun _ _ _ => some (0 : Fin 1), fun a e i => Or.inr ⟨rfl, aeval Y.x (g l) / Y.x b ^ d,
      ⟨b, l, hb, rfl, fun l' => hl l' (Finset.mem_univ _)⟩, hlt l⟩, fun a => ?_, hsum⟩
    simpa [construct_homogeneous_tuple] using hc a

theorem finite_solution_set_implies_finite_exceptional_set (hFI : finite_solution_set_property_schneider_transcendence_height_2) : finite_exceptional_set_from_witness_cone_bound_implication_chain_3 := by
  intro k K _ _ _ _ Y n s d g hn hk hg h ⟨pred_trace, m, ω, hind, hreg⟩
  obtain ⟨G, e, hG, scaled_denominator_result, hfin⟩ := finite_solution_set_with_valuation_constraint hFI hk Y (construct_homogeneous_tuple Y g hg h) hn pred_trace ω hind
    fun i O hO => homogeneous_tuple_valuation_property Y g hg h O (hreg i O hO)
  refine ⟨G * X 0, e + 1, hG.mul (isHomogeneous_X _ _), by simpa [Y.x_zero] using scaled_denominator_result, fun F _ _ T hF => ?_⟩
  let φ : Projectivization F (Fin (Y.M + 1) → F) → Fin (Y.M + 1) → F := fun x j => (x.rep 0)⁻¹ * x.rep j
  have kernel_nonzero : ∀ x : Projectivization F (Fin (Y.M + 1) → F), aeval x.rep (G * X 0) ≠ 0 →
      x.rep 0 ≠ 0 ∧ aeval x.rep G ≠ 0 := by
    intro x hx
    rw [map_mul, aeval_X] at hx
    exact ⟨right_ne_zero_of_mul hx, left_ne_zero_of_mul hx⟩
  refine Set.Finite.of_finite_image (f := φ) ((hfin F T hF).subset ?_) ?_
  · rintro _ ⟨x, ⟨hx, h_g_def, h_prod_ne_zero⟩, rfl⟩
    obtain ⟨h0, h_min_spec⟩ := kernel_nonzero x h_g_def
    refine ⟨inv_mul_cancel₀ h0, valuation_condition_scalar_multiple Y hx (inv_ne_zero h0), ?_, fun O hO j b hb hy => Or.inl ?_⟩
    · change aeval (fun i => (x.rep 0)⁻¹ * x.rep i) G ≠ 0
      rw [coordinate_subsystem_ideal_vanishing.aeval_homogeneous_scaling_homogenization_evaluation hG]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) h_min_spec
    · obtain ⟨l, hl⟩ := h_prod_ne_zero O hO b (right_ne_zero_of_mul hb) fun i => by
        have := hy i
        simp only [φ] at this
        rwa [mul_div_mul_left _ _ (inv_ne_zero h0)] at this
      refine ⟨l, ?_⟩
      change 1 ≤ O.valuation (aeval (fun i => (x.rep 0)⁻¹ * x.rep i) (g l) / ((x.rep 0)⁻¹ * x.rep b) ^ d)
      rwa [coordinate_subsystem_ideal_vanishing.aeval_homogeneous_scaling_homogenization_evaluation (hg l), mul_pow,
        mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero h0))]
  · rintro x ⟨-, h_g_def, -⟩ x' ⟨-, h_x_prime_mem_3, -⟩ hxx'
    have h0 := (kernel_nonzero x h_g_def).1
    rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep x', Projectivization.mk_eq_mk_iff']
    refine ⟨x.rep 0 * (x'.rep 0)⁻¹, funext fun i => ?_⟩
    have hi := congrFun hxx' i
    simp only [φ] at hi
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← hi, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain
