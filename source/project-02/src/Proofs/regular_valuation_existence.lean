import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace main_result_20

theorem empty_construction_regular_iff_condition {L K : Type} [Field L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K)
    {p m : ℕ} (O : ValuationSubring K) (ω : tensor_exterior_power L K p m) :
    (delta_structure.empty X).is_integral_over_adjoin O ω ↔ is_expressible_over_set L p m (O : Set K) ω := by
  classical
  constructor
  · rintro ⟨t, c, z, approximation_step_frobenius_approximation_convergence, almost_every, hc, rfl⟩
    have hnone : ∀ a e i, approximation_step_frobenius_approximation_convergence a e i = none := fun a e i => by
      rcases approximation_step_frobenius_approximation_convergence a e i with _ | j
      · rfl
      · exact j.elim0
    have hz : ∀ a e i, O.valuation (z a e i) = 1 := fun a e i => by
      have h := almost_every a e i
      rw [hnone] at h
      exact h
    have hc' : ∀ a, O.valuation (c a) ≤ 1 := fun a => by
      have h := hc a
      simpa [hnone, delta_structure.empty] using h
    refine ⟨t, fun a => c a / ∏ e, ∏ i, z a e i, z, fun a => ?_, fun a e i => ?_, rfl⟩
    · rw [SetLike.mem_coe, ← ValuationSubring.valuation_le_one_iff]
      simp [map_div₀, map_prod, hz, hc']
    · rw [SetLike.mem_coe, ← ValuationSubring.valuation_le_one_iff, hz]
  · rintro ⟨t, c, z, hc, hz, rfl⟩
    let z' : Fin t → Fin m → Fin p → K := fun a e i =>
      if O.valuation (z a e i) = 1 then z a e i else 1 + z a e i
    have hz' : ∀ a e i, O.valuation (z' a e i) = 1 := by
      intro a e i
      simp only [z']
      split_ifs with h
      · exact h
      · have hle : O.valuation (z a e i) ≤ 1 :=
          (ValuationSubring.valuation_le_one_iff _ _).2 (hz a e i)
        exact Valuation.map_one_add_of_lt _ (lt_of_le_of_ne hle h)
    have hD : ∀ a e, kaehler_differential_wedge L p (z' a e) = kaehler_differential_wedge L p (z a e) := by
      intro a e
      unfold kaehler_differential_wedge
      congr 1
      funext i
      simp only [z']
      split_ifs <;> simp
    have kernel_nonzero : ∀ a, (∏ e, ∏ i, z' a e i) ≠ 0 := by
      intro a
      refine Finset.prod_ne_zero_iff.2 fun e _ => Finset.prod_ne_zero_iff.2 fun i _ => ?_
      intro h0
      have h1 := hz' a e i
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have hc' : ∀ a, O.valuation (c a) ≤ 1 := fun a =>
      (ValuationSubring.valuation_le_one_iff _ _).2 (hc a)
    refine ⟨t, fun a => c a * ∏ e, ∏ i, z' a e i, z', fun _ _ _ => none, fun a e i => hz' a e i,
      fun a => ?_, ?_⟩
    · simp [delta_structure.empty, map_mul, map_prod, hz', hc']
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_div_assoc, div_self (kernel_nonzero a), mul_one]
      simp only [hD]

theorem empty_construction_valuation_bound_is_one {L K : Type} [Field L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) :
    valuation_bound_height_valuation_transfer (delta_structure.empty X) = 1 := by
  funext O
  simp [valuation_bound_height_valuation_transfer, delta_structure.empty]

theorem empty_construction_admissible_at_level_n (hP : conjunction_of_bounds) {L K : Type} [Field L] [CharZero L] [Field K]
    [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (n : ℕ) (hn : has_transcendence_basis L K n) (hX : smooth_locus_def X) :
    admissible_system (delta_structure.empty X) n := by
  refine ⟨hn, hX, fun j => j.elim0, fun b q hq => ?_⟩
  obtain ⟨z, hz⟩ := hP L K X n b q hn hX hq
  exact ⟨z, fun j => j.elim0, ⟨hz, fun j => j.elim0, fun j => j.elim0⟩⟩

theorem existence_special_configuration_with_regular_valuations (comap_witness : exists_smooth_refinement) (hP : conjunction_of_bounds) (hT : exists_finite_dimensional)
    (h_prod_eq_one : empty_diagram_property) (h_mem_t_5 : diagram_relation_equivalence) (h_product_bound_6 : characterization_of_diophantine_condition) {L K : Type} [Field L]
    [CharZero L] [Field K] [Algebra L K] (X₀ : auxiliary_polynomial_system_height_bound_transcendence L K) (E : IntermediateField L K)
    (hE : has_good_reduction_invariant E) :
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      is_proportional_family L p m (fun i => omega_tprod L m τ (f i)) ∧ ∀ i (O : ValuationSubring K),
        (∀ a : L, algebraMap L K a ∈ O) → is_expressible_over_set L p m (O : Set K) (omega_tprod L m τ (f i)) := by
  obtain ⟨X, hX, -⟩ := comap_witness L K X₀
  obtain ⟨n, hn⟩ := hT L K ⟨X₀⟩
  have h_lift_preserves_pair := empty_construction_admissible_at_level_n hP X n hn hX
  have hB := h_prod_eq_one L K X E hE
  obtain ⟨he_exists, p, -, h_trunc_error_bound, -⟩ := id hB
  obtain ⟨m, τ, f, h_mem_t_4⟩ := ((h_product_bound_6 L K X (delta_structure.empty X) n h_lift_preserves_pair).2 E p he_exists h_trunc_error_bound).1 hB
  have hF := (h_mem_t_5 L K X (delta_structure.empty X) n p m _ _ h_lift_preserves_pair).1 h_mem_t_4
  exact ⟨p, m, _, _, hF.1, hF.2.1, fun i O hO => (empty_construction_regular_iff_condition X O _).1 (hF.2.2 i O hO)⟩

theorem existence_intermediate_field_from_configuration (hR : algebraic_independence_valuation_equivalence) (h_transfer_4 : algebraic_dependence_transfer_height_valuation_transfer) (effective_transfer_property_holds : lift_to_intermediate_field)
    {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K] (X₀ : auxiliary_polynomial_system_height_bound_transcendence L K) (p m : ℕ)
    (τ : Fin p → K) (f : Fin (p + 1) → K) (hp : 0 < p)
    (hind : is_proportional_family L p m (fun i => omega_tprod L m τ (f i)))
    (hreg : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
      is_expressible_over_set L p m (O : Set K) (omega_tprod L m τ (f i))) :
    ∃ E : IntermediateField L K, is_algebraically_closed_in E ∧ has_good_reduction_invariant E := by
  have last_component_3 : ∀ X : auxiliary_polynomial_system_height_bound_transcendence L K, (delta_structure.empty X).delta_solution_property m τ f := fun X =>
    ⟨hp, hind, fun i O hO => (empty_construction_regular_iff_condition X O _).2 (hreg i O hO)⟩
  obtain ⟨E, τ₀, f₀, he_exists, hconn, hbasis, hτ, hf⟩ := effective_transfer_property_holds L K X₀ (delta_structure.empty X₀) p m τ f (last_component_3 X₀)
  have e1 : (fun a => (τ₀ a : K)) = τ := funext hτ
  have e2 : (fun i => (f₀ i : K)) = f := funext hf
  refine ⟨E, hconn, he_exists, p, hp, ⟨τ₀, hbasis⟩, fun X' Y _ _ _ =>
    ⟨m, fun i => omega_tprod L m τ₀ (f₀ i), ?_, fun i => ?_⟩⟩
  · refine (hR L K E p m τ₀ f₀ hbasis.1).2 ?_
    have eval_one_neg_three_sum_twelve : (fun i => omega_tprod L m (fun a => (τ₀ a : K)) (f₀ i : K)) =
        fun i => omega_tprod L m τ (f i) := by
      funext i
      rw [e1, hf]
    rw [eval_one_neg_three_sum_twelve]
    exact hind
  · have hF : (delta_structure.empty X').delta_solution_property m (fun a => (τ₀ a : K)) (fun i => (f₀ i : K)) := by
      rw [e1, e2]
      exact last_component_3 X'
    have h := h_transfer_4 L K X' (delta_structure.empty X') p m E Y τ₀ f₀ ⟨τ₀, hbasis⟩ hF i
    rw [empty_construction_valuation_bound_is_one] at h
    exact h

end main_result_20

open main_result_20 in
theorem main_result_20 : chain_condition_height_valuation_transfer := by
  intro comap_witness hP hT hR h_transfer_4 effective_transfer_property_holds h_prod_eq_one h_mem_t_5 h_product_bound_6 L K _ _ _ _ kernel_nonzero
  obtain ⟨X₀⟩ := kernel_nonzero
  have hA := fun E hE => existence_special_configuration_with_regular_valuations comap_witness hP hT h_prod_eq_one h_mem_t_5 h_product_bound_6 X₀ E hE
  have hB := fun p m τ f hp hind hreg => existence_intermediate_field_from_configuration hR h_transfer_4 effective_transfer_property_holds X₀ p m τ f hp hind hreg
  refine ⟨⟨fun hs hF => ?_, fun log_lead_exists E _ hg => log_lead_exists (hA E hg)⟩, ⟨fun hs E hg => ?_, fun h E _ => h E⟩⟩
  · obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hF
    obtain ⟨E, hc, hg⟩ := hB p m τ f hp hind hreg
    exact hs E hc hg
  · obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hA E hg
    obtain ⟨E', hc, hg'⟩ := hB p m τ f hp hind hreg
    exact hs E' hc hg'

end bounded_height_framework.height_valuation_transfer
