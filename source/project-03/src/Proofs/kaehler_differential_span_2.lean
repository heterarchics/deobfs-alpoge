module
public import Proofs.integral_closure_conjectures
public import Proofs.kaehler_finite_generation
public import Proofs.subalgebra_units_smooth
public import Proofs.integrally_closed_instances
public import Proofs.colon_submodule_avoidance

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.integrally_closed_subalgebra_conjectures

open NumberField Module KaehlerDifferential

variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

theorem exterior_power_differential_span (O : Subring K) (t : Fin g → K) (v : Fin g → Ω[K⁄L])
    (boolean_component_weight : ∀ i, ∃ c : Fin g → K, (∀ j, c j ∈ O) ∧ v i = ∑ j, c j • D L K (t j)) :
    ∃ h ∈ O, exteriorPower.ιMulti K g v = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
  choose c c_choice_2 hc using boolean_component_weight
  set η := exteriorPower.ιMulti K g (fun i => D L K (t i))
  have hvc : v = fun i => ∑ j, c i j • D L K (t j) := funext hc
  have hs : exteriorPower.ιMulti K g (fun i => ∑ j, c i j • D L K (t j)) =
      ∑ r : Fin g → Fin g, exteriorPower.ιMulti K g (fun i => c i (r i) • D L K (t (r i))) :=
    (exteriorPower.ιMulti K g).toMultilinearMap.map_sum (fun i j => c i j • D L K (t j))
  rw [hvc, hs]
  refine Finset.sum_induction _ (fun x => ∃ h ∈ O, x = h • η) ?_ ⟨0, O.zero_mem, by simp⟩ ?_
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, O.add_mem ha hb, by rw [add_smul]⟩
  · intro σ _
    have aeval_homogeneous_scaling_span_integrality_transcendence : exteriorPower.ιMulti K g (fun i => c i (σ i) • D L K (t (σ i))) =
        (∏ i, c i (σ i)) • exteriorPower.ιMulti K g (fun i => D L K (t (σ i))) :=
      (exteriorPower.ιMulti K g).toMultilinearMap.map_smul_univ (fun i => c i (σ i)) (fun i => D L K (t (σ i)))
    rw [aeval_homogeneous_scaling_span_integrality_transcendence]
    have H_product_rule : ∏ i, c i (σ i) ∈ O := O.prod_mem fun i _ => c_choice_2 i (σ i)
    by_cases hσ : Function.Injective σ
    · let e : Equiv.Perm (Fin g) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)
      have dg_deg_bot_eq := (exteriorPower.ιMulti K g).map_perm (fun i => D L K (t i)) e
      have he : (fun i => D L K (t (σ i))) = (fun i => D L K (t i)) ∘ e := rfl
      refine ⟨(∏ i, c i (σ i)) * ((Equiv.Perm.sign e : ℤ) : K), O.mul_mem H_product_rule (intCast_mem O _), ?_⟩
      rw [he, dg_deg_bot_eq, mul_smul, Units.smul_def, Int.cast_smul_eq_zsmul K]
    · refine ⟨0, O.zero_mem, ?_⟩
      rw [(exteriorPower.ιMulti K g).map_eq_zero_of_not_injective _ (fun h => hσ fun a b hab =>
        h (congrArg (fun k => D L K (t k)) hab)), smul_zero, zero_smul]

theorem differential_span_extension (O : Subring K) (B : Set K) (h_subset_9 : B ⊆ O) (hO : fraction_ring_localization_condition B O) (t : Fin g → K)
    (ht : ∀ b ∈ B, ∃ c : Fin g → K, (∀ i, c i ∈ B) ∧ D L K b = ∑ i, c i • D L K (t i)) (y : K) (hy : y ∈ O) :
    ∃ c : Fin g → K, (∀ j, c j ∈ O) ∧ D L K y = ∑ j, c j • D L K (t j) := by
  obtain ⟨b, hb, s, hs, hs0, h_remainder_10, rfl⟩ := hO y hy
  obtain ⟨tuple_x, hcb, h_param_power_bound⟩ := ht b hb
  obtain ⟨cs, hcs, hDs⟩ := ht s hs
  have hinv : D L K s⁻¹ = -(s⁻¹ * s⁻¹) • D L K s := by
    have h1 : D L K (s * s⁻¹) = 0 := by rw [mul_inv_cancel₀ hs0, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz] at h1
    have h2 : s • D L K s⁻¹ = -(s⁻¹ • D L K s) := eq_neg_of_add_eq_zero_left h1
    calc D L K s⁻¹ = s⁻¹ • (s • D L K s⁻¹) := by rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
      _ = _ := by rw [h2, smul_neg, smul_smul, neg_smul]
  refine ⟨fun j => s⁻¹ * tuple_x j + b * (-(s⁻¹ * s⁻¹)) * cs j, fun j => ?_, ?_⟩
  · exact O.add_mem (O.mul_mem h_remainder_10 (h_subset_9 (hcb j)))
      (O.mul_mem (O.mul_mem (h_subset_9 hb) (O.neg_mem (O.mul_mem h_remainder_10 h_remainder_10))) (h_subset_9 (hcs j)))
  · rw [Derivation.leibniz, hinv, h_param_power_bound, hDs, smul_smul]
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_smul, ← add_smul]
    congr 1
    ring

theorem exterior_power_form_in_span (O : Subring K) (B : Set K) (h_subset_9 : B ⊆ O) (hO : fraction_ring_localization_condition B O) (t : Fin g → K)
    (ht : ∀ b ∈ B, ∃ c : Fin g → K, (∀ i, c i ∈ B) ∧ D L K b = ∑ i, c i • D L K (t i))
    (ω : ⋀[K]^g Ω[K⁄L]) (hω : differential_form_generated_by L (O : Set K) ω) :
    ∃ h ∈ O, ω = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
  obtain ⟨n, a, f, hmem, rfl⟩ := hω
  refine Finset.sum_induction _ (fun x => ∃ h ∈ O, x = h • exteriorPower.ιMulti K g (fun i => D L K (t i))) ?_
    ⟨0, O.zero_mem, by simp⟩ ?_
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, O.add_mem ha hb, by rw [add_smul]⟩
  · intro j _
    obtain ⟨h, hh, he⟩ := exterior_power_differential_span O t _ fun i =>
      differential_span_extension O B h_subset_9 hO t ht (f j i) ((hmem j).2 i)
    exact ⟨a j * h, O.mul_mem (hmem j).1 hh, by rw [he, mul_smul]⟩

theorem main_theorem_conditional_integrally_closed_subalgebra_conjectures (hD : kaehler_differential_finite_generation_conjecture) (hF : ess_finite_type_and_formally_smooth_conjecture) (hN : integrally_closed_instances)
    (hK : local_avoidance_conjecture_integrally_closed_subalgebra_conjectures_2) : integrally_closed_subalgebra_conjectures := by
  intro L K _ _ _ _ g B ω hg hB hreg
  obtain ⟨t, h_teichmuller_zero, ht⟩ := hD L K g B hg hB
  have place : ∀ O : Subalgebra (𝓞 L) K, B ≤ O → (∀ y : K, y ∈ O ∨ y⁻¹ ∈ O) → fraction_ring_localization_condition (B : Set K) O →
      ∃ h ∈ O, ω = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
    intro O h_subset_9 boolean_component_weight hfr
    obtain ⟨h1, h2⟩ := hF L K B O hB h_subset_9 hfr
    exact exterior_power_form_in_span O.toSubring B h_subset_9 hfr t ht ω (hreg O ⟨boolean_component_weight, h1, h2⟩ h_subset_9)
  have fraction_surj := hB.2.1
  have htop : fraction_ring_localization_condition (B : Set K) (⊤ : Subalgebra (𝓞 L) K) := by
    intro y _
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := B) y
    refine ⟨a, a.2, s, s.2, ?_, Algebra.mem_top, div_eq_mul_inv _ _⟩
    exact fun h0 => nonZeroDivisors.ne_zero hs (Subtype.ext h0)
  obtain ⟨h₀, -, h_extra_50⟩ := place ⊤ le_top (fun _ => Or.inl (Algebra.mem_top)) htop
  by_cases hη : exteriorPower.ιMulti K g (fun i => D L K (t i)) = 0
  · refine ⟨0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
    rw [h_extra_50, hη, smul_zero]
    simp
  · have hB₀ : h₀ ∈ B := by
      by_contra hx
      obtain ⟨h_integrality_6, hInt⟩ := hN L K B hB
      obtain ⟨O, h_subset_9, boolean_component_weight, hfr, h_x_ne_zero⟩ := hK K B.toSubring h_integrality_6 hInt fraction_surj h₀ hx
      let O' : Subalgebra (𝓞 L) K := { O with algebraMap_mem' := fun r => h_subset_9 (B.algebraMap_mem r) }
      obtain ⟨h, hh, hω⟩ := place O' (fun x hx => h_subset_9 hx) boolean_component_weight hfr
      have : h₀ = h := smul_left_injective K hη (h_extra_50.symm.trans hω)
      exact h_x_ne_zero (by rw [this]; exact hh)
    refine ⟨1, fun _ => h₀, fun _ => t, fun _ => ⟨hB₀, h_teichmuller_zero⟩, ?_⟩
    rw [Fin.sum_univ_one]
    exact h_extra_50

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.integrally_closed_subalgebra_conjectures

namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds

public theorem kaehler_differential_closing_unconditional : integrally_closed_subalgebra_conjectures :=
  integrally_closed_subalgebra_conjectures.main_theorem_conditional_integrally_closed_subalgebra_conjectures integrally_closed_subalgebra_conjectures.implies_main_result_integrally_closed_subalgebra_conjectures integrally_closed_subalgebra_conjectures.essentially_finite_type_and_formally_smooth
    integrally_closed_subalgebra_conjectures.noetherian_integrally_closed_conjecture_holds integrally_closed_subalgebra_conjectures.local_avoidance_conjecture_integrally_closed_subalgebra_conjectures_3

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
