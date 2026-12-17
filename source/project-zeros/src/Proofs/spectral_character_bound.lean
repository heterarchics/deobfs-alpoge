module

public import Proofs.induced_character_orthogonality_2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Tactic.Module

@[expose] public section

namespace spectral_character_approximation

open scoped Classical

open Module LinearMap

theorem instance_spectral_character_approximation : involution_character_bound := by
  intro G _ _ V _ _ _ ρ c hc
  obtain ⟨T, hT⟩ : ∃ T : Module.End ℂ V, T = ρ c := ⟨_, rfl⟩
  have h_indep_family_2 : ∀ v : V, T (T v) = v := by
    intro v
    have h : ρ (c * c) v = v := by rw [hc, map_one, Module.End.one_apply]
    rwa [map_mul, Module.End.mul_apply, ← hT] at h
  obtain ⟨P, hP⟩ : ∃ P : Module.End ℂ V, P = (2 : ℂ)⁻¹ • (1 + T) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Module.End ℂ V, Q = (2 : ℂ)⁻¹ • (1 - T) := ⟨_, rfl⟩
  have h_matrix_identity : ∀ v : V, P v = (2 : ℂ)⁻¹ • (v + T v) := by
    intro v; rw [hP]; rfl
  have h_q_exists_5 : ∀ v : V, Q v = (2 : ℂ)⁻¹ • (v - T v) := by
    intro v; rw [hQ]; rfl
  have hPi : IsIdempotentElem P := by
    refine LinearMap.ext fun v => ?_
    rw [Module.End.mul_apply, h_matrix_identity, h_matrix_identity, map_smul, map_add, h_indep_family_2]
    module
  have hQi : IsIdempotentElem Q := by
    refine LinearMap.ext fun v => ?_
    rw [Module.End.mul_apply, h_q_exists_5, h_q_exists_5, map_smul, map_sub, h_indep_family_2]
    module
  have hsum : (1 : Module.End ℂ V) = P + Q := by
    refine LinearMap.ext fun v => ?_
    rw [Module.End.one_apply, LinearMap.add_apply, h_matrix_identity, h_q_exists_5]
    module
  have hdiff : T = P - Q := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sub_apply, h_matrix_identity, h_q_exists_5]
    module
  have h_trace_zero_2 : trace ℂ V P = (finrank ℂ (range P) : ℂ) := hPi.isProj_range.trace
  have trace_bound : trace ℂ V Q = (finrank ℂ (range Q) : ℂ) := hQi.isProj_range.trace
  refine ⟨finrank ℂ (range P), finrank ℂ (range Q), ?_, ?_, ?_⟩
  · rw [Representation.char_one, ← LinearMap.trace_one, hsum, map_add, h_trace_zero_2, trace_bound]
  · change trace ℂ V (ρ c) = _
    rw [← hT, hdiff, map_sub, h_trace_zero_2, trace_bound]
  · refine Submodule.finrank_mono fun v boolean_component_weight => ⟨v, ?_⟩
    have hv' : T v = v := by rw [hT]; exact (Representation.mem_invariants ρ v).1 boolean_component_weight c
    rw [h_matrix_identity, hv']
    module

end spectral_character_approximation
