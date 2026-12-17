module
public import Proofs.cocycle_log_series
public import Proofs.weakly_modular_forms

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : mat2_zmod_p p → mat2_zmod_p p → ℍ → ℂ} {ψ : mat2_zmod_p p}

theorem finite_dimensional_span_modular_forms {ι : Type}
    (f : ι → ℍ → ℂ) (A : ℕ)
    (hf : ∀ i (g : SL(2, ℤ)), ∃ φ : ℕ → ℂ, qexp_weakly_holomorphic p A (fun τ => f i (g • τ)) φ)
    (h_pos_zero_two : ∀ i (g : SL(2, ℤ)), g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ τ, f i (g • τ) = f i τ) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hle : Submodule.span ℂ (Set.range f) ≤ ModularForm.weakly_modular_form_space p A := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨fun γ hγ τ => h_pos_zero_two i γ ?_ τ, fun γ => ?_⟩
    · have h1 := congrArg Subtype.val (CongruenceSubgroup.Gamma_mem'.mp hγ)
      simpa using h1
    · obtain ⟨φ, -, hφ⟩ := hf i γ
      exact ⟨φ, fun τ => by simpa using hφ τ⟩
  have hfin : FiniteDimensional ℂ (ModularForm.weakly_modular_form_space p A) := by
    rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff]
    exact (ModularForm.modular_form_space_rank_bound hp A).trans_lt
      (by exact_mod_cast Cardinal.natCast_lt_aleph0)
  exact Submodule.finiteDimensional_of_le hle

end valuation_height_bounds_4
