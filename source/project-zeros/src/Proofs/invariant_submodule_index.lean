module

public import Proofs.regular_representation_galois

@[expose] public section

namespace spectral_character_approximation.galois_trace_artin

variable {G : Type*} [Group G]

theorem index_antitone_subgroup {H H' : Subgroup G} (h : H ≤ H') : H_invariant_submodule H' ≤ H_invariant_submodule H :=
  fun f hf x hx g => hf x (h hx) g

theorem index_meet_eq_join (H₁ H₂ : Subgroup G) :
    H_invariant_submodule H₁ ⊓ H_invariant_submodule H₂ = H_invariant_submodule (H₁ ⊔ H₂) := by
  ext f
  rw [Submodule.mem_inf]
  constructor
  · rintro ⟨h₁, h₂⟩ h hh g
    let S : Subgroup G :=
      { carrier := {h | ∀ g, f (h * g) = f g}
        mul_mem' := fun {a b} ha hb g => by rw [mul_assoc, ha, hb]
        one_mem' := fun g => by rw [one_mul]
        inv_mem' := fun {a} ha g => by rw [← ha (a⁻¹ * g), mul_inv_cancel_left] }
    have hS : H₁ ⊔ H₂ ≤ S := sup_le (fun x hx => h₁ x hx) (fun x hx => h₂ x hx)
    exact hS hh g
  · intro hf
    exact ⟨index_antitone_subgroup le_sup_left hf, index_antitone_subgroup le_sup_right hf⟩

theorem index_invariant_under_translation (H : Subgroup G) (g : G) : ∀ f ∈ H_invariant_submodule H, left_regular_representation g f ∈ H_invariant_submodule H := by
  intro f hf h hh x
  show f (h * x * g) = f (x * g)
  rw [mul_assoc]
  exact hf h hh _

theorem invariant_function_in_index_set (H : Subgroup G) {f : G → ℂ} (hf : ∀ x, left_regular_representation x f = f) :
    f ∈ H_invariant_submodule H := by
  intro h _ g
  have h1 : f (g * (g⁻¹ * h * g)) = f g := congrFun (hf _) g
  simpa [mul_assoc] using h1

theorem discriminant_tower_inequality {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    decomposition_subgroup L M ≤ decomposition_subgroup K M := by
  intro σ hσ
  show ∀ x : K, σ (algebraMap K M x) = algebraMap K M x
  intro x
  rw [IsScalarTower.algebraMap_apply K L M]
  exact hσ _

theorem discriminant_base_change {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M]
    [Algebra M₀ M] (K : IntermediateField ℚ M₀) : decomposition_subgroup K M = fixing_subgroup_of_intermediate_field K M := by
  ext σ
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x x.2⟩

end spectral_character_approximation.galois_trace_artin
