module
public import Proofs.bounded_height_covering

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.height_bound_implications.Core
open bounded_height_framework_2

def core_property_statement : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, extended_hypotheses_spectral_sl2_analytic_3 ι κ φ n s k J₀ Q

theorem core_property_from_smoothness_and_cover {tower_height : ℕ → ℕ} (hM : existence_of_smoothness_bounded_height_framework_3) (hC : cover_property_bounded_height_framework tower_height) : core_property_statement := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
  obtain ⟨J₀, Q, hH⟩ := uniform_J0Q_exists hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

end bounded_height_framework_2.height_bound_implications.Core
