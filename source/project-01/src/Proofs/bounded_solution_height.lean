module
public import Proofs.cross_ratio_height_forms

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.height_conjectures_and_cross_ratio

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def ultraproduct_transfer_framework : Prop :=
  ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : coprime_homogeneous_pair F δ),
    f.sub_equiv_mapped_inductive → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.has_degenerate_orbit (u i)) →
      (∀ s, pairwise_independent (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ log_height_one_sum (choice f u s)

def good_hypothesis : Prop :=
  ∀ δ, 1 ≤ δ → ∀ k e, ∃ B : ℕ, ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, weighted_homogeneous_height_conjectures_and_cross_ratio G e →
    ∀ (F : Type) [Field F] [NumberField F] (f : coprime_homogeneous_pair F δ), ¬ f.bounded_degenerate_points B → ∃ u : Fin k → Fin 2 → F,
      (∀ i, f.has_degenerate_orbit (u i)) ∧ ∀ s, pairwise_independent (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0

end bounded_height_framework_2.height_conjectures_and_cross_ratio
