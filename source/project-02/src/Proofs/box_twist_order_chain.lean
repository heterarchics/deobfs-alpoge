import Proofs.scheme_derivation_covering
import Proofs.differential_form_integrality
noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open Module NumberField KaehlerDifferential smooth_proper_integral_curve
open Scheme (is_wth_power_form)
open scoped ENNReal NNReal
theorem order_prop_10_implication_chain : order_prop_single := by
  intro _ hM hC E K _ _ _ _ hK d t m ht d1 hd hm σ n s
  obtain ⟨h1, h2, h3⟩ := hC E K hK d t m ht d1 hd hm σ n s
  refine ⟨h1, h2, fun hs => h3 hs.1 fun j => hM E K hK d t m ht d1 hd hm σ _ fun W hW => ?_⟩
  obtain ⟨z, hz, c, hc, h⟩ := (hs.2 (s j)).2 (Submodule.subset_span ⟨j, rfl⟩) W hW
  rw [h, mul_smul, ← Scheme.differential_form_properties.kaehler_differential_smul_height_kahler_differential_bounds, ← hd z]
  exact Submodule.subset_span ⟨c, hc, fun _ => z, fun _ => hz, rfl⟩
end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
