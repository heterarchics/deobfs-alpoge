module
public import Proofs.derivation_height_bounds
public import Proofs.double_exponential_growth_bounds
import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial derivations_and_power_series_independence
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

@[reducible] def gluing_data_structure_derivation_height_main.trivial_index_instantiation (ω : gluing_data_structure_derivation_height_main ρ) :
    gluing_data fun _ : Unit => (1 : MvPolynomial (Fin (r + 1)) k) where
  M := ω.M
  g := ω.g
  c := ω.c
  homogeneous := ω.homogeneous
  glue _ _ _ _ _ h := absurd (h.2 ()).1 (by simp)
  separation_valuation_existence _ _ _ _ _ h := absurd (h.2 ()).1 (by simp)

theorem bounded_complexity_condition_derivation_height_main.trivial_index_instantiation {g : ℕ} [NumberField k] {θ : k} [Fintype ι] {ω : gluing_data_structure_derivation_height_main ρ}
    (h : bounded_complexity_condition_derivation_height_main g θ ρ ω) : derivations_and_power_series_independence.bounded_complexity_condition_derivation_height_main g θ _ ω.trivial_index_instantiation := by
  obtain ⟨h1, h2, -, h4, h5, reduction_coordinate_height_dichotomy, -, z_sub_x_ne_zero⟩ := h
  refine ⟨h1, h2, ?_, h4, h5, reduction_coordinate_height_dichotomy, fun _ => ⟨1, bounded_height_framework.V.algebraic_independence_bounding.one_is_approximable_at_every_degree g, map_one _⟩, z_sub_x_ne_zero⟩
  simp only [Fintype.card_unit]
  omega

def degree_bound_formula_derivation_height_main (G : ℕ → ℕ) (m : ℕ) : ℕ := 4 * (m + 1) ^ 3 * (algebraic_independence_bounding.iterated_triple_apply G m + 1)

end valuation_height_bounds_4.derivation_height_main
