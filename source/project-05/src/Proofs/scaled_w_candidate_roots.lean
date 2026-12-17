module
public import Proofs.algebraic_group_decomposition

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence

namespace number_field_data_structure_derivations_and_power_series_independence
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : number_field_data_structure_derivations_and_power_series_independence k r)

def scaled_w_function (t : Z.K) (e : ℕ) (b : Fin (r + 1)) : Fin Z.n → Z.K :=
  (t / Z.ξ b ^ e)⁻¹ • Z.braid_vector (t / Z.ξ b ^ e)

def updated_row_determinant {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (v : Fin Z.n → Z.K) (J : Fin Z.n → Fin g)
    (i₀ : Fin Z.n) : Z.K :=
  (Matrix.updateRow (Matrix.of fun i => w (J i)) i₀ v).det

open Classical in
def candidate_roots_set {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (t : Z.K) (e : ℕ) (b : Fin (r + 1)) :
    Finset Z.K :=
  Finset.univ.image (fun I => Z.cross_product_symmetry w I) ∪
    Finset.univ.image
      (fun p : (Fin Z.n → Fin g) × Fin Z.n => Z.updated_row_determinant w (Z.scaled_w_function t e b) p.1 p.2)

end number_field_data_structure_derivations_and_power_series_independence

end valuation_height_bounds_4.derivations_and_power_series_independence
