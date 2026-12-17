module
public import Proofs.derivation_basis_jacobian

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

namespace number_field_data_structure_derivations_and_power_series_independence

variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : number_field_data_structure_derivations_and_power_series_independence k r) {w_type : Type}
  {ρ : w_type → MvPolynomial (Fin (r + 1)) k}

def ratio_def (ω : gluing_data ρ) (I₀ I : Fin Z.n → Fin ω.g) : Z.K :=
  Z.cross_product_symmetry (fun a i => Z.submodule_x ω a (Z.D i)) I / Z.cross_product_symmetry (fun a i => Z.submodule_x ω a (Z.D i)) I₀

end number_field_data_structure_derivations_and_power_series_independence

def formally_rational_at_point {ι T F : Type} [Field F] (x : ι → F) (w : ι → MvPowerSeries T F)
    (f : MvPowerSeries T F) : Prop :=
  ∃ G H : MvPolynomial ι F, eval x H ≠ 0 ∧ f * aeval w H = aeval w G

section Series

variable {k : Type} [Field k] {r : ℕ} {w_type : Type} {ρ : w_type → MvPolynomial (Fin (r + 1)) k}
  (ω : gluing_data ρ) (o : Fin (r + 1)) {ι T F : Type} [Field F] [Algebra k F]
  (w : ι → MvPowerSeries T F) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι)

def pderiv_eval_matrix_entry (a : Fin ω.g) (t : T) : MvPowerSeries T F :=
  ∑ l, aeval (fun l => w (witt_index_inr_inr_inr_inl l)) (ω.c a o l) * MvPowerSeries.pderiv t (w (witt_index_inr_inr_inr_inl l))

def jacobian_determinant_derivations_and_power_series_independence {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) : MvPowerSeries T F :=
  (Matrix.of fun i j => pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl (I i) (ν j)).det

def jacobian_ratio {n : ℕ} (ν : Fin n ≃ T) (I₀ I : Fin n → Fin ω.g) : MvPowerSeries T F :=
  jacobian_determinant_derivations_and_power_series_independence ω o w witt_index_inr_inr_inr_inl ν I * (jacobian_determinant_derivations_and_power_series_independence ω o w witt_index_inr_inr_inr_inl ν I₀)⁻¹

end Series

end valuation_height_bounds_4.derivations_and_power_series_independence
