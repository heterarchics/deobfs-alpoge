module
public import Proofs.approximation_data_extension
public import Proofs.scaled_w_candidate_roots

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

namespace algebraic_independence_bounding
open bounded_height_framework.V.algebraic_independence_bounding

variable {r : ℕ} {B : Finset (Fin (r + 1))}

def number_field_embedding_matrix {k : Type} [Field k] [NumberField k] (Z : number_field_data_structure_derivations_and_power_series_independence k r) {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data ρ) : Fin ω.g → Fin Z.n → Z.K :=
  fun a i => Z.submodule_2 ω a (Z.D i)

def sup_absolute_value_extension_existence_and_growth_bounds {k : Type} [Field k] [NumberField k] (Z : number_field_data_structure_derivations_and_power_series_independence k r) {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data ρ) (t : Z.K) (e : ℕ) {F : Type} [Field F]
    (φ : bounded_height_framework.V.pointed_stalk_hom Z.K F) (v : AbsoluteValue F ℝ) (b : Fin (r + 1)) : ℝ :=
  ⨆ f : Z.candidate_roots_set (number_field_embedding_matrix Z ω) t e b, v (φ.val f)

def regulator_determinant {k : Type} [Field k] [NumberField k] (Z : number_field_data_structure_derivations_and_power_series_independence k r) (w : variable_index_type_extension_existence_and_growth_bounds r B → Z.K)
    {F : Type} [Field F] (φ : bounded_height_framework.V.pointed_stalk_hom Z.K F) (I : Fin Z.n → variable_index_type_extension_existence_and_growth_bounds r B) : F :=
  (Matrix.of fun j t => φ.val (Z.D j (w (I t))) / φ.val (w (I t))).det

def iterate_G_ten (G : ℕ → ℕ) (m : ℕ) : ℕ := G^[10] m

def scaled_G_iterate_plus_d (G : ℕ → ℕ) (m d : ℕ) : ℕ := 2 * G (G^[12] m + d)

end algebraic_independence_bounding

end valuation_height_bounds_3.derivations_and_power_series_independence
