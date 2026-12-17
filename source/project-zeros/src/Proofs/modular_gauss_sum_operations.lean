module
public import Proofs.diophantine_approximation_stability

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace modular_reduction_counting_independence

def energy_power_bound (E : main_structure_spectral_character_approximation L) (j : ℕ) : ℕ := E.P ^ (⌈E.Z ^ 5⌉₊ - j * E.υ)

instance energy_power_ne_zero (E : main_structure_spectral_character_approximation L) (j : ℕ) : NeZero (energy_power_bound E j) :=
  ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def modular_subtraction {D : Type} {q q' : ℕ} (X : product_finite_type → vec_mod_q D q) (Y : product_finite_type → vec_mod_q D q') : product_finite_type → vec_mod_q D q :=
  fun ω j => X ω j - (((Y ω j).val : ℕ) : ZMod q)

def modular_linear_combination (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q : ι → ℕ}
    (D : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (H : ι → product_finite_type → vec_mod_q E.w.D (E.complement_power r)) : ι → product_finite_type → vec_mod_q E.w.D E.top :=
  fun i ω j => (((E.matrix_transformed_family G r D i ω j).val + E.P ^ r * (H i ω j).val : ℕ) : ZMod E.top)

def modular_matrix_action (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) {q : ι → ℕ}
    (Y : ι → product_finite_type → vec_mod_q E.w.D E.top) (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) : ι → product_finite_type → vec_mod_q E.w.D E.top :=
  fun i ω j => Y i ω j + ∑ l, (G i l : ZMod E.top) * (((X l ω j).val : ℕ) : ZMod E.top)

end modular_reduction_counting_independence

end spectral_character_approximation.main_structure_spectral_character_approximation

end
