module
public import Proofs.scaled_config_large_construction
public import Proofs.finitely_supported_product
public import Proofs.field_element_sum_def
public import Proofs.frobenius_twist_primes
public import Proofs.bijective_modular_split
public import Proofs.basis_repr_zmod_quotient
public import Proofs.weighted_entropy_sections

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {rho_image_in_adjoin : κ → ℕ} [∀ α, NeZero (rho_image_in_adjoin α)] {rho_image_in_ball : ℕ} [NeZero rho_image_in_ball]

namespace large_construction_data
variable (D : large_construction_data w c c₁ k κ rho_image_in_adjoin rho_image_in_ball)

def N₀ : ℕ := ∏ Q ∈ D.Qs, (Q : ℕ)

def M (α : κ) : ℕ := D.N₀ * D.u α

def Ω (α : κ) : ℕ := w.m0 * D.M α

def P₂ : Finset (transcendental_witness L) := primes_in_set_finset D.Qs

open Classical in
def norm_estimate_quadratic_remainder (α : κ) (p : transcendental_witness L) : ℝ := if p ∈ D.Ps then D.s α p else if p ∈ D.P₂ then D.a₂ else 0

open Classical in
def place_weight_algebraic_independence_transformed_family (p : transcendental_witness L) : ℝ := if p ∈ D.Ps then D.minkowski_construction p else if p ∈ D.P₂ then D.a₂ else 0

open Classical in
def place_ideal (p : transcendental_witness L) : Ideal (𝓞 L) :=
  if p ∈ D.Ps then RingHom.ker p.1.ι * Ideal.span {((w.m0 : ℕ) : 𝓞 L)}
  else Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)}

abbrev composite_structure (α : κ) : Type := (w.D → ZMod (D.v₁ * D.v' α)) × uniform_ball w.D w.m0

def lift_to_ring_of_integers (X : κ × Fin D.N → saturation_set → uniform_ball w.D rho_image_in_ball) (i : κ × Fin D.N) : saturation_set → 𝓞 L :=
  w.twisted_module_map 1 fun o => middle_component_mod_M w.m0 (D.M i.1) (X i o)

def residue_map_algebraic_independence_transformed_family (X : κ × Fin D.N → saturation_set → uniform_ball w.D rho_image_in_ball) (i : κ × Fin D.N) (o : saturation_set) : D.composite_structure i.1 :=
  split_high_low w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o)

def pair_with_ideal_elem (X : κ × Fin D.N → saturation_set → uniform_ball w.D rho_image_in_ball) (p : transcendental_witness L) (i : κ × Fin D.N) (o : saturation_set) :
    algebraic_closure_zmod p.1.P × D.composite_structure i.1 :=
  (p.1.ι (D.lift_to_ring_of_integers X i o), D.residue_map_algebraic_independence_transformed_family X i o)

def pair_with_residue_construction (X : κ × Fin D.N → saturation_set → uniform_ball w.D rho_image_in_ball) (i : κ × Fin D.N) (o : saturation_set) : uniform_ball w.D D.N₀ × D.composite_structure i.1 :=
  (basis_repr_to_zmod (w.ext_galois_basis 1) D.N₀ (D.lift_to_ring_of_integers X i o), D.residue_map_algebraic_independence_transformed_family X i o)

def function_definable (X : κ × Fin D.N → saturation_set → uniform_ball w.D rho_image_in_ball) : w.W.M.F := gamma_condition w.W fun o i => D.pair_with_residue_construction X i o

open Classical in
def place_scaled_matrix (X : κ × Fin D.N → saturation_set → uniform_ball w.D rho_image_in_ball) (p : transcendental_witness L) : w.W.M.F :=
  if p ∈ D.Ps then convex_combination_probabilistic_independence_bounds_3 w.W (D.pair_with_ideal_elem X p) (fun i => (D.s i.1 p).toNNReal) else D.a₂.toNNReal • D.function_definable X

open Classical in
def ν (X : κ × Fin D.N → saturation_set → uniform_ball w.D rho_image_in_ball) : w.geometric_data := mk_finite_support_element (D.Ps ∪ D.P₂) (D.place_scaled_matrix X)

end large_construction_data
end additive_combinatorics_sieve.Field.field_galois_approximation
