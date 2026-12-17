module
public import Proofs.field_element_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.approximation_embedding_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

def property_R_monotone_with_params (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ := Sum.elim (fun a => a) (fun j => k + 1 + j)

abbrev low_part_type (k : ℕ) : Type := (a : {i : Fin G.n // (i : ℕ) < k}) → uniform_ball D (G.modulus_exponent_shifted a.1)

abbrev high_part_type (k : ℕ) : Type :=
  ((a : {i : Fin G.n // k < (i : ℕ)}) → uniform_ball D (G.modulus_exponent_shifted a.1)) × uniform_ball D G.B₀ × uniform_ball D G.has_sesquilinear_decomposition

def low (k : ℕ) (ω : saturation_set) : low_part_type G k := fun a => G.X a.1 ω

def high (k : ℕ) (ω : saturation_set) : high_part_type G k := (fun a => G.X a.1 ω, G.Z ω, G.R ω)

def index_to_degree (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ := Sum.elim (fun a => G.modulus_exponent_shifted a) (fun j => G.M (k + 1 + j))

instance index_degree_ne_zero (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : NeZero (index_to_degree G k γ) := by
  rcases γ with a | j
  · exact G.field_intermediate_ne_zero _
  · exact G.m_alpha_ne_zero _

def low_poly (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : saturation_set → uniform_ball D (index_to_degree G k γ) :=
  fun ω => basis_repr_to_zmod b (index_to_degree G k γ) (G.conditional_generator k (property_R_monotone_with_params G k γ) ω)

def index_to_degree_ext (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ :=
  Sum.elim (fun a => G.modulus_exponent_shifted a) (fun j => if k + 1 + (j : ℕ) < G.n then G.modulus_exponent_shifted (k + 1 + j) else G.has_sesquilinear_decomposition)

instance index_degree_ext_ne_zero (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : NeZero (index_to_degree_ext G k γ) := by
  rcases γ with a | j
  · exact G.field_intermediate_ne_zero _
  · simp only [index_to_degree_ext, Sum.elim_inr]
    split_ifs
    · exact G.field_intermediate_ne_zero _
    · exact G.field_R_bound_ne_zero

def high_poly (c₀ : ℤ) (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : saturation_set → uniform_ball D (index_to_degree_ext G k γ) :=
  fun ω => basis_repr_to_zmod b (index_to_degree_ext G k γ) (G.piecewise_lift_or_scaled c₀ k (property_R_monotone_with_params G k γ) ω)

end additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.approximation_embedding_construction
