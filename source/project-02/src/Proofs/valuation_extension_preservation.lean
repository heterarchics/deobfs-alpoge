module
public import Proofs.homogeneous_derivation_gluing

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.nondegeneracy_and_valuation_extension
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem property_closed_under_sum_elim {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hρ : abelian_function_data ρ) (hσ : abelian_function_data σ) :
    abelian_function_data (Sum.elim ρ σ) := by
  rintro (i | i)
  exacts [hρ i, hσ i]

def restrict_embedding_to_smaller_subalgebra (ω : gluing_data_structure_derivation_height_main ρ) (σ : ι' → MvPolynomial (Fin (r + 1)) k) : gluing_data_structure_derivation_height_main (Sum.elim ρ σ) where
  M := ω.M
  g := ω.g
  c := ω.c
  Λ := ω.Λ
  homogeneous := ω.homogeneous
  unit L _ _ x hx := ω.unit L x fun i => hx (Sum.inl i)
  kind_one_indicator L _ _ x hx := ω.kind_one_indicator L x fun i => hx (Sum.inl i)
  glue L _ _ x y hxy := ω.glue L x y ⟨hxy.1, fun i => hxy.2 (Sum.inl i)⟩

theorem extend_preserves_nondegeneracy_and_valuation_extension_2 {ω : gluing_data_structure_derivation_height_main ρ} {σ : ι' → MvPolynomial (Fin (r + 1)) k} {o : Fin (r + 1)}
    {L : Type} [Field L] [Algebra k L] {x : Fin (r + 1) → L} (h : (restrict_embedding_to_smaller_subalgebra ω σ).base_point_condition o x) : ω.base_point_condition o x :=
  ⟨h.1, h.2.1, fun i => h.2.2 (Sum.inl i)⟩

theorem extend_preserves_nondegeneracy_and_valuation_extension_3 {ω : gluing_data_structure_derivation_height_main ρ} (σ : ι' → MvPolynomial (Fin (r + 1)) k) (h : ω.basis_decomposition_data) :
    (restrict_embedding_to_smaller_subalgebra ω σ).basis_decomposition_data :=
  fun L _ _ o x hx D hD => h L o x (extend_preserves_nondegeneracy_and_valuation_extension_2 hx) D hD

theorem restrict_preserves_smooth_section {ω : gluing_data_structure_derivation_height_main ρ} (σ : ι' → MvPolynomial (Fin (r + 1)) k) (h : ω.ring_like_structure_on_relation) :
    (restrict_embedding_to_smaller_subalgebra ω σ).ring_like_structure_on_relation :=
  fun L _ _ o x hx a D D' => h L o x (extend_preserves_nondegeneracy_and_valuation_extension_2 hx) a D D'

theorem extend_with_card_bound [NumberField k] {g : ℕ} {θ : k} [Fintype ι] [Fintype ι'] {ω : gluing_data_structure_derivation_height_main ρ}
    {σ : ι' → MvPolynomial (Fin (r + 1)) k} (h : bounded_complexity_condition_derivation_height_main g θ ρ ω)
    (hcard : Fintype.card ι + Fintype.card ι' ≤ g) (hσ : ∀ i, field_extension_data g θ (σ i)) :
    bounded_complexity_condition_derivation_height_main g θ (Sum.elim ρ σ) (restrict_embedding_to_smaller_subalgebra ω σ) := by
  obtain ⟨h1, h2, -, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := h
  refine ⟨h1, h2, by rwa [Fintype.card_sum], h4, h5, reduction_coordinate_height_dichotomy, ?_, z_sub_x_ne_zero⟩
  rintro (i | i)
  exacts [h7 i, hσ i]

end valuation_height_bounds_3.derivation_height_main.nondegeneracy_and_valuation_extension
