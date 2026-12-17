module
public import Proofs.valuation_height_bound_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial bounded_height_framework.effective_nullstellensatz_projective

variable {k k' : Type} [Field k] [Field k'] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem aeval_map_ring_hom_eq (f : k →+* k') {L : Type} [CommRing L] [Algebra k L] [Algebra k' L]
    (hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a) {n : Type} (x : n → L) (p : MvPolynomial n k) :
    aeval x (map f p) = aeval x p := by
  rw [aeval_def, aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext hf

def gluing_data_structure_derivation_height_main.base_change_along_field_ext (f : k →+* k') (ω : gluing_data_structure_derivation_height_main ρ) : gluing_data_structure_derivation_height_main fun i => map f (ρ i) where
  M := ω.M
  g := ω.g
  c a b l := map f (ω.c a b l)
  Λ := ω.Λ
  homogeneous a b l := (ω.homogeneous a b l).map f
  unit L _ _ x hx hint b hb l hl := by
    letI : Algebra k L := ((algebraMap k' L).comp f).toAlgebra
    have hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a := fun _ => rfl
    exact ω.unit L x (fun i => by rw [← aeval_map_ring_hom_eq f hf]; exact hx i) hint b hb l hl
  kind_one_indicator L _ _ x hx hint a b hb := by
    letI : Algebra k L := ((algebraMap k' L).comp f).toAlgebra
    have hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a := fun _ => rfl
    have h := ω.kind_one_indicator L x (fun i => by rw [← aeval_map_ring_hom_eq f hf]; exact hx i) hint a b hb
    simpa only [ratio_expression, aeval_map_ring_hom_eq f hf] using h
  glue L _ _ x y hxy hint a b b' hb hb' := by
    letI : Algebra k L := ((algebraMap k' L).comp f).toAlgebra
    have hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a := fun _ => rfl
    have ht : trivial_square_zero_spec ρ x y := ⟨hxy.1, fun i => by
      have h := hxy.2 i
      simp only [pderiv_map, aeval_map_ring_hom_eq f hf] at h
      exact h⟩
    have h := ω.glue L x y ht hint a b b' hb hb'
    simpa only [ratio_expression, aeval_map_ring_hom_eq f hf] using h

theorem gluing_data_structure_derivation_height_main.transported_derivative_invariant (f : k →+* k') (ω : gluing_data_structure_derivation_height_main ρ) {L : Type} [Field L] [Algebra k L] [Algebra k' L]
    (hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a) (a : Fin ω.g) (o : Fin (r + 1)) (x : Fin (r + 1) → L)
    (D : L → L) : (ω.base_change_along_field_ext f).gen_element_of_index_schanuel_main_existence a o x D = ω.gen_element_of_index_schanuel_main_existence a o x D := by
  simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, gluing_data_structure_derivation_height_main.base_change_along_field_ext, aeval_map_ring_hom_eq f hf]

theorem gluing_data_structure_derivation_height_main.transported_nonvanishing_invariant (f : k →+* k') (ω : gluing_data_structure_derivation_height_main ρ) {L : Type} [Field L] [Algebra k L] [Algebra k' L]
    (hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a) (o : Fin (r + 1)) (x : Fin (r + 1) → L) :
    (ω.base_change_along_field_ext f).base_point_condition o x ↔ ω.base_point_condition o x := by
  simp only [gluing_data_structure_derivation_height_main.base_point_condition, gluing_data_structure_derivation_height_main.base_change_along_field_ext, aeval_map_ring_hom_eq f hf]

end valuation_height_bounds_4.derivation_height_main
