module
public import Proofs.matrix_reduction_bundle

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.One

def algebraic_specialization_preservation (g : ℕ) {ι K S : Type} [CommRing K] [CommRing S] (y : ι → K) (w : ι → S) : Prop :=
  ∀ h : MvPolynomial ι ℤ, bounded_height_number_field_conditions g h → aeval y h = 0 → aeval w h = 0

abbrev extended_index_type_height_bound_main_4 (ι : Type) (s s' r' : ℕ) : Type := ι ⊕ ι × Fin s ⊕ ι × Fin s' ⊕ ι × Fin r'

def build_triple {ι S : Type} {s s' r' : ℕ} (z : matrix_data_bundle ι s s' r' S) : extended_index_type_height_bound_main_4 ι s s' r' → S
  | .inl l => z.x l
  | .inr (.inl (l, a)) => z.V l a
  | .inr (.inr (.inl (l, a))) => z.A l a
  | .inr (.inr (.inr (l, a))) => z.ν l a

def mv_polynomial_generators (ι : Type) (s s' r' : ℕ) : matrix_data_bundle ι s s' r' (MvPolynomial (extended_index_type_height_bound_main_4 ι s s' r') ℤ) :=
  ⟨fun l => X (.inl l), fun l a => X (.inr (.inl (l, a))), fun l a => X (.inr (.inr (.inl (l, a)))),
    fun l a => X (.inr (.inr (.inr (l, a))))⟩

def degree_bound_formula_height_bound_main_4 (N s' W : ℕ) : ℕ := 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1)

def aux_bound_nwdl (N W D l' : ℕ) : ℕ := (N + 2) * (W + N + 2) * (D + l' + 2)

def aux_bound_ng (N g : ℕ) : ℕ := (N + 1) * (2 * g + N + 2)

def combined_degree_bound_height_bound_main_4 (N g W D l' : ℕ) : ℕ := 4 * (aux_bound_nwdl N W D l' + aux_bound_ng N g + N * N + 4)

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
