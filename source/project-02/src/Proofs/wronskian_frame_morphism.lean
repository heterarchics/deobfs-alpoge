import Proofs.definable_field_height_frame

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.schneider_transcendence_height

open reduced_basis_valuation lattice_reduction_core
open scoped Classical

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def bracket_expression (D : Derivation k F F) {r : ℕ} (e : Fin r → F) : F := (Matrix.of fun i l : Fin r => D^[i] (e l)).det

def wt (n r : ℕ) : ℕ := n * r + r.choose 2

variable (X : Frame k F)

def divisibility_at_point (n : ℤ) (y : valuation_subring_data_reduced_basis_valuation k F) (q : F) : Prop := y.upper_tail_sup (1 - n * X.K y) q

def total_count (n : ℕ) : Set (valuation_subring_data_reduced_basis_valuation k F) :=
  {y | ∃ (r : ℕ) (e : Fin r → F), is_basis_of k e (X.R n 0) ∧ divisibility_at_point X (wt n r) y (bracket_expression X.D e)}

def adjoin_element_of_sequence (T : Finset (valuation_subring_data_reduced_basis_valuation k F)) : divisor_data k F := ∑ y ∈ T, Finsupp.single y 1

def pullback_uniqueness (S : Set (valuation_subring_data_reduced_basis_valuation k F)) : Set F := {q | q ≠ 0 ∧ ∃ T : Finset (valuation_subring_data_reduced_basis_valuation k F), ↑T ⊆ S ∧ X.R 3 (-adjoin_element_of_sequence T) = k ∙ q}

def row_update_pair (S : Set (valuation_subring_data_reduced_basis_valuation k F)) : Set k := {c | ∃ q ∈ pullback_uniqueness X S, ∃ q' ∈ pullback_uniqueness X S, ∃ y ∈ S, ∃ y' ∈ S,
  ¬divisibility_at_point X 3 y q' ∧ ¬divisibility_at_point X 3 y' q ∧ c = y.val (q / q') * y'.val (q' / q)}

variable {k' F' : Type} [Field k'] [Field F'] [Algebra k' F']

structure canonical_submodule_pair (X' : Frame k' F') (i : k →+* k') (j : F →+* F') (π : valuation_subring_data_reduced_basis_valuation k F → valuation_subring_data_reduced_basis_valuation k' F') (u : F') : Prop where
  ne : u ≠ 0
  inj : Function.Injective π
  comm : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a)
  shift_deriv : ∀ f, X'.D (j f) = u * j (X.D f)
  on : ∀ P, X'.K (π P) + (π P).to_fin_conversion u = X.K P ∧ ∀ f, (π P).to_fin_conversion (j f) = P.to_fin_conversion f
  off : ∀ P', P' ∉ Set.range π → X'.K P' + P'.to_fin_conversion u = 0 ∧ ∀ f, P'.to_fin_conversion (j f) = 0
  val : ∀ P f, P.upper_tail_sup 0 f → (π P).val (j f) = i (P.val f)
  triple_from_pair : ∀ (n : ℤ) E, X'.R n (Finsupp.mapDomain π E) = .span k' ((fun q => u ^ n * j q) '' X.R n E)
  indep : ∀ (r : ℕ) (v : Fin r → F), LinearIndependent k v → LinearIndependent k' (j ∘ v)

end

def frame_invariant_predicate (p : ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (_ : Frame k F) (_ : Frame k' F') (_ : k →+* k'), (valuation_subring_data_reduced_basis_valuation k F → valuation_subring_data_reduced_basis_valuation k' F') → Prop) : Prop :=
  ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] [Field k'] [Field F'] [Algebra k' F']
    [alg_closed_char_zero_with_transcendental_ext k' F'] (X : Frame k F) (X' : Frame k' F') (i : k →+* k') (j : F →+* F') (π : valuation_subring_data_reduced_basis_valuation k F → valuation_subring_data_reduced_basis_valuation k' F')
    (u : F'), canonical_submodule_pair X X' i j π u → p k F k' F' X X' i π

def galois_correspondence_structure (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] : Prop :=
  ∃ (F₀ : Type) (_ : Field F₀) (_ : Algebra k₀ F₀) (_ : alg_closed_char_zero_with_transcendental_ext k₀ F₀) (j : F₀ →+* F), compatible_field_extension (algebraMap k₀ k) j

end bounded_height_framework.definable_field_height_frame.schneider_transcendence_height
