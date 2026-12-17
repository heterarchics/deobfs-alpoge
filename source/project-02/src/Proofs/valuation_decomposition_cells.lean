module
public import Proofs.homogeneous_derivation_gluing

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.conditional_derivative_property
open MvPolynomial

variable (S : Type) [Fintype S] [DecidableEq S] (r : ℕ)

abbrev cell_type_valuation_decomposition_conditions : Type := Option (S × Fin 4)

def dim : ℕ := Fintype.card (Fin (r + 1) × cell_type_valuation_decomposition_conditions S) - 1

def stab_sup_pi : Fin (r + 1) × cell_type_valuation_decomposition_conditions S ≃ Fin (dim S r + 1) :=
  Fintype.equivFinOfCardEq (Nat.sub_add_cancel Fintype.card_pos).symm

abbrev monic_kernel_generator_structure (ι : Type) : Type :=
  ((Fin (r + 1) × cell_type_valuation_decomposition_conditions S) × (Fin (r + 1) × cell_type_valuation_decomposition_conditions S)) ⊕ (ι × cell_type_valuation_decomposition_conditions S) ⊕ (Fin (r + 1) × S × Fin 3)

variable {S r}

def Y {R : Type} [CommSemiring R] (p : Fin (r + 1) × cell_type_valuation_decomposition_conditions S) : MvPolynomial (Fin (dim S r + 1)) R :=
  X (stab_sup_pi S r p)

def color_count (s : S) (j : Fin 2) : cell_type_valuation_decomposition_conditions S := some (s, ![0, 2] j)

def den (s : S) (j : Fin 2) : cell_type_valuation_decomposition_conditions S := some (s, ![1, 3] j)

variable {k : Type} [Field k] {ι : Type}

def constraint_vector (l : Fin (r + 1)) (s : S) (t : Fin 3) : MvPolynomial (Fin (dim S r + 1)) k :=
  ![Y (l, some (s, 0)) * Y (l, some (s, 1)) - Y (l, none) ^ 2,
    Y (l, some (s, 2)) + Y (l, some (s, 0)) - Y (l, none),
    Y (l, some (s, 2)) * Y (l, some (s, 3)) - Y (l, none) ^ 2] t

def eqns (ρ : ι → MvPolynomial (Fin (r + 1)) k) : monic_kernel_generator_structure S r ι → MvPolynomial (Fin (dim S r + 1)) k
  | .inl (p, q) => Y p * Y q - Y (p.1, q.2) * Y (q.1, p.2)
  | .inr (.inl (i, κ)) => rename (fun m => stab_sup_pi S r (m, κ)) (ρ i)
  | .inr (.inr (l, s, t)) => constraint_vector l s t

variable (S)

def sum_equiv_fin (g : ℕ) : Fin g ⊕ (S × Fin 2) ≃ Fin (g + Fintype.card (S × Fin 2)) :=
  (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _)).trans finSumFinEquiv

variable {S}

def neighborhood_filter_valuation_decomposition_conditions (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (j : Fin (dim S r + 1)) : Finset (Fin (dim S r + 1)) :=
  Finset.univ.filter fun j' =>
    (((stab_sup_pi S r).symm j').1 ∈ Λ ((stab_sup_pi S r).symm j).1 ∧ ((stab_sup_pi S r).symm j').2 = ((stab_sup_pi S r).symm j).2) ∨
      (((stab_sup_pi S r).symm j).2 ≠ none ∧ ((stab_sup_pi S r).symm j').1 = ((stab_sup_pi S r).symm j).1)

def linear_coefficient (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (b : Fin (r + 1)) (κ : cell_type_valuation_decomposition_conditions S)
    (q : Fin (r + 1) × cell_type_valuation_decomposition_conditions S) : MvPolynomial (Fin (dim S r + 1)) k :=
  if q.2 = κ then Y (b, κ) * rename (fun m => stab_sup_pi S r (m, κ)) (c q.1) else 0

def special_coefficient (M : ℕ) (s : S) (j : Fin 2) (b : Fin (r + 1)) (κ : cell_type_valuation_decomposition_conditions S) (q : Fin (r + 1) × cell_type_valuation_decomposition_conditions S) :
    MvPolynomial (Fin (dim S r + 1)) k :=
  if q = (b, none) then -Y (b, κ) ^ (M + 1)
  else if q = (b, color_count s j) then
    (if κ = none then Y (b, none) ^ M * Y (b, den s j) else Y (b, κ) ^ (M + 1))
  else 0

variable {ρ : ι → MvPolynomial (Fin (r + 1)) k}

def coeff (ω : gluing_data_structure_derivation_height_main ρ) (a : Fin (ω.g + Fintype.card (S × Fin 2))) (j j' : Fin (dim S r + 1)) :
    MvPolynomial (Fin (dim S r + 1)) k :=
  match (sum_equiv_fin S ω.g).symm a with
  | .inl a => linear_coefficient (ω.c a ((stab_sup_pi S r).symm j).1) ((stab_sup_pi S r).symm j).1 ((stab_sup_pi S r).symm j).2 ((stab_sup_pi S r).symm j')
  | .inr (s, t) => special_coefficient ω.M s t ((stab_sup_pi S r).symm j).1 ((stab_sup_pi S r).symm j).2 ((stab_sup_pi S r).symm j')

def evaluate_tag {F : Type} [Field F] (c : S → F) : cell_type_valuation_decomposition_conditions S → F
  | none => 1
  | some (s, t) => ![c s, (c s)⁻¹, 1 - c s, (1 - c s)⁻¹] t

def evaluate_point {F : Type} [Field F] (z : Fin (r + 1) → F) (c : S → F) : Fin (dim S r + 1) → F :=
  fun j => z ((stab_sup_pi S r).symm j).1 * evaluate_tag c ((stab_sup_pi S r).symm j).2

end valuation_height_bounds_3.derivation_height_main.conditional_derivative_property
