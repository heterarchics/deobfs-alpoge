module
public import Proofs.coeff_sum_trace

@[expose] public section

noncomputable section

open Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

structure hilbert_iancu_data (κ : Type) (R : Type) [CommRing R] where
  G : R[X][Y]
  π : R[X]
  b : R
  ρ : R
  ring_component : R
  D : R[X]
  num : κ → R[X][Y]
  wt : κ → ℕ

structure hilbert_iancu_auxiliary_data (κ : Type) (N : ℕ) (R : Type) [CommRing R] where
  χ : κ → R[X][Y]
  τ : (κ → Fin N) → R[X]

variable {κ : Type} {N : ℕ} {R S : Type} [CommRing R] [CommRing S]

namespace hilbert_iancu_data

variable (L : hilbert_iancu_data κ R)

def pair_data_map (f : R →+* S) : hilbert_iancu_data κ S where
  G := L.G.map (mapRingHom f)
  π := L.π.map f
  b := f L.b
  ρ := f L.ρ
  ring_component := f L.ring_component
  D := L.D.map f
  num c := (L.num c).map (mapRingHom f)
  wt := L.wt

def shifted_branch_polynomial : R[X] := C L.ring_component * (L.π - C L.b)

def mv_polynomial_var_image {K : Type} [Field K] [Algebra R K] (x : K) : K := aeval x L.shifted_branch_polynomial

def gen_element_of_index_schanuel_main_existence {K : Type} [Field K] [Algebra R K] (x y : K) (c : κ) : K :=
  aevalAeval x y (L.num c) / aeval (L.mv_polynomial_var_image x) L.D ^ L.wt c

structure good_pair_condition_lattice_auxiliary_polynomial (n m : ℕ) : Prop where
  coeff_one_degree_le : coeff_one_and_degree_le n L.G
  coeff_one_degree_le_2 : coeff_one_and_degree_le m L.π
  unit : L.ρ * L.ring_component = 1

end hilbert_iancu_data

namespace hilbert_iancu_auxiliary_data

variable (t : hilbert_iancu_auxiliary_data κ N R)

def pair_data_map (f : R →+* S) : hilbert_iancu_auxiliary_data κ N S where
  χ c := (t.χ c).map (mapRingHom f)
  τ γ := (t.τ γ).map f

def bad_prime_set : Set R := (⋃ c, bivariate_coeff_range (t.χ c)) ∪ ⋃ γ, coeff_range (t.τ γ)

structure triple_lattice_condition [Fintype κ] (L : hilbert_iancu_data κ R) (n m : ℕ) : Prop where
  monic : ∀ c, coeff_one_and_degree_le (n * m) (t.χ c)
  eqn : ∀ c, L.G ∣ ∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.shifted_branch_polynomial) * L.num c ^ j *
    C (L.D.comp L.shifted_branch_polynomial) ^ (L.wt c * (n * m - j))
  trace : ∀ γ, t.τ γ * L.D ^ (∑ c, L.wt c * γ c) =
    (iterated_coeff_sum n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)

structure adjoin_simple_condition [Fintype κ] {k K : Type} [Field k] [Field K] [Algebra k K] (t : hilbert_iancu_auxiliary_data κ N k) (T : K)
    (u : κ → K) : Prop where
  eqn : ∀ c, aevalAeval T (u c) (t.χ c) = 0
  trace : ∀ γ : κ → Fin N, Algebra.trace k⟮T⟯ K (∏ c, u c ^ (γ c : ℕ)) = aeval (AdjoinSimple.gen k T) (t.τ γ)

end hilbert_iancu_auxiliary_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
