import Auxiliary.weight_bounded_filtration
import Proofs.bounded_index_witt

section

noncomputable section
namespace bounded_height_framework.height_bound_implications.bounded_pole_structure
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

structure filtered_ring_structure_witt_verschiebung_filtration (R : Type) [CommRing R] [Algebra K R] (s H : ℕ) where
  F : ℕ → Submodule K R
  mono : Monotone F
  one : (1 : R) ∈ F 0
  mul : ∀ {a b x y}, x ∈ F a → y ∈ F b → x * y ∈ F (a + b)
  fin : ∀ D, Module.Finite K (F D) ∧ Module.finrank K (F D) ≤ H * (D + 1) ^ s
abbrev mv_poly_ring_witt_verschiebung_filtration (R : Type) [CommRing R] (s m : ℕ) := MvPolynomial (Fin s × Fin m) R
def weight_exponent {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : ℕ := if v.1 = i then p ^ (v.2 + 1 : ℕ) else 0
def degree_weight_witt_verschiebung_filtration {s m : ℕ} (v : Fin s × Fin m) : ℕ := (v.2 + 1) * p ^ (v.2 + 1 : ℕ)
def witt_vector_eval_const_coeff {R σ : Type} [CommRing R] [Algebra K R] (x : σ → R)
    (P : MvPolynomial σ (WittVector p K)) : R :=
  eval₂ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) x P
def witt_vector_eval {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) : WittVector p A :=
  eval₂ (valuation_weight_filtration.card_le_pow_self p K A) x P
def one_point_coords {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : WittVector p A :=
  WittVector.mk p fun j => match j with | 0 => x₀ | j + 1 => if h : j < m then y ⟨j, h⟩ else 0
structure local_solution_data_witt_verschiebung_filtration {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H) (g : ℕ) (y : R)
    (ξ : Fin s → R) where
  i₀ : Fin s
  P : MvPolynomial (Option (Fin s)) (WittVector p K)
  u : R
  u' : R
  deg : P.totalDegree < g
  mem : y ∈ Φ.F 1 ∧ (∀ i, ξ i ∈ Φ.F 1) ∧ u ∈ Φ.F 1 ∧ u' ∈ Φ.F 1
  zero : witt_vector_eval_const_coeff p K (fun o : Option (Fin s) => o.elim y ξ) P = 0
  hu : u * witt_vector_eval_const_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none P) = 1
  hu' : u' * witt_vector_eval_const_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i₀) P) = 1
def local_solution_data_witt_verschiebung_filtration.M {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H} {g : ℕ} {y : R}
    {ξ : Fin s → R} (E : local_solution_data_witt_verschiebung_filtration p K Φ g y ξ) : R :=
        -(E.u * witt_vector_eval_const_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P))
structure tree_data_witt_verschiebung_filtration_3 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H) (g : ℕ)
    (B : Type) where
  ξ : B → Fin s → R
  index_map_x : B → Fin s → R
  inv : ∀ β i, ξ β i * index_map_x β i = 1 ∧ ξ β i ∈ Φ.F 1 ∧ index_map_x β i ∈ Φ.F 1
  root : B
  par : B → B
  rk : B → ℕ
  relfinrank_le_poly_degree : ∀ β, rk β ≤ s
  adjoin_single_finite_dim_le_degree : rk root = 0
  pos : B → Fin s
  E : ∀ β, β ≠ root → local_solution_data_witt_verschiebung_filtration p K Φ g (ξ (par β) (pos β)) (ξ β)
  step : ∀ β h, rk (par β) < rk β ∧ (E β h).i₀ = pos β ∧ ∀ i ≠ pos β, ξ (par β) i = ξ β i
  jac : B → R
  root_product_eq_one : jac root = 1
  nonroot_product_relation : ∀ β h, jac β = jac (par β) * (E β h).M
structure tree_data_witt_verschiebung_filtration_3.tree_lift_data {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H} {g : ℕ}
    {B : Type} (𝒯 : tree_data_witt_verschiebung_filtration_3 p K Φ g B) (m : ℕ) (A : Type) [CommRing A] [Algebra K A] where
  f : R →ₐ[K] A
  x : B → Fin s → WittVector p A
  tag_of : ∀ β i, (x β i).coeff 0 = f (𝒯.ξ β i)
  T_r_determine_point : ∀ β ≠ 𝒯.root, ∀ i ≠ 𝒯.pos β, ∀ j ≤ m, (x (𝒯.par β) i).coeff j = (x β i).coeff j
  rel : ∀ β h, ∀ j ≤ m, (witt_vector_eval p K (fun o : Option (Fin s) => o.elim (x (𝒯.par β) (𝒯.pos β)) (x β))
      (𝒯.E β h).P).coeff j = 0
def frobenius_like_endomorphism_witt_verschiebung_filtration_3 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    mv_poly_ring_witt_verschiebung_filtration R s m →ₐ[R] mv_poly_ring_witt_verschiebung_filtration R s m :=
  aeval fun v => ((one_point_coords p (A := mv_poly_ring_witt_verschiebung_filtration R s m) 1 (fun j => X (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
    (if v.1 = i₀ then 1 else one_point_coords p (A := mv_poly_ring_witt_verschiebung_filtration R s m) 1 fun j => X (v.1, j)) :
        WittVector p (mv_poly_ring_witt_verschiebung_filtration R s m))).coeff (v.2 + 1)

end bounded_height_framework.height_bound_implications.bounded_pole_structure
