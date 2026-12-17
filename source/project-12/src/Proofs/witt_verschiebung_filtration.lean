module
public import Auxiliary.weight_bounded_filtration
public import Proofs.bounded_index_witt

@[expose] public section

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
def two_function_contradiction {s m : ℕ} (v : Fin s × Fin m) : ℕ := (v.2 + 1) * p ^ (v.2 + 1 : ℕ)
def eval_constant_coeff {R σ : Type} [CommRing R] [Algebra K R] (x : σ → R) (P : MvPolynomial σ (WittVector p K)) : R :=
  eval₂ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) x P
def eval_witt_poly {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A) (P : MvPolynomial σ (WittVector p K)) : WittVector p A :=
  eval₂ (valuation_weight_filtration.subfield_x p K A) x P
def one_point_coords {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : WittVector p A :=
  WittVector.mk p fun j => match j with | 0 => x₀ | j + 1 => if h : j < m then y ⟨j, h⟩ else 0
structure implicit_function_data_witt_verschiebung_filtration {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H) (g : ℕ) (y : R) (ξ : Fin s → R) where
  i₀ : Fin s
  P : MvPolynomial (Option (Fin s)) (WittVector p K)
  u : R
  u' : R
  deg : P.totalDegree < g
  mem : y ∈ Φ.F 1 ∧ (∀ i, ξ i ∈ Φ.F 1) ∧ u ∈ Φ.F 1 ∧ u' ∈ Φ.F 1
  zero : eval_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) P = 0
  hu : u * eval_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none P) = 1
  hu' : u' * eval_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i₀) P) = 1
def implicit_function_data_witt_verschiebung_filtration.M {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) : R := -(E.u * eval_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P))
def implicit_function_data_witt_verschiebung_filtration.M' {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) : R := -(E.u' * eval_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))
structure tree_data_witt_verschiebung_filtration_2 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H) (g : ℕ) (B : Type) where
  ξ : B → Fin s → R
  index_map_x : B → Fin s → R
  inv : ∀ β i, ξ β i * index_map_x β i = 1 ∧ ξ β i ∈ Φ.F 1 ∧ index_map_x β i ∈ Φ.F 1
  root : B
  par : B → B
  rk : B → ℕ
  relfinrank_le_poly_degree : ∀ β, rk β ≤ s
  adjoin_single_finite_dim_le_degree : rk root = 0
  pos : B → Fin s
  E : ∀ β, β ≠ root → implicit_function_data_witt_verschiebung_filtration p K Φ g (ξ (par β) (pos β)) (ξ β)
  step : ∀ β h, rk (par β) < rk β ∧ (E β h).i₀ = pos β ∧ ∀ i ≠ pos β, ξ (par β) i = ξ β i
  jac : B → R
  root_product_eq_one : jac root = 1
  nonroot_product_relation : ∀ β h, jac β = jac (par β) * (E β h).M
structure tree_data_witt_verschiebung_filtration_2.main_hypothesis_structure_valuation_geometric_conditions_2 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H} {g : ℕ} {B : Type} (𝒯 : tree_data_witt_verschiebung_filtration_2 p K Φ g B) (m : ℕ) (A : Type) [CommRing A] [Algebra K A] where
  f : R →ₐ[K] A
  x : B → Fin s → WittVector p A
  tag_of : ∀ β i, (x β i).coeff 0 = f (𝒯.ξ β i)
  T_r_determine_point : ∀ β ≠ 𝒯.root, ∀ i ≠ 𝒯.pos β, ∀ j ≤ m, (x (𝒯.par β) i).coeff j = (x β i).coeff j
  rel : ∀ β h, ∀ j ≤ m, (eval_witt_poly p K (fun o : Option (Fin s) => o.elim (x (𝒯.par β) (𝒯.pos β)) (x β)) (𝒯.E β h).P).coeff j = 0
def frobenius_like_endomorphism_witt_verschiebung_filtration_2 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) : mv_poly_ring_witt_verschiebung_filtration R s m →ₐ[R] mv_poly_ring_witt_verschiebung_filtration R s m :=
  aeval fun v => ((one_point_coords p (A := mv_poly_ring_witt_verschiebung_filtration R s m) 1 (fun j => X (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
    (if v.1 = i₀ then 1 else one_point_coords p (A := mv_poly_ring_witt_verschiebung_filtration R s m) 1 fun j => X (v.1, j)) : WittVector p (mv_poly_ring_witt_verschiebung_filtration R s m))).coeff (v.2 + 1)

def witt_vector_weighted_frobenius : Prop := ∀ (s g H l c' : ℕ) (B R : Type) [Fintype B] [CommRing R] [Algebra K R]
  (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H) (𝒯 : tree_data_witt_verschiebung_filtration_2 p K Φ g B), 0 < s → 0 < g → 0 < H → 2 * 2 ^ l ≤ p →
  100 * Fintype.card B * H * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
  let m := 2 ^ l; let c := 4 * c'
  ∃ (Q : computable_with_exp_bound K fun _ : Fin s => m + 1) (q : B → mv_poly_ring_witt_verschiebung_filtration R s m), Q ≠ 0 ∧ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (s * (l + c + 1) : ℕ) ∧
    (∀ β, (∀ b, (q β).coeff b ∈ Φ.F (27 * g * s ^ 2 * c * p ^ m)) ∧ mv_polynomial_weight_bounded (two_function_contradiction p) ((m * s * (l + c) + c) * p ^ m) (q β) ∧
      ∀ e i₀, mv_polynomial_weight_bounded (weight_exponent p i₀) ((l + c + ∑ i, (e i).natAbs) * p ^ m) (frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e i₀ (q β))) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (z : 𝒯.main_hypothesis_structure_valuation_geometric_conditions_2 p K m A) (β : B),
      entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev K _ (z.x 𝒯.root) Q = z.f (𝒯.jac β * ∏ i, 𝒯.ξ β i) ^ (l * p ^ m) *
        eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff (v.2 + 1) * z.f (𝒯.index_map_x β v.1) ^ p ^ (v.2 + 1 : ℕ)) (q β)


end bounded_height_framework.height_bound_implications.bounded_pole_structure
