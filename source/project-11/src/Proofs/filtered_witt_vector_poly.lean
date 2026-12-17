import Auxiliary.weight_bounded_filtration
import Proofs.bounded_index_witt

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_closure

open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

structure filtered_ring (R : Type) [CommRing R] [Algebra K R] (s H : ℕ) where
  space : ℕ → Submodule K R
  mono : Monotone space
  one_mem : (1 : R) ∈ space 0
  mul_mem : ∀ {a b x y}, x ∈ space a → y ∈ space b → x * y ∈ space (a + b)
  finite : ∀ D, Module.Finite K (space D) ∧ Module.finrank K (space D) ≤ H * (D + 1) ^ s

abbrev mv_polynomial_indexed (R : Type) [CommRing R] (s m : ℕ) := MvPolynomial (Fin s × Fin m) R

def modified_weight {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : ℕ :=
  if v.1 = i then p ^ (v.2 + 1 : ℕ) else 0

def secondary_exponent {s m : ℕ} (v : Fin s × Fin m) : ℕ := (v.2 + 1) * p ^ (v.2 + 1 : ℕ)

def eval_witt_constant_coeff {R σ : Type} [CommRing R] [Algebra K R] (x : σ → R)
    (P : MvPolynomial σ (WittVector p K)) : R :=
  eval₂ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) x P

def eval_witt_vector_poly {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) : WittVector p A :=
  eval₂ (valuation_weight_filtration.card_le_pow_self p K A) x P

def witt_vector_from_head_and_tail {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : WittVector p A :=
  WittVector.mk p fun j => match j with
    | 0 => x₀
    | j + 1 => if h : j < m then y ⟨j, h⟩ else 0

structure implicit_function_data_number_field_height_closure {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtered_ring K R s H)
    (g : ℕ) (y : R) (ξ : Fin s → R) where
  i₀ : Fin s
  P : MvPolynomial (Option (Fin s)) (WittVector p K)
  u : R
  u' : R
  total_degree_lt : P.totalDegree < g
  mem : y ∈ Φ.space 1 ∧ (∀ i, ξ i ∈ Φ.space 1) ∧ u ∈ Φ.space 1 ∧ u' ∈ Φ.space 1
  specialization_transfer_root : eval_witt_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) P = 0
  eval_witt_eq_one : u * eval_witt_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none P) = 1
  val_2 :
    u' * eval_witt_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i₀) P) = 1

def implicit_function_data_number_field_height_closure.implicit_function_jacobian_i0 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    {Φ : filtered_ring K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : implicit_function_data_number_field_height_closure p K Φ g y ξ) : R :=
  -(E.u * eval_witt_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P))

def implicit_function_data_number_field_height_closure.implicit_function_jacobian_none {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    {Φ : filtered_ring K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : implicit_function_data_number_field_height_closure p K Φ g y ξ) : R :=
  -(E.u' * eval_witt_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))

structure jacobi_tree {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtered_ring K R s H)
    (g : ℕ) (B : Type) where
  ξ : B → Fin s → R
  index_map_x : B → Fin s → R
  inv : ∀ β i, ξ β i * index_map_x β i = 1 ∧ ξ β i ∈ Φ.space 1 ∧ index_map_x β i ∈ Φ.space 1
  root : B
  parent : B → B
  depth : B → ℕ
  depth_le : ∀ β, depth β ≤ s
  h_root_depth : depth root = 0
  pos : B → Fin s
  exchange : ∀ β, β ≠ root → implicit_function_data_number_field_height_closure p K Φ g (ξ (parent β) (pos β)) (ξ β)
  step : ∀ β h, depth (parent β) < depth β ∧ (exchange β h).i₀ = pos β ∧
    ∀ i ≠ pos β, ξ (parent β) i = ξ β i
  jac : B → R
  root_product_eq_one : jac root = 1
  nonroot_product_relation : ∀ β h, jac β = jac (parent β) * (exchange β h).implicit_function_jacobian_i0

structure jacobi_tree.jacobi_tree_truncation {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    {Φ : filtered_ring K R s H} {g : ℕ} {B : Type} (𝒯 : jacobi_tree p K Φ g B) (m : ℕ) (A : Type)
    [CommRing A] [Algebra K A] where
  f : R →ₐ[K] A
  x : B → Fin s → WittVector p A
  coeff_zero : ∀ β i, (x β i).coeff 0 = f (𝒯.ξ β i)
  coeff_eq : ∀ β ≠ 𝒯.root, ∀ i ≠ 𝒯.pos β, ∀ j ≤ m, (x (𝒯.parent β) i).coeff j = (x β i).coeff j
  eval_witt_bound : ∀ β h, ∀ j ≤ m, (eval_witt_vector_poly p K
    (fun o : Option (Fin s) => o.elim (x (𝒯.parent β) (𝒯.pos β)) (x β))
      (𝒯.exchange β h).P).coeff j = 0

def frobenius_lift_algebra_endomorphism (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    mv_polynomial_indexed R s m →ₐ[R] mv_polynomial_indexed R s m :=
  aeval fun v => ((witt_vector_from_head_and_tail p (A := mv_polynomial_indexed R s m) 1 (fun j => X (i₀, j)) ^
      (e v.1 % (p : ℤ) ^ m).toNat *
    (if v.1 = i₀ then 1 else witt_vector_from_head_and_tail p (A := mv_polynomial_indexed R s m) 1 fun j => X (v.1, j)) :
      WittVector p (mv_polynomial_indexed R s m))).coeff (v.2 + 1)

def main_existence_statement_number_field_height_closure_2 : Prop :=
  ∀ (s g H l c' : ℕ) (B R : Type) [Fintype B] [CommRing R] [Algebra K R]
    (Φ : filtered_ring K R s H) (𝒯 : jacobi_tree p K Φ g B), 0 < s → 0 < g → 0 < H →
    2 * 2 ^ l ≤ p → 100 * Fintype.card B * H * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
    let m := 2 ^ l; let c := 4 * c'
    ∃ (Q : computable_with_exp_bound K fun _ : Fin s => m + 1) (q : B → mv_polynomial_indexed R s m), Q ≠ 0 ∧
      Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (s * (l + c + 1) : ℕ) ∧
      (∀ β, (∀ b, (q β).coeff b ∈ Φ.space (27 * g * s ^ 2 * c * p ^ m)) ∧
        mv_polynomial_weight_bounded (secondary_exponent p) ((m * s * (l + c) + c) * p ^ m) (q β) ∧
        ∀ e i₀, mv_polynomial_weight_bounded (modified_weight p i₀) ((l + c + ∑ i, (e i).natAbs) * p ^ m)
          (frobenius_lift_algebra_endomorphism p R m e i₀ (q β))) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (z : 𝒯.jacobi_tree_truncation p K m A) (β : B),
        entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev K _ (z.x 𝒯.root) Q =
          z.f (𝒯.jac β * ∏ i, 𝒯.ξ β i) ^ (l * p ^ m) *
            eval₂ z.f.toRingHom
              (fun v => (z.x β v.1).coeff (v.2 + 1) * z.f (𝒯.index_map_x β v.1) ^ p ^ (v.2 + 1 : ℕ)) (q β)

end multivariate_polynomial_homogeneous.number_field_height_closure
