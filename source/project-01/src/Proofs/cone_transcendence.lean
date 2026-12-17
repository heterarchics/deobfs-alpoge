module

public import Proofs.jacobian_hilbert_irreducibility

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.transcendence_cone_existence

open MvPolynomial bounded_height_framework_2.V.primcodable_structure Fintype

variable {ι α β γ : Type} [Fintype α] [Fintype β]

def cone_target_map {K L : Type} [Field K] [Field L] [Algebra K L] (T : L) (w : ι → K) : Option ι → L :=
  fun o => o.elim T fun i => algebraMap K L (w i)

def triple_from_pair {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) {S : Type} [CommRing S]
    (x : Option ι → S) : Fin m → S :=
  fun j => ∑ q, (ℓ j q : S) * weighted_product_term ρ θ u x q

structure Cone {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ : ℕ) (w : ι → K) (θ : α → ι)
    (u : β → ι) (T : L) (n : ℕ) where
  wt : ℕ
  F : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  ℓ : Fin (n + 2) → β × α × α → ℤ
  lead : ℕ
  y : L
  Y : MvPolynomial (Option ι) ℤ
  den : MvPolynomial ι ℤ
  size : n + wt + lead ≤ s ∧ bounded_univariate_poly_of_mv s F ∧ (∀ j q, (ℓ j q).natAbs ≤ s) ∧ bounded_height_number_field_conditions s Y ∧ bounded_height_number_field_conditions s den
  ne_zero : 0 < wt ∧ 0 < lead ∧ aeval w den ≠ 0
  monic : F.Monic
  homogeneous : ∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)
  indep : AlgebraicIndependent ℚ (triple_from_pair ℓ ρ θ u (cone_target_map T w))
  minimal : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
    P.eval₂ (aeval (triple_from_pair ℓ ρ θ u (cone_target_map T w))).toRingHom y = 0 ↔ F ∣ P
  integral : ∀ q, ∃ W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ), W.Monic ∧ bounded_univariate_poly_of_mv s W ∧
    W.eval₂ (aeval (triple_from_pair ℓ ρ θ u (cone_target_map T w))).toRingHom ((lead : L) * weighted_product_term ρ θ u (cone_target_map T w) q) = 0
  integral_operator : (algebraMap K L (aeval w den)) * y = aeval (cone_target_map T w) Y ∧
    ∀ o, cone_target_map T w o ∈ IntermediateField.adjoin (gen (triple_from_pair ℓ ρ θ u (cone_target_map T w))) {y}

structure cone_data_transcendence_cone_existence {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ : ℕ) (w : ι → K) (θ : α → ι)
    (u : β → ι) (v : γ → ι) (T : L) (n : ℕ) where
  wt : ℕ
  F : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  Δ : MvPolynomial (Fin (n + 2)) ℤ
  num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  ℓ : Fin (n + 2) → β × α × α → ℤ
  lead : ℕ
  N : ℕ
  coeff_invert_map : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  eqn : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  base : Fin (n + 2) → Fin N
  product : β × α × α → Fin N
  rel : ℕ → MvPolynomial (Fin N) ℤ
  off : MvPolynomial ι ℤ
  y : L
  size : n + wt + lead ≤ s ∧ bounded_univariate_poly_of_mv s F ∧ bounded_height_number_field_conditions s Δ ∧ (∀ o, bounded_univariate_poly_of_mv s (num o)) ∧
    (∀ j q, (ℓ j q).natAbs ≤ s) ∧ bounded_height_number_field_conditions s off ∧ N ≤ s ∧ (∀ k, bounded_univariate_poly_of_mv s (coeff_invert_map k) ∧ bounded_univariate_poly_of_mv s (eqn k)) ∧
    (∀ i, bounded_height_number_field_conditions s (rel i)) ∧ ∀ i, s ≤ i → rel i = 0
  ne_zero : 0 < wt ∧ 0 < lead ∧ Δ ≠ 0 ∧ aeval w off ≠ 0
  monic : F.Monic ∧ ∀ k, (eqn k).Monic
  homogeneous : Δ.IsHomogeneous Δ.totalDegree ∧
    (∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)) ∧
    ∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * wt = Δ.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d
  separable : Polynomial.C Δ ∈ Ideal.span {F, F.derivative}
  indep : AlgebraicIndependent ℚ (triple_from_pair ℓ ρ θ u (cone_target_map T w))
  minimal : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
    P.eval₂ (aeval (triple_from_pair ℓ ρ θ u (cone_target_map T w))).toRingHom y = 0 ↔ F ∣ P
  count_coloring_fibers : ∀ o, (num o).eval₂ (aeval (triple_from_pair ℓ ρ θ u (cone_target_map T w))).toRingHom y =
    aeval (triple_from_pair ℓ ρ θ u (cone_target_map T w)) Δ * cone_target_map T w o
  unit : ∃ (i : β) (j : γ) (a : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (k : ℕ),
    a.eval₂ (aeval (triple_from_pair ℓ ρ θ u (cone_target_map T w))).toRingHom y *
      (cone_target_map T w none * cone_target_map T w (some (u i)) * cone_target_map T w (some (v j))) =
        aeval (triple_from_pair ℓ ρ θ u (cone_target_map T w)) Δ ^ k
  poly_eval_vanish : (∀ j, (coeff_invert_map (base j)).eval₂ (aeval (triple_from_pair ℓ ρ θ u (cone_target_map T w))).toRingHom y =
      aeval (triple_from_pair ℓ ρ θ u (cone_target_map T w)) Δ * triple_from_pair ℓ ρ θ u (cone_target_map T w) j) ∧
    ∀ q, (coeff_invert_map (product q)).eval₂ (aeval (triple_from_pair ℓ ρ θ u (cone_target_map T w))).toRingHom y =
      aeval (triple_from_pair ℓ ρ θ u (cone_target_map T w)) Δ * ((lead : L) * weighted_product_term ρ θ u (cone_target_map T w) q)
  eval_in_ideal_2 : ∀ k, (eqn k).eval₂ (aeval (triple_from_pair ℓ ρ θ u (cone_target_map T w))).toRingHom
    ((coeff_invert_map k).eval₂ (aeval (triple_from_pair ℓ ρ θ u (cone_target_map T w))).toRingHom y / aeval (triple_from_pair ℓ ρ θ u (cone_target_map T w)) Δ) = 0
  relations : RingHom.ker (aeval (R := ℚ) fun k => (coeff_invert_map k).eval₂ (aeval (triple_from_pair ℓ ρ θ u (cone_target_map T w))).toRingHom y /
      aeval (triple_from_pair ℓ ρ θ u (cone_target_map T w)) Δ) =
    Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i))
  closed : IsIntegrallyClosed (bounded_integral_presentation.adjoin_range_bounded_integral_presentation fun k => (coeff_invert_map k).eval₂ (aeval (triple_from_pair ℓ ρ θ u (cone_target_map T w))).toRingHom y /
      aeval (triple_from_pair ℓ ρ θ u (cone_target_map T w)) Δ)
  mvpoly_eq_sum_monomials_from_support : ∀ (L' : Type) [Field L'] (x : ι → L'), zero_preserving_map w x → aeval x off ≠ 0 →
    ∃ (t : Fin (n + 2) → L') (y : L'), aeval t Δ ≠ 0 ∧ F.eval₂ (aeval t).toRingHom y = 0 ∧
      ∀ o, (num o).eval₂ (aeval t).toRingHom y = aeval t Δ * o.elim 1 x

section
variable {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {s ρ n : ℕ} {w : ι → K} {θ : α → ι}
  {u : β → ι} {v : γ → ι} {T : L}

def cone_data_transcendence_cone_existence.pullback_section_to_ring (M : cone_data_transcendence_cone_existence s ρ w θ u v T n) : Fin M.N → L :=
  fun k => (M.coeff_invert_map k).eval₂ (aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w))).toRingHom M.y /
    aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w)) M.Δ

structure auxiliary_data_structure_matrix_quadratic_forms (s' : ℕ) (M : cone_data_transcendence_cone_existence s ρ w θ u v T n) where
  res : MvPolynomial (Fin (n + 1)) ℤ
  rel : ℕ → MvPolynomial (Fin M.N) ℤ
  size : bounded_height_number_field_conditions s' res
  ne_zero : res ≠ 0
  cone_finite_set_vanishing : ∀ i, aeval M.pullback_section_to_ring (rel i) = 0
  smooth : ∀ (k : Type) [Field k] (z : Fin M.N → k), (∀ i, aeval z (rel i) = 0) → aeval (z ∘ M.base) M.Δ = 0 →
    aeval (z ∘ M.base ∘ Fin.succ) res ≠ 0 → jacobian_det_condition (n + 2) rel z (· ≠ 0)
end

def approximation_cone_lift : Prop := ∀ G, good_basis_data G → bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.combined_conclusion_height_bound_roth_theorem G → ∀ (E : alg_indep_data_algebraic_independence_bounding) (s ρ : ℕ) (ι α β : Type) [Fintype ι]
  [Fintype α] [Fintype β] [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι) (T : E.τ → α), E.smooth_nonvanishing_theta_structure s w →
  card α + card β + ρ ≤ s → w ∘ θ ∘ T = E.y → (∃ a, w (θ a) = 1) → w ∘ u ≠ 0 →
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra E.K L) (X : L) (n : ℕ), Transcendental E.K X ∧
      Nonempty (Cone (G^[99 ^ 2] s) ρ w θ u X n)

def cone_transcendental_construction : Prop := ∀ G, good_basis_data G → bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.combined_conclusion_height_bound_roth_theorem G → ∀ (E : alg_indep_data_algebraic_independence_bounding) (s ρ n : ℕ) (ι α β γ L : Type)
  [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (X : L), E.smooth_nonvanishing_theta_structure s w → card α + card β + ρ ≤ s → w ∘ u ≠ 0 → w ∘ v ≠ 0 →
    Transcendental E.K X →
    Cone s ρ w θ u X n → Nonempty (cone_data_transcendence_cone_existence (G^[99 ^ 2] s) ρ w θ u v X n)

def coefficient_bound_shift : Prop := ∀ G, good_basis_data G → ∀ (s ρ n : ℕ) (ι α β γ K L : Type) [Fintype α] [Fintype β] [Field K]
  [Field L] [CharZero L] [Algebra K L] (w : ι → K) (θ : α → ι) (u : β → ι) (v : γ → ι) (X : L),
    cone_data_transcendence_cone_existence s ρ w θ u v X n → ∃ M : cone_data_transcendence_cone_existence (G^[99 ^ 2] s) ρ w θ u v X n,
      M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0

def hermitian_matrix_identities : Prop := prime_ideal_derivations → ∀ G, good_basis_data G → bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.combined_conclusion_height_bound_roth_theorem G → ∀ (s ρ n : ℕ) (ι α β γ K L : Type)
  [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L] (w : ι → K) (θ : α → ι) (u : β → ι)
  (v : γ → ι) (X : L) (M : cone_data_transcendence_cone_existence s ρ w θ u v X n), M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0 →
    Nonempty (auxiliary_data_structure_matrix_quadratic_forms (G^[99 ^ 2] s) M)

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.transcendence_cone_existence
