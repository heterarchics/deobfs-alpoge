module
public import Proofs.weierstrass_isogeny_lattice

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real
open scoped MatrixGroups NNReal

noncomputable def period_pair_from_tau (τ : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h2 := congrArg Complex.im h
    have h1 := congrArg Complex.re h
    simp only [Complex.real_smul, mul_one, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      coe_re, Complex.ofReal_im, coe_im, zero_mul, sub_zero, Complex.zero_re, Complex.add_im,
      Complex.mul_im, add_zero, zero_add, Complex.zero_im, mul_eq_zero] at h1 h2
    have ht : t = 0 := by
      rcases h2 with h2 | h2
      · exact h2
      · exact absurd h2 τ.im_pos.ne'
    subst ht
    simpa using h1

noncomputable def lattice_point_from_zmod_pair (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (((v 0).val : ℂ) - ((v 1).val : ℂ) * τ) / p

noncomputable def eisenstein_g2_scaled (τ : ℍ) : ℂ := 12 * (period_pair_from_tau τ).g₂

noncomputable def eisenstein_g3_scaled (τ : ℍ) : ℂ := 216 * (period_pair_from_tau τ).g₃

noncomputable def discriminant_j_invariant (τ : ℍ) : ℂ := (eisenstein_g2_scaled τ ^ 3 - eisenstein_g3_scaled τ ^ 2) / 1728

noncomputable def j_invariant_ratio (τ : ℍ) : ℂ := eisenstein_g2_scaled τ ^ 3 / discriminant_j_invariant τ

noncomputable def weierstrass_p_at_lattice_point (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (period_pair_from_tau τ).weierstrassP (lattice_point_from_zmod_pair p v τ)

noncomputable def scaled_weierstrass_triple (k : Fin 3) (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  match k with
  | 0 => eisenstein_g2_scaled τ * eisenstein_g3_scaled τ * weierstrass_p_at_lattice_point p v τ / discriminant_j_invariant τ
  | 1 => eisenstein_g2_scaled τ ^ 2 * weierstrass_p_at_lattice_point p v τ ^ 2 / discriminant_j_invariant τ
  | 2 => eisenstein_g3_scaled τ * weierstrass_p_at_lattice_point p v τ ^ 3 / discriminant_j_invariant τ

def power_of_twelve_p (k : Fin 3) (p : ℕ) : ℕ := (12 * p) ^ (k.val + 1)

noncomputable def std_add_char_zmod (p : ℕ) [NeZero p] : ℂ := ZMod.stdAddChar (1 : ZMod p)

noncomputable def eta_quotient_ratio (p : ℕ) (a b : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (weierstrass_p_at_lattice_point p a τ - weierstrass_p_at_lattice_point p b τ) ^ 12 / discriminant_j_invariant τ ^ 2

def j_invariant_surjective_equiv : Prop :=
  (∀ z : ℂ, ∃ τ : ℍ, modular_j_invariant_ratio τ = z) ∧ ∀ τ₁ τ₂ : ℍ, modular_j_invariant_ratio τ₁ = modular_j_invariant_ratio τ₂ ↔ ∃ g : SL(2, ℤ), g • τ₁ = τ₂

def j_invariant_ramification_order_valuation_height_bounds_5_2 : Prop :=
  ∀ τ₀ : ℍ, analyticOrderAt (fun z : ℂ => modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ₀) (τ₀ : ℂ) =
    if modular_j_invariant_ratio τ₀ = 0 then 3 else if modular_j_invariant_ratio τ₀ = 1728 then 2 else 1

def j_invariant_growth_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ τ ∈ ModularGroup.fd, |log⁺ ‖modular_j_invariant_ratio τ‖ - 2 * π * τ.im| ≤ 100

def j_equals_analytic_j_valuation_height_bounds_5 : Prop := ∀ τ : ℍ, j_invariant_ratio τ = modular_j_invariant_ratio τ

def theta_modular_covariance : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    scaled_weierstrass_triple k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = scaled_weierstrass_triple k p v τ

def existence_of_beta_sequence_valuation_height_bounds_5 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p), v ≠ 0 → ∃ β : ℕ → ℂ,
    (∀ n, β n ∈ cyclotomic_subring p) ∧
      qparam_expansion_property p p (fun τ => power_of_twelve_p k p * scaled_weierstrass_triple k p v τ) β

def galois_compatibility_of_beta_valuation_height_bounds_5 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (s : ZMod p) (σ : ℂ ≃+* ℂ)
    (β β' : ℕ → ℂ), v ≠ 0 → s ≠ 0 → σ (std_add_char_zmod p) = std_add_char_zmod p ^ s.val →
    qparam_expansion_property p p (fun τ => power_of_twelve_p k p * scaled_weierstrass_triple k p v τ) β →
    qparam_expansion_property p p (fun τ => power_of_twelve_p k p * scaled_weierstrass_triple k p ![s * v 0, v 1] τ) β' →
      ∀ n, σ (β n) = β' n

def theta_cubic_identities : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (τ : ℍ),
    scaled_weierstrass_triple 0 p v τ ^ 2 = (modular_j_invariant_ratio τ - 1728) * scaled_weierstrass_triple 1 p v τ ∧
      scaled_weierstrass_triple 0 p v τ ^ 3 = modular_j_invariant_ratio τ * (modular_j_invariant_ratio τ - 1728) * scaled_weierstrass_triple 2 p v τ

def distinct_vectors_ratio_approximation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b : Fin 2 → ZMod p), a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
    (∀ τ, weierstrass_p_at_lattice_point p a τ ≠ weierstrass_p_at_lattice_point p b τ) ∧ ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ cyclotomic_subring p ∧ β' n ∈ cyclotomic_subring p) ∧
      qparam_expansion_property p A (fun τ => p ^ m * eta_quotient_ratio p a b τ) β ∧
      qparam_expansion_property p A (fun τ => p ^ m / eta_quotient_ratio p a b τ) β'

open Classical in
def sl2_action_polynomial_identity : Prop :=
  ∀ (A : Subring ℂ) (ι : Type) [Fintype ι] [MulAction SL(2, ℤ) ι] (n N : ℕ) (f : ι → ℍ → ℂ), 0 < n →
    (∀ a, ∃ β : ℕ → ℂ, (∀ k, β k ∈ A) ∧ qparam_expansion_property n N (f a) β) →
    (∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ) →
    ∃ H : MvPolynomial (Option ι) (Polynomial A), ∀ τ : ℍ,
      ∏ e ∈ Finset.univ.filter (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a),
        (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (f (e a) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom A.subtype (modular_j_invariant_ratio τ)) H

def matrix_factorization_finite_set : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)), 7 ≤ p → μ.card ≤ 6 →
    (∀ a, ∃ U ∈ μ, M.mulVec a = U.mulVec (M'.mulVec a)) → ∃ U ∈ μ, M = U * M'

def valuation_root_bound_valuation_height_bounds_5 : Prop :=
  ∀ (K : Type) [Field K] (v : Valuation K ℝ≥0) (μ₀ : ℕ) (e : Fin 2 → ℕ) (x₀ x : Fin 2 → K)
    (Q : Polynomial (MvPolynomial (Fin 2) K)) (y : K), (∀ k, 0 < e k) → Q.Monic →
    (∀ k, v (x₀ k) ≤ 1 ∧ v (x k) ≤ 1) →
    (∀ i (m : Fin 2 →₀ ℕ), v ((MvPolynomial.aeval (fun k => MvPolynomial.X k +
      MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff m) ≤ 1) →
    (∀ i (m : Fin 2 →₀ ℕ), (MvPolynomial.aeval (fun k => MvPolynomial.X k +
      MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff m ≠ 0 →
        (Q.natDegree - i) * μ₀ ≤ e 0 * m 0 + e 1 * m 1) →
    (Q.map (MvPolynomial.eval x)).eval y = 0 →
      v y ≤ (⨆ k, (v (x k - x₀ k) : ℝ≥0) ^ ((1 : ℝ) / e k)) ^ μ₀

def congruence_matrix_family (l : ℕ) : Option (Fin l) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![(l : ℤ), 0; 0, 1]
  | some k => !![1, (k.val : ℤ); 0, (l : ℤ)]

noncomputable def farey_transform (l : ℕ) (k : Option (Fin l)) (τ : ℍ) : ℍ :=
  ofComplex (match k with
    | none => (l : ℂ) * τ
    | some k => ((τ : ℂ) + k.val) / l)

noncomputable def modular_polynomial_product (k : Fin 3) (p l : ℕ) [NeZero p] (τ : ℍ) :
    MvPolynomial (Option (Fin 2 → ZMod p)) ℂ :=
  let Ξ : (Fin 2 → ZMod p) → ℍ → ℂ := fun a σ => power_of_twelve_p k p * scaled_weierstrass_triple k p a σ
  let s := Finset.univ.filter fun a : Fin 2 → ZMod p => a ≠ 0
  (∏ B : Option (Fin l), (MvPolynomial.X none - ∑ a ∈ s, MvPolynomial.X (some a) *
    MvPolynomial.C (Ξ (((congruence_matrix_family l B).map ((↑) : ℤ → ZMod p)).mulVec a) (farey_transform l B τ)))) -
  (MvPolynomial.X none - ∑ a ∈ s, MvPolynomial.X (some a) * MvPolynomial.C (Ξ a τ ^ l)) *
  (MvPolynomial.X none ^ l - ∑ a ∈ s, MvPolynomial.X (some a) ^ l *
    MvPolynomial.C (Ξ ((l : ZMod p) • a) τ))

def equivariant_coefficient_approximation : Prop :=
  ∀ (k : Fin 3) (p l : ℕ) [Fact p.Prime], l.Prime → ¬ l ∣ 6 * p →
    (∀ (g : SL(2, ℤ)) (τ : ℍ), modular_polynomial_product k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (modular_polynomial_product k p l τ)) ∧
    ∀ (m : Option (Fin 2 → ZMod p) →₀ ℕ) (g : SL(2, ℤ)), ∃ (A : ℕ) (β : ℕ → ℂ),
      (∀ n, ∃ c ∈ cyclotomic_subring p, β n = l * c) ∧
      qparam_expansion_property p A (fun τ => (modular_polynomial_product k p l (g • τ)).coeff m) β

def j_invariant_approximation : Prop :=
  ∃ c : ℕ → ℤ, c 0 = 1 ∧ qparam_expansion_property 1 1 modular_j_invariant_ratio fun n => (c n : ℂ)

def theta_transformation_law_valuation_height_bounds_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    weierstrass_p_at_lattice_point p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      ((g.1 1 0 : ℂ) * τ + g.1 1 1) ^ 2 * weierstrass_p_at_lattice_point p v τ

def stabilizer_cardinality_formula : Prop :=
  ∀ τ : ℍ, Nat.card {g : SL(2, ℤ) // g • τ = τ} =
    2 * (if modular_j_invariant_ratio τ = 0 then 3 else if modular_j_invariant_ratio τ = 1728 then 2 else 1)

def beta_difference_divisibility_valuation_height_bounds_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∃ c : ℤ, c ≠ 0 ∧ c ∣ 12 * p ∧
    ∀ (s s' : ZMod p) (β β' : ℕ → ℂ),
      qparam_expansion_property p p (fun τ => power_of_twelve_p 0 p * scaled_weierstrass_triple 0 p ![s, -1] τ) β →
      qparam_expansion_property p p (fun τ => power_of_twelve_p 0 p * scaled_weierstrass_triple 0 p ![s', -1] τ) β' →
      β 0 = β' 0 ∧ β 1 - β' 1 = c * (std_add_char_zmod p ^ s.val - std_add_char_zmod p ^ s'.val)

end valuation_height_bounds_4
