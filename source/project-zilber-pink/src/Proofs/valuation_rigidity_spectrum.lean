module
public import Proofs.core_property_smoothness
public import Proofs.diophantine_height_bounds_3

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.Core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField IsDedekindDomain

abbrev e7_structure (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
def prime_exponent_existence (w : e7_structure L) (y : L) : ℤ := -WithZero.log (w.valuation L y)
def Over (w : e7_structure L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
def matrix_compatibility_under_map (w : e7_structure L) (q : ℕ) (y : L) : ℝ := (prime_exponent_existence w y : ℝ) / (prime_exponent_existence w (q : L) : ℝ)
def valuation_approximately_fixed (w : e7_structure L) (g : L ≃ₐ[ℚ] L) : Prop := ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1
def ramification_controlled_set (w : e7_structure L) (y : L) : Prop := ∀ g, valuation_approximately_fixed w g → g y = y
end

def eval_eval_ring_hom {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
def eval_mod_p {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (eval_eval_ring_hom c x) Θ
def matrix_system_scalar {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
def projection_pair_data {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ height_bound_algebraic_independence κ m J H ∧ aeval t H = 0

def coefficient_identity_mod_p (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : σ => n) (R : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (probabilistic_independence_bounds.positive_valuation_set p) S] (x : triplet_structure p (σ ⊕ ν) S) (y : triplet_structure p ζ S),
    IsUnit ((aeval x D).coeff 0) → (∀ w, matrix_system_scalar n (aeval x D * y w) (aeval x (b w))) →
    ev (probabilistic_independence_bounds.positive_valuation_set p) _ (fun l => x (.inl l)) Q₀ = (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.positive_valuation_set p) _ y R
def core_main_condition (σ ν ζ φ : Type) (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (t : σ ⊕ ν → ℚ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
    (cls : Nat.Primes → φ) (M : ℤ), J₀ ≤ J → (∀ l, Height.logHeight₁ (t l) ≤ k * J) → height_bound_algebraic_independence k Q J D → (∀ f w, height_bound_algebraic_independence k Q J (b f w)) →
    aeval t D ≠ 0 → (∀ f, t (.inr (bi f)) ≠ 0) →
    (∀ (q : Nat.Primes) w, 0 ≤ padicValRat q (aeval t (b (some (cls q)) w) / aeval t D)) →
    (∀ w, Q * Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J) →
    J / k ≤ (∑ᶠ q : Nat.Primes, (padicValRat q (t (.inr (bi (some (cls q))))) : ℝ) * Real.log (q : ℕ)) -
      Real.log |(t (.inr (bi none)) : ℝ)| →
    M ≠ 0 → one_le_pow_2 M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
      ∃ (Q₀ : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : σ => n) (R : Option φ → main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : ζ => n), Q₀ ≠ 0 ∧
        Q₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ ∀ f, R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ coefficient_identity_mod_p p n D (b f) (bi f) Q₀ (R f)) →
    projection_pair_data κ m J fun l => t (.inl l)
def is_bounded_degree_poly_eval : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q, core_main_condition σ ν ζ φ n k κ m J₀ Q

structure polynomial_data_structure (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  coefficient_true_branch : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  lifting_with_ring_hom : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  twist_unit : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  holds_scheme_height_bounds : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (lifting_with_ring_hom f i).Monic
namespace polynomial_data_structure
variable {γ σ ν η ζ φ : Type} (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)
def admissible_tree_pullback_submodule : Prop := ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (eval_eval_ring_hom c x 𝒜.D) → eval_mod_p c x Θ 𝒜.W = 0 →
  IsUnit (eval_mod_p c x Θ (Polynomial.derivative 𝒜.W)) ∧ ∀ f i, eval_mod_p c x (eval_mod_p c x Θ (𝒜.coefficient_true_branch f i)) (𝒜.lifting_with_ring_hom f i) = 0
def complex_structure_matrix (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : σ => n)
    (R : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (probabilistic_independence_bounds.positive_valuation_set p) S] (x : triplet_structure p (σ ⊕ ν) S) (Θ : WittVector p S) (Y : η → S)
    (Z : triplet_structure p ζ S) (β : S), IsUnit ((eval_eval_ring_hom c x 𝒜.D).coeff 0) → matrix_system_scalar n (eval_mod_p c x Θ 𝒜.W) 0 →
    (∀ i, (eval_eval_ring_hom c x 𝒜.D).coeff 0 * Y i = (eval_mod_p c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, matrix_system_scalar n (eval_eval_ring_hom c x 𝒜.D * Z i) (eval_mod_p c x (eval_mod_p c x Θ (𝒜.coefficient_true_branch f i)) (𝒜.twist_unit f i))) →
    (eval_eval_ring_hom c x 𝒜.D).coeff 0 * β = (eval_mod_p c x Θ (𝒜.be f)).coeff 0 →
    ev (probabilistic_independence_bounds.positive_valuation_set p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.positive_valuation_set p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R
variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)
def scaled_y0 (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] : σ ⊕ ν → L := fun l => (t l : L)
def x_var_high (f : φ) (i : η) : L := eval_mod_p c (scaled_y0 t L) ϑ (𝒜.y f i) / eval_eval_ring_hom c (scaled_y0 t L) 𝒜.D
def T_maps_B_to_L (f : φ) : L := eval_mod_p c (scaled_y0 t L) ϑ (𝒜.be f) / eval_eval_ring_hom c (scaled_y0 t L) 𝒜.D
def a2_2 (f : φ) (i : ζ) : L := eval_mod_p c (scaled_y0 t L) ϑ (𝒜.coefficient_true_branch f i)
def evaluate_over_D (f : φ) (i : ζ) : L := eval_mod_p c (scaled_y0 t L) (𝒜.a2_2 c t ϑ f i) (𝒜.twist_unit f i) / eval_eval_ring_hom c (scaled_y0 t L) 𝒜.D
end polynomial_data_structure
def core_galois_main_statement : Prop :=
  ∀ (δ n : ℕ), 0 < n → ∃ C : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) (infinite_place_coefficient_data k : ℕ), 0 < k → 𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.lifting_with_ring_hom f i).natDegree ≤ δ) →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J → (∀ g, Q * one_le_pow_2 (c g) ≤ J) → 𝒜.admissible_tree_pullback_submodule c →
      (∀ l, Height.logHeight₁ (t l) ≤ k * J) → eval_eval_ring_hom c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.lifting_with_ring_hom f i).map (eval_eval_ring_hom c t)).Separable) →
      M ≠ 0 → one_le_pow_2 M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
        (w : Nat.Primes → e7_structure L) (τ : L →+* ℂ), Nat.card (L ≃ₐ[ℚ] L) ≤ δ → (𝒜.W.map (eval_eval_ring_hom c (polynomial_data_structure.scaled_y0 t L))).Splits →
        (∀ f i, ((𝒜.lifting_with_ring_hom f i).map (eval_eval_ring_hom c (polynomial_data_structure.scaled_y0 t L))).Splits) → eval_mod_p c (polynomial_data_structure.scaled_y0 t L) ϑ 𝒜.W = 0 → (∀ f, 𝒜.T_maps_B_to_L c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.x_var_high c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.evaluate_over_D c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.holds_scheme_height_bounds (cls q) = false → δ < (q : ℕ) ∧ ∀ i, ramification_controlled_set (w q) (𝒜.a2_2 c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.x_var_high c t ϑ 𝒜.inf i)‖) ≤ J) → (∀ i, Q * Real.log (max 1 ‖τ (𝒜.evaluate_over_D c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (matrix_compatibility_under_map (w q) q (𝒜.T_maps_B_to_L c t ϑ (cls q)) - 1 - if 𝒜.holds_scheme_height_bounds (cls q) then (C * (infinite_place_coefficient_data + 1) : ℝ) else 0) *
          Real.log (q : ℕ)) - Real.log ‖τ (𝒜.T_maps_B_to_L c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : σ => n) (R : φ → main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ ∀ f, R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧
              R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (Sum.elim 0 1) infinite_place_coefficient_data ∧ 𝒜.complex_structure_matrix c p n f Q₀ (R f)) →
        projection_pair_data κ m J fun l => t (.inl l)

structure presentation_data_descent_data_frobenius_lifting (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  real_to_complex : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  rank_bounded_by_card : ∀ β, rk β ≤ s
  root_set_adjoin_bound : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
namespace presentation_data_descent_data_frobenius_lifting
variable {γ Φ B : Type} {s : ℕ} (𝓜 : presentation_data_descent_data_frobenius_lifting γ s Φ B) (c : γ → ℤ)
def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S := fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
def admissible_tree_pullback_submodule : Prop := ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S), IsUnit (eval_eval_ring_hom c T 𝓜.dl) →
  eval_mod_p c T Θ 𝓜.W = 0 → (∀ f, eval_eval_ring_hom c T 𝓜.dl * v f = eval_mod_p c T Θ (𝓜.el f)) →
  IsUnit (eval_mod_p c T Θ (Polynomial.derivative 𝓜.W)) ∧
  (∀ f, v f * v (𝓜.inv f) = 1 ∧ eval_mod_p c T (eval_mod_p c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
  (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.real_to_complex 𝓜.root) = ∏ i, T i ∧
  ∀ β ≠ 𝓜.root, eval_eval_ring_hom c (𝓜.arg v β) (𝓜.P β) = 0 ∧ v (𝓜.u β) * eval_eval_ring_hom c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
    v (𝓜.u' β) * eval_eval_ring_hom c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
    v (𝓜.real_to_complex β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) = -(v (𝓜.real_to_complex (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
variable {L : Type} [Field L] [NumberField L]
def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  eval_mod_p c (fun i => (t i : L)) ϑ (𝓜.el f) / eval_eval_ring_hom c (fun i => (t i : L)) 𝓜.dl
open Classical in
def unit_sum_mod_p (t : Fin s → ℚ) (ϑ : L) (w : e7_structure L) (β : B) : ℝ := if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end presentation_data_descent_data_frobenius_lifting
def structure_full_axioms : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : presentation_data_descent_data_frobenius_lifting γ s Φ B) (k : ℕ), 0 < s → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J → (∀ g, Q * one_le_pow_2 (c g) ≤ J) → 𝓜.admissible_tree_pullback_submodule c →
      (∀ i, Height.logHeight₁ (t i) ≤ k * J) → eval_eval_ring_hom c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (eval_eval_ring_hom c t)).Separable) →
      E ≠ 0 → Q * one_le_pow_2 E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → e7_structure L) (β : Nat.Primes → B)
        (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k → (𝓜.W.map (eval_eval_ring_hom c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (eval_eval_ring_hom c fun i => (t i : L))).Splits) → eval_mod_p c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, ramification_controlled_set (w q) (𝓜.val c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (matrix_compatibility_under_map (w q) q (𝓜.val c t ϑ (𝓜.real_to_complex (β q))) - 𝓜.unit_sum_mod_p c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.val c t ϑ (𝓜.real_to_complex βi))‖ →
        projection_pair_data κ m J t

end bounded_height_framework.height_bound_implications.Core
