import Mathlib

noncomputable section

open Matrix MvPolynomial

namespace ideal_saturation_main_theorems.K

structure adelic_data (E L : Type) [Field E] [Field L] where
  P : Type
  e : P → E →+* L
  v : P → AbsoluteValue L ℝ
  nonarchimedean_valuation_sum_bound : ∀ p, IsNonarchimedean (v p)
  nat : ∀ p (n : ℕ), n ≠ 0 → v p n = 1
  fin : ∀ x, {p | 1 < v p (e p x)}.Finite
  prod : ∀ x ≠ 0, ∑ᶠ p, Real.log (v p (e p x)) = 0

section Defs
variable {E L R ι σ Λ : Type} [Field E] [Field L] [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  {m : ℕ}

def is_initial_value (v : AbsoluteValue L ℝ) (k : Matrix ι ι L) : Prop := (∀ i j, v (k i j) ≤ 1) ∧ v k.det = 1

def hermitian_norm (v : AbsoluteValue L ℝ) (S : Matrix ι σ L) : ℝ := ⨆ I : σ → ι, v (S.submatrix I id).det

def adelic_gauge_condition (A : adelic_data E L) (g : A.P → Matrix ι ι L) : Prop := (∀ p, (g p).det ≠ 0) ∧ {p | ¬ is_initial_value (A.v p) (g p)}.Finite

def degree_2 (A : adelic_data E L) (g : A.P → Matrix ι ι L) (S : Matrix ι σ E) : ℝ :=
  -∑ᶠ p, Real.log (hermitian_norm (A.v p) (g p * S.map (A.e p)))

def height_bound_condition_derivation_valuation_framework (A : adelic_data E L) (g : A.P → Matrix ι ι L) (T : Set ι) (a : ℝ) : Prop := ∀ (s : ℕ) (S : Matrix ι (Fin s) E),
  LinearIndependent E Sᵀ → (∀ i ∉ T, S i = 0) → degree_2 A g S ≤ a * s

def H_det_one (g : Matrix ι ι R) (x : (Fin m → ι) → R) (I : Fin m → ι) : R := ∑ J, (∏ s, g (I s) (J s)) * x J

def adelic_polynomial_height (A : adelic_data E L) (g : A.P → Matrix ι ι L) (x : (Fin m → ι) → E) : ℝ :=
  -∑ᶠ p, Real.log (⨆ I, A.v p (H_det_one (g p) (A.e p ∘ x) I))

def partition_block (κ : ι → Λ) (g : Matrix ι ι R) : Prop := ∀ i j, κ i ≠ κ j → g i j = 0

def wt (I : Fin m → ι) (i : ι) : ℕ := (Finset.univ.filter fun s => I s = i).card

def balanced_weight_condition (d : ℕ) (n : ι → ℕ) (x : (Fin m → ι) → R) : Prop := ∃ c : (Fin m → ι) → ℕ, c ≠ 0 ∧ (∀ I, x I = 0 → c I = 0) ∧
  ∀ i, d * ∑ I, c I * wt I i = (∑ I, c I) * n i

def chi_extended (n : ι → ℕ) (g : Matrix ι ι R) : R :=
  ∏ t ∈ Finset.range (∑ i, n i), (g.submatrix (Subtype.val : {i // t < n i} → ι) Subtype.val).det

def lead (d : ℕ) (n : ι → ℕ) (x : (Fin m → ι) → R) (I : Fin m → ι) : R := if d * ∑ s, n (I s) = ∑ i, n i ^ 2 then x I else 0

end Defs

def universal_quantifier_over_adelic (Q : ∀ (E L ι : Type) [Field E] [Field L] [Fintype ι] [DecidableEq ι] (A : adelic_data E L)
    (_ : A.P → Matrix ι ι L), Prop) : Prop := ∀ (E L ι : Type) [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Fintype ι]
  [DecidableEq ι] (A : adelic_data E L) g, adelic_gauge_condition A g → Q E L ι A g

def modular_action_structure : Prop := ∀ (L ι σ Λ : Type) [Field L] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  (v : AbsoluteValue L ℝ), IsNonarchimedean v → (∀ (k : Matrix ι ι L) (S : Matrix ι σ L) (h : Matrix σ σ L),
    (is_initial_value v k → hermitian_norm v (k * S) = hermitian_norm v S ∧ is_initial_value v k⁻¹ ∧ ∀ (m : ℕ) (x : (Fin m → ι) → L),
      ⨆ I, v (H_det_one k x I) = ⨆ I, v (x I)) ∧ hermitian_norm v (S * h) = hermitian_norm v S * v h.det ∧ (LinearIndependent L Sᵀ → 0 < hermitian_norm v S) ∧
      ∀ f : σ → ι, (∀ i ∉ Set.range f, S i = 0) → hermitian_norm v S = v (S.submatrix f id).det) ∧
  ∀ (F : Subfield L) (κ : ι → Λ) (n : ι → ℕ) (g : Matrix ι ι L), partition_block κ g → (∀ i j, g i j ∈ F) → ∃ k b, g = k * b ∧ is_initial_value v k ∧
    partition_block κ k ∧ partition_block κ b ∧ ∀ i j, k i j ∈ F ∧ b i j ∈ F ∧ (n i < n j → b i j = 0)

def weighted_determinant_axioms : Prop := ∀ (R ι : Type) [CommRing R] [Fintype ι] [DecidableEq ι] (m d : ℕ) (n : ι → ℕ) (g h : Matrix ι ι R)
  (x : (Fin m → ι) → R), H_det_one (g * h) x = H_det_one g (H_det_one h x) ∧ H_det_one 1 x = x ∧
    (∀ c : ι → R, chi_extended n (diagonal c) = ∏ i, c i ^ n i ∧ ∀ I, H_det_one (diagonal c) x I = (∏ i, c i ^ wt I i) * x I) ∧
    (partition_block n h → chi_extended n (g * h) = chi_extended n g * chi_extended n h ∧ chi_extended n hᵀ = chi_extended n h ∧ (IsUnit h.det → IsUnit (chi_extended n h))) ∧
    (∀ (R' : Type) [CommRing R'] (φ : R →+* R'), φ ∘ H_det_one g x = H_det_one (g.map φ) (φ ∘ x) ∧ φ (chi_extended n g) = chi_extended n (g.map φ)) ∧
    ((∀ i j, n i < n j → g i j = 0) → (∀ i j, h i j = if n i = n j then g i j else 0) → chi_extended n g = chi_extended n h ∧
      ((∀ I, x I ≠ 0 → ∑ i, n i ^ 2 ≤ d * ∑ s, n (I s)) → 0 < d → lead d n (H_det_one g x) = H_det_one h (lead d n x) ∧
        ∀ I, H_det_one g x I ≠ 0 → ∑ i, n i ^ 2 ≤ d * ∑ s, n (I s)))

def height_function_existence_with_finiteness : Prop := universal_quantifier_over_adelic fun E _ ι _ _ _ _ A g => ∃ δ : Submodule E (ι → E) → ℝ, BddAbove (Set.range δ) ∧
  (∀ U W, δ U + δ W ≤ δ (U ⊓ W) + δ (U ⊔ W)) ∧ ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (S : Matrix ι σ E),
    LinearIndependent E Sᵀ → degree_2 A g S = δ (Submodule.span E (Set.range Sᵀ)) ∧
      (Function.support fun p => Real.log (hermitian_norm (A.v p) (g p * S.map (A.e p)))).Finite

def height_strict_increase_property : Prop := ∀ (E V : Type) [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  (δ : Submodule E V → ℝ), BddAbove (Set.range δ) → (∀ U W, δ U + δ W ≤ δ (U ⊓ W) + δ (U ⊔ W)) →
    ∃ N, ∃ ε > 0, ∀ U, δ U ≤ δ N ∧ (¬ U ≤ N → δ U + ε ≤ δ N)

def main_implication_framework : Prop := ∀ (E L E' : Type) [Field E] [Field L] [IsAlgClosed L] [Field E'] [CharZero E] [Algebra E E']
  [FiniteDimensional E E'] [IsGalois E E'] (A : adelic_data E L), ∃ (A' : adelic_data E' L) (π : A'.P → A.P) (c : ℕ), 0 < c ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (g : A.P → Matrix ι ι L), adelic_gauge_condition A g → adelic_gauge_condition A' (g ∘ π) ∧
      (∀ T a, height_bound_condition_derivation_valuation_framework A g T a → height_bound_condition_derivation_valuation_framework A' (g ∘ π) T (c * a)) ∧
        ∀ (m : ℕ) (x : (Fin m → ι) → E), x ≠ 0 → adelic_polynomial_height A' (g ∘ π) (algebraMap E E' ∘ x) = c * adelic_polynomial_height A g x

def convex_combination_variance_bound : Prop := ∀ (ι σ : Type) [Fintype ι] [Fintype σ] [Nonempty σ] (w : σ → ι → ℚ), ∃ c : σ → ℚ, (∀ s, 0 ≤ c s) ∧
  ∑ s, c s = 1 ∧ ∀ t, (∑ s, c s • w s) ⬝ᵥ (∑ s, c s • w s) ≤ (∑ s, c s • w s) ⬝ᵥ w t

def matrix_degree_bound_with_field_embedding : Prop := ∀ (Ω ι Λ : Type) [Field Ω] [IsAlgClosed Ω] [Fintype ι] [DecidableEq ι] (m : ℕ) (κ : ι → Λ)
  (x : (Fin m → ι) → Ω), x ≠ 0 → ∃ (h : Matrix ι ι Ω) (d : ℕ) (n : ι → ℕ), partition_block κ h ∧ h.det ≠ 0 ∧ 0 < d ∧
    (∀ I, H_det_one h x I ≠ 0 → ∑ i, n i ^ 2 ≤ d * ∑ s, n (I s)) ∧ ∀ (k : Type) [Field k] (φ : Ω →+* k) (l : Matrix ι ι k),
      partition_block κ l → partition_block n l → l.det ≠ 0 → balanced_weight_condition d n (H_det_one l (φ ∘ lead d n (H_det_one h x)))

def predicate_transfer_via_matrix_condition (Q : ∀ (Ω ι Λ : Type) [Field Ω] [CharZero Ω] [Fintype ι] [DecidableEq ι] (m _d : ℕ) (_ : ι → ℕ) (_ : ι → Λ)
    (_ : (Fin m → ι) → Ω), Prop) : Prop := ∀ (Ω ι Λ : Type) [Field Ω] [CharZero Ω] [Fintype ι] [DecidableEq ι] (m d : ℕ)
  (n : ι → ℕ) (κ : ι → Λ) (x : (Fin m → ι) → Ω), (∀ i j, κ i = κ j → n i = n j) →
    (∀ (k : Type) [Field k] (φ : Ω →+* k) (l : Matrix ι ι k), partition_block κ l → l.det ≠ 0 → balanced_weight_condition d n (H_det_one l (φ ∘ x))) →
      Q Ω ι Λ m d n κ x

def covering_interval_codimension_generators : Prop := ∀ (K ι Λ : Type) [Field K] [Fintype ι] [DecidableEq ι] (O : ValuationSubring K) (κ : ι → Λ)
  (g : Matrix ι ι K), partition_block κ g → ∃ (k k' : Matrix ι ι O) (c : ι → K), partition_block κ k ∧ partition_block κ k' ∧ IsUnit k.det ∧ IsUnit k'.det ∧
    g = k.map O.subtype * diagonal c * k'.map O.subtype

def valuation_bound_on_leading_term : Prop := predicate_transfer_via_matrix_condition fun Ω ι _ _ _ _ _ _ d n κ x => ∀ (K : Type) [Field K] (φ : Ω →+* K)
  (O : ValuationSubring K) (l : Matrix ι ι K), (∀ c, φ c ∈ O) → partition_block κ l → l.det ≠ 0 →
    ∃ I, O.valuation (chi_extended n l) ≤ O.valuation (H_det_one l (φ ∘ x) I) ^ d

def computable_pair_computable_function_closure_5_2 {R σ : Type} [CommRing R] (P Q : MvPolynomial σ R) : R :=
  ∑ α ∈ P.support, (α.prod fun _ k => (k.factorial : R)) * P.coeff α * Q.coeff α

def factorial_pairing_symmetry_and_nonvanishing_derivation_valuation_framework_3 : Prop := (∀ (R σ : Type) [CommRing R] [Fintype σ] (M : Matrix σ σ R) (P Q : MvPolynomial σ R),
  computable_pair_computable_function_closure_5_2 P (aeval (fun i => ∑ j, C (M i j) * X j) Q) = computable_pair_computable_function_closure_5_2 (aeval (fun i => ∑ j, C (M j i) * X j) P) Q) ∧
    ∀ (σ : Type) (P : MvPolynomial σ ℚ), P ≠ 0 → computable_pair_computable_function_closure_5_2 P P ≠ 0

def equivariance_preserving : Prop := predicate_transfer_via_matrix_condition fun _ ι _ _ _ _ _ m d n κ x => ∃ (i : ℕ) (f : MvPolynomial (Fin m → ι) ℚ), 0 < i ∧
  f.IsHomogeneous (i * d) ∧ aeval x f ≠ 0 ∧ ∀ (k : Type) [Field k] [CharZero k] (l : Matrix ι ι k) (y : (Fin m → ι) → k),
    partition_block κ l → l.det ≠ 0 → aeval (H_det_one l y) f = chi_extended n l ^ i * aeval y f

def height_bound_via_homogeneous_polynomial : Prop := universal_quantifier_over_adelic fun E _ ι _ _ _ _ A g => ∀ (Λ : Type) (κ : ι → Λ) (a : Λ → ℝ) (m d i : ℕ) (n : ι → ℕ)
  (x : (Fin m → ι) → E) (f : MvPolynomial (Fin m → ι) ℚ) [CharZero E], (∀ p, partition_block κ (g p)) →
  (∀ l, height_bound_condition_derivation_valuation_framework A g {j | κ j = l} (a l)) → 0 < d → 0 < i → (∀ I, x I ≠ 0 → ∑ j, n j ^ 2 ≤ d * ∑ s, n (I s)) →
  f.IsHomogeneous (i * d) → aeval (lead d n x) f ≠ 0 → (∀ (k : Type) [Field k] [CharZero k] (l : Matrix ι ι k) y, partition_block κ l →
    partition_block n l → l.det ≠ 0 → aeval (H_det_one l y) f = chi_extended n l ^ i * aeval y f) → d * adelic_polynomial_height A g x ≤ ∑ j, n j * a (κ j)

def adelic_height_bounds : Prop := universal_quantifier_over_adelic fun E _ ι _ _ _ _ A g => ∀ (Λ : Type) (κ : ι → Λ) (a : Λ → ℝ) (m : ℕ) (l : Fin m → Λ)
  (x : (Fin m → ι) → E), (∀ p, partition_block κ (g p)) → (∀ l, height_bound_condition_derivation_valuation_framework A g {j | κ j = l} (a l)) → x ≠ 0 →
    (∀ I, x I ≠ 0 → κ ∘ I = l) → adelic_polynomial_height A g x ≤ ∑ s, a (l s)

def matrix_split_data : Prop := universal_quantifier_over_adelic fun E L ι _ _ _ _ A g => ∀ F : A.P → Subfield L, (∀ p, (∀ x, A.e p x ∈ F p) ∧
    ∀ i j, g p i j ∈ F p) → ∃ (s r : ℕ) (h : Matrix ι (Fin s ⊕ Fin r) E) (h' : Matrix (Fin s ⊕ Fin r) ι E)
  (k : A.P → Matrix ι (Fin s ⊕ Fin r) L) (k' : A.P → Matrix (Fin s ⊕ Fin r) ι L) (a : A.P → Matrix (Fin s) (Fin s) L)
  (b : A.P → Matrix (Fin s) (Fin r) L) (c : A.P → Matrix (Fin r) (Fin r) L) (ε : ℝ), h * h' = 1 ∧ h' * h = 1 ∧ 0 < ε ∧
    (∀ p, g p * h.map (A.e p) = k p * fromBlocks (a p) (b p) 0 (c p) ∧ k p * k' p = 1 ∧ k' p * k p = 1 ∧
      ∀ i j, A.v p (k p i j) ≤ 1 ∧ A.v p (k' p j i) ≤ 1 ∧ k p i j ∈ F p ∧ k' p j i ∈ F p) ∧
    adelic_gauge_condition A c ∧ height_bound_condition_derivation_valuation_framework A c Set.univ (-ε) ∧ (adelic_gauge_condition A fun p => fromBlocks (a p)⁻¹ᵀ 0 0 (c p)) ∧
    height_bound_condition_derivation_valuation_framework A (fun p => fromBlocks (a p)⁻¹ᵀ 0 0 (c p)) (Set.range .inl) 0 ∧
    height_bound_condition_derivation_valuation_framework A (fun p => fromBlocks (a p)⁻¹ᵀ 0 0 (c p)) (Set.range .inr) (-ε) ∧
    (degree_2 A g (1 : Matrix ι ι E) ≤ 0 → ¬ height_bound_condition_derivation_valuation_framework A g Set.univ 0 → 0 < s ∧ 0 < r)

end ideal_saturation_main_theorems.K
