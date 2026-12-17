import Proofs.homogeneous_form_derivations

noncomputable section

open MvPolynomial Topology
open Filter hiding map

namespace derivation_frame_existence

abbrev subexponential_growth_ultrafilter_limit_independence (n : ℕ) : Type := Fin n →₀ ℕ

def bounded_multi_indices (n d : ℕ) : Finset (subexponential_growth_ultrafilter_limit_independence n) := Finset.finsuppAntidiag Finset.univ d

section Defs
variable {n p : ℕ} {A : Type} [CommRing A]

def H_det_one (Y : Matrix (Fin n) (Fin n) A) (F : MvPolynomial (Fin n) A) : MvPolynomial (Fin n) A :=
  ∑ i, ∑ j, C (Y i j) * (X j * pderiv i F)

def extend_derivation_to_poly {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A) (F : MvPolynomial (Fin n) A) :
    MvPolynomial (Fin n) A := ∑ α ∈ F.support, monomial α (D (F.coeff α))

def val (F : MvPolynomial (Fin n) A) : MvPolynomial (subexponential_growth_ultrafilter_limit_independence n) ℤ →+* A := eval₂Hom (Int.castRingHom A) fun α => F.coeff α

def trans (I : Fin n × Fin n → subexponential_growth_ultrafilter_limit_independence n) (F : MvPolynomial (Fin n) A) : Matrix (Fin n × Fin n) (Fin n × Fin n) A :=
  Matrix.of fun q r => (X r.2 * pderiv r.1 F).coeff (I q)

variable {K L : Type} [Field K] [Field L]

def Over (k : Type) [Field k] [Algebra k L] (O : ValuationSubring L) : Prop := ∀ a : k, algebraMap k L a ∈ O

def ramification_condition_ramification_uniformization (O : ValuationSubring L) (F : MvPolynomial (Fin n) L) : Prop :=
  ∃ F₀ : MvPolynomial (Fin n) O, map O.subtype F₀ = F ∧ nondegenerate_polynomial F₀

def generic_integral_reduction (O : ValuationSubring K) (F : MvPolynomial (Fin n) K) : Prop :=
  ∃ (F' : MvPolynomial (Fin n) K) (g : GL (Fin n) (AlgebraicClosure K)), ramification_condition_ramification_uniformization O F' ∧
    map (algebraMap K (AlgebraicClosure K)) F' = subst g.val (map (algebraMap K (AlgebraicClosure K)) F)

def good_reduction_over_subfield (k : Type) [Field k] [Algebra k L] (O : ValuationSubring L) (F : MvPolynomial (Fin n) L)
    (g : GL (Fin n) L) (I : Fin n × Fin n → subexponential_growth_ultrafilter_limit_independence n) : Prop := (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) ∧
  (∀ q, (subst g.val F).coeff (I q) ∈ (algebraMap k L).range) ∧ O.valuation (trans I (subst g.val F)).det = 1

def Frame (k : Type) [Field k] [Algebra k K] (O : ValuationSubring K) (Z : Set K) (τ : Fin p → K) (ρ : K) : Prop :=
  ∃ (q : ℕ) (z : Fin q → K) (t : Fin p → Fin q → K), (∀ i, z i ≠ 0 ∧ z i ∈ Z) ∧
    (∀ (D : Derivation k K K) (a : Fin p), D (τ a) = ∑ i, t a i * (D (z i) / z i)) ∧
      ∀ I : Fin p → Fin q, O.valuation (Matrix.of fun a b => t a (I b)).det ≤ O.valuation ρ

def choice_admissibility (k : Type) [Field k] [Algebra k L] [Algebra K L] (O : ValuationSubring L) (Z : Set K) (τ : Fin p → K)
    (m : ℕ) (s : L) : Prop := ∃ (q : ℕ) (z : Fin q → K) (c : Fin p → Fin q → L) (M : Matrix (Fin p) (Fin p) L),
  (∀ i, z i ≠ 0 ∧ z i ∈ Z) ∧ (∀ b i, c b i ∈ O) ∧ (∀ (D : Derivation k L L) (b : Fin p),
    ∑ a, M b a * D (algebraMap K L (τ a)) = ∑ i, c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))) ∧
      O.valuation s ≤ O.valuation M.det ^ m

def one_2 (τ : Fin p → A) : Fin (p + 1) → A := Fin.cons 1 τ

def positive_continuous_weight {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (δ : Fin p → Derivation k A A)
    (W : (A →ₐ[k] ℂ) → ℝ) : Prop := (∀ φ, 0 < W φ) ∧
  ∀ (T : Type) (l : Filter T) (Φ : T → A →ₐ[k] ℂ) (φ : A →ₐ[k] ℂ), (∀ a, Tendsto (fun t => Φ t a) l (𝓝 (φ a))) →
    Tendsto (fun t => W (Φ t)) l (𝓝 (W φ)) ∧ ∃ c > (0 : ℝ), ∀ᶠ t in l, ∀ (Θ : ℂ → A →ₐ[k] ℂ) (v : Fin p → ℂ),
      Θ 0 = Φ t → (∀ a, AnalyticAt ℂ (fun s => Θ s a) 0 ∧ HasDerivAt (fun s => Θ s a) (∑ i, v i * Θ 0 (δ i a)) 0) →
        local_lower_bound_via_analytic (fun s => W (Θ s)) 0 (c * ‖v‖ ^ 2)

end Defs

structure NullstellensatzCertificate (n d : ℕ) where
  s : ℕ
  N : ℕ
  φ : Fin s → MvPolynomial (subexponential_growth_ultrafilter_limit_independence n) ℤ
  G : Fin s → Fin n → Fin n → MvPolynomial (Fin n) (MvPolynomial (subexponential_growth_ultrafilter_limit_independence n) ℤ)
  cert : ∀ (A : Type) [CommRing A] (F : MvPolynomial (Fin n) A), F.IsHomogeneous d → ∀ l i,
    C (val F (φ l)) * X i ^ N = ∑ j, map (val F) (G l i j) * pderiv j F
  ne : ∀ (L : Type) [Field L] (F : MvPolynomial (Fin n) L), (d : L) ≠ 0 → F.IsHomogeneous d → nondegenerate_polynomial F →
    ∃ l, val F (φ l) ≠ 0

def nullstellensatz_certificates_exist : Prop := ∀ n d, Nonempty (NullstellensatzCertificate n d)

def subst_operational_identities : Prop := ∀ (n : ℕ) (A : Type) [CommRing A] (F : MvPolynomial (Fin n) A), subst 1 F = F ∧
  (∀ g h, subst h (subst g F) = subst (g * h) F) ∧ (∀ g d, F.IsHomogeneous d → (subst g F).IsHomogeneous d) ∧
  (∀ (a : A) g d, F.IsHomogeneous d → subst (a • g) F = C (a ^ d) * subst g F) ∧
  (∀ g : GL (Fin n) A, nondegenerate_polynomial F → nondegenerate_polynomial (subst g.val F)) ∧
  (∀ (B : Type) [CommRing B] (f : A →+* B), (∀ g, map f (subst g F) = subst (g.map f) (map f F)) ∧
    (∀ Y, map f (H_det_one Y F) = H_det_one (Y.map f) (map f F)) ∧ (∀ I, trans I (map f F) = (trans I F).map f) ∧
    (∀ φ, val (map f F) φ = f (val F φ)) ∧
    (nondegenerate_polynomial F → nondegenerate_polynomial (map f F))) ∧
  (∀ Y I q, (H_det_one Y F).coeff (I q) = ∑ r, trans I F q r * Y r.1 r.2) ∧
  (∀ g x j, eval x (pderiv j (subst g F)) = ∑ i, g i j * eval (g.mulVec x) (pderiv i F)) ∧
  (∀ (S : Subring A) (g : Matrix (Fin n) (Fin n) A), (∀ α, F.coeff α ∈ S) → (∀ i j, g i j ∈ S) →
    ∀ α, (subst g F).coeff α ∈ S) ∧
  ∀ (k : Type) [CommRing k] [Algebra k A] (D : Derivation k A A), (∀ α, (extend_derivation_to_poly D F).coeff α = D (F.coeff α)) ∧
    (∀ d, F.IsHomogeneous d → (extend_derivation_to_poly D F).IsHomogeneous d) ∧
    (∀ g : Matrix (Fin n) (Fin n) A, extend_derivation_to_poly D (subst g F) =
      subst g (extend_derivation_to_poly D F) + ∑ i, ∑ j, C (D (g i j)) * (X j * subst g (pderiv i F))) ∧
    ∀ g : GL (Fin n) A, extend_derivation_to_poly D (subst g.val F) = subst g.val (extend_derivation_to_poly D F) + H_det_one ((g⁻¹).val * g.val.map D) (subst g.val F)

def integral_model_coefficient_characterization : Prop := ∀ (n d : ℕ) (e : NullstellensatzCertificate n d) (L : Type) [Field L] (O : ValuationSubring L)
  (F : MvPolynomial (Fin n) L), F.IsHomogeneous d → O.valuation (d : L) = 1 →
    (ramification_condition_ramification_uniformization O F ↔ (∀ α, F.coeff α ∈ O) ∧ ∃ l, O.valuation (val F (e.φ l)) = 1)

def derivation_axioms : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L],
  (∀ (S : Set L) (y : L), IsAlgebraic (IntermediateField.adjoin k S) y ↔
    ∀ D : Derivation k L L, (∀ s ∈ S, D s = 0) → D y = 0) ∧
  (∀ (p : ℕ) (τ : Fin p → L), AlgebraicIndependent k τ →
    ∃ δ : Fin p → Derivation k L L, ∀ a b, δ a (τ b) = if a = b then 1 else 0) ∧
  ∀ (K : Type) [Field K] [Algebra k K] [Algebra K L] [IsScalarTower k K L],
    (∀ D : Derivation k K K, ∃ D' : Derivation k L L, ∀ x, D' (algebraMap K L x) = algebraMap K L (D x)) ∧
    ∀ (p : ℕ) (τ : Fin p → K) (δ : Fin p → Derivation k K K), IsTranscendenceBasis k τ →
      (∀ a b, δ a (τ b) = if a = b then 1 else 0) → ∀ (D : Derivation k L L) (x : K),
        D (algebraMap K L x) = ∑ a, algebraMap K L (δ a x) * D (algebraMap K L (τ a))

def filter_structure_shift_lift_convexity : Prop := ∀ (k E ι : Type) [Field k] [Field E] [Algebra k E] [Finite ι] (T : Set E)
  (δ : ι → Derivation k E E), (⊤ : IntermediateField k E).FG → T.Finite → ∃ A : Subalgebra k E, A.FG ∧
    IsFractionRing A E ∧ T ⊆ A ∧ ∃ δ' : ι → Derivation k A A, ∀ i (a : A), (δ' i a : E) = δ i a

def nonvanishing_transformation_degree_ge_3 : Prop := ∀ (n d : ℕ) (L : Type) [Field L] [CharZero L] (F : MvPolynomial (Fin n) L), 3 ≤ d →
  F.IsHomogeneous d → nondegenerate_polynomial F → ∃ I, (trans I F).det ≠ 0

def Lift : Prop := ∀ (k R ι : Type) [Field k] [Infinite k] [CommRing R] [IsDomain R] [ValuationRing R] [Algebra k R]
  [IsAlgClosed (FractionRing R)] [Fintype ι] [DecidableEq ι] (P : ι → MvPolynomial ι R) (u : MvPolynomial ι R)
  (x₀ : ι → R), IsUnit (eval x₀ (u * (Matrix.of fun q r => pderiv r (P q)).det)) →
    ∃ x : ι → R, (∀ q, eval x (P q) ∈ (algebraMap k R).range) ∧ IsUnit (eval x u)

def valuation_reduction : Prop := ∀ (n d : ℕ) (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (F : MvPolynomial (Fin n) L), 3 ≤ d → Over k O → F.IsHomogeneous d → ramification_condition_ramification_uniformization O F →
    ∃ g I, good_reduction_over_subfield k O F g I

def derivation_coefficient_control : Prop := ∀ (n : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] (O : ValuationSubring L)
  (F : MvPolynomial (Fin n) L) (g : GL (Fin n) L) (I : Fin n × Fin n → subexponential_growth_ultrafilter_limit_independence n), good_reduction_over_subfield k O F g I →
  (∀ α, F.coeff α ∈ O) → (∀ α, ∃ c : subexponential_growth_ultrafilter_limit_independence n → L, (∀ β, c β ∈ O) ∧ ∀ D : Derivation k L L,
      D ((subst g.val F).coeff α) = ∑ β ∈ F.support, c β * D (F.coeff β)) ∧
    (∀ D : Derivation k L L, extend_derivation_to_poly D F = 0 → ∀ i j, D (g.val i j) = 0) ∧
    ∀ (D : Derivation k L L) (Y : Matrix (Fin n) (Fin n) L), extend_derivation_to_poly D (subst g.val F) = H_det_one Y (subst g.val F) →
      extend_derivation_to_poly D (subst g.val F) = 0

def Base : Prop := ∀ (n d : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (F : MvPolynomial (Fin n) K),
  3 ≤ d → F.IsHomogeneous d → nondegenerate_polynomial F → ∃ (p : ℕ) (τ : Fin p → K) (g : GL (Fin n) (AlgebraicClosure K))
    (I : Fin n × Fin n → subexponential_growth_ultrafilter_limit_independence n), AlgebraicIndependent k τ ∧ good_reduction_over_subfield k ⊤ (map (algebraMap K (AlgebraicClosure K)) F) g I ∧
      ∀ D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K), (∀ a, D (algebraMap K _ (τ a)) = 0) ↔
        extend_derivation_to_poly D (subst g.val (map (algebraMap K (AlgebraicClosure K)) F)) = 0

def reducible_to_good_system : Prop := ∀ (k K L J : Type) [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  [Algebra K L] [IsScalarTower k K L] [Finite J] [Nonempty J] (p m : ℕ) (O : ValuationSubring K) (Z : Set K)
  (τ : Fin p → K) (O' : J → ValuationSubring L) (s : J → L), 0 < m →
  (∀ j, (O' j).comap (algebraMap K L) = O ∧ s j ≠ 0 ∧ choice_admissibility k (O' j) Z τ m (s j)) →
    ∃ ρ, Frame k O Z τ ρ ∧ ∀ j, s j * algebraMap K L ρ ^ m ∈ O' j

def global_frame_existence_property : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m : ℕ) (τ : Fin p → K)
  (s : AlgebraicClosure K), 0 < m → s ≠ 0 → (∀ a, τ a ≠ 0) → ∃ (r : ℕ) (f : K), f ≠ 0 ∧
    ∀ (O : ValuationSubring K) (Z : Set K), (∀ O' : ValuationSubring (AlgebraicClosure K),
      O'.comap (algebraMap K _) = O → ∀ i, choice_admissibility k O' Z τ m (s * algebraMap K _ (one_2 τ i))) →
        ∃ ρ, Frame k O Z τ ρ ∧ ∀ i, f * one_2 τ i * ρ ^ r ∈ O

def finite_cover_valuation_subring : Prop := ∀ (L ι : Type) [Field L] (S : Set L) (T : ι → Set L), (∀ i, (T i).Finite) →
  (∀ O : ValuationSubring L, S ⊆ O → ∃ i, T i ⊆ O) → ∃ s : Finset ι, ∀ O : ValuationSubring L, S ⊆ O → ∃ i ∈ s, T i ⊆ O

def logarithmic_derivative_decomposition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (O : ValuationSubring (AlgebraicClosure K)) (y : AlgebraicClosure K), Over k O →
    ∃ (q : ℕ) (z : Fin q → K) (c : Fin q → AlgebraicClosure K), (∀ i, z i ≠ 0 ∧ c i ∈ O) ∧
      ∀ D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K),
        D y / y = ∑ i, c i * (D (algebraMap K _ (z i)) / algebraMap K _ (z i))

def main_frame_existence_theorem : Prop := ∀ (n d : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
  (F : MvPolynomial (Fin n) K) (𝒯 : Set (Set K)), 3 ≤ d → F.IsHomogeneous d → nondegenerate_polynomial F → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → generic_integral_reduction O F) →
    ∃ (p m : ℕ) (τ : Fin p → K) (f : K) (g : GL (Fin n) (AlgebraicClosure K)), AlgebraicIndependent k τ ∧ f ≠ 0 ∧
      (∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
        ((subst g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∧
      ∀ O : ValuationSubring K, Over k O →
        ∃ ρ, Frame k O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * one_2 τ i * ρ ^ m ∈ O

end derivation_frame_existence
