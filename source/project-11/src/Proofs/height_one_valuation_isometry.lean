import Proofs.vanishing_height_closure

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_closure

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField IsDedekindDomain

abbrev height_one_spectrum_number_field_height_closure (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)

section

variable {L : Type} [Field L] [NumberField L]

def height_one_valuation_log (w : height_one_spectrum_number_field_height_closure L) (y : L) : ℤ := -WithZero.log (w.valuation L y)

def prime_in_valuation_ideal (w : height_one_spectrum_number_field_height_closure L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal

def valuation_ratio (w : height_one_spectrum_number_field_height_closure L) (q : ℕ) (y : L) : ℝ :=
  (height_one_valuation_log w y : ℝ) / (height_one_valuation_log w (q : L) : ℝ)

def isometry_condition_number_field_height_closure (w : height_one_spectrum_number_field_height_closure L) (g : L ≃ₐ[ℚ] L) : Prop :=
  ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1

def fixed_by_isometries (w : height_one_spectrum_number_field_height_closure L) (y : L) : Prop := ∀ g, isometry_condition_number_field_height_closure w g → g y = y

end

def mv_polynomial_eval_hom_number_field_height_closure {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) :
    MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)

def poly_eval_at_theta {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (mv_polynomial_eval_hom_number_field_height_closure c x) Θ

def witt_vector_prefix_eq {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j = b.coeff j

def small_height_root_exists {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ bounded_height_framework.height_bound_algebraic_independence κ m J H ∧ aeval t H = 0

def teichmuller_expansion_identity (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν) (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n)
    (R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : witt_vector_family p (σ ⊕ ν) S) (y : witt_vector_family p ζ S),
    IsUnit ((aeval x D).coeff 0) → (∀ w, witt_vector_prefix_eq n (aeval x D * y w) (aeval x (b w))) →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ =
      (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y R

def main_height_bound_property_number_field_height_closure (σ ν ζ φ : Type) (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (t : σ ⊕ ν → ℚ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ)
    (bi : Option φ → ν) (cls : Nat.Primes → φ) (M : ℤ), J₀ ≤ J →
    (∀ l, Height.logHeight₁ (t l) ≤ k * J) → bounded_height_framework.height_bound_algebraic_independence k Q J D → (∀ f w, bounded_height_framework.height_bound_algebraic_independence k
        Q J (b f w)) →
    aeval t D ≠ 0 → (∀ f, t (.inr (bi f)) ≠ 0) →
    (∀ (q : Nat.Primes) w, 0 ≤ padicValRat q (aeval t (b (some (cls q)) w) / aeval t D)) →
    (∀ w, Q * Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J) →
    J / k ≤ (∑ᶠ q : Nat.Primes,
        (padicValRat q (t (.inr (bi (some (cls q))))) : ℝ) * Real.log (q : ℕ)) -
      Real.log |(t (.inr (bi none)) : ℝ)| →
    M ≠ 0 → bounded_height_framework.negation_vector M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
      ∃ (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) (R : Option φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n),
        Q₀ ≠ 0 ∧ Q₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ ∀ f, R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧
            teichmuller_expansion_identity p n D (b f) (bi f) Q₀ (R f)) →
    small_height_root_exists κ m J fun l => t (.inl l)

def height_bound_existence_number_field_height_closure : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q, main_height_bound_property_number_field_height_closure σ ν ζ φ n k κ m J₀ Q

structure polynomial_system_data (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  sc_nnreal : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  substitution_preserves_property : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  off_diagonal_block : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  holds_scheme_height_bounds : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (substitution_preserves_property f i).Monic

namespace polynomial_system_data

variable {γ σ ν η ζ φ : Type} (𝒜 : polynomial_system_data γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)

def representable : Prop :=
  ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (mv_polynomial_eval_hom_number_field_height_closure c x 𝒜.D) →
    poly_eval_at_theta c x Θ 𝒜.W = 0 →
    IsUnit (poly_eval_at_theta c x Θ (Polynomial.derivative 𝒜.W)) ∧
      ∀ f i, poly_eval_at_theta c x (poly_eval_at_theta c x Θ (𝒜.sc_nnreal f i)) (𝒜.substitution_preserves_property f i) = 0

def witt_vector_evaluation_identity_witt_vector_root_evaluation (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n)
    (R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : witt_vector_family p (σ ⊕ ν) S) (Θ : WittVector p S)
    (Y : η → S) (Z : witt_vector_family p ζ S) (β : S), IsUnit ((mv_polynomial_eval_hom_number_field_height_closure c x 𝒜.D).coeff 0) →
    witt_vector_prefix_eq n (poly_eval_at_theta c x Θ 𝒜.W) 0 →
    (∀ i, (mv_polynomial_eval_hom_number_field_height_closure c x 𝒜.D).coeff 0 * Y i = (poly_eval_at_theta c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, witt_vector_prefix_eq n (mv_polynomial_eval_hom_number_field_height_closure c x 𝒜.D * Z i)
      (poly_eval_at_theta c x (poly_eval_at_theta c x Θ (𝒜.sc_nnreal f i)) (𝒜.off_diagonal_block f i))) →
    (mv_polynomial_eval_hom_number_field_height_closure c x 𝒜.D).coeff 0 * β = (poly_eval_at_theta c x Θ (𝒜.be f)).coeff 0 →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R

variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)

def embed_rationals_to_field (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] : σ ⊕ ν → L := fun l => (t l : L)

def lifted_rational_function (f : φ) (i : η) : L :=
  poly_eval_at_theta c (embed_rationals_to_field t L) ϑ (𝒜.y f i) / mv_polynomial_eval_hom_number_field_height_closure c (embed_rationals_to_field t L) 𝒜.D

def auxiliary_root_value (f : φ) : L :=
  poly_eval_at_theta c (embed_rationals_to_field t L) ϑ (𝒜.be f) / mv_polynomial_eval_hom_number_field_height_closure c (embed_rationals_to_field t L) 𝒜.D

def auxiliary_polynomial_eval (f : φ) (i : ζ) : L := poly_eval_at_theta c (embed_rationals_to_field t L) ϑ (𝒜.sc_nnreal f i)

def auxiliary_normalized_value (f : φ) (i : ζ) : L :=
  poly_eval_at_theta c (embed_rationals_to_field t L) (𝒜.auxiliary_polynomial_eval c t ϑ f i) (𝒜.off_diagonal_block f i) /
    mv_polynomial_eval_hom_number_field_height_closure c (embed_rationals_to_field t L) 𝒜.D

end polynomial_system_data

def main_theorem_statement_number_field_height_closure : Prop :=
  ∀ (δ n : ℕ), 0 < n → ∃ C : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν]
    [Fintype η] [Fintype ζ] [Fintype φ] (𝒜 : polynomial_system_data γ (σ ⊕ ν) η ζ φ) (infinite_place_coefficient_data k : ℕ), 0 < k →
    𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.substitution_preserves_property f i).natDegree ≤ δ) →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J →
      (∀ g, Q * bounded_height_framework.negation_vector (c g) ≤ J) → 𝒜.representable c → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
      mv_polynomial_eval_hom_number_field_height_closure c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.substitution_preserves_property f i).map (mv_polynomial_eval_hom_number_field_height_closure c t)).Separable) →
      M ≠ 0 → bounded_height_framework.negation_vector M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes)
        (cls : Nat.Primes → φ) (w : Nat.Primes → height_one_spectrum_number_field_height_closure L) (τ : L →+* ℂ),
        Nat.card (L ≃ₐ[ℚ] L) ≤ δ →
        (𝒜.W.map (mv_polynomial_eval_hom_number_field_height_closure c (polynomial_system_data.embed_rationals_to_field t L))).Splits →
        (∀ f i, ((𝒜.substitution_preserves_property f i).map (mv_polynomial_eval_hom_number_field_height_closure c (polynomial_system_data.embed_rationals_to_field t L))).Splits) →
        poly_eval_at_theta c (polynomial_system_data.embed_rationals_to_field t L) ϑ 𝒜.W = 0 →
        (∀ f, 𝒜.auxiliary_root_value c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) →
        ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, prime_in_valuation_ideal (w q) q ∧ (∀ i, (w q).valuation L (𝒜.lifted_rational_function c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.auxiliary_normalized_value c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.holds_scheme_height_bounds (cls q) = false → δ < (q : ℕ) ∧
            ∀ i, fixed_by_isometries (w q) (𝒜.auxiliary_polynomial_eval c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.lifted_rational_function c t ϑ 𝒜.inf i)‖) ≤ J) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.auxiliary_normalized_value c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (valuation_ratio (w q) q (𝒜.auxiliary_root_value c t ϑ (cls q)) - 1 -
            if 𝒜.holds_scheme_height_bounds (cls q) then (C * (infinite_place_coefficient_data + 1) : ℝ) else 0) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝒜.auxiliary_root_value c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n)
            (R : φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ ∀ f, R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧
              R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (Sum.elim 0 1) infinite_place_coefficient_data ∧ 𝒜.witt_vector_evaluation_identity_witt_vector_root_evaluation c p n f Q₀ (R f)) →
        small_height_root_exists κ m J fun l => t (.inl l)

structure recursive_system_structure (γ : Type) (s : ℕ) (Φ B : Type) where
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
  lattice_elem_from_scalars : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  relfinrank_le_poly_degree : ∀ β, rk β ≤ s
  adjoin_single_finite_dim_le_degree : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i

namespace recursive_system_structure

variable {γ Φ B : Type} {s : ℕ} (𝓜 : recursive_system_structure γ s Φ B) (c : γ → ℤ)

def option_elim_map_recursive_system_solution {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S :=
  fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)

def representable : Prop :=
  ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S), IsUnit (mv_polynomial_eval_hom_number_field_height_closure c T 𝓜.dl) →
    poly_eval_at_theta c T Θ 𝓜.W = 0 →
    (∀ f, mv_polynomial_eval_hom_number_field_height_closure c T 𝓜.dl * v f = poly_eval_at_theta c T Θ (𝓜.el f)) →
    IsUnit (poly_eval_at_theta c T Θ (Polynomial.derivative 𝓜.W)) ∧
    (∀ f, v f * v (𝓜.inv f) = 1 ∧
      poly_eval_at_theta c T (poly_eval_at_theta c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.lattice_elem_from_scalars 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, mv_polynomial_eval_hom_number_field_height_closure c (𝓜.option_elim_map_recursive_system_solution v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * mv_polynomial_eval_hom_number_field_height_closure c (𝓜.option_elim_map_recursive_system_solution v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) *
          mv_polynomial_eval_hom_number_field_height_closure c (𝓜.option_elim_map_recursive_system_solution v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.lattice_elem_from_scalars β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.lattice_elem_from_scalars (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

variable {L : Type} [Field L] [NumberField L]

def tensor_table_evaluate (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  poly_eval_at_theta c (fun i => (t i : L)) ϑ (𝓜.el f) / mv_polynomial_eval_hom_number_field_height_closure c (fun i => (t i : L)) 𝓜.dl

open Classical in
def valuation_indicator_recursive_system_solution (t : Fin s → ℚ) (ϑ : L) (w : height_one_spectrum_number_field_height_closure L) (β : B) : ℝ :=
  if ∀ i, w.valuation L (𝓜.tensor_table_evaluate c t ϑ (𝓜.fr β i)) = 1 then 0 else 1

end recursive_system_structure

def auxiliary_theorem_statement : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : recursive_system_structure γ s Φ B) (k : ℕ),
    0 < s → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J →
      (∀ g, Q * bounded_height_framework.negation_vector (c g) ≤ J) → 𝓜.representable c → (∀ i, Height.logHeight₁ (t i) ≤ k * J) →
      mv_polynomial_eval_hom_number_field_height_closure c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (mv_polynomial_eval_hom_number_field_height_closure c t)).Separable) →
      E ≠ 0 → Q * bounded_height_framework.negation_vector E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → height_one_spectrum_number_field_height_closure L)
        (β : Nat.Primes → B) (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k →
        (𝓜.W.map (mv_polynomial_eval_hom_number_field_height_closure c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (mv_polynomial_eval_hom_number_field_height_closure c fun i => (t i : L))).Splits) →
        poly_eval_at_theta c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, prime_in_valuation_ideal (w q) q ∧
          (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, fixed_by_isometries (w q) (𝓜.tensor_table_evaluate c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (valuation_ratio (w q) q (𝓜.tensor_table_evaluate c t ϑ (𝓜.lattice_elem_from_scalars (β q))) -
            𝓜.valuation_indicator_recursive_system_solution c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.tensor_table_evaluate c t ϑ (𝓜.lattice_elem_from_scalars βi))‖ →
        small_height_root_exists κ m J t

end multivariate_polynomial_homogeneous.number_field_height_closure
