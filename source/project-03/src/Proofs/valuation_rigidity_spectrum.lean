module
public import Proofs.core_property_smoothness
public import Proofs.diophantine_height_bounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.Core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField IsDedekindDomain

abbrev well_typed_assignment (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
def valuation_log_val (w : well_typed_assignment L) (y : L) : ℤ := -WithZero.log (w.valuation L y)
def Over (w : well_typed_assignment L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
def normalized_valuation_ratio_core_diophantine_approximation (w : well_typed_assignment L) (q : ℕ) (y : L) : ℝ := (valuation_log_val w y : ℝ) / (valuation_log_val w (q : L) : ℝ)
def galois_ramification_condition (w : well_typed_assignment L) (g : L ≃ₐ[ℚ] L) : Prop := ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1
def valuation_rigid_element_core_diophantine_approximation (w : well_typed_assignment L) (y : L) : Prop := ∀ g, galois_ramification_condition w g → g y = y
end

def mv_eval_with_integer_and_ring_vars {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
def eval_mod_p {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (mv_eval_with_integer_and_ring_vars c x) Θ
def witt_vector_truncation_agreement_core_diophantine_approximation {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
def uniform_shift_bound_section_bundle_quotient {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ height_bound_algebraic_independence κ m J H ∧ aeval t H = 0

def coefficient_identity_mod_p (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) (R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p (σ ⊕ ν) S) (y : tree_truncation_data p ζ S),
    IsUnit ((aeval x D).coeff 0) → (∀ w, witt_vector_truncation_agreement_core_diophantine_approximation n (aeval x D * y w) (aeval x (b w))) →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ = (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y R
def core_main_condition (σ ν ζ φ : Type) (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (t : σ ⊕ ν → ℚ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
    (cls : Nat.Primes → φ) (M : ℤ), J₀ ≤ J → (∀ l, Height.logHeight₁ (t l) ≤ k * J) → height_bound_algebraic_independence k Q J D → (∀ f w, height_bound_algebraic_independence k Q J (b f w)) →
    aeval t D ≠ 0 → (∀ f, t (.inr (bi f)) ≠ 0) →
    (∀ (q : Nat.Primes) w, 0 ≤ padicValRat q (aeval t (b (some (cls q)) w) / aeval t D)) →
    (∀ w, Q * Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J) →
    J / k ≤ (∑ᶠ q : Nat.Primes, (padicValRat q (t (.inr (bi (some (cls q))))) : ℝ) * Real.log (q : ℕ)) -
      Real.log |(t (.inr (bi none)) : ℝ)| →
    M ≠ 0 → negation_vector M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
      ∃ (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) (R : Option φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n), Q₀ ≠ 0 ∧
        Q₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ ∀ f, R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ coefficient_identity_mod_p p n D (b f) (bi f) Q₀ (R f)) →
    uniform_shift_bound_section_bundle_quotient κ m J fun l => t (.inl l)
def core_existence_statement : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q, core_main_condition σ ν ζ φ n k κ m J₀ Q

structure polynomial_data_structure (γ ι η ζ φ : Type) where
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
namespace polynomial_data_structure
variable {γ σ ν η ζ φ : Type} (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)
def adjoin_simple_condition : Prop := ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (mv_eval_with_integer_and_ring_vars c x 𝒜.D) → eval_mod_p c x Θ 𝒜.W = 0 →
  IsUnit (eval_mod_p c x Θ (Polynomial.derivative 𝒜.W)) ∧ ∀ f i, eval_mod_p c x (eval_mod_p c x Θ (𝒜.sc_nnreal f i)) (𝒜.substitution_preserves_property f i) = 0
def monic_homogeneous_degree_condition (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n)
    (R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p (σ ⊕ ν) S) (Θ : WittVector p S) (Y : η → S)
    (Z : tree_truncation_data p ζ S) (β : S), IsUnit ((mv_eval_with_integer_and_ring_vars c x 𝒜.D).coeff 0) → witt_vector_truncation_agreement_core_diophantine_approximation n (eval_mod_p c x Θ 𝒜.W) 0 →
    (∀ i, (mv_eval_with_integer_and_ring_vars c x 𝒜.D).coeff 0 * Y i = (eval_mod_p c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, witt_vector_truncation_agreement_core_diophantine_approximation n (mv_eval_with_integer_and_ring_vars c x 𝒜.D * Z i) (eval_mod_p c x (eval_mod_p c x Θ (𝒜.sc_nnreal f i)) (𝒜.off_diagonal_block f i))) →
    (mv_eval_with_integer_and_ring_vars c x 𝒜.D).coeff 0 * β = (eval_mod_p c x Θ (𝒜.be f)).coeff 0 →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R
variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)
def scaled_base_point (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] : σ ⊕ ν → L := fun l => (t l : L)
def evaluate_y_over_D (f : φ) (i : η) : L := eval_mod_p c (scaled_base_point t L) ϑ (𝒜.y f i) / mv_eval_with_integer_and_ring_vars c (scaled_base_point t L) 𝒜.D
def evaluate_be_over_D (f : φ) : L := eval_mod_p c (scaled_base_point t L) ϑ (𝒜.be f) / mv_eval_with_integer_and_ring_vars c (scaled_base_point t L) 𝒜.D
def a2_2 (f : φ) (i : ζ) : L := eval_mod_p c (scaled_base_point t L) ϑ (𝒜.sc_nnreal f i)
def evaluate_over_D (f : φ) (i : ζ) : L := eval_mod_p c (scaled_base_point t L) (𝒜.a2_2 c t ϑ f i) (𝒜.off_diagonal_block f i) / mv_eval_with_integer_and_ring_vars c (scaled_base_point t L) 𝒜.D
end polynomial_data_structure
def core_galois_main_statement : Prop :=
  ∀ (δ n : ℕ), 0 < n → ∃ C : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) (infinite_place_coefficient_data k : ℕ), 0 < k → 𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.substitution_preserves_property f i).natDegree ≤ δ) →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J → (∀ g, Q * negation_vector (c g) ≤ J) → 𝒜.adjoin_simple_condition c →
      (∀ l, Height.logHeight₁ (t l) ≤ k * J) → mv_eval_with_integer_and_ring_vars c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.substitution_preserves_property f i).map (mv_eval_with_integer_and_ring_vars c t)).Separable) →
      M ≠ 0 → negation_vector M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
        (w : Nat.Primes → well_typed_assignment L) (τ : L →+* ℂ), Nat.card (L ≃ₐ[ℚ] L) ≤ δ → (𝒜.W.map (mv_eval_with_integer_and_ring_vars c (polynomial_data_structure.scaled_base_point t L))).Splits →
        (∀ f i, ((𝒜.substitution_preserves_property f i).map (mv_eval_with_integer_and_ring_vars c (polynomial_data_structure.scaled_base_point t L))).Splits) → eval_mod_p c (polynomial_data_structure.scaled_base_point t L) ϑ 𝒜.W = 0 → (∀ f, 𝒜.evaluate_be_over_D c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.evaluate_y_over_D c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.evaluate_over_D c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.holds_scheme_height_bounds (cls q) = false → δ < (q : ℕ) ∧ ∀ i, valuation_rigid_element_core_diophantine_approximation (w q) (𝒜.a2_2 c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.evaluate_y_over_D c t ϑ 𝒜.inf i)‖) ≤ J) → (∀ i, Q * Real.log (max 1 ‖τ (𝒜.evaluate_over_D c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (normalized_valuation_ratio_core_diophantine_approximation (w q) q (𝒜.evaluate_be_over_D c t ϑ (cls q)) - 1 - if 𝒜.holds_scheme_height_bounds (cls q) then (C * (infinite_place_coefficient_data + 1) : ℝ) else 0) *
          Real.log (q : ℕ)) - Real.log ‖τ (𝒜.evaluate_be_over_D c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) (R : φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ ∀ f, R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧
              R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (Sum.elim 0 1) infinite_place_coefficient_data ∧ 𝒜.monic_homogeneous_degree_condition c p n f Q₀ (R f)) →
        uniform_shift_bound_section_bundle_quotient κ m J fun l => t (.inl l)

structure auxiliary_polynomial_system_height_bound_transcendence (γ : Type) (s : ℕ) (Φ B : Type) where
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
namespace auxiliary_polynomial_system_height_bound_transcendence
variable {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (c : γ → ℤ)
def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S := fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
def adjoin_simple_condition : Prop := ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S), IsUnit (mv_eval_with_integer_and_ring_vars c T 𝓜.dl) →
  eval_mod_p c T Θ 𝓜.W = 0 → (∀ f, mv_eval_with_integer_and_ring_vars c T 𝓜.dl * v f = eval_mod_p c T Θ (𝓜.el f)) →
  IsUnit (eval_mod_p c T Θ (Polynomial.derivative 𝓜.W)) ∧
  (∀ f, v f * v (𝓜.inv f) = 1 ∧ eval_mod_p c T (eval_mod_p c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
  (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.lattice_elem_from_scalars 𝓜.root) = ∏ i, T i ∧
  ∀ β ≠ 𝓜.root, mv_eval_with_integer_and_ring_vars c (𝓜.arg v β) (𝓜.P β) = 0 ∧ v (𝓜.u β) * mv_eval_with_integer_and_ring_vars c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
    v (𝓜.u' β) * mv_eval_with_integer_and_ring_vars c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
    v (𝓜.lattice_elem_from_scalars β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) = -(v (𝓜.lattice_elem_from_scalars (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
variable {L : Type} [Field L] [NumberField L]
def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  eval_mod_p c (fun i => (t i : L)) ϑ (𝓜.el f) / mv_eval_with_integer_and_ring_vars c (fun i => (t i : L)) 𝓜.dl
open Classical in
def sqrt_expression_nr (t : Fin s → ℚ) (ϑ : L) (w : well_typed_assignment L) (β : B) : ℝ := if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end auxiliary_polynomial_system_height_bound_transcendence
def core_height_bound_statement : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (k : ℕ), 0 < s → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J → (∀ g, Q * negation_vector (c g) ≤ J) → 𝓜.adjoin_simple_condition c →
      (∀ i, Height.logHeight₁ (t i) ≤ k * J) → mv_eval_with_integer_and_ring_vars c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (mv_eval_with_integer_and_ring_vars c t)).Separable) →
      E ≠ 0 → Q * negation_vector E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → well_typed_assignment L) (β : Nat.Primes → B)
        (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k → (𝓜.W.map (mv_eval_with_integer_and_ring_vars c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (mv_eval_with_integer_and_ring_vars c fun i => (t i : L))).Splits) → eval_mod_p c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, valuation_rigid_element_core_diophantine_approximation (w q) (𝓜.val c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (normalized_valuation_ratio_core_diophantine_approximation (w q) q (𝓜.val c t ϑ (𝓜.lattice_elem_from_scalars (β q))) - 𝓜.sqrt_expression_nr c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.val c t ϑ (𝓜.lattice_elem_from_scalars βi))‖ →
        uniform_shift_bound_section_bundle_quotient κ m J t

end bounded_height_framework.height_bound_implications.Core
