import Proofs.gauss_norm_height_bounds
import Proofs.mordell_weil_height_scheme
import Proofs.prime_variety_dimension

noncomputable section

namespace bounded_height_framework.scheme_height_bounds

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures MvPolynomial
open scoped Classical

def ht {ι : Type} [Finite ι] (a : ι → dual_algebraic_closure_Q) : ℝ := log_height_with_one fun o : Option ι => o.elim 1 a

abbrev up {E : Type} [Field E] [Algebra E dual_algebraic_closure_Q] (a : E) : dual_algebraic_closure_Q := algebraMap E dual_algebraic_closure_Q a

def is_rational_over (E : Type) [Field E] [Algebra E dual_algebraic_closure_Q] (a : dual_algebraic_closure_Q) : Prop := ∃ c : E, up c = a

structure Ext (E : Type) [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q] where
  inf : InfinitePlace E → AbsoluteValue dual_algebraic_closure_Q ℝ
  fin : FinitePlace E → AbsoluteValue dual_algebraic_closure_Q ℝ
  inf_eq : ∀ v (a : E), inf v (up a) = v a
  finite_homogeneous_polynomial_vanishing : ∀ v (a : E), fin v (up a) = v a

def Ext.sum_phi {E : Type} [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q] (T : Ext E) (φ : AbsoluteValue dual_algebraic_closure_Q ℝ → ℝ) : ℝ :=
  ∑ v, v.mult * φ (T.inf v) + ∑ᶠ v, φ (T.fin v)

structure integral_data (F K : Type) [Field F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] (n : ℕ) where
  ρ : (dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) →* (K ≃+* K)
  z : Fin 2 → K
  G : MvPolynomial (Fin 2) dual_algebraic_closure_Q
  aeval_intertwining : ∀ γ c, ρ γ (algebraMap dual_algebraic_closure_Q K c) = algebraMap dual_algebraic_closure_Q K (γ c)
  fix : ∀ γ i, ρ γ (z i) = z i
  half_module : smooth_proper_integral_curve.quadratic_extension_data n z G
  rat : ∀ m, is_rational_over F (G.coeff m)

variable {F K : Type} [Field F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] {n : ℕ} (C : integral_data F K n)

def integral_data.H : ℝ := ht fun m : C.G.support => C.G.coeff m

def integral_data.is_fixed (E : Type) [Field E] [Algebra E dual_algebraic_closure_Q] (φ : K) : Prop := ∀ γ, (∀ a : E, γ (up a) = up a) → C.ρ γ φ = φ

def weight_set (n₀ n₁ : ℕ) : Finset ℕ := {2, n₀, n₁, 2 * n₀ + n₁ - 1, 2 * n₀ + n₁ + 1}

def has_rational_expansion {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → dual_algebraic_closure_Q) (u : Fin r → Fin s → dual_algebraic_closure_Q) : Prop :=
  n' + r = s ∧ LinearIndependent dual_algebraic_closure_Q u ∧ LinearIndependent dual_algebraic_closure_Q (fun j i => aeval b (pderiv i (p j))) ∧
    ∀ j, aeval b (p j) = 0 ∧ ∀ a, ∑ i, u a i * aeval b (pderiv i (p j)) = 0

section

variable (g n₀ n₁ N₀ m : ℕ) (X : Frame dual_algebraic_closure_Q K) {s : ℕ} (b : Fin s → dual_algebraic_closure_Q) (e : ∀ w, Fin (dim g w) → K)

def local_weight_scheme_height_bounds {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k) (w : ℕ)
    (f : Fin r → K) (Q : Fin r → valuation_subring_data_reduced_basis_valuation k K) : ℝ :=
  v (Matrix.of fun i j => (Q j).val (f i)).det * ∏ j, (⨅ l, v ((Q j).val X.x - b l)) ^ w

structure MainHypothesis [NumberField F] (A₀ : ℝ) : Prop where
  branch : tower_solution X b
  card : degree_2 X + s ≤ N₀
  ne : ∀ i, b i ≠ 0
  upper_range_set_is_closed : ∀ (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) i, ∃ j, γ (b i) = b j
  rat : C.is_fixed F X.x ∧ ∀ w ∈ weight_set n₀ n₁, ∀ j, C.is_fixed F (e w j)
  height : ht b ≤ A₀ * (C.H + 1)
  of_target : ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (A₀ * (C.H + 1)) ∧ ∀ v : AbsoluteValue dual_algebraic_closure_Q ℝ,
    IsNonarchimedean v → v (N₀.factorial : dual_algebraic_closure_Q) = 1 → ∀ w ∈ weight_set n₀ n₁, witt_congruence_pair v X b w (e w) (-Real.log (v M))

def MainConclusion {r : ℕ} (u : Fin r → Fin s → dual_algebraic_closure_Q) (ε A : ℝ) : Prop := ∀ f : Fin (dim g m) → K,
  Submodule.span dual_algebraic_closure_Q (.range f) = X.R m 0 → ∃ Z : Finset dual_algebraic_closure_Q, ∀ (E : Type) [Field E] [NumberField E]
  [Algebra E dual_algebraic_closure_Q] (T : Ext E) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) E)
  (q : Fin g → E) (h : ℝ) (y l : AbsoluteValue dual_algebraic_closure_Q ℝ → ℝ), (∀ a ∈ Z, is_rational_over E a) →
  (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ weight_set n₀ n₁, (c ν w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c ν w i j)) ≤ h) →
  ht (fun ν => up (q ν)) ≤ h → (∀ a, ht (u a) ≤ h) →
  (Function.support fun v => y (T.fin v)).Finite → (Function.support fun v => l (T.fin v)).Finite →
  (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim g m) → valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, (∀ j, (Q j).upper_tail_sup 0 X.x) →
    Real.exp (l v) * local_weight_scheme_height_bounds v X b m f Q ≤ 1) →
  (∀ v, (2 * g - 2) * sup_det_log_bound (T.inf v) b u r ≤ y (T.inf v)) →
  (∀ v, (2 * g - 2) * sup_det_log_bound (T.fin v) b u r ≤ y (T.fin v) ∨ T.fin v (N₀.factorial : dual_algebraic_closure_Q) = 1 ∧ ∃ (ν : Fin g) (θ : ℝ),
    0 ≤ θ ∧ step_case (T.fin v) X b n₀ n₁ (fun w i => ∑ j, up (c ν w i j) • e w j) (up (q ν)) ν u 0 θ ∧
    (2 * g - 2) * (θ + sup_det_log_bound (T.fin v) b u r - sup_det_log_bound (T.fin v) b u 1) + 3 * ν * power_ring_hom (T.fin v) (up (q ν)) ≤ y (T.fin v)) →
    T.sum_phi l ≤ m * (m - 1) / 2 * T.sum_phi y + finrank ℚ E * (A + ε * h)

end

def galois_scheme_definitions : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] (C : integral_data F K n), genus_2 dual_algebraic_closure_Q K = g →
    ∃ (X : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q) (e : ∀ w, Fin (dim g w) → K), MainHypothesis C g n₀ n₁ N₀ X b e A₀ ∧
      ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → dual_algebraic_closure_Q), has_rational_expansion p b u → ∀ ε > 0,
        MainConclusion g n₀ n₁ N₀ m X b e u ε (A₀ * (C.H + 1) + A m s n' p ε)

section

variable (X : Frame dual_algebraic_closure_Q K)

def valuation_subring_iff_abs_val_le_one (V : ValuationSubring K) (v : AbsoluteValue dual_algebraic_closure_Q ℝ) : Prop := ∀ a, algebraMap dual_algebraic_closure_Q K a ∈ V ↔ v a ≤ 1

def element_has_weight_w_form (A : Set K) (w : ℕ) (φ : K) : Prop := ∃ c ∈ A, ∃ u, φ = c * (X.D u / u) ^ w

def special_place_condition [NumberField F] (g : ℕ) (l : FinitePlace F) (ν : ℕ) : Prop := ∃ (G : ∀ w, Fin (dim g w) → K)
  (T : Finset (Set K)), (∀ w ≥ 2, Submodule.span dual_algebraic_closure_Q (.range (G w)) = X.R w 0 ∧ ∀ j, C.is_fixed F (G w j)) ∧
  ∀ v : AbsoluteValue dual_algebraic_closure_Q ℝ, (∀ a : F, v (up a) ≤ 1 ↔ l a ≤ 1) →
    (∀ w ≥ 2, ∀ (a : Fin (dim g w) → dual_algebraic_closure_Q) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, valuation_subring_iff_abs_val_le_one V v ∧
      ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • G w j ∈ V) ∧
    ∀ V, valuation_subring_iff_abs_val_le_one V v → ∃ θ, θ ≠ 0 ∧ element_has_weight_w_form X V 1 θ ∧ (∀ w ≥ 2, ∀ j, G w j / θ ^ w ∈ V) ∧ ({φ ∈ V | C.is_fixed F φ} ∉ T →
      (∀ w ≥ 2, ∀ j, ∃ a, G w j / θ ^ w - algebraMap dual_algebraic_closure_Q K a ∈ V.nonunits) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → element_has_weight_w_form X V.nonunits 2 (G 2 j))

def trace_integral_bound (σ : dual_algebraic_closure_Q →+* ℂ) (m : ℕ) (φ : K) : Prop := ∀ (Y : Frame dual_algebraic_closure_Q K) (d p : Polynomial dual_algebraic_closure_Q) (i : ℕ),
  C.is_fixed F Y.x → 0 < i → Polynomial.aeval (AdjoinSimple.gen dual_algebraic_closure_Q Y.x) p =
    Algebra.trace dual_algebraic_closure_Q⟮Y.x⟯ K ((φ * (Y.D X.x * Polynomial.aeval Y.x d) ^ m) ^ i) →
    ∫⁻ T : ℂ, ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖d.eval₂ σ T‖ ^ 2) ≤ 1

end

def main_height_bound_scheme_height_bounds : Prop := ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ A : ℝ,
  ∀ (F E K : Type) [Field F] [NumberField F] [Algebra F dual_algebraic_closure_Q] [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q] [Field K]
    [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] (C : integral_data F K n) (X : Frame dual_algebraic_closure_Q K) (r : FinitePlace F →₀ ℕ) (N : ℕ) (s : Fin N → K)
    (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
    is_rational_over F ≤ is_rational_over E → finrank ℚ F ≤ d → genus_2 dual_algebraic_closure_Q K = g → C.is_fixed F X.x →
    (∀ l, 2 * g - 2 ≤ r l ∨ ∃ ν, special_place_condition C X g l ν ∧ 3 * ν ≤ r l) → (∀ j, C.is_fixed E (s j)) → LinearIndependent dual_algebraic_closure_Q s →
    Submodule.span dual_algebraic_closure_Q (.range s) = X.R m 0 →
    (∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : dual_algebraic_closure_Q →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) → trace_integral_bound C X σ m (∑ j, up (γ v i j) • s j)) →
    (∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue dual_algebraic_closure_Q ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
      valuation_subring_iff_abs_val_le_one V v' → element_has_weight_w_form X V m (∑ j, up (γ' v i j) • s j)) → {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite →
      ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det) ≤
        finrank ℚ E * (m ^ 2 / 2 * ((r.sum (fun l k => k * Real.log (Ideal.absNorm l.maximalIdeal.asIdeal)) +
          (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) / finrank ℚ F + ε * C.H) + A)

end bounded_height_framework.scheme_height_bounds
