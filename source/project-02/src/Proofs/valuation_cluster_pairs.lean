import Mathlib

noncomputable section

open Polynomial Finset
open scoped Classical

namespace bounded_height_framework.valuation_algebraic_dependence_2

structure place_type_measure_minkowski_constructions (K : Type) [Field K] where
  ord : K → ℤ
  π : K
  pi_ne_zero_iff_eventually_ne_zero : π ≠ 0
  ord_pi_eq_one : ord π = 1
  zero : ord 0 = 0
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → ord (a * b) = ord a + ord b
  add : ∀ a b, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (ord a) (ord b) ≤ ord (a + b)
  nat : ∀ n : ℕ, n ≠ 0 → ord (n : K) = 0

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K]

namespace place_type_measure_minkowski_constructions

variable (v : place_type_measure_minkowski_constructions K)

def valuation_le_pred (n : ℤ) (a : K) : Prop := a = 0 ∨ n ≤ v.ord a

def sup_det_log_bound (a : K) : ℤ := max 0 (-v.ord a)

def taylor_coefficient_valuation_bound (c : K) (l n : ℤ) (h : K[X]) : Prop := ∀ j : ℕ, v.valuation_le_pred (n - j * l) ((taylor c h).coeff j)

def mk_word (I : Finset K) (c : K) (l : ℤ) : Finset K := I.filter fun x => v.valuation_le_pred l (x - c)

def pairwise_ord_bounded (I : Finset K) (ρ σ : ℤ) : Prop := ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ρ ≤ v.ord (x - y) ∧ v.ord (x - y) ≤ σ

def cluster_pairs (I : Finset K) (ρ σ : ℤ) : Finset (ℤ × Finset K) :=
  ((Ioc ρ σ ×ˢ I).image fun p => (p.1, v.mk_word I p.2 p.1)).filter fun E => 2 ≤ #E.2

def is_cluster_center (I : Finset K) (ρ : ℤ) (c : K) (l : ℤ) : Prop := c ∈ I ∧ ρ ≤ l ∧ 2 ≤ #(v.mk_word I c l)

def up (I : Finset K) (ρ : ℤ) (μ : ℤ × Finset K → ℤ) (c : K) (l : ℤ) : ℤ := ∑ i ∈ Ioc ρ l, μ (i, v.mk_word I c i)

def span_closed (I : Finset K) : ℕ := (I ×ˢ I).sup fun p => (v.ord (p.1 - p.2)).natAbs

def T (k : Type) [Field k] [Algebra k K] : Set (Derivation k K K) := {e | ∀ a, v.valuation_le_pred 0 a → v.valuation_le_pred 0 (e a)}

def Over [Algebra K L] (V : ValuationSubring L) : Prop := ∀ a : K, algebraMap K L a ∈ V ↔ v.valuation_le_pred 0 a

end place_type_measure_minkowski_constructions

def wt (c : ℝ) (n j : ℕ) : ℝ := if 2 ≤ j ∧ j < n then j * (n + 1 - j) / n - c else 0

def place_type_measure_minkowski_constructions.F (v : place_type_measure_minkowski_constructions K) (c : ℝ) (I : Finset K) : ℝ := ∑ E ∈ v.cluster_pairs I (-v.span_closed I) (v.span_closed I), wt c #I #E.2

inductive poly_functional : ℕ → (Derivation k K K → K) → Prop
  | const (a : K) : poly_functional 0 fun _ => a
  | lin (x : K) : poly_functional 1 fun e => e x
  | zero (n : ℕ) : poly_functional n fun _ => 0
  | add {n : ℕ} {f g : Derivation k K K → K} : poly_functional n f → poly_functional n g → poly_functional n fun e => f e + g e
  | mul {m n : ℕ} {f g : Derivation k K K → K} : poly_functional m f → poly_functional n g → poly_functional (m + n) fun e => f e * g e

def option_bool_fin_pair_type (k : Type) [Field k] [Algebra k L] (V : ValuationSubring L) : Submodule V Ω[L⁄k] :=
  Submodule.span V (Set.range fun a : L => a⁻¹ • KaehlerDifferential.D k L a)

def algebraic_dependence_criterion_valuation_algebraic_dependence_2 : Prop := ∀ (k L Λ : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype Λ] (τ : Λ → Ω[L⁄k]) (m : ℕ)
  (s : L) (y : Option Λ → L), (⊤ : IntermediateField k L).FG → LinearIndependent L τ → 1 ≤ m → s ≠ 0 →
  (∀ V : ValuationSubring L, (∀ a, algebraMap k L a ∈ V) → ∃ c : Λ → L, (∀ i, c i ≠ 0 ∧ (c i)⁻¹ • τ i ∈ option_bool_fin_pair_type k V) ∧
    s * ∏ i, c i ^ m ∈ V ∧ ∀ j, (s * ∏ i, c i ^ m) * y j ∈ V) → ¬ AlgebraicIndependent k y

def place_type_measure_minkowski_constructions.norm_bound_term (v : place_type_measure_minkowski_constructions K) (Z : Finset K) : ℝ := ∑ z ∈ Z, (v.sup_det_log_bound z : ℝ)

variable (k) in
structure Flat (Z : Finset K) (γ : place_type_measure_minkowski_constructions K → ℕ) (𝒱 : Set (place_type_measure_minkowski_constructions K)) : Prop where
  bdd : ∀ a : K, ∃ M : ℤ, ∀ v ∈ 𝒱, |v.ord a| ≤ M
  dual : ∀ v ∈ 𝒱, ∀ w : Ω[K⁄k], (∀ e ∈ v.T k, v.valuation_le_pred 0 (e.liftKaehlerDifferential w)) →
    ∃ (n : ℕ) (a b : Fin n → K), (∀ i, v.valuation_le_pred 0 (a i) ∧ v.valuation_le_pred 0 (b i)) ∧ w = ∑ i, a i • KaehlerDifferential.D k K (b i)
  to_function : ∀ (N : ℕ) (Δ : Derivation k K K → K), poly_functional N Δ → (∃ e, Δ e ≠ 0) → ∀ η : ℝ, 0 < η → ∃ (u : K) (M : ℕ), u ≠ 0 ∧ 1 ≤ M ∧
    ∀ v ∈ 𝒱, ∃ e ∈ v.T k, Δ e ≠ 0 ∧ (v.ord (Δ e) : ℝ) ≤ v.ord u / M + N * γ v + η * v.norm_bound_term Z
  fib : ∀ S : Finset K, ∃ k' : IntermediateField k K, (∃ z ∈ Z, Transcendental k' z) ∧
    ∀ V : ValuationSubring K, (∀ a ∈ k', a ∈ V) → (∀ a ∈ S, a ∈ V) ∨ ∃ v ∈ 𝒱, v.Over V

end bounded_height_framework.valuation_algebraic_dependence_2
