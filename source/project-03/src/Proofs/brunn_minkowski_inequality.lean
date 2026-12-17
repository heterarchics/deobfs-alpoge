module
public import Proofs.lattice_point_exponential_sum

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.brunn_minkowski_lattice
open Finset NumberField IsDedekindDomain

section specialization_many_roots
variable {K ι : Type} [Fintype ι]

def top_val (b : K → ℝ) (Y : Finset K) : ℝ := ∑ u ∈ Y, b u ^ 2

def total_sum_of_squares (b : ι → K → ℝ) (Y : Finset K) : ℝ := ∑ i, top_val (b i) Y

def action_2 (b : ι → K → ℝ) (Z : Finset (ι → K)) : ℝ := ∑ z ∈ Z, ∏ i, b i (z i)

def greedy_marginal_property (A : Finset K) (b : ι → K → ℝ) : Prop := ∀ i, (∀ u, 0 ≤ b i u) ∧ top_val (b i) A ≤ 1

def integral_covering_lifting (A : Finset K) (Z : Finset (ι → K)) (L : ℝ) : Prop :=
  ∀ b : ι → K → ℝ, (∀ i u, 0 ≤ b i u) → action_2 b Z ≤ L * ∏ i, √(top_val (b i) A)

variable [AddCommGroup K]

def zero_sum_selection (A : Finset K) (Z : Finset (ι → K)) : Prop := ∀ z ∈ Z, (∀ i, z i ∈ A) ∧ ∑ i, z i = 0

def height_bounded_by (n : ℕ) (A : Finset K) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ Z : Finset (ι → K), zero_sum_selection A Z → integral_covering_lifting A Z M

open Classical in
def restricted_product_sum (A : Finset K) (b : ι → K → ℝ) (s : K) : ℝ :=
  action_2 b {x ∈ Fintype.piFinset fun _ => A | ∑ i, x i = s}

def nonvanishing_partial_sums_brunn_minkowski_lattice (l : ℕ) (z : ι → K) : Prop := ∀ τ : Finset ι, #τ = l → ∑ i ∈ τ, z i ≠ 0

end specialization_many_roots

def discrepancy_weighted_sum {α C : Type} [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (u u' : α) : ℝ := ∑ c with χ c u ≠ χ c u', ω c

def fourier_coefficient_2d (f : ℝ → ℝ → ℂ) (ξ : ℤ × ℤ) : ℂ := ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
  f x y * Complex.exp (-(2 * Real.pi * Complex.I * (ξ.1 * x + ξ.2 * y)))

variable {K : Type} [Field K]

def valuation_log_val (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) : ℤ := -WithZero.log (v x)

def local_contribution (v : Valuation K (WithZero (Multiplicative ℤ))) (t t' : K) : ℤ :=
  max 0 (max (valuation_log_val v (t - 1)) (valuation_log_val v (t' - 1)))

structure height_one_spectrum_data (K : Type) [Field K] : Type 1 where
  P : Type
  [fintype : Fintype P]
  val : P → Valuation K (WithZero (Multiplicative ℤ))
  w : P → ℝ
  w_nonneg : ∀ p, 0 ≤ w p
  map_stab : K →+* K
  Γ : Set K
  uniform_avg_unit : ∀ u ∈ Γ, u * map_stab u = 1
  div_mem : ∀ u ∈ Γ, ∀ u' ∈ Γ, u / u' ∈ Γ

attribute [instance] height_one_spectrum_data.fintype

namespace height_one_spectrum_data
variable (X : height_one_spectrum_data K)

def size (u : K) : ℝ := ∑ p, (|valuation_log_val (X.val p) u| : ℤ) * X.w p

def computable_list_length_computable_function_closure_5 {ι : Type} [Fintype ι] (z : ι → K) : ℝ := ∑ i, X.size (z i)

def lift_to_QD {ι : Type} [Fintype ι] (o : K) (z : ι → K) : ℝ := ∑ i, X.size (z i / o)

open Classical in
def power_param (S : Finset X.P) (σ u : K) (p : X.P) : ℤ :=
  local_contribution (X.val p) (u / σ) (u * X.map_stab σ) -
    if p ∉ S ∧ valuation_log_val (X.val p) σ = 0 ∧ valuation_log_val (X.val p) (X.map_stab σ) = 0 ∧
      (valuation_log_val (X.val p) u ≠ 0 ∨ local_contribution (X.val p) (u / σ) (u * X.map_stab σ) ≠ 0) then 1 else 0

def multivariate_eval (S : Finset X.P) (σ u : K) : ℝ := ∑ p, X.power_param S σ u p * X.w p

open Classical in
def pair_indicator_product {ι : Type} (S : Finset X.P) (I : Finset ι) (z : ι → K) : ℝ :=
  ∑ p with p ∉ S ∧ ∀ i ∈ I, valuation_log_val (X.val p) (z i) ≠ 0, X.w p

def dyadic_shell_filter (A : Finset K) (r : ℕ) (V : ℝ) : Finset K := {u ∈ A | V ≤ r * X.size u ∧ X.size u < 2 * V}

def bounded_family_operations (q B : ℕ) : Prop := (∀ U : Finset K, (∀ u ∈ U, u ∈ X.Γ ∧ X.size u ≤ q) → #U ≤ B) ∧
  ∀ (V : ℝ) (S : Finset X.P) (ι : Type) (τ : Finset ι) (z : ι → K) (U : Finset K), 1 ≤ V → ∑ p ∈ S, X.w p ≤ q * V →
    #τ ≤ q → (∀ i ∈ τ, z i ∈ X.Γ ∧ X.size (z i) ≤ 2 * V) → ∑ i ∈ τ, z i ≠ 0 →
    (∀ u ∈ U, u ∈ X.Γ ∧ X.size u ≤ 2 * V ∧ (u = ∑ i ∈ τ, z i ∨ V ≤ q * X.multivariate_eval S (∑ i ∈ τ, z i) u)) → #U ≤ B

structure graded_ring_data (A : Finset K) (l q B : ℕ) (M M₀ : ℝ) : Prop where
  mem : ∀ u ∈ A, u ∈ X.Γ
  neg : ∀ u ∈ A, -u ∈ A
  two_le : 2 ≤ l
  bound : height_bounded_by (2 * l) A M
  lower : height_bounded_by (2 * l - 2) A M₀
  lower_bound_on_true_count : X.bounded_family_operations q B

end height_one_spectrum_data

def conjunction_of_bounds (n ρ r t q : ℕ) : Prop := 0 < ρ ∧ 4 * ρ * n ^ 5 * 2 ^ n ≤ r ∧ 0 < t ∧ 2 * n * t ^ 2 ≤ q ∧ r ≤ q

def upper_bound_exponential_bound (n r t B : ℕ) (M M₀ : ℝ) : ℝ := 2 * n ^ 3 * r / t * M + n ^ 3 * 2 ^ n * √(B * M₀ * M)

def local_height_weight [NumberField K] (p : HeightOneSpectrum (𝓞 K)) : ℝ := Real.log (Ideal.absNorm p.asIdeal)

def number_field_height_data [NumberField K] (map_stab : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))) : height_one_spectrum_data K where
  P := Q
  val p := p.1.valuation K
  w p := local_height_weight p.1
  w_nonneg _ := Real.log_natCast_nonneg _
  map_stab := map_stab
  Γ := {u | u * map_stab u = 1 ∧ (∀ v : InfinitePlace K, v u = 1) ∧ ∀ p ∉ Q, p.valuation K u = 1}
  uniform_avg_unit _ h := h.1
  div_mem u h u' h' := ⟨by rw [map_div₀, div_mul_div_comm, h.1, h'.1, div_one],
    fun v => by rw [map_div₀, h.2.1, h'.2.1, div_one], fun p hp => by rw [map_div₀, h.2.2 p hp, h'.2.2 p hp, div_one]⟩

open Classical in
def weighted_height_inequality [NumberField K] {k : ℕ} (s a : K) (t : Fin k → K) (E : ℝ) : Prop :=
  ∀ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p ∉ Q, p.valuation K s = 1 ∧ ∀ j, p.valuation K (t j) = 1) →
    ∑ p ∈ Q, ((∑ j, local_contribution (p.valuation K) (t j) (a * t j)) - if p.valuation K s ≠ 1 ∨ ∃ j,
      p.valuation K (t j) ≠ 1 ∨ local_contribution (p.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) * local_height_weight p ≤ E

def log_height_sum [NumberField K] {k : ℕ} (s a : K) (t : Fin k → K) : ℝ := Height.logHeight₁ s + Height.logHeight₁ a +
  ∑ j, (Height.logHeight₁ (t j) + Height.logHeight₁ (t j - 1) + Height.logHeight₁ (a * t j - 1))

end valuation_height_bounds_3.brunn_minkowski_lattice
