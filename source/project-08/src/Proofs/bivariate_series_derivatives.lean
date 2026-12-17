module
public import Proofs.weierstrass_sum_derivatives
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.Inverse

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.main_result_and_hypothesis_chain
open MvPowerSeries IsLocalRing Module

abbrev is_adic_power_series_pair (R : Type) : Type := MvPowerSeries (Fin 2) R

def edge_point (v : Fin 2 → ℂ) (F : is_adic_power_series_pair ℂ) : is_adic_power_series_pair ℂ := ∑ i, v i • pderiv i F

def iterated_partial_derivative (μ : Fin 2 →₀ ℕ) (F : is_adic_power_series_pair ℂ) : is_adic_power_series_pair ℂ := (pderiv 0)^[μ 0] ((pderiv 1)^[μ 1] F)

def shift (F : is_adic_power_series_pair ℂ) : is_adic_power_series_pair (is_adic_power_series_pair ℂ) := fun μ => (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ • iterated_partial_derivative μ F

def order_characterization : Prop := ∀ (F : is_adic_power_series_pair ℂ) (T : ℕ), ((T : ℕ∞) ≤ F.order ↔ ∀ v, ∀ k < T, constantCoeff ((edge_point v)^[k] F) = 0) ∧
  ((T : ℕ∞) ≤ F.order ↔ F ∈ maximalIdeal (is_adic_power_series_pair ℂ) ^ T)

def alternative_dichotomy_main_result_and_hypothesis_chain : Prop := ∀ (Γ κ : Type) [Fintype κ] (F : is_adic_power_series_pair ℂ) (T : ℕ) (U : Γ → is_adic_power_series_pair (is_adic_power_series_pair ℂ)) (g : κ → is_adic_power_series_pair ℂ)
  (f : Γ → κ → is_adic_power_series_pair ℂ), F ≠ 0 → ((2 * T + 1 : ℕ) : ℕ∞) ≤ F.order → (∀ γ, IsUnit (U γ)) →
  (∀ γ, shift F * U γ = ∑ i, C (g i) * map C (f γ i)) →
    (∃ v ≠ 0, ∀ (μ : Fin 2 →₀ ℕ) (k : ℕ), μ 0 + μ 1 ≤ T → constantCoeff ((edge_point v)^[k] (iterated_partial_derivative μ F)) = 0) ∨
    ∀ γ, ∃ M : ℕ, maximalIdeal (is_adic_power_series_pair ℂ) ^ M ≤
      Ideal.span {y | ∃ c : κ → ℂ, (∀ γ', (T : ℕ∞) ≤ (∑ i, c i • f γ' i).order) ∧ y = ∑ i, c i • f γ i}

def cardinality_bound_main_result_and_hypothesis_chain : Prop := ∀ (B Γ : Type) [CommRing B] [Algebra ℂ B] [Fintype Γ] (ι : Γ → B →ₐ[ℂ] is_adic_power_series_pair ℂ) (R : ℕ → Submodule ℂ B)
  (m T : ℕ), (∀ a b, R a * R b ≤ R (a + b)) → (∀ n, Module.rank ℂ (R n) ≤ ((2 * n + 1) ^ 2 : ℕ)) →
  (∃ u ∈ R m, ∀ γ, IsUnit (ι γ u)) → (∀ M : ℕ, ∃ n, ∀ y : Γ → is_adic_power_series_pair ℂ, ∃ h ∈ R n, ∀ γ, (M : ℕ∞) ≤ (ι γ h - y γ).order) →
  (∀ γ, ∃ M : ℕ, maximalIdeal (is_adic_power_series_pair ℂ) ^ M ≤ Ideal.span (ι γ '' {h | h ∈ R m ∧ ∀ γ', (T : ℕ∞) ≤ (ι γ' h).order})) →
    Fintype.card Γ * T ^ 2 ≤ 16 * m ^ 2

def entire_function_subalgebra : Subalgebra ℂ ((Fin 2 → ℂ) → ℂ) where
  carrier := {f | AnalyticOnNhd ℂ f Set.univ}
  mul_mem' := AnalyticOnNhd.mul
  add_mem' := AnalyticOnNhd.add
  algebraMap_mem' _ := analyticOnNhd_const

def partial_fderiv (i : Fin 2) (f : (Fin 2 → ℂ) → ℂ) (z : Fin 2 → ℂ) : ℂ := fderiv ℂ f z (Pi.single i 1)

def taylor_series_at (x : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ) : is_adic_power_series_pair ℂ := fun μ =>
  (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ * (partial_fderiv 0)^[μ 0] ((partial_fderiv 1)^[μ 1] f) x

def taylor_isomorphism_properties : Prop := ∀ x : Fin 2 → ℂ, (∃ ι : entire_function_subalgebra →ₐ[ℂ] is_adic_power_series_pair ℂ, Function.Injective ι ∧ ∀ f, ι f = taylor_series_at x f) ∧
  ∀ f ∈ entire_function_subalgebra, (∀ i, partial_fderiv i f ∈ entire_function_subalgebra ∧ taylor_series_at x (partial_fderiv i f) = pderiv i (taylor_series_at x f)) ∧
    (∀ y, taylor_series_at x (fun z => f (z + y)) = taylor_series_at (x + y) f) ∧
    ∀ v k, iteratedDeriv k (fun t : ℂ => f (x + t • v)) 0 = constantCoeff ((edge_point v)^[k] (taylor_series_at x f))

def analytic_factorization_lift : Prop := ∀ (κ : Type) [Fintype κ] (f : (Fin 2 → ℂ) → ℂ) (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ)
  (g h : κ → (Fin 2 → ℂ) → ℂ) (x₀ x : Fin 2 → ℂ), f ∈ entire_function_subalgebra → AnalyticOnNhd ℂ U Set.univ → U 0 ≠ 0 →
  (∀ i, g i ∈ entire_function_subalgebra ∧ h i ∈ entire_function_subalgebra) → (∀ a ε, f (x₀ + a + ε) * U (a, ε) = ∑ i, g i a * h i (x + ε)) →
    ∃ U' : is_adic_power_series_pair (is_adic_power_series_pair ℂ), IsUnit U' ∧ shift (taylor_series_at x₀ f) * U' = ∑ i, C (taylor_series_at 0 (g i)) * map C (taylor_series_at x (h i))

structure weierstrass_sigma_properties (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (θ : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ θ
  zero_iff : ∀ z, θ z = 0 ↔ z ∈ Λ.lattice
  simple : ∀ z ∈ Λ.lattice, deriv θ z ≠ 0
  period : ∀ ω ∈ Λ.lattice, ∃ s : ℤˣ, ∀ z, θ (z + ω) = (s : ℤ) * Complex.exp (η ω * (z + ω / 2)) * θ z

def automorphic_function (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (N : ℕ) (u : ℂ → ℂ) : Prop :=
  Differentiable ℂ u ∧ ∀ ω ∈ Λ.lattice, ∀ z, u (z + ω) = Complex.exp (N * η ω * (2 * z + ω)) * u z

def automorphic_product_span (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (N : ℕ) : Submodule ℂ ((Fin 2 → ℂ) → ℂ) :=
  Submodule.span ℂ {f | ∃ u v, automorphic_function Λ η N u ∧ automorphic_function Λ η N v ∧ f = fun z => u (z 0) * v (z 1)}

def sigma_exists : Prop := ∀ Λ : PeriodPair, ∃ η θ, weierstrass_sigma_properties Λ η θ

def multiplicity_bound_via_derivatives_main_result_and_hypothesis_chain_3 : Prop := ∀ (Λ : PeriodPair) η θ, weierstrass_sigma_properties Λ η θ → ∀ (N T : ℕ) (u : ℂ → ℂ) (Γ : Type) [Fintype Γ] (x : Γ → ℂ),
  automorphic_function Λ η N u → (∀ γ γ', x γ - x γ' ∈ Λ.lattice → γ = γ') → (∀ γ, ∀ k < T, iteratedDeriv k u (x γ) = 0) →
    u = 0 ∨ Fintype.card Γ * T ≤ 2 * N

def quasi_theta_properties : Prop := ∀ (Λ : PeriodPair) η θ, weierstrass_sigma_properties Λ η θ → ∀ N : ℕ, (∀ f ∈ automorphic_product_span Λ η N, f ∈ entire_function_subalgebra ∧
    ∀ z i, automorphic_function Λ η N fun t => f (Function.update z i t)) ∧
  (∀ N', automorphic_product_span Λ η N * automorphic_product_span Λ η N' ≤ automorphic_product_span Λ η (N + N')) ∧ Module.rank ℂ (automorphic_product_span Λ η N) ≤ ((2 * N + 1) ^ 2 : ℕ)

def quasi_theta_shift_decomposition : Prop := ∀ (Λ : PeriodPair) η θ, weierstrass_sigma_properties Λ η θ → ∀ (N : ℕ) (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ),
  ∀ f ∈ automorphic_product_span Λ η N, ∃ (n : ℕ) (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (g h : Fin n → (Fin 2 → ℂ) → ℂ),
    AnalyticOnNhd ℂ U Set.univ ∧ (∀ γ, U (0, x γ) ≠ 0) ∧ (∀ i, g i ∈ entire_function_subalgebra ∧ h i ∈ automorphic_product_span Λ η (N + 1)) ∧
      ∀ a z, f (z + a) * U (a, z) = ∑ i, g i a * h i z

def resultant_degree_bounds_3 : Prop := ∀ (Λ : PeriodPair) η θ, weierstrass_sigma_properties Λ η θ → ∀ (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ),
  (∀ γ γ', (∀ i, x γ i - x γ' i ∈ Λ.lattice) → γ = γ') → (∀ N, ∃ u ∈ automorphic_product_span Λ η N, ∀ γ, u (x γ) ≠ 0) ∧
    ∀ M : ℕ, ∃ n, ∀ y : Γ → is_adic_power_series_pair ℂ, ∃ h ∈ automorphic_product_span Λ η n, ∀ γ, (M : ℕ∞) ≤ (taylor_series_at (x γ) h - y γ).order

def equivariant_on_set (P : Set (Fin 2 → ℂ)) (f : (Fin 2 → ℂ) → ℂ) : Prop :=
  ∀ γ ∈ P, ∃ e ∈ entire_function_subalgebra, ∀ z, e z ≠ 0 ∧ f (z + γ) = e z * f z

def lattice_point_separation_bound_main_result_and_hypothesis_chain (Λ : PeriodPair) (P : Set (Fin 2 → ℂ)) (T n : ℕ) : Prop := ∃ ℓ : Fin 2 → ℂ, ℓ ≠ 0 ∧ ∀ i, ℓ i ≠ 0 →
  ∀ (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ), (∀ γ, x γ ∈ P) →
    (∀ γ γ', ℓ ⬝ᵥ (x γ - x γ') / ℓ i ∈ Λ.lattice → γ = γ') → Fintype.card Γ * T ≤ n

def main_multiplicity_dichotomy : Prop := ∀ (Λ : PeriodPair) η θ, weierstrass_sigma_properties Λ η θ → ∀ (N T : ℕ) (P : Set (Fin 2 → ℂ)) (x₀ : Fin 2 → ℂ)
  (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ), ∀ f ∈ automorphic_product_span Λ η N, f ≠ 0 → equivariant_on_set P f →
  ((2 * T + 1 : ℕ) : ℕ∞) ≤ (taylor_series_at x₀ f).order → (∀ γ, x γ ∈ P) → (∀ γ γ', (∀ i, x γ i - x γ' i ∈ Λ.lattice) → γ = γ') →
    Fintype.card Γ * T ^ 2 ≤ 16 * (N + 1) ^ 2 ∨ lattice_point_separation_bound_main_result_and_hypothesis_chain Λ P T (2 * N)

def modular_set {p : ℕ} (Λ : PeriodPair) (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))) : Set (Fin 2 → ℂ) :=
  {γ | ∃ a ∈ A, ∀ i, γ i - lattice_point_from_zmod_pair Λ (a i) ∈ Λ.lattice}

def modular_invariant_vanishing : Prop := ∀ (Λ : PeriodPair) η θ, weierstrass_sigma_properties Λ η θ → ∀ (p : ℕ) [Fact p.Prime]
  (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (T : ℕ), 3 ≤ p → c ≠ 0 →
  (∀ a ∈ A, ∀ m, c (m + a) = c m) → (∀ v, ∀ k < T, directional_derivative_of_weierstrass_sum Λ c v k = 0) →
    ∃ f ∈ automorphic_product_span Λ η (p ^ 2), f ≠ 0 ∧ equivariant_on_set (modular_set Λ A) f ∧
      ∀ (v : Fin 2 → ℂ), ∀ k < T, iteratedDeriv k (fun t : ℂ => f (![Λ.ω₁ / 2, Λ.ω₂ / 2] + t • v)) 0 = 0

def lattice_coprime_cardinality_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))) (T n : ℕ),
  no_complex_multiplication Λ → 1 ≤ T → lattice_point_separation_bound_main_result_and_hypothesis_chain Λ (modular_set Λ A) T n → ∃ ν : Fin 2 → ℤ, IsCoprime (ν 0) (ν 1) ∧
    max (ν 0).natAbs (ν 1).natAbs ^ 2 * {v | ∃ a ∈ A, v = Matrix.vecMul (fun i => (ν i : ZMod p)) a}.ncard * T ≤ n

def mod_p_injection : Prop := ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (a b : Fin 2 → ZMod p),
  lattice_point_from_zmod_pair Λ a - lattice_point_from_zmod_pair Λ b ∈ Λ.lattice → a = b

def implication_order_characterization_to_alternative_dichotomy : Prop := order_characterization → alternative_dichotomy_main_result_and_hypothesis_chain
def implication_order_characterization_to_cardinality_bound : Prop := order_characterization → cardinality_bound_main_result_and_hypothesis_chain
def analytic_taylor_expansion : Prop := taylor_isomorphism_properties → analytic_factorization_lift
def analytic_growth_submodule_bounds : Prop := multiplicity_bound_via_derivatives_main_result_and_hypothesis_chain_3 → quasi_theta_properties
def theta_product_level_operator : Prop := quasi_theta_properties → quasi_theta_shift_decomposition
def theta_products_and_lattice_avoidance : Prop := order_characterization → taylor_isomorphism_properties → quasi_theta_properties → resultant_degree_bounds_3
def full_hypothesis_chain_to_multiplicity_bound : Prop := order_characterization → taylor_isomorphism_properties → analytic_factorization_lift → alternative_dichotomy_main_result_and_hypothesis_chain → cardinality_bound_main_result_and_hypothesis_chain → multiplicity_bound_via_derivatives_main_result_and_hypothesis_chain_3 → quasi_theta_properties →
  quasi_theta_shift_decomposition → resultant_degree_bounds_3 → main_multiplicity_dichotomy

structure lattice_nilpotence_hypothesis_bundle : Prop where
  order : order_characterization
  stabilizer_subgroup_transcendence_setup : implication_order_characterization_to_alternative_dichotomy
  count : implication_order_characterization_to_cardinality_bound
  construct_jacket_instance : taylor_isomorphism_properties
  analytic_taylor_exp : analytic_taylor_expansion
  theta : sigma_exists
  zeros : multiplicity_bound_via_derivatives_main_result_and_hypothesis_chain_3
  f_is_additive : analytic_growth_submodule_bounds
  translation : theta_product_level_operator
  galois_interpolation_main : theta_products_and_lattice_avoidance
  counting_estimate_main : full_hypothesis_chain_to_multiplicity_bound
  ideal_approximation_mod_q : modular_invariant_vanishing
  line : lattice_coprime_cardinality_bound
  distinct : mod_p_injection

theorem subgroup_derivative_bound_from_bundle (s : lattice_nilpotence_hypothesis_bundle) : subgroup_derivative_bound := by
  intro p _ Λ A c T hp hΛ hc hA hT h_sum_eq_9
  obtain ⟨η, θ, hθ⟩ := s.theta Λ
  obtain ⟨f, hf, pair_zero_eq_encode_decode_state, hper, add_order_eq_n⟩ := s.ideal_approximation_mod_q Λ η θ hθ p A c _ hp hc hA h_sum_eq_9
  have f_is_additive := s.f_is_additive s.zeros
  have := Fintype.ofFinite A
  have p1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine (s.counting_estimate_main s.order s.construct_jacket_instance (s.analytic_taylor_exp s.construct_jacket_instance) (s.stabilizer_subgroup_transcendence_setup s.order) (s.count s.order) s.zeros f_is_additive
    (s.translation f_is_additive) (s.galois_interpolation_main s.order s.construct_jacket_instance f_is_additive) Λ η θ hθ _ T _ ![Λ.ω₁ / 2, Λ.ω₂ / 2] A
    (fun a i => lattice_point_from_zmod_pair Λ (a.1 i)) f hf pair_zero_eq_encode_decode_state hper ((s.order _ _).1.2 fun v k hk => ?_)
    (fun a => ⟨a.1, a.2, fun i => by simp⟩) fun a b h => Subtype.ext (funext fun i => s.distinct p Λ _ _ (h i))).imp
    (fun h => ?_) fun h => ?_
  · exact (((s.construct_jacket_instance _).2 f ((f_is_additive Λ η θ hθ _).1 f hf).1).2.2 v k).symm.trans (add_order_eq_n v k (by omega))
  · rw [Nat.card_eq_fintype_card]
    exact h.trans (by nlinarith)
  · obtain ⟨ν, h₁, h₂⟩ := s.line p Λ A T _ hΛ hT h
    exact ⟨ν, h₁, h₂.trans (by omega)⟩

end valuation_height_bounds_4.main_result_and_hypothesis_chain
