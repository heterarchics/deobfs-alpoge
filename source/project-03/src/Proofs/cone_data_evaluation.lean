module
public import Proofs.gaussian_theta_index_types

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial NumberField Height Module height_bound_roth_theorem

section Data

variable {𝒞 : Cone} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L']

def Cone.cone_eval_map (𝒞 : Cone) (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') : 𝒞.θ ⊕ 𝒞.η → L' :=
  Sum.elim (fun a => algebraMap L L' (s * t a)) fun j => algebraMap L L' s ^ 𝒞.wt j * y j

def is_rational_linear_combination {K : Type} [Field K] {m : ℕ} (θ : K) (n : ℤ) (N : Fin m → ℤ) (α : K) : Prop :=
  α = ∑ k, ((N k : K) / n) * θ ^ (k : ℕ)

def monic_poly_with_rational_coeffs (m : ℕ) (n : ℤ) (N : Fin m → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ m + ∑ k : Fin m, Polynomial.C ((N k : ℚ) / n) * Polynomial.X ^ (k : ℕ)

variable (𝒞 L L') in
structure table_data where
  l_prime : L'
  sc_nnreal : L
  s : L
  G : L'
  A : 𝒞.Φ → L'

namespace table_data

variable (D : table_data 𝒞 L L')

def lift_to_away_den (t : 𝒞.θ → L) (y : 𝒞.η → L') : 𝒞.θ ⊕ 𝒞.η → L' := 𝒞.cone_eval_map D.s t y

def omega (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) : L' := aeval (D.lift_to_away_den t y) (𝒞.W f) / D.G

def moment_condition (g : ℕ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  IntermediateField.adjoin ℚ {D.l_prime} = ⊤ ∧ IntermediateField.adjoin ℚ {D.sc_nnreal} = ⊤ ∧ D.s ≠ 0 ∧
    D.G ≠ 0 ∧ ∑ f, D.A f * aeval (D.lift_to_away_den t y) (𝒞.W f) ^ g = D.G ^ g

def height_bound_condition_cone_data_arithmetic_conditions (C : ℝ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∀ φ : L' →+* ℂ, ‖φ D.l_prime‖ ≤ Real.exp C) ∧
  (∀ φ ψ : L' →+* ℂ, φ ≠ ψ → Real.exp (-C) ≤ ‖φ D.l_prime - ψ D.l_prime‖) ∧
  (∀ φ : L →+* ℂ, ‖φ D.sc_nnreal‖ ≤ Real.exp C) ∧
  (∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-C) ≤ ‖φ D.sc_nnreal - ψ D.sc_nnreal‖) ∧
  (∀ φ : L' →+* ℂ, (∃ a, Real.exp (-C) ≤ ‖φ (D.lift_to_away_den t y (Sum.inl a))‖) ∧
    ∀ v, ‖φ (D.lift_to_away_den t y v)‖ ≤ Real.exp C) ∧
  (∀ φ : L' →+* ℂ, (∃ f, Real.exp (-C) ≤ ‖φ (D.omega t y f)‖) ∧
    ∀ f, ‖φ (D.omega t y f)‖ ≤ Real.exp C) ∧
  ∀ (φ : L' →+* ℂ) f, ‖φ (D.A f)‖ ≤ Real.exp C

def integral_at_prime (q : ℕ) (α : L') : Prop :=
  ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → w.valuation L' α ≤ 1

def unimodular_at_prime {ι : Type} (q : ℕ) (v : ι → L') : Prop :=
  ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
    (∀ i, w.valuation L' (v i) ≤ 1) ∧ ∃ i, w.valuation L' (v i) = 1

def good_reduction_condition_cone_data_arithmetic_conditions (S : Finset ℕ) (c₀ : ℕ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∃ θ : 𝓞 L, D.sc_nnreal = θ ∧ ∀ q ∈ S, padicValNat q
    (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤ padicValNat q c₀) ∧
  (∃ θ : 𝓞 L', D.l_prime = θ ∧ ∀ q ∈ S, padicValNat q
    (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤ padicValNat q c₀) ∧
  ∀ q ∈ S, unimodular_at_prime q (fun a => D.lift_to_away_den t y (Sum.inl a)) ∧
    (∀ j, integral_at_prime q (D.lift_to_away_den t y (Sum.inr j))) ∧ (∀ f, integral_at_prime q (D.A f)) ∧
    unimodular_at_prime q (D.omega t y)

def good_outside_finset (S : Finset ℕ) (n : ℤ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∀ q : ℕ, q.Prime → (q : ℤ) ∣ n → q ∈ S) ∧
  ∀ q : ℕ, q.Prime → q ∉ S →
    (∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' (algebraMap L L' (Polynomial.aeval D.sc_nnreal (Polynomial.derivative (minpoly ℚ D.sc_nnreal)))) = 1 ∧
      w.valuation L' D.G = 1) ∧
    unimodular_at_prime q (fun a => D.lift_to_away_den t y (Sum.inl a)) ∧
    (∀ j, integral_at_prime q (D.lift_to_away_den t y (Sum.inr j))) ∧
    unimodular_at_prime q (fun f => aeval (D.lift_to_away_den t y) (𝒞.W f))

variable (d₀ d' : ℕ)

def divisor_data_condition (c : Bool) (t : 𝒞.θ → L) (y : 𝒞.η → L') (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ (den c) ∧
  minpoly ℚ D.l_prime = monic_poly_with_rational_coeffs d' (ζ (den c)) (fun k => ζ (index_d1_inj c k)) ∧
  minpoly ℚ D.sc_nnreal = monic_poly_with_rational_coeffs d₀ (ζ (den c)) (fun k => ζ (index_d0_inj c k)) ∧
  is_rational_linear_combination D.l_prime (ζ (den c)) (fun k => ζ (index_d2_inj c k)) (algebraMap L L' D.sc_nnreal) ∧
  (∀ a, is_rational_linear_combination D.sc_nnreal (ζ (den c)) (fun k => ζ (inject_theta_fin_d0 c a k)) (D.s * t a)) ∧
  (∀ j, is_rational_linear_combination D.l_prime (ζ (den c)) (fun k => ζ (inject_eta_fin_dprime c j k)) (D.lift_to_away_den t y (Sum.inr j))) ∧
  is_rational_linear_combination D.l_prime (ζ (den c)) (fun k => ζ (inject_fin_dprime c k)) D.G ∧
  ∀ f, is_rational_linear_combination D.l_prime (ζ (den c)) (fun k => ζ (inject_phi_fin_dprime c f k)) (D.A f)

end table_data

variable (d₀ d' : ℕ)

def pair_height_conditions (D nonvanishing_product_condition_index_type : table_data 𝒞 L L') (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ inject_unit ∧ is_rational_linear_combination D.l_prime (ζ inject_unit) (fun k => ζ (inject_fin_dprime_left k)) nonvanishing_product_condition_index_type.l_prime ∧
    is_rational_linear_combination nonvanishing_product_condition_index_type.l_prime (ζ inject_unit) (fun k => ζ (inject_fin_dprime_right k)) D.l_prime ∧
    is_rational_linear_combination D.sc_nnreal (ζ inject_unit) (fun k => ζ (inject_fin_d0 k)) (nonvanishing_product_condition_index_type.s / D.s)

def table_data.norm_derivative_power (D : table_data 𝒞 L L') (g a : ℕ) : ℚ :=
  Algebra.norm ℚ (algebraMap L L' (Polynomial.aeval D.sc_nnreal (Polynomial.derivative (minpoly ℚ D.sc_nnreal))) * D.G) ^
    (g * a)

def ratio_quantity (D nonvanishing_product_condition_index_type : table_data 𝒞 L L') (n sc_J_pow_floor : ℤ) (g e a a' : ℕ) : ℚ :=
  (n : ℚ) ^ a' * D.norm_derivative_power g a *
      Algebra.norm ℚ (algebraMap L L' (nonvanishing_product_condition_index_type.s / D.s)) ^ (-(exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a)).toNat /
    ((sc_J_pow_floor : ℚ) ^ a' * nonvanishing_product_condition_index_type.norm_derivative_power g a *
      Algebra.norm ℚ (algebraMap L L' (nonvanishing_product_condition_index_type.s / D.s)) ^ (exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a).toNat)

def smooth_part_product (S : Finset ℕ) (A : ℤ) : ℕ := ∏ q ∈ S, q ^ padicValInt q A

def bezout_conditions (X : ℚ) (S : Finset ℕ) (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ (inject_fin_six 1) ∧ IsCoprime (ζ (inject_fin_six 0)) (ζ (inject_fin_six 1)) ∧
    ((ζ (inject_fin_six 0) : ℚ) / ζ (inject_fin_six 1)) = X ∧ ζ (inject_fin_six 2) = smooth_part_product S (ζ (inject_fin_six 0)) ∧
    ζ (inject_fin_six 0) = ζ (inject_fin_six 2) * ζ (inject_fin_six 3) ∧
    ζ (inject_fin_six 4) * ζ (inject_fin_six 1) + ζ (inject_fin_six 5) * ζ (inject_fin_six 2) = 1 ∧
    0 ≤ ζ (inject_fin_six 4) ∧ ζ (inject_fin_six 4) < ζ (inject_fin_six 2)

end Data

open table_data

def normalized_log_height_gaussian_theta_transformations_2 {L ι : Type} [Field L] [NumberField L] [Finite ι] (t : ι → L) : ℝ :=
  logHeight t / finrank ℚ L

def Cone.cone_satisfaction (𝒞 : Cone) (d : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A) {L L' : Type} [Field L]
    [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') :
    Prop :=
  finrank ℚ L' ≤ d ∧ IntermediateField.adjoin L (Set.range y) = ⊤ ∧
    (∀ G ∈ 𝒞.I, aeval (𝒞.cone_combined_map t y) G = 0) ∧ aeval (𝒞.cone_combined_map t y) (𝒞.Δ α) ≠ 0 ∧
    t a₀ ≠ 0 ∧ (∃ f, aeval (𝒞.cone_combined_map t y) (𝒞.W f) ≠ 0) ∧
    Real.log |(discr L : ℝ)| / finrank ℚ L ≤ K * (normalized_log_height_gaussian_theta_transformations_2 t + 1)

def existence_bounded_data : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L'), 𝒞.cone_satisfaction d K a₀ α t y →
      ∃ D : table_data 𝒞 L L', D.moment_condition g t y ∧ D.height_bound_condition_cone_data_arithmetic_conditions C t y ∧
        logHeight ![(1 : L'), D.l_prime] / finrank ℚ L' ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        logHeight ![(1 : L), D.sc_nnreal] / finrank ℚ L ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), D.lift_to_away_den t y v] / finrank ℚ L' ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) ∧
        logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1)

def valuation_log_bound_gaussian_theta_transformations : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : table_data 𝒞 L L'), 𝒞.cone_satisfaction d K a₀ α t y →
      D.moment_condition g t y → D.height_bound_condition_cone_data_arithmetic_conditions C₀ t y →
      logHeight ![(1 : L'), D.l_prime] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L), D.sc_nnreal] / finrank ℚ L ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      (∀ v, logHeight ![(1 : L'), D.lift_to_away_den t y v] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      (∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) →
      ∃ ζ : height_bound_roth_theorem 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, D.divisor_data_condition _ _ true t y ζ ∧
        Real.log (ζ (den true)) ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        ∀ l, matches_bool_top true l → |(ζ l : ℝ)| ≤ ζ (den true) * Real.exp C

def prime_factorization_bound : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : table_data 𝒞 L L') (n : ℤ), 𝒞.cone_satisfaction d K a₀ α t y →
      D.moment_condition g t y → D.height_bound_condition_cone_data_arithmetic_conditions C₀ t y →
      logHeight ![(1 : L'), D.l_prime] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L), D.sc_nnreal] / finrank ℚ L ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      (∀ v, logHeight ![(1 : L'), D.lift_to_away_den t y v] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      0 < n → Real.log n ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime) ∧ D.good_outside_finset S n t y ∧
        ∑ q ∈ S, Real.log q ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1)

def second_data_existence : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ (c₀ : ℕ) (C : ℝ), 0 < c₀ ∧
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : table_data 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.cone_satisfaction d K a₀ α t y → D.moment_condition g t y → D.height_bound_condition_cone_data_arithmetic_conditions C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.lift_to_away_den t y v] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) →
      (∀ q ∈ S, q.Prime) → D.good_outside_finset S n t y → ∑ q ∈ S, Real.log q ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      ∃ nonvanishing_product_condition_index_type : table_data 𝒞 L L', nonvanishing_product_condition_index_type.moment_condition g t y ∧ nonvanishing_product_condition_index_type.good_reduction_condition_cone_data_arithmetic_conditions S c₀ t y ∧
        logHeight ![(1 : L'), nonvanishing_product_condition_index_type.l_prime] / finrank ℚ L' ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        logHeight ![(1 : L), nonvanishing_product_condition_index_type.sc_nnreal] / finrank ℚ L ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        logHeight ![(1 : L), nonvanishing_product_condition_index_type.s / D.s] / finrank ℚ L ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), nonvanishing_product_condition_index_type.lift_to_away_den t y v] / finrank ℚ L' ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) ∧
        logHeight ![(1 : L'), nonvanishing_product_condition_index_type.G] / finrank ℚ L' ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), nonvanishing_product_condition_index_type.A f] / finrank ℚ L' ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1)

def valuation_padic_bound : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (nonvanishing_product_condition_index_type : table_data 𝒞 L L') (S : Finset ℕ),
      (∀ q ∈ S, q.Prime) →
      𝒞.cone_satisfaction d K a₀ α t y → nonvanishing_product_condition_index_type.moment_condition g t y → nonvanishing_product_condition_index_type.good_reduction_condition_cone_data_arithmetic_conditions S c₀ t y →
      logHeight ![(1 : L'), nonvanishing_product_condition_index_type.l_prime] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L), nonvanishing_product_condition_index_type.sc_nnreal] / finrank ℚ L ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      (∀ v, logHeight ![(1 : L'), nonvanishing_product_condition_index_type.lift_to_away_den t y v] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) →
      logHeight ![(1 : L'), nonvanishing_product_condition_index_type.G] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      (∀ f, logHeight ![(1 : L'), nonvanishing_product_condition_index_type.A f] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) →
      ∃ ζ : height_bound_roth_theorem 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, nonvanishing_product_condition_index_type.divisor_data_condition _ _ false t y ζ ∧
        (∀ q ∈ S, padicValInt q (ζ (den false)) ≤ padicValNat q c₀) ∧
        Real.log (ζ (den false)) ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        ∀ l, matches_bool_top false l → bounded_height_framework.negation_vector (ζ l) ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1)

def pair_valuation_bound_gaussian_theta_transformations : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D nonvanishing_product_condition_index_type : table_data 𝒞 L L'), 𝒞.cone_satisfaction d K a₀ α t y →
      D.moment_condition g t y → nonvanishing_product_condition_index_type.moment_condition g t y →
      logHeight ![(1 : L'), D.l_prime] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L'), nonvanishing_product_condition_index_type.l_prime] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L), D.sc_nnreal] / finrank ℚ L ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L), nonvanishing_product_condition_index_type.s / D.s] / finrank ℚ L ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      ∃ ζ : height_bound_roth_theorem 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, pair_height_conditions _ _ D nonvanishing_product_condition_index_type ζ ∧
        ∀ l : index_type_reduced (finrank ℚ L) (finrank ℚ L'), bounded_height_framework.negation_vector (ζ (Sum.inr (Sum.inl l))) ≤
          C * (normalized_log_height_gaussian_theta_transformations_2 t + 1)

def rational_bezout_existence : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' : ℕ) (X : ℚ) (S : Finset ℕ), X ≠ 0 → (∀ q ∈ S, q.Prime) →
    ∃ ζ : Fin 6 → ℤ, ∀ ζ' : height_bound_roth_theorem 𝒞 d₀ d' → ℤ, (∀ i, ζ' (inject_fin_six i) = ζ i) →
      bezout_conditions _ _ X S ζ' ∧ ∀ i, bounded_height_framework.negation_vector (ζ i) ≤ 2 * logHeight₁ X + 1

def smooth_part_log_inequality : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ, ∀ a a' : ℕ,
    0 < a →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D nonvanishing_product_condition_index_type : table_data 𝒞 L L') (n sc_J_pow_floor : ℤ) (S : Finset ℕ),
      𝒞.cone_satisfaction d K a₀ α t y → D.moment_condition g t y → D.height_bound_condition_cone_data_arithmetic_conditions C₀ t y →
      (∀ q ∈ S, q.Prime) → D.good_outside_finset S n t y → 0 < n →
      nonvanishing_product_condition_index_type.moment_condition g t y → nonvanishing_product_condition_index_type.good_reduction_condition_cone_data_arithmetic_conditions S c₀ t y → 0 < sc_J_pow_floor →
      (∀ q ∈ S, padicValInt q sc_J_pow_floor ≤ padicValNat q c₀) →
      (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
          (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) / finrank ℚ L') - e * normalized_log_height_gaussian_theta_transformations_2 t -
          g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * normalized_log_height_gaussian_theta_transformations_2 t -
          C * (a + a' + 1) ≤
        Real.log (smooth_part_product S (ratio_quantity D nonvanishing_product_condition_index_type n sc_J_pow_floor g e a a').num)

def polynomial_vanishing_nonvanishing : Prop :=
  ∀ (𝒞 : Cone) (g e d a a' : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A) (L L' : Type) [Field L]
    [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (D nonvanishing_product_condition_index_type : table_data 𝒞 L L') (S : Finset ℕ) (ζ : height_bound_roth_theorem 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ),
    𝒞.cone_satisfaction d K a₀ α t y → D.moment_condition g t y → nonvanishing_product_condition_index_type.moment_condition g t y →
    D.divisor_data_condition _ _ true t y ζ → nonvanishing_product_condition_index_type.divisor_data_condition _ _ false t y ζ → pair_height_conditions _ _ D nonvanishing_product_condition_index_type ζ →
    bezout_conditions _ _ (ratio_quantity D nonvanishing_product_condition_index_type (ζ (den true)) (ζ (den false)) g e a a') S ζ →
    (∀ i, eval ζ (all_generators_lifted (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') g e a a' i) = 0) ∧
      eval ζ (discriminant_element (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) ≠ 0

def auxiliary_height_bound_existence_gaussian_theta_transformations : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ, ∀ a a' : ℕ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D nonvanishing_product_condition_index_type : table_data 𝒞 L L') (n sc_J_pow_floor : ℤ),
      𝒞.cone_satisfaction d K a₀ α t y → D.moment_condition g t y → nonvanishing_product_condition_index_type.moment_condition g t y →
      logHeight ![(1 : L), D.sc_nnreal] / finrank ℚ L ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L), nonvanishing_product_condition_index_type.sc_nnreal] / finrank ℚ L ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L'), nonvanishing_product_condition_index_type.G] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L), nonvanishing_product_condition_index_type.s / D.s] / finrank ℚ L ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      0 < n → 0 < sc_J_pow_floor → Real.log n ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      Real.log sc_J_pow_floor ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      ratio_quantity D nonvanishing_product_condition_index_type n sc_J_pow_floor g e a a' ≠ 0 ∧
        logHeight₁ (ratio_quantity D nonvanishing_product_condition_index_type n sc_J_pow_floor g e a a') ≤ C * (a + a' + 1) * (normalized_log_height_gaussian_theta_transformations_2 t + 1)

def cone_height_bound_main_hypothesis_bundle : Prop :=
  cone_height_bound_gaussian_theta_transformations_2 → existence_bounded_data → valuation_log_bound_gaussian_theta_transformations → prime_factorization_bound →
    second_data_existence → valuation_padic_bound → pair_valuation_bound_gaussian_theta_transformations → rational_bezout_existence → auxiliary_height_bound_existence_gaussian_theta_transformations → smooth_part_log_inequality →
    polynomial_vanishing_nonvanishing → main_height_inequality_gaussian_theta_transformations

def secondary_hypothesis_bundle : Prop :=
  conjugate_separated_generator → scaled_integral_element_existence_gaussian_theta_transformations_2 → bounded_conjugate_power_sum_inversion → cone_extension_magnitude_bound →
    discriminant_log_bound_gaussian_theta_transformations_3 → existence_bounded_data

def hypothesis_bundle_a : Prop := coefficient_bound_and_p_adic_control → logheight_one_bound → valuation_log_bound_gaussian_theta_transformations

def hypothesis_bundle_b : Prop :=
  bounded_index_integral_generator → prime_aware_scaling_existence → prime_aware_power_sum_inversion → cone_extension_magnitude_bound →
    discriminant_log_bound_gaussian_theta_transformations_3 → second_data_existence

def height_bound_implies_valuation_and_p_adic_control : Prop := coefficient_bound_and_p_adic_control → logheight_one_bound → valuation_padic_bound

def height_bound_implies_pair_valuation_bound : Prop := logheight_one_bound → pair_valuation_bound_gaussian_theta_transformations


def height_bound_implies_prime_factorization_bound : Prop := logheight_one_bound → prime_factorization_bound

def height_bound_implies_auxiliary_height_bound_existence : Prop := logheight_one_bound → auxiliary_height_bound_existence_gaussian_theta_transformations

end bounded_height_framework.gaussian_theta_transformations
