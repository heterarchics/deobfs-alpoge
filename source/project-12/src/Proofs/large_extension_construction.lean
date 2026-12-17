module

public import Proofs.flat_circuit_param_encoding

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open cone_bound_implication_chain

private theorem unique_threshold_index (c : ℕ) : ∃ ν, 10000 ≤ ν ∧ c * ν ≤ 2 ^ ν := by
  obtain ⟨b₀, hb⟩ := @polynomial_le_exponential_eventually Val.valuation_trivial c 1
  have := hb (b₀ + 10000) (Nat.le_add_right ..)
  rw [pow_one] at this
  exact ⟨b₀ + 10000, Nat.le_add_left .., (Nat.le_add_right ..).trans this⟩

private def linear_offset_a (a : ℕ) : ℕ := 464 + 2 * (12 * (a * 466) + 11)
private def quadratic_expansion_a (a : ℕ) : ℕ := a * linear_offset_a a + 1021 * (a * linear_offset_a a + linear_offset_a a) + 1

private def construct_specialized_evaluation_structure (k : natural_params_struct) (g : guide_parameters) (I₁ I₂ l l₂ T₂ T' : ℕ) : large_params_struct :=
  let T := T' + (l + 1)
  { T', l, T₂, l₂, I₁, I₂
    H := 2 ^ (10 * g.ζ) - 1, b := 10 * g.ζ, π := 2 ^ g.p, q := 2 ^ (22 * g.ζ)
    quadratic_fourier_condition := 2 ^ g.R, option_eval_logheight := 2 ^ g.R, semiconj_map := 2 ^ g.R, k₀ := 2 ^ (g.A₁ + g.Γ + g.p + g.ζ), W₀ := 2 ^ g.w₀
    y := 2 ^ (g.Γ + g.Ω), Co := 2 ^ (2 * g.A₁ + 2 * g.ζ), theta_span_condition_cyclotomic_field_height_bounds := 2 ^ (4 * g.A₁ + 3 * g.ζ)
    no := 2 ^ (12 * g.A₁ + 10 * g.ζ), γ₁ := 2 ^ g.Γ, p_adic_field_data := g.ζ, σ₁ := 2 ^ g.s₁, q₁ := g.μ
    index_type_d := 2 ^ (3 * g.A₂ + 2 * I₂ + 3 * g.ζ), eq_pow_two_3 := 2 ^ (6 * g.A₂ + 4 * I₂ + 5 * g.ζ)
    upper_triangular_forces_zero_column := 2 ^ (18 * g.A₂ + 12 * I₂ + 16 * g.ζ), γ₂ := 2 ^ I₂
    weight_eq := 4 * (0 + k.K * 2 ^ (12 * g.A₁ + 10 * g.ζ)) + g.ζ
    σ₂ := 2 ^ g.s₂, σ₃ := 2 ^ (2 * g.A₁ + g.Γ + 2 * (l + 1) + I₂ + g.ζ)
    D₁ := 2 ^ (25 * (g.A₂ + I₂)), D := 2 ^ (2 * l₂), d := 2 * l₂, D_positive := Nat.two_pow_pos _
    s := 2 ^ (g.Ω + T + 11 * g.ζ), Δ := 2 ^ (g.Ω + T), h₀ := 2 ^ (g.Ω + 22 * g.ζ)
    h := 2 ^ (g.Ω + 22 * g.ζ) * 2 ^ T + 1
    eq_pow_two_4 := 2 ^ (g.Ω + T + g.A₁ + g.Γ + g.ζ), eq_pow_two_2 := 2 ^ (g.Ω + T + g.A₂ + I₂ + 2 * g.ζ)
    eq_pow_two_6 := 2 ^ (2 * g.A₁ + 2 * (l + 1) + I₂ + 2 * g.ζ), eq_pow_two_5 := 2 ^ (2 * g.A₁ + 2 * (l + 1) + 2 * I₂ + g.A₂ + 2 * g.ζ)
    Λ := T₂ + l₂ + g.A₁ + (l + 1) + g.A₂ + I₂ + 2 * g.ζ
    weight_bracket_coefficients := 2 ^ g.bound_n_H, x₂ := 2 ^ (g.w₀ + 5 * g.τ + g.ζ), ceil_t_pow := 2 ^ g.τ, W₃ := 2 ^ g.w₃
    v₀ := 2 ^ g.Ω, v := 2 ^ (g.Ω + 5 * g.ζ), lam := 2 ^ g.ζ, z := 2 ^ g.ζ, kt := 2 ^ (74 * g.ζ)
    C₀ := 2 ^ (23 * g.ζ), C₀' := 2 ^ (24 * g.ζ), n := 2 ^ (73 * g.ζ), witt_index_inr_inr_inr_inl := 2 ^ (g.p + 1032 * g.τ)
    c₁ := 2 ^ (g.Ω + T + 23 * g.ζ), c := 2 ^ (g.Ω + T + g.Γ + 13 * g.ζ), c₂ := 2 ^ (g.Ω + T + g.Γ + 14 * g.ζ)
    g := 2 ^ (g.Ω + T + 11 * g.ζ), m₁ := 2 ^ (g.Ω + T + g.Γ + 2 * g.ζ), m₃ := 2 ^ (g.Ω + T + 9 * g.ζ)
    tower_function_growth_tower_construction := 2 ^ (74 * g.ζ), w := 3 * T, eta_to_fourth := 2 ^ (g.Ω + 167 * g.ζ) }

private theorem constructed_structure_satisfies_property (k : natural_params_struct) {g : guide_parameters} (hμ : le_pow_two g.μ g.ν) (I₁ I₂ l l₂ T₂ T' : ℕ) :
    divisibility_constraints_full (construct_specialized_evaluation_structure k g I₁ I₂ l l₂ T₂ T') g := by
  constructor
  case μ => exact hμ
  case H => exact Nat.sub_add_cancel Nat.one_le_two_pow
  all_goals rfl

theorem existence_of_large_extension (k : natural_params_struct) (h1 : 1 ≤ k.a) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ scaled_product_le_c_m_sq_c_le_one : extended_params_struct, scaled_product_le_c_m_sq_c_le_one.e' = e' →
    ∃ P g, Choice k scaled_product_le_c_m_sq_c_le_one P g := by
  refine ⟨2 * quadratic_expansion_a k.a + 8, Nat.le_add_left .., fun scaled_product_le_c_m_sq_c_le_one he => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 1000 + k.a + k.e + k.K + k.n₀ + k.cp + scaled_product_le_c_m_sq_c_le_one.x + scaled_product_le_c_m_sq_c_le_one.C + scaled_product_le_c_m_sq_c_le_one.C₂ + scaled_product_le_c_m_sq_c_le_one.C₃ + scaled_product_le_c_m_sq_c_le_one.n₀ + scaled_product_le_c_m_sq_c_le_one.β + scaled_product_le_c_m_sq_c_le_one.K :=
    ⟨_, rfl⟩
  obtain ⟨ν, weight_bound_mul, hν⟩ := unique_threshold_index ((10400 + 20 * scaled_product_le_c_m_sq_c_le_one.C₂ + 2 * scaled_product_le_c_m_sq_c_le_one.C₃) * quadratic_expansion_a k.a * (10000 + scaled_product_le_c_m_sq_c_le_one.C₃) + S)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = (10000 + scaled_product_le_c_m_sq_c_le_one.C₃) * ν := ⟨_, rfl⟩
  have obtain_laurent : 10000 * ν + scaled_product_le_c_m_sq_c_le_one.C₃ * ν = ζ := by rw [hζ, add_mul]
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, k.a * (464 * ζ + 2 * ζ) = A₁ := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂, I₂ = 464 * ζ + 2 * (12 * A₁ + 11 * ζ) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, k.a * I₂ = A₂ := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l₂, l₂ = 1021 * (A₂ + I₂) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = A₂ + l₂ + ζ := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = 1040 * τ + scaled_product_le_c_m_sq_c_le_one.C₂ * (2 * τ) := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 10 * l + (S + scaled_product_le_c_m_sq_c_le_one.C₃ * (2 * τ)) := ⟨_, rfl⟩
  have a1 : 464 * ζ + 2 * ζ ≤ A₁ := hA₁ ▸ Nat.le_mul_of_pos_left _ h1
  have a2 : I₂ ≤ A₂ := hA₂ ▸ Nat.le_mul_of_pos_left _ h1
  have h_ring_witness : τ = quadratic_expansion_a k.a * ζ := by rw [hτ, hl₂, ← hA₂, hI₂, ← hA₁, quadratic_expansion_a, linear_offset_a]; ring
  have μν : le_pow_two μ ν := by
    refine le_trans ?_ hν
    calc μ = (10400 + 20 * scaled_product_le_c_m_sq_c_le_one.C₂ + 2 * scaled_product_le_c_m_sq_c_le_one.C₃) * quadratic_expansion_a k.a * (10000 + scaled_product_le_c_m_sq_c_le_one.C₃) * ν + S := by rw [hμ, hl, h_ring_witness, hζ]; ring
      _ ≤ _ := by rw [add_mul _ S]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by                omega)) _
  have kt : 100 * μ ≤ 2 ^ (74 * ζ) := le_of_log_le_log ((le_pow_two.log_level_self _ : le_pow_two 100 100).mul μν) (.log_level_pow_two _) (by omega)
  have ceil_t_pow : 100 * 2 ^ (74 * ζ) ≤ 2 ^ τ := le_of_log_le_log ((le_pow_two.log_level_self _ : le_pow_two 100 100).mul (.log_level_pow_two _)) (.log_level_pow_two _) (by omega)
  obtain ⟨bound_n_H, hwb⟩ : ∃ bound_n_H, bound_n_H + A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ + (l + 1) = 10 * 2 ^ τ :=
    ⟨10 * 2 ^ τ - (A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ + (l + 1)), by omega⟩
  obtain ⟨w₃, hw₃⟩ : ∃ w₃, w₃ + τ + 2 * 2 ^ τ = 10 * 2 ^ τ + 4 * ζ := ⟨8 * 2 ^ τ + 4 * ζ - τ, by omega⟩
  let p := bound_n_H + A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁
  let T' := p + (l + 1) + 464 * ζ + A₁ + ζ
  let g : guide_parameters :=
    { ν, ζ, μ, τ, A₁, A₂, p, bound_n_H, w₃, Γ := 464 * ζ, Ω := p + (l + 1), α₀ := 12 * A₁ + 11 * ζ, w₀ := bound_n_H + A₂ + I₂
      R := bound_n_H + A₂ + I₂ + (A₁ + (463 * ζ + 2 * (12 * A₁ + 11 * ζ)) + A₂ + (l + 1)) + l₂ + A₁
      s₁ := 464 * ζ + p + (p + (l + 1) + 464 * ζ + ζ + (l + 1))
      s₂ := bound_n_H + 2 * A₁ + I₂ + 2 * (l + 1) + (T' + (l + 1)) + 464 * ζ }
  refine ⟨construct_specialized_evaluation_structure k g (464 * ζ + 2 * ζ) I₂ l l₂ (A₁ + I₂ + A₂ + (l + 1) + ζ) T', g, ?_, ?_, constructed_structure_satisfies_property k μν .., rfl, h3⟩
  · constructor
    case A₁ => exact hA₁
    case A₂ => exact hA₂
    case I₂ => exact hI₂
    case l₂ => exact hl₂
    case τ => exact hτ
    case l => exact hl
    all_goals rfl
  · refine ⟨⟨weight_bound_mul, (Nat.le_add_right ..).trans obtain_laurent.le, a1, a2, (Nat.le_add_right ..).trans hμ.ge, hwb⟩, ⟨kt, ceil_t_pow⟩,
      hS ▸ (Nat.le_add_left ..).trans hμ.ge, (Nat.le_add_left ..).trans obtain_laurent.le, ?_,
      hw₃.trans (congrArg (· + 4 * ζ) hwb.symm)⟩
    change 2 * τ ≤ scaled_product_le_c_m_sq_c_le_one.e' * ζ
    rw [he, h_ring_witness, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)

end entropy_decomposition_determinant.circuit_complexity_encoding
