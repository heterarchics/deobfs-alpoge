module
public import Proofs.flat_circuit_constraints

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open cone_bound_implication_chain

private theorem unique_index (c : ℕ) : ∃ ν, 10000 ≤ ν ∧ c * ν ≤ 2 ^ ν := by
  obtain ⟨b₀, hb⟩ := @polynomial_dominated_by_exponential Val.multiplicative_map_preserves_nilpotent c 1
  refine ⟨b₀ + 10000, by omega, ?_⟩
  have h := hb (b₀ + 10000) (by omega)
  rw [pow_one] at h
  exact le_trans (Nat.le_add_right _ 2) h

private def linear_offset_a (a : ℕ) : ℕ := 464 + 2 * (12 * (a * 466) + 11)
private def quadratic_expansion_a (a : ℕ) : ℕ := a * linear_offset_a a + 1021 * (a * linear_offset_a a + linear_offset_a a) + 1

private def construct_specialized_evaluation_structure (k : natural_params_struct) (g : guide_parameters) (I₁ I₂ l l₂ T₂ T' : ℕ) : automorphic_data_axioms :=
  let T := T' + (l + 1)
  { T', l, T₂, l₂, I₁, I₂
    H := 2 ^ (10 * g.ζ) - 1, b := 10 * g.ζ, π := 2 ^ g.p, q := 2 ^ (22 * g.ζ)
    cubic_rational_function_identity := 2 ^ g.R, triangular_group_structure := 2 ^ g.R, semiconj_map := 2 ^ g.R, k₀ := 2 ^ (g.A₁ + g.Γ + g.p + g.ζ), W₀ := 2 ^ g.w₀
    y := 2 ^ (g.Γ + g.Ω), Co := 2 ^ (2 * g.A₁ + 2 * g.ζ), theta_span_condition_cyclotomic_field_height_bounds := 2 ^ (4 * g.A₁ + 3 * g.ζ)
    no := 2 ^ (12 * g.A₁ + 10 * g.ζ), γ₁ := 2 ^ g.Γ, p_adic_field_data_2 := g.ζ, σ₁ := 2 ^ g.s₁, q₁ := g.μ
    coeffs_in_valuation_ring := 2 ^ (3 * g.A₂ + 2 * I₂ + 3 * g.ζ), eq_pow_two_3 := 2 ^ (6 * g.A₂ + 4 * I₂ + 5 * g.ζ)
    upper_triangular_forces_zero_column := 2 ^ (18 * g.A₂ + 12 * I₂ + 16 * g.ζ), γ₂ := 2 ^ I₂
    weight_eq := 4 * (0 + k.K * 2 ^ (12 * g.A₁ + 10 * g.ζ)) + g.ζ
    σ₂ := 2 ^ g.s₂, σ₃ := 2 ^ (2 * g.A₁ + g.Γ + 2 * (l + 1) + I₂ + g.ζ)
    D₁ := 2 ^ (25 * (g.A₂ + I₂)), D := 2 ^ (2 * l₂), d := 2 * l₂, D_positive := Nat.two_pow_pos _
    s := 2 ^ (g.Ω + T + 11 * g.ζ), Δ := 2 ^ (g.Ω + T), h₀ := 2 ^ (g.Ω + 22 * g.ζ)
    h := 2 ^ (g.Ω + 22 * g.ζ) * 2 ^ T + 1
    eq_pow_two_4 := 2 ^ (g.Ω + T + g.A₁ + g.Γ + g.ζ), eq_pow_two_2 := 2 ^ (g.Ω + T + g.A₂ + I₂ + 2 * g.ζ)
    eq_pow_two_6 := 2 ^ (2 * g.A₁ + 2 * (l + 1) + I₂ + 2 * g.ζ), eq_pow_two_5 := 2 ^ (2 * g.A₁ + 2 * (l + 1) + 2 * I₂ + g.A₂ + 2 * g.ζ)
    Λ := T₂ + l₂ + g.A₁ + (l + 1) + g.A₂ + I₂ + 2 * g.ζ
    analytic_continuation_data := 2 ^ g.bound_n_H, x₂ := 2 ^ (g.w₀ + 5 * g.τ + g.ζ), ceil_t_pow := 2 ^ g.τ, W₃ := 2 ^ g.w₃
    v₀ := 2 ^ g.Ω, v := 2 ^ (g.Ω + 5 * g.ζ), lam := 2 ^ g.ζ, z := 2 ^ g.ζ, kt := 2 ^ (74 * g.ζ)
    C₀ := 2 ^ (23 * g.ζ), C₀' := 2 ^ (24 * g.ζ), n := 2 ^ (73 * g.ζ), witt_index_inr_inr_inr_inl := 2 ^ (g.p + 1032 * g.τ)
    c₁ := 2 ^ (g.Ω + T + 23 * g.ζ), c := 2 ^ (g.Ω + T + g.Γ + 13 * g.ζ), c₂ := 2 ^ (g.Ω + T + g.Γ + 14 * g.ζ)
    g := 2 ^ (g.Ω + T + 11 * g.ζ), m₁ := 2 ^ (g.Ω + T + g.Γ + 2 * g.ζ), m₃ := 2 ^ (g.Ω + T + 9 * g.ζ)
    sign_form := 2 ^ (74 * g.ζ), w := 3 * T, eta_to_fourth := 2 ^ (g.Ω + 167 * g.ζ) }

private theorem construction_circuit_complexity_encoding_2 (k : natural_params_struct) {g : guide_parameters} (hμ : p_adic_field_data g.μ g.ν) (I₁ I₂ l l₂ T₂ T' : ℕ) :
    product_dimension_structure (construct_specialized_evaluation_structure k g I₁ I₂ l l₂ T₂ T') g := by
  constructor
  all_goals first | exact hμ | exact Nat.sub_add_cancel Nat.one_le_two_pow | rfl

theorem choice_with_eventually (k : natural_params_struct) (h1 : 1 ≤ k.a) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ pair_four_eq_neg_2 : extended_params_struct, pair_four_eq_neg_2.e' = e' →
    ∃ P g, Choice k pair_four_eq_neg_2 P g := by
  refine ⟨2 * quadratic_expansion_a k.a + 8, by omega, fun pair_four_eq_neg_2 he => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 1000 + k.a + k.e + k.K + k.n₀ + k.cp + pair_four_eq_neg_2.x + pair_four_eq_neg_2.C + pair_four_eq_neg_2.C₂ + pair_four_eq_neg_2.C₃ + pair_four_eq_neg_2.n₀ + pair_four_eq_neg_2.β +
    pair_four_eq_neg_2.K := ⟨_, rfl⟩
  obtain ⟨ν, hν, hc⟩ := unique_index ((10400 + 20 * pair_four_eq_neg_2.C₂ + 2 * pair_four_eq_neg_2.C₃) * quadratic_expansion_a k.a * (10000 + pair_four_eq_neg_2.C₃) + S)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = (10000 + pair_four_eq_neg_2.C₃) * ν := ⟨_, rfl⟩
  have h_nu_le_zeta : 10000 * ν ≤ ζ := hζ ▸ Nat.mul_le_mul_right ν (by omega)
  have h_mul_le_right_3 : pair_four_eq_neg_2.C₃ * ν ≤ ζ := hζ ▸ Nat.mul_le_mul_right ν (by omega)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = 464 * ζ := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, k.a * (Γ + 2 * ζ) = A₁ := ⟨_, rfl⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α₀, α₀ = 12 * A₁ + 11 * ζ := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂, I₂ = Γ + 2 * α₀ := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, k.a * I₂ = A₂ := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l₂, l₂ = 1021 * (A₂ + I₂) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = A₂ + l₂ + ζ := ⟨_, rfl⟩
  have e_le_tau_pow : τ = quadratic_expansion_a k.a * ζ := by subst_vars; unfold quadratic_expansion_a linear_offset_a; ring
  obtain ⟨l, hl⟩ : ∃ l, l = 1040 * τ + pair_four_eq_neg_2.C₂ * (2 * τ) := ⟨_, rfl⟩
  obtain ⟨μ, mu_exp_bound⟩ : ∃ μ, μ = 10 * l + S + pair_four_eq_neg_2.C₃ * (2 * τ) := ⟨_, rfl⟩
  have h_a_plus_two_ge_one : Γ + 2 * ζ ≤ A₁ := hA₁ ▸ Nat.le_mul_of_pos_left _ h1
  have h_pow_pos_5 : I₂ ≤ A₂ := hA₂ ▸ Nat.le_mul_of_pos_left _ h1
  have hμ : p_adic_field_data μ ν := by
    have e : μ = (10400 + 20 * pair_four_eq_neg_2.C₂ + 2 * pair_four_eq_neg_2.C₃) * quadratic_expansion_a k.a * (10000 + pair_four_eq_neg_2.C₃) * ν + S := by
      rw [mu_exp_bound, hl, e_le_tau_pow, hζ]; ring
    have hS' : S ≤ S * ν := Nat.le_mul_of_pos_right _ (by omega)
    unfold p_adic_field_data
    rw [add_mul] at hc
    omega
  have theorem_implies : 100 * μ ≤ 2 ^ (74 * ζ) :=
    integral_lub_minimal (p_adic_field_data.mul (p_adic_field_data.self_2 100) hμ) (covering_condition_weight_decomposition_proximity.is_pow_two_of_pow _) (by show 100 + ν ≤ 74 * ζ; omega)
  have degree_le_x : 100 * 2 ^ (74 * ζ) ≤ 2 ^ τ :=
    integral_lub_minimal (p_adic_field_data.mul (p_adic_field_data.self_2 100) (p_adic_field_data.is_pow_two_of_pow _)) (covering_condition_weight_decomposition_proximity.is_pow_two_of_pow _) (by show 100 + 74 * ζ ≤ τ; omega)
  obtain ⟨bound_n_H, hwb⟩ : ∃ bound_n_H, bound_n_H = 10 * 2 ^ τ - (A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ + (l + 1)) :=
    ⟨_, rfl⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = bound_n_H + A₂ + I₂ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = w₀ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = w₀ + (A₁ + (463 * ζ + 2 * α₀) + A₂ + (l + 1)) + l₂ + A₁ := ⟨_, rfl⟩
  obtain ⟨Ω, sym_implies⟩ : ∃ Ω, Ω = p + (l + 1) := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = Γ + p + (Ω + Γ + ζ + (l + 1)) := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = bound_n_H + 2 * A₁ + I₂ + 2 * (l + 1) + (Ω + Γ + A₁ + ζ + (l + 1)) + Γ := ⟨_, rfl⟩
  obtain ⟨w₃, hw₃⟩ : ∃ w₃, w₃ = Ω + 4 * ζ - τ - 2 * 2 ^ τ := ⟨_, rfl⟩
  have h_card_eq_5 : Ω = 10 * 2 ^ τ := by
    clear * - hwb hw₀ hp sym_implies theorem_implies degree_le_x mu_exp_bound hl hτ hl₂ hI₂ hα₀ hS
    omega
  have h_omega_eq : w₃ + τ + 2 * 2 ^ τ = Ω + 4 * ζ := by
    clear * - hw₃ h_card_eq_5 theorem_implies degree_le_x mu_exp_bound hl
    omega
  have hcon : 1000 + k.a + k.e + k.K + k.n₀ + k.cp + pair_four_eq_neg_2.x + pair_four_eq_neg_2.C + pair_four_eq_neg_2.C₂ + pair_four_eq_neg_2.C₃ + pair_four_eq_neg_2.n₀ + pair_four_eq_neg_2.β + pair_four_eq_neg_2.K +
      pair_four_eq_neg_2.C₃ * (2 * τ) ≤ μ := by
    clear * - mu_exp_bound hS
    omega
  have h_fderiv2_bound : 2 * τ ≤ pair_four_eq_neg_2.e' * ζ := by
    rw [he, e_le_tau_pow]; ring_nf; omega
  let g : guide_parameters := ⟨ν, ζ, μ, τ, Γ, Ω, A₁, A₂, α₀, p, R, w₀, bound_n_H, w₃, s₁, s₂⟩
  refine ⟨construct_specialized_evaluation_structure k g (Γ + 2 * ζ) I₂ l l₂ (A₁ + I₂ + A₂ + (l + 1) + ζ) (Ω + Γ + A₁ + ζ), g, ?_, ?_,
    construction_circuit_complexity_encoding_2 k hμ _ _ _ _ _ _, rfl, h3⟩
  · exact ⟨hA₁, hA₂, hΓ, rfl, hα₀, hI₂, hl₂, hτ, hl, rfl, rfl, hw₀, hp, hR, sym_implies, rfl, hs₁, hs₂, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
  · have eval_sum_result : 10 * l ≤ μ := by omega
    exact ⟨⟨hν, h_nu_le_zeta, h_a_plus_two_ge_one, h_pow_pos_5, eval_sum_result, h_card_eq_5⟩, ⟨theorem_implies, degree_le_x⟩, hcon, h_mul_le_right_3, h_fderiv2_bound, h_omega_eq⟩

end entropy_decomposition_determinant.circuit_complexity_encoding
