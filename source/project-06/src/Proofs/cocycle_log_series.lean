module
public import Proofs.orbital_weight_coefficient

@[expose] public section

namespace valuation_height_bounds_3

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

abbrev mat2_zmod_p (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)

abbrev cocycle_type (p : ℕ) := mat2_zmod_p p → ℤ → mat2_zmod_p p → ℤ

variable {p : ℕ} [Fact p.Prime]

noncomputable def std_add_char_instance (p : ℕ) [Fact p.Prime] : teichmuller_ring p :=
  ⟨ZMod.stdAddChar (1 : ZMod p), Subring.subset_closure (Set.mem_singleton _)⟩

def matrix_entry_valuation_height_bounds_5 (a : ℤ) (b : ZMod p) (d : ℤ) : mat2_zmod_p p :=
  !![(a : ZMod p), b; 0, (d : ZMod p)]

def cocycle_eval (c : cocycle_type p) (ψ : mat2_zmod_p p) (a : ℤ) (b : ZMod p) (d : ℤ) : ℤ :=
  c ψ (-(a * d)) (matrix_entry_valuation_height_bounds_5 a b d)

noncomputable def triple_product_valuation_height_bounds_5 (c : cocycle_type p) (ψ : mat2_zmod_p p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    (qParam p τ₂ ^ d - ZMod.stdAddChar b * qParam p τ₁ ^ a) ^ cocycle_eval c ψ a b d

noncomputable def log_series_term (c : cocycle_type p) (ψ : mat2_zmod_p p) (τ₁ τ₂ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p × ℕ, (cocycle_eval c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2.1 * qParam p τ₁ ^ (x.1 + 1) * qParam p τ₂ ^ (x.2.2 + 1))

noncomputable def single_log_series (k : Fin 2) (c : cocycle_type p) (ψ : mat2_zmod_p p) (τ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p, (c ψ 0 (if k = 0 then matrix_entry_valuation_height_bounds_5 (x.1 + 1 : ℕ) x.2 0
      else matrix_entry_valuation_height_bounds_5 0 x.2 (-((x.1 + 1 : ℕ) : ℤ))) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))

def weighted_cocycle_sum (k : Fin 2) (c : cocycle_type p) (ψ : mat2_zmod_p p) (m₀ : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
    (if k = 0 then (a : ℤ) else d) * cocycle_eval c ψ a b d

noncomputable def main_expression_two_var (c : cocycle_type p) (ψ : mat2_zmod_p p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₁ ^ (-weighted_cocycle_sum 0 c ψ m₀) * qParam p τ₂ ^ (-weighted_cocycle_sum 1 c ψ m₀) *
    triple_product_valuation_height_bounds_5 c ψ m₀ τ₁ τ₂ * Complex.exp (log_series_term c ψ τ₁ τ₂)

noncomputable def eisenstein_series_factor (c : cocycle_type p) (ψ : mat2_zmod_p p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₂ ^ (-weighted_cocycle_sum 1 c ψ m₀) * triple_product_valuation_height_bounds_5 c ψ m₀ τ₁ τ₂ *
    Complex.exp (log_series_term c ψ τ₁ τ₂ + single_log_series 0 c ψ τ₁)

noncomputable def discriminant_modular_form_valuation_height_bounds_5 (k : Fin 2) (ψ : mat2_zmod_p p) (τ : ℍ) : ℂ :=
  if ψ 1 0 = 0 then ModularForm.discriminant (ofComplex ((p : ℂ) * τ))
  else ModularForm.discriminant
    (ofComplex (((τ : ℂ) + ((if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val : ℂ)) / p))

def level_factor (ψ : mat2_zmod_p p) : ℕ := if ψ 1 0 = 0 then p ^ 2 else 1

def quadratic_exponent_sum (c : cocycle_type p) (ψ : mat2_zmod_p p) (m₀ : ℕ) : ℤ :=
  24 * ∑ k ∈ Finset.Icc 1 m₀, c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0

noncomputable def main_formula (c : cocycle_type p) (ψ : mat2_zmod_p p) (m₀ N₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) * main_expression_two_var c ψ m₀ τ₁ τ₂ ^ 24 *
    (discriminant_modular_form_valuation_height_bounds_5 0 ψ τ₁ * discriminant_modular_form_valuation_height_bounds_5 1 ψ τ₂ /
      (ModularForm.discriminant τ₁ * ModularForm.discriminant τ₂)) ^ N₀ /
    (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ₂) ^ quadratic_exponent_sum c ψ m₀

def exponent_a (c : cocycle_type p) (ψ : mat2_zmod_p p) (m₀ N₀ : ℕ) : ℤ :=
  N₀ * ((level_factor ψ : ℤ) + p) - 24 * weighted_cocycle_sum 0 c ψ m₀

def exponent_b (k : Fin 2) (c : cocycle_type p) (ψ : mat2_zmod_p p) (m₀ N₀ : ℕ) : ℤ :=
  24 * weighted_cocycle_sum k c ψ m₀ - N₀ * ((level_factor ψ : ℤ) - p) - p * quadratic_exponent_sum c ψ m₀

noncomputable def eisenstein_product_def (c : cocycle_type p) (ψ : mat2_zmod_p p) (m₀ : ℕ) :
    MvPowerSeries (Fin 2) (teichmuller_ring p) :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    if a = d ∧ p ∣ a ∧ b = 0 then 1 else
      (MvPowerSeries.X 1 ^ d - MvPowerSeries.C (std_add_char_instance p ^ b.val) * MvPowerSeries.X 0 ^ a) ^
        (24 * cocycle_eval c ψ a b d).toNat

noncomputable def p_trace_formula (F : mat2_zmod_p p → mat2_zmod_p p → ℍ → ℂ) (ψ Y : mat2_zmod_p p) (τ : ℍ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
    F ψ !![Y 0 0, v 0; Y 1 0, v 1] τ * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1)

def q_expansion_convergence (A : ℕ) (R : ℍ → ℍ → ℂ) (S : MvPowerSeries (Fin 2) (teichmuller_ring p)) : Prop :=
  ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im → modular_j_invariant_ratio τ₁ ≠ modular_j_invariant_ratio τ₂ →
    HasSum (fun e : Fin 2 →₀ ℕ => ((MvPowerSeries.coeff e S : teichmuller_ring p) : ℂ) *
      qParam p τ₁ ^ e 0 * qParam p τ₂ ^ e 1) ((qParam p τ₁ * qParam p τ₂) ^ A * R τ₁ τ₂)

open Classical in
noncomputable def modified_coefficient (c : cocycle_type p) (ψ : mat2_zmod_p p)
    (X : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  if ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1 then 0
  else c ψ (-X.det) (X.map ((↑) : ℤ → ZMod p))

open Classical in
noncomputable def determinant_sum (c : cocycle_type p) (t : ZMod p) (Y : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  ∑ ψ ∈ Finset.univ.filter (fun ψ : mat2_zmod_p p => ψ.det = t), modified_coefficient c ψ Y.adjugate

structure structure_pseudo_modular_data (c : cocycle_type p) (m₀ N₀ : ℕ) (t : ZMod p) (A r : ℕ) (b : Fin r → ℍ → ℂ)
    (β : Fin r → ℕ → teichmuller_ring p) (n : ℕ) (m : mat2_zmod_p p → Fin r → Fin r → teichmuller_ring p)
    (R : mat2_zmod_p p → ℍ → ℍ → ℂ) : Prop where
  pos : 0 < N₀ / 50000 ∧ 0 < n
  pole : A ≤ 10 ^ 8 * p * (N₀ / 50000)
  expansion : ∀ i, qparam_expansion_property p A (b i) fun k => β i k
  equiv_index : ∀ (g : SL(2, ℤ)) i, ∃ i', ∀ τ, b i (g • τ) = b i' τ
  level : ∀ (g : SL(2, ℤ)) i, g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ τ, b i (g • τ) = b i τ
  tensor : ∀ ψ τ₁ τ₂, ψ.det = t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂
  twist : ∀ σ : teichmuller_ring p ≃+* teichmuller_ring p, ∃ u : Equiv.Perm (Fin r),
    (∀ i k, σ (β i k) = β (u i) k) ∧ ∀ ψ, ψ.det = t → ∃ ψ', ψ'.det = t ∧ ∀ τ₁ τ₂,
      n * R ψ' τ₁ τ₂ = ∑ i, ∑ i', (σ (m ψ i i') : ℂ) * b (u i) τ₁ * b (u i') τ₂
  isometry_equivariance_of_bilinear_form : ∀ ψ (g₁ g₂ : SL(2, ℤ)) τ₁ τ₂, ψ.det = t →
    R (g₂.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g₂ • τ₂) = R ψ τ₁ τ₂ ∧
      R ψ (g₁ • τ₁) τ₂ = R (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) τ₁ τ₂
  construct_lattice_data : ∀ ψ (s : Finset (ℕ × ZMod p × ℕ)), ψ.det = t →
    (∀ z ∈ s, bounded_matrix_condition_valuation_height_bounds_5 ψ !![(z.1 : ℤ), (z.2.1.val : ℤ); 0, (z.2.2 : ℤ)]) →
    ∃ (ζ : teichmuller_ring p) (G : MvPowerSeries (Fin 2) (teichmuller_ring p)),
      (ζ : ℂ) = ZMod.stdAddChar (1 : ZMod p) ∧ ∀ e : Fin 2 →₀ ℕ,
        ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * ∏ z ∈ s,
          (MvPowerSeries.X 1 ^ z.2.2 - MvPowerSeries.C (ζ ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^
            (N₀ / 50000))
  agree : ∀ ψ, ψ.det = t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → modular_j_invariant_ratio τ₁ ≠ modular_j_invariant_ratio τ₂ →
    R ψ τ₁ τ₂ = main_formula c ψ m₀ N₀ τ₁ τ₂
  integral_closure_power_intersection : ∀ ψ, ψ.det = t → A = (exponent_b 0 c ψ m₀ N₀).toNat
  shape : ∀ ψ, ψ.det = t → ∃ G : MvPowerSeries (Fin 2) (teichmuller_ring p), ∀ e : Fin 2 →₀ ℕ,
    ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * eisenstein_product_def c ψ m₀)

end valuation_height_bounds_3
