import Proofs.lie_algebra_section_bound
import Proofs.symplectic_block_matrix_3
import Proofs.height_theta_series_approximation

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex matrix_quadratic_form_bounds NumberField Filter Topology IsDedekindDomain
open Real (posLog)

structure number_field_growth_data where
  𝒰 : Ultrafilter ℕ
  k : ℕ → vector_field_and_frame_conditions
  product_sum_eval : ∀ m, NumberField (k m)
  h : ℕ → ℝ
  pos : ∀ m, 0 < h m
  tower_one_lower_bound : Tendsto (fun m => (@normalized_log_discriminant_height_bounds_and_theta_series_approximation (k m) (product_sum_eval m) + Module.finrank ℚ (k m)) / h m) 𝒰 (𝓝 0)
abbrev number_field_growth_data.G (S : number_field_growth_data) := Germ (S.𝒰 : Filter ℕ) ℂ
def number_field_growth_data.ht (S : number_field_growth_data) (x : ∀ m, S.k m) (m : ℕ) : ℝ :=
  haveI := S.product_sum_eval m; Height.logHeight₁ (x m) / Module.finrank ℚ (S.k m) / S.h m
def number_field_growth_data.gl_int_to_matrix_R (S : number_field_growth_data) (x : ∀ m, S.k m) : S.G := (fun m => (x m : ℂ) : ℕ → ℂ)
def number_field_growth_data.o (S : number_field_growth_data) : Set S.G := {a | ∃ x, a = S.gl_int_to_matrix_R x ∧ Tendsto (S.ht x) S.𝒰 (𝓝 0)}
def number_field_growth_data.main_hypotheses_bundle_automorphic_transfer_framework_2 (S : number_field_growth_data) : Set S.G := {a | ∃ x C, a = S.gl_int_to_matrix_R x ∧ ∀ᶠ m in (S.𝒰 : Filter ℕ), S.ht x m ≤ C}
def beta_representation_prop : Prop := ∀ S : number_field_growth_data, ∃ k₀ k₁ : Subfield S.G, ↑k₀ = S.o ∧ ↑k₁ = S.main_hypotheses_bundle_automorphic_transfer_framework_2 ∧ k₀ ≤ k₁ ∧
  ∀ x, IsAlgebraic k₀ (S.gl_int_to_matrix_R x) → S.gl_int_to_matrix_R x ∈ k₀
def schanuel_type_inequality_height_bounds_and_theta_series_approximation : Prop := ∀ (S : number_field_growth_data) (k₀ : Subfield S.G) (ν β : Type) [Fintype ν] [Fintype β] (κ : β → Type) [∀ b, Fintype (κ b)]
  (ρ a n : ℕ) (ξ : ν → ∀ m, S.k m) (δ : Fin ρ → Derivation k₀ S.G S.G) (pairing_eq_f_zero : Fin ρ → ν → ∀ m, S.k m)
  (x : ∀ m b, κ b → S.k m) (e : β → ℤ) (option_condition : ℕ → ValuationSubring ℂ → Prop) (w : ℕ → ℝ), ↑k₀ ⊆ S.o →
  (∀ j, S.gl_int_to_matrix_R (ξ j) ∈ S.main_hypotheses_bundle_automorphic_transfer_framework_2) → Algebra.trdeg k₀ (IntermediateField.adjoin k₀ (Set.range fun j => S.gl_int_to_matrix_R (ξ j))) = ρ →
  (∀ i j, δ i (S.gl_int_to_matrix_R (ξ j)) = S.gl_int_to_matrix_R (pairing_eq_f_zero i j)) → (∀ m, @p_adic_condition (S.k m) (S.product_sum_eval m) (option_condition m) (w m)) →
  Tendsto (fun m => w m / S.h m) S.𝒰 (𝓝 0) →
  (∀ᶠ m in (S.𝒰 : Filter ℕ), (∀ b, x m b ≠ 0) ∧ ∀ (v : AbsoluteValue (S.k m) ℝ) (s : ℝ), 0 ≤ s →
    (∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) → ∃ (I : Fin ρ → ν) (theta_log_map : Fin ρ → Bool),
      (Matrix.of fun i j => pairing_eq_f_zero i (I j) m).det ≠ 0 ∧ (∀ j, theta_log_map j = true → ξ (I j) m ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
        (∀ p : S.k m, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ option_condition m O → v (ξ (I j) m) = 1) ∧
      ∑ b, e b * Real.log (⨆ i, v (x m b i)) ≤ a * (Real.log (v (Matrix.of fun i j => pairing_eq_f_zero i (I j) m).det) -
        ∑ j, if theta_log_map j then Real.log (v (ξ (I j) m)) else 2 * posLog (v (ξ (I j) m))) + n * s) →
  ∀ ε > 0, ∀ᶠ m in (S.𝒰 : Filter ℕ), ∑ b, e b * minimal_height_height_bounds_and_theta_series_approximation (fun i => (x m b i : ℂ)) ≤ ε * S.h m
def trace_norm_inequality : Prop := ∀ (𝒰 : Ultrafilter ℕ) (ν : Type) [Fintype ν] (ξ pairing_eq_f_zero : ℕ → ν → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (c : Set ν) (𝓔 : Finset (MvPolynomial ν ℤ)),
  (∀ j, δ (fun m => ξ m j : ℕ → ℂ) = (fun m => pairing_eq_f_zero m j : ℕ → ℂ)) → (∀ j ∈ c, ∀ m, pairing_eq_f_zero m j = 0) →
  (∀ f ∈ 𝓔, ∀ m, MvPolynomial.aeval (ξ m) f = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x : ℂ → ν → ℂ, AnalyticAt ℂ x 0 ∧
    x 0 = ξ m ∧ HasDerivAt x (pairing_eq_f_zero m) 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ j ∈ c, x s j = ξ m j) ∧ ∀ f ∈ 𝓔, MvPolynomial.aeval (x s) f = 0
def analytic_ideal_preservation : Prop := ∀ (𝒰 : Ultrafilter ℕ) (K : Subfield ℂ) (ν : Type) [Fintype ν] (ξ : ℕ → ν → ℂ) (𝒟 : ν → MvPolynomial ν K)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (𝒢 : Set (MvPolynomial ν K)),
  (∀ a ∈ K, δ (fun _ => a : ℕ → ℂ) = 0) →
  (∀ j, δ (fun m => ξ m j : ℕ → ℂ) = (fun m => MvPolynomial.aeval (ξ m) (𝒟 j) : ℕ → ℂ)) →
  (∀ f ∈ 𝒢, ∀ m, MvPolynomial.aeval (ξ m) f = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∀ x : ℂ → ν → ℂ, AnalyticAt ℂ x 0 → x 0 = ξ m →
    (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt x (fun j => MvPolynomial.aeval (x s) (𝒟 j)) s) →
      ∀ f ∈ 𝒢, ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.aeval (x s) f = 0

variable {g : ℕ}
def poly_size_bound (M : ℕ) (τ : triplet_structure g) (c : separating_model_data g M) (z : Fin g → ℂ) : ℂ := theta_series_height_bounds_and_theta_series_approximation τ (fun i => ((c i : ℕ) : ℚ) / M) z
def coercion_difference (M : ℕ) (τ : triplet_structure g) (c₁ : separating_model_data g M) (z v : Fin g → ℂ) (c : separating_model_data g M) : ℂ :=
  deriv (fun s : ℂ => poly_size_bound M τ c (z + s • v) / poly_size_bound M τ c₁ (z + s • v)) 0
def two_pow_d_le_D (M : ℕ) (τ : triplet_structure g) (c : separating_model_data g M) (z v : Fin g → ℂ) : ℂ := deriv (logDeriv fun s : ℂ => poly_size_bound M τ c (z + s • v)) 0
def alg_hom_rename (M : ℕ) (τ : triplet_structure g) (c₀ : separating_model_data g M) (p q : separating_model_data g M → ℂ) : Option (Fin 4 × separating_model_data g M) → ℂ :=
  fun o => o.elim (epsilon_M M) fun i => ![growth_factor_growth_sequence_moments M c₀ τ, fun c => (growth_factor_growth_sequence_moments M c₀ τ c)⁻¹, p, q] i.1 i.2
def independence_union_theorem : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∀ a b c c' : separating_model_data g M, (∀ i, 2 ∣ (a i : ℕ) + b i + c i + c' i) →
  ∃ (n : (fin_g_coproduct g → Fin 2) → ℕ) (p : (fin_g_coproduct g → Fin 2) → Fin 4 → separating_model_data g M), ∀ τ ∈ symm_implies g, ∀ z w,
    2 ^ g * (poly_size_bound M τ a (z + w) * poly_size_bound M τ b (z - w) * rational_theta_series M τ c * rational_theta_series M τ c') = ∑ η, epsilon_M M ^ n η *
      (poly_size_bound M τ (p η 0) z * poly_size_bound M τ (p η 1) z * poly_size_bound M τ (p η 2) w * poly_size_bound M τ (p η 3) w)
def frame_orthogonality_property : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∀ (Z : Set (separating_model_data g M)) (c₀ c₁ : separating_model_data g M),
  ∃ (𝒟 : separating_model_data g M → separating_model_data g M → MvPolynomial (Option (Fin 4 × separating_model_data g M)) ℚ) (W : MvPolynomial (Option (Fin 4 × separating_model_data g M)) ℚ),
    ∀ τ ∈ symm_implies g, {c | rational_theta_series M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, poly_size_bound M τ c₁ z ≠ 0 →
      (∀ c, coercion_difference M τ c₁ z v c = ∑ b, MvPolynomial.aeval (alg_hom_rename M τ c₀ 0 fun e => poly_size_bound M τ e z / poly_size_bound M τ c₁ z) (𝒟 c b) *
        coercion_difference M τ c₀ 0 v b) ∧ two_pow_d_le_D M τ c₁ z v - two_pow_d_le_D M τ c₀ 0 v =
        MvPolynomial.aeval (alg_hom_rename M τ c₀ (coercion_difference M τ c₀ 0 v) fun e => poly_size_bound M τ e z / poly_size_bound M τ c₁ z) W
def matrix_factorization_bound_height_bounds_and_theta_series_approximation : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∃ n : ℕ, ∀ τ ∈ symm_implies g, ∀ (k : vector_field_and_frame_conditions) (c₀ c₁ : separating_model_data g M) (z : Fin g → ℂ)
  (u x : separating_model_data g M → k) (v : AbsoluteValue k ℝ) (κ : ℝ), epsilon_M M ∈ k → rational_theta_series M τ c₀ ≠ 0 → poly_size_bound M τ c₁ z ≠ 0 →
  (∀ c, (u c : ℂ) = growth_factor_growth_sequence_moments M c₀ τ c ∧ (x c : ℂ) = poly_size_bound M τ c z / poly_size_bound M τ c₁ z ∧ v (x c) ≤ 1) → 0 ≤ κ →
  (∀ p q, v (p + q) ≤ Real.exp κ * max (v p) (v q)) → ∃ A : Matrix (separating_model_data g M) (separating_model_data g M) k,
    (∀ b c, v (A b c) ≤ Real.exp (n * (κ + posLog (v 2⁻¹) + ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹))))) ∧
    ∀ w b, coercion_difference M τ c₀ 0 w b = ∑ c, (A b c : ℂ) * coercion_difference M τ c₁ z w c
def auxiliary_condition_b : Prop := ∀ g, chain_threshold_structure fun M => ∀ r (𝒰 : Ultrafilter ℕ) (T : ℕ → triplet_structure (g + r)) (pairing_eq_f_zero : ℕ → coefficient_sum_type g r M × coefficient_sum_type g r M → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)), (∀ m, T m ∈ extended_siegel_domain g r) →
  (∀ j, δ (fun m => scaling_factor_existence (theta_series_lie_algebra.co M (T m)) j : ℕ → ℂ) = (fun m => pairing_eq_f_zero m j : ℕ → ℂ)) →
  (∀ c c' m, pairing_eq_f_zero m ((none, c), (none, c')) = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ Δ : triplet_structure (g + r), Δ.IsSymm ∧ delta_i Δ = 0 ∧
    ∀ j, theta_series_lie_algebra.co M (T m) j.2 ≠ 0 → HasDerivAt (fun s : ℂ => scaling_factor_existence (theta_series_lie_algebra.co M (T m + s • Δ)) j) (pairing_eq_f_zero m j) 0
def theta_alpha_integrality_condition : Prop := set_indicator_representation fun g r M 𝔲 D => (∀ T ∈ extended_siegel_domain g r, ∀ (k : vector_field_and_frame_conditions) (e : coefficient_sum_type g r M → ℤ), epsilon_M M ∈ k →
    (∀ i, scaling_factor_existence (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (mod_p_map S) = 0) →
      ∏ j, theta_series_lie_algebra.co M T j ^ e j ∈ k) ∧
  ∀ i i', (∃ T ∈ extended_siegel_domain g r, D.θ T i * D.θ T i' ≠ 0) → ∑ j, D.α i j = ∑ j, D.α i' j ∧
    ∀ S ∈ 𝔲, ∑ j, ((D.α i j : ℚ) - D.α i' j) * j.1.elim 0 (mod_p_map S) = 0
def rank_factorization_dichotomy : Prop := ∀ (F : Type) [Field F] (k₀ : Subfield F) (ρ a : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (Ω : α → Fin ρ → F) (l : β → Fin ρ → F), (Matrix.of Ω).rank = a → (Matrix.of (Sum.elim Ω l)).rank = ρ → 0 < ρ →
  (∀ I I' : Fin ρ → α ⊕ β, (∀ j, ((I j).isLeft = true ↔ (j : ℕ) < a) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < a)) →
    (Matrix.of fun j => Sum.elim Ω l (I j)).det / (Matrix.of fun j => Sum.elim Ω l (I' j)).det ∈ k₀) →
  (∃ x : Fin ρ → F, x ≠ 0 ∧ (∀ b, Ω b ⬝ᵥ x = 0) ∧ ∀ b, l b ⬝ᵥ x ∈ k₀) ∨ ∃ (X : Matrix (Fin ρ) (Fin ρ) F) (I : Fin ρ → α),
    Matrix.of (fun j => Ω (I j)) * X = 1 ∧ ∀ b j, (Matrix.of Ω * X) b j ∈ k₀
def conditional_select (N : ℕ) (τ : triplet_structure g) (z : Fin g → ℂ) (I : Option (Fin g) → separating_model_data g N) : ℂ :=
  (Matrix.of fun i j : Option (Fin g) => j.elim (poly_size_bound N τ (I i) z) fun l =>
    deriv (fun s : ℂ => poly_size_bound N τ (I i) (z + s • Pi.single l 1)) 0).det
def main_nonvanishing_and_height_bound : Prop := ∀ g, ∃ N : ℕ, 0 < N ∧ 8 ∣ N ∧ (∀ τ ∈ symm_implies g, ∀ z, conditional_select N τ z ≠ 0) ∧
  (∀ M, 0 < M → N ∣ M → ∃ c : ℝ, ∀ τ ∈ symm_implies g, ∀ l : fin_g_coproduct g → ℤ, polynomial_data_structure (rational_theta_series M τ) → polynomial_data_structure (conditional_select N τ (affine_transform τ fun i => l i / M)) →
    (g + 2) * minimal_height_height_bounds_and_theta_series_approximation (rational_theta_series M τ) ≤ minimal_height_height_bounds_and_theta_series_approximation (conditional_select N τ (affine_transform τ fun i => l i / M)) + c) ∧
  ∀ (M k r : ℕ) (𝒮 : Finset (MvPolynomial (Fin r × separating_model_data g N) ℂ)), ∀ τ ∈ symm_implies g, 0 < M → N * k.factorial ∣ M →
    ∑ H ∈ 𝒮, H.totalDegree ≤ k → (∀ H ∈ 𝒮, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
      ∃ p : Fin r → fin_g_coproduct g → ℝ, MvPolynomial.eval (fun v => witt_index_inr_inr_inr_inl N τ (p v.1) v.2) H ≠ 0) →
    ∃ l : Fin r → fin_g_coproduct g → ℤ, ∀ H ∈ 𝒮, MvPolynomial.eval (fun v => witt_index_inr_inr_inr_inl N τ (fun i => l v.1 i / M) v.2) H ≠ 0
def intermediate_main_implication : Prop := quotient_ker_one_minus_sigma_mod_range → height_bound_implications → beta_representation_prop → schanuel_type_inequality_height_bounds_and_theta_series_approximation → auxiliary_condition_b → main_nonvanishing_and_height_bound → ratio_height_bound_height_bounds_and_theta_series_approximation
def full_main_implication : Prop := quotient_ker_one_minus_sigma_mod_range → ratio_height_bound_height_bounds_and_theta_series_approximation → beta_representation_prop → schanuel_type_inequality_height_bounds_and_theta_series_approximation → analytic_ideal_preservation → frame_orthogonality_property → matrix_factorization_bound_height_bounds_and_theta_series_approximation → auxiliary_condition_b → theta_alpha_integrality_condition → rank_factorization_dichotomy → orbit_stabilizer_axioms → height_upper_bound_in_open_set

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
