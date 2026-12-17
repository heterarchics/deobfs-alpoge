import Proofs.scheme_approximation_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds

open Module reduced_basis_valuation IntermediateField Polynomial
open scoped NNReal Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k)

def sqrt_eight_lambda_eta (φ : K) : k[X] := Classical.epsilon fun p => aeval (AdjoinSimple.gen k X.x) p = Algebra.trace k⟮X.x⟯ K φ

def degree_2 : ℕ := finrank k⟮X.x⟯ K

def minimal_poly_product : K := ∏ i, (X.x - algebraMap k K (b i))

structure tower_solution : Prop where
  inj : Function.Injective b
  two : 2 ≤ s
  restricted_degree : ∀ y : valuation_subring_data_reduced_basis_valuation k K, y.upper_tail_sup 0 X.x → X.K y ≠ 0 → y.val X.x ∈ Set.range b
  inf : ∀ y : valuation_subring_data_reduced_basis_valuation k K, y.upper_tail_sup (-1) X.x

def val_ev_dominated_by_const (p : k[X]) (c : k) (ρ : ℝ) : ℝ := ⨆ j, v ((taylor c p).coeff j) * ρ ^ j

def g_image_finset (w : ℕ) (φ : K) (c : k) (ρ : ℝ) : ℝ :=
  (⨆ i : Fin (degree_2 X), val_ev_dominated_by_const v (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) *
    (ρ / ∏ j, max ρ (v (c - b j))) ^ w

def pairwise_sup_bound (w : ℕ) (φ : K) : ℝ := ⨆ π : Fin s × Fin s, g_image_finset v X b w φ (b π.1) (v (b π.1 - b π.2))

def prod_mk_2 (u : Fin s → k) (φ : K) : k :=
  ∑ i, u i * (sqrt_eight_lambda_eta X (φ * minimal_poly_product X b)).eval (b i) / ∏ j ∈ Finset.univ.erase i, (b i - b j)

def conditional_on_K_parameters (u : Fin s → k) (π : Fin s × Fin s) : k := (u π.1 - u π.2) / (b π.1 - b π.2)

def sup_det_log_bound (u : Fin r → Fin s → k) (n : ℕ) : ℝ := Real.log (⨆ (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)),
  v (Matrix.of fun i j => conditional_on_K_parameters b (u (σ.1 i)) (σ.2 j)).det)

abbrev dim (g w : ℕ) : ℕ := (2 * w - 1) * (g - 1)

def witt_congruence_pair (w : ℕ) {n : ℕ} (e : Fin n → K) (δ : ℝ) : Prop := Submodule.span k (.range e) = X.R w 0 ∧ ∀ a : Fin n → k,
  (⨆ i, v (a i)) ≤ Real.exp δ * pairwise_sup_bound v X b w (∑ i, a i • e i) ∧ pairwise_sup_bound v X b w (∑ i, a i • e i) ≤ Real.exp δ * ⨆ i, v (a i)

def bounded_hull (A : Set K) : Set K :=
  {φ | ∃ (n : ℕ) (c : Fin n → k) (q : Fin n → K), (∀ i, q i ∈ A ∧ v (c i) ≤ 1) ∧ φ = ∑ i, c i • q i}

def power_ring_hom (q : k) : ℝ := max 0 (-Real.log (v q))

section

variable {g : ℕ} (n₀ n₁ : ℕ) (G : ∀ w, Fin (dim g w) → K) (q : k) (ν : ℕ)

def special_element_set_scheme_height_bounds_2 : Set K := {η | η ∈ bounded_hull v (.range (G 2)) ∧ ∀ j, η * G (2 * n₀ + n₁ - 1) j ∈ bounded_hull v
  ({φ | ∃ i i' l, φ = (G n₀ i * X.D (G n₀ i') - G n₀ i' * X.D (G n₀ i)) * G n₁ l} ∪
    {φ | ∃ (i : Fin (dim g 2)) (l : _), ν ≤ i ∧ φ = G 2 i * G (2 * n₀ + n₁ - 1) l} ∪
    .range fun i => q • G (2 * n₀ + n₁ + 1) i)}

structure step_case (u : Fin r → Fin s → k) (δ θ : ℝ) : Prop where
  ne : q ≠ 0
  of_target : ∀ w ∈ ({2, n₀, n₁, 2 * n₀ + n₁ - 1, 2 * n₀ + n₁ + 1} : Finset ℕ), witt_congruence_pair v X b w (G w) δ
  op : ∀ η ∈ special_element_set_scheme_height_bounds_2 v X n₀ n₁ G q ν, ∀ a, v (prod_mk_2 X b (u a) η) ≤ Real.exp θ

end

def uniform_statement_scheme_scheme_height_bounds (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (_ : Frame Ω F)
    (_ : Valuation Ω ℝ≥0) (s : ℕ), (Fin s → Ω) → Prop) : Prop :=
  uniformly_for_all_frames fun L Ω F _ _ _ _ _ _ X β => 2 ≤ genus_2 Ω F → ∀ (s : ℕ) (b : Fin s → Ω), tower_solution X b → p L Ω F X β s b

def base_case_property_scheme_height_bounds : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (X : Frame k K) (s : ℕ)
  (b : Fin s → k), tower_solution X b → (∀ u, ∃ ξ : K →ₗ[k] k, ∀ η ∈ X.R 2 0, ξ η = prod_mk_2 X b u η) ∧
    ∀ (d : Derivation ℤ k k) a, good_element_condition_growth_sequence_moments d a → ∀ η ∈ X.R 2 0, frame_deriv_sum X a η = -prod_mk_2 X b (fun i => d (b i)) η

def norm_compatibility_property : Prop := uniform_statement_scheme_scheme_height_bounds fun _ _ _ _ _ _ _ _ X β _ b => ∀ w : ℕ, 0 < w → ∀ φ ∈ X.R w 0,
  pairwise_sup_bound (fun a => β a) X b w φ = frame_sup_norm_reduced_basis_valuation X w β φ

def derivation_bound_property_scheme_height_bounds : Prop := uniform_statement_scheme_scheme_height_bounds fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω), (∀ a, ∀ η ∈ X.R 2 0, ξ a η = prod_mk_2 X b (u a) η) →
    diophantine_approximation_main_results L X β ξ ((2 * genus_2 Ω F - 2) * sup_det_log_bound (fun a => β a) b u r)

def main_inductive_property_scheme_height_bounds : Prop := ∀ g : ℕ, ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℝ,
  uniform_statement_scheme_scheme_height_bounds fun L Ω F _ _ _ _ _ X β s b => genus_2 Ω F = g → ∀ (r ν : ℕ) (u : Fin r → Fin s → Ω)
    (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (δ θ : ℝ), 0 ≤ δ → 0 ≤ θ →
    (∀ a, ∀ η ∈ X.R 2 0, ξ a η = prod_mk_2 X b (u a) η) → step_case (fun a => β a) X b n₀ n₁ G q ν u δ θ →
      diophantine_approximation_main_results L X β ξ ((2 * g - 2) * (θ + sup_det_log_bound (fun a => β a) b u r - sup_det_log_bound (fun a => β a) b u 1) +
        3 * ν * power_ring_hom (fun a => β a) q + A * δ)

def modular_action_structure : Prop := base_case_property_scheme_height_bounds ∧ norm_compatibility_property ∧ derivation_bound_property_scheme_height_bounds ∧ main_inductive_property_scheme_height_bounds

end bounded_height_framework.scheme_height_bounds
