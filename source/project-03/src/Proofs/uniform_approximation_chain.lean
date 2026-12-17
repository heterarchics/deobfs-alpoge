module
public import Proofs.sum_product_conjectures
public import Proofs.product_entropy_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
open Finset Real NumberField IsDedekindDomain Module bounded_height_framework.V.algebraic_independence_bounding Height diophantine_approximation_height_bounds
open scoped Pointwise Classical

def uniform_approximation_statement : Prop := ∀ (s : ℕ) (ε : ℝ), ε ≤ 1 → 1 ≤ ε * s → product_entropy_bound_with_collision ε (1 / 2 ^ (50 * s))

def sumset_product_measure_condition (ε κ₁ K₁ : ℝ) : Prop := ∀ {Ω₁ Ω₂ α β γ : Type}
  (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ),
  μ₁.is_probability_measure_entropy_mutual_information_fundamentals → μ₂.is_probability_measure_entropy_mutual_information_fundamentals →
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.measure_of_event (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.measure_of_event fun ω => lam ω = l) →
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.measure_of_event (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.measure_of_event fun ω => mu ω = l) →
  (μ₁.finset_prod_x μ₂).y_determines_x W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) →
  (μ₁.finset_prod_x μ₂).measure_of_event (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1 ∨ ∃ Δ : ℕ, 1 ≤ Δ ∧
    κ₁ ≤ ((μ₁.finset_prod_x μ₂).indicator_embed W).measure_of_event (fun p => (Δ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) ∧
    μ₁.expected_value (fun ω => |(X ω : ℝ)|) + μ₂.expected_value (fun ω => |(Y ω : ℝ)|) ≤ K₁ * Δ

def ultraproduct_transfer_framework : Prop := ∀ (s : ℕ) (ε : ℝ), ε ≤ 1 → 1 ≤ ε * s →
  sumset_product_measure_condition ε (1 / 2 ^ (16000 * s ^ 2)) (2 ^ (16000 * s ^ 2))

def scale_constraints : Prop := ∀ (s : ℕ) (η : ℝ), η ≤ 1 → 1 ≤ η * s → ∀ (K : Type) [Field K] [NumberField K] (A B C : Finset K)
  (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) →
  (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => Quotient.mk (log_height_setoid K) ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N

def height_spectrum_decomposition_entropy_density_shifted_bounds : Prop := ∀ ε κ κ₁ K₁ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ₁ → 0 < K₁ → sumset_product_measure_condition ε κ₁ K₁ →
  ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : galois_descent_data_galois_descent_heights K), B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → σ.bad_partition_condition P A B C ε κ R₀ →
    ∀ q ∈ σ.sigma_bad_spectrum_filter P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.sigma_approximation_condition B C q Δ m K₁ κ₁

def height_spectrum_lower_bound : Prop := ∀ (t : ℕ) (ε κ : ℝ), 1 ≤ ε * t → 1 ≤ κ * t → product_entropy_bound_with_collision ε κ →
  ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : galois_descent_data_galois_descent_heights K), B.Nonempty → C.Nonempty →
    (0 : K) ∉ C → σ.bad_partition_condition P A B C ε κ R₀ → ∀ q ∈ σ.sigma_bad_spectrum_filter P C, ∀ (Δ : ℕ) (m : K → ℤ),
      σ.sigma_approximation_condition B C q Δ m t (1 / t) → 1 / 2 ^ 2 ^ (200 * t ^ 3) ≤ σ.sigma_separation_measure B C q Δ R₀

def sumset_product_growth_implication : Prop := ∀ n u R₀ : ℕ, sub_fin_succ 3 (3 * 10 ^ 8 * (n + 1) ^ 2) ≤ u → 1 ≤ R₀ →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ u → ∀ (A B C : Finset K) (N : ℕ), A.Nonempty → B.Nonempty →
    C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
    2 ^ (u + 2) ^ 3 * (10 * R₀) ^ (10 * (n + 1)) ≤ N →
    (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) →
    (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) → lattice_reduction_core K (1 / u) u R₀

def main_chain_implication_entropy_density_shifted_bounds : Prop := uniform_approximation_statement → ultraproduct_transfer_framework → scale_constraints → height_spectrum_decomposition_entropy_density_shifted_bounds → height_spectrum_lower_bound → sumset_product_growth_implication

def height_bound_on_finite_set : Prop := ∀ (r H : ℕ) (K : Type) [Field K] [NumberField K] (U : Finset K),
  finrank ℚ K ≤ r → (∀ x ∈ U, degree_weight_finsupp x ≤ H) → #U ≤ 2 ^ (10 * (r + 1) ^ 3 * (H + 1))

def pi_finset_filter_cardinality_bound_entropy_density_shifted_bounds : Prop := ∀ (e m : ℕ) (K : Type) [Field K] [CharZero K] (U : Fin m → Finset K) (R : ℕ),
  1 ≤ R → (∀ j, R ≤ #(U j)) → (#((Fintype.piFinset U).filter fun u => has_small_degree_annihilator e u) : ℝ) * R ≤
    (2 ^ (e + 2) ^ (m + 2) : ℕ) * #(Fintype.piFinset U)

def discriminant_log_bound_entropy_density_shifted_bounds_3 : Prop := ∀ (r : ℕ) (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K) (T : ℝ),
  finrank ℚ K ≤ r → 0 ≤ T → IntermediateField.adjoin ℚ (Set.range u) = ⊤ → (∀ j, degree_weight_finsupp (u j) ≤ T) →
    Real.log |(discr K : ℝ)| ≤ finrank ℚ K * (4 * r ^ 2 * T + 2 * r ^ 2)

def galois_divisor_group (G : ℕ → ℕ) : Prop := ∀ (r k g : ℕ) (ε : ℝ), 3 * k + 2 ≤ g → r ≤ g → 3 ≤ ε * g →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : K) (u : Fin k → K) (T : ℝ), 0 ≤ T → s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
    (∀ q ∉ S, valuation_log_val q s = 0 ∧ ∀ j, valuation_log_val q (u j) = 0) → degree_weight_finsupp s ≤ T → (∀ j, degree_weight_finsupp (u j) ≤ T) →
    ¬ has_small_degree_annihilator (G g) (fun o : Option (Fin k) => o.elim s u) →
      (∑ q ∈ S, ∑ j, (max 0 (valuation_log_val q (u j - 1)) : ℝ) * local_height_weight q) / finrank ℚ K ≤
        ∑ q ∈ S, local_height_weight q + (4 * r ^ 2 + 1) * T + ε * ∑ j, degree_weight_finsupp (u j) + (2 * r ^ 2 + 2 * k + G g)

def discriminant_implies_weighted_bound : Prop := discriminant_log_bound_entropy_density_shifted_bounds_3 → ∀ G : ℕ → ℕ, weighted_valuation_sumset_bound G → galois_divisor_group G

def nonexistence_of_property_via_growth (G : ℕ → ℕ) : Prop := ∀ u g : ℕ, 1 ≤ u → g = 2000 * u ^ 5 → g ≤ G g →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ u → ¬ lattice_reduction_core K (1 / u) u (2 ^ (G g + 2) ^ g)

def height_and_filter_implies_nonexistence_entropy_density_shifted_bounds_3 : Prop := height_bound_on_finite_set → pi_finset_filter_cardinality_bound_entropy_density_shifted_bounds → ∀ G, galois_divisor_group G → nonexistence_of_property_via_growth G

def tower_growth_condition_entropy_density_shifted_bounds : Prop := ∀ N₀ : ℕ → ℕ → ℕ, (∀ d n, 1 ≤ N₀ d n) → sum_product_estimate_conjecture N₀ →
  higher_moment_bound_conjecture fun h d n => (2 * N₀ d (h ^ 2 * (n + 1) - 1)) ^ h

def entropy_method_data : Prop := (∀ j x y, x ≤ y → sub_fin_succ j x ≤ sub_fin_succ j y) ∧ (∀ j x, x ≤ sub_fin_succ j x) ∧
  (∀ d n u g : ℕ, u = sub_fin_succ 3 (3 * 10 ^ 8 * (n + 1) ^ 2 + d) → g = 2000 * u ^ 5 →
    2 ^ (u + 2) ^ 3 * (10 * 2 ^ (sub_fin_succ 5 (10 ^ 8 * (g + 1) ^ 3) + 2) ^ g) ^ (10 * (n + 1)) ≤
      sub_fin_succ 9 (10 ^ 9 * (n + 1) ^ 2 + d)) ∧
  ∀ h d n : ℕ, 2 ≤ h → (2 * sub_fin_succ 9 (10 ^ 9 * (h ^ 2 * (n + 1) - 1 + 1) ^ 2 + d)) ^ h ≤
    sub_fin_succ 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

theorem main_composite_bound (left : sumset_product_growth_implication) (limit_of_primewise_limit : entropy_method_data) (telescope : tower_growth_condition_entropy_density_shifted_bounds)
    (none : nonexistence_of_property_via_growth fun g => sub_fin_succ 5 (10 ^ 8 * (g + 1) ^ 3)) : specific_sum_product_conjecture ∧ specific_moment_bound_conjecture := by
  obtain ⟨mono, self, three, many⟩ := limit_of_primewise_limit
  have sp : specific_sum_product_conjecture := by
    intro d n F _ _ hF A B C N hA hB hC h_bound_37 h_log_nonneg_15 hAN hBN h_c0_le_n hN
    by_contra h
    push Not at h
    obtain ⟨u, hu⟩ : ∃ u, u = sub_fin_succ 3 (3 * 10 ^ 8 * (n + 1) ^ 2 + d) := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = 2000 * u ^ 5 := ⟨_, rfl⟩
    have hd : 3 * 10 ^ 8 * (n + 1) ^ 2 + d ≤ u := hu ▸ self _ _
    have hn : 0 < (n + 1) ^ 2 := by positivity
    have hG : g ≤ sub_fin_succ 5 (10 ^ 8 * (g + 1) ^ 3) :=
      le_trans (by have := Nat.le_self_pow (n := 3) (by norm_num) (g + 1); omega) (self _ _)
    have hu' : sub_fin_succ 3 (3 * 10 ^ 8 * (n + 1) ^ 2) ≤ u := (mono 3 _ _ (Nat.le_add_right _ d)).trans hu.ge
    exact none u g (by omega) hg hG F (by omega)
      (left n u _ hu' Nat.one_le_two_pow F (by omega) A B C N hA hB hC h_bound_37 h_log_nonneg_15
        hAN hBN h_c0_le_n ((three d n u g hu hg).trans hN) h.1 h.2)
  refine ⟨sp, fun h d n hh F _ _ hF A hA => (telescope _ (fun d n => ?_) sp h d n hh F hF A hA).trans ?_⟩
  · have hn : 0 < (n + 1) ^ 2 := by positivity
    exact le_trans (by omega) (self 9 (10 ^ 9 * (n + 1) ^ 2 + d))
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast many h d n hh) (le_max_of_le_left (Nat.cast_nonneg _))

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
