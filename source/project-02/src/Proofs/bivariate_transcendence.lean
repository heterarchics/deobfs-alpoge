import Proofs.algebraic_integer_height_bound
import Proofs.modular_form_axioms
import Proofs.height_approximation_bounds

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve.admissible_growth
open height_bound_conjectures_2 CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField
open derivation_interpolation_data geometric_setup_field_extension_valuation smooth_proper_integral_curve.extended_curve_data
open integral_covering_and_lifting (leading_term_at_k bounded_support_step)
open differential_operator_structure (order_gap_property coprime_polynomial_existence valuation_hahn_evaluation)
open LaurentSeries (derivative)
open scoped LaurentSeries

def eval_polynomial_family {K L : Type} [Field K] [Field L] [Algebra K L] {D k : ℕ} (y z : L) (q : Fin D × Fin k → K) : L :=
  ∑ i, algebraMap K L (q i) * (y ^ (i.1 : ℕ) * z ^ (i.2 : ℕ))

def bivariate_dependence (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] (D k : ℕ) (y z u : L) : Prop :=
  ∃ p q : Fin D × Fin k → K, (p ≠ 0 ∨ q ≠ 0) ∧ u * eval_polynomial_family y z q = eval_polynomial_family y z p

def transcendental_finite_dim_bound (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] (u : L) (n : ℕ) : Prop :=
  Transcendental K u ∧ FiniteDimensional K⟮u⟯ L ∧ finrank K⟮u⟯ L ≤ n

def eventually_rat_approximation_pow4 : Prop := ∀ k n : ℕ, ∃ D, ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (y z u : L),
  transcendental_finite_dim_bound K y k → transcendental_finite_dim_bound K z n → transcendental_finite_dim_bound K u n → bivariate_dependence K D k y z u

def order_bound_implies_valuation : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (j : L →ₐ[K] K⸨X⸩) (k : ℕ) (y z : L), 0 < k →
  leading_term_at_k k (j y) → leading_term_at_k (k + 1) (j z) → (∀ f ∈ Algebra.adjoin K {y, z}, (j f).order ≤ 0) → K⟮y, z⟯ = ⊤ →
    transcendental_finite_dim_bound K y k ∧ transcendental_finite_dim_bound K z (k + 1)

def valuation_preservation_under_ring_map_hahn_series_laurent_diophantine_approximation_3 : Prop := ∀ (F K F' K' : Type) [Field F] [Field K] [Field F'] [Field K'] [Algebra F K] [Algebra F' K']
  (σ : F →+* F') (ψ : K →+* K') (u : K) (n : ℕ), ψ.comp (algebraMap F K) = (algebraMap F' K').comp σ →
  adjoin F' (Set.range ψ) = ⊤ → Algebra.Transcendental F' K' → transcendental_finite_dim_bound F u n → transcendental_finite_dim_bound F' (ψ u) n

def laurent_series_derivative : Prop := ∀ (F K E : Type) [Field F] [Field K] [Field E] [Algebra F K] (σ : F →+* E) (Θ : K →+* E⸨X⸩)
  (τ u d : K), Θ.comp (algebraMap F K) = (algebraMap E E⸨X⸩).comp σ → D F K u = d • D F K τ →
    derivative E (Θ u) = Θ d * derivative E (Θ τ)

def laurent_series_subalgebra_properties (B : Subalgebra ℂ ℂ⸨X⸩) (ev : ℂ → B →ₐ[ℂ] ℂ) : Prop := (∀ f, bounded_support_step {a | ‖a‖ ≤ 1} f → f ∈ B) ∧
  (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧ ∀ f : B,
    (∀ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, HasSum (fun n : ℤ => f.1.coeff n * s ^ n) (ev s f)) ∧
    (∃ f' : B, f'.1 = LaurentSeries.derivative ℂ f.1 ∧ ∀ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, HasDerivAt (ev · f) (ev s f') s) ∧
    (f ≠ 0 → {s ∈ Metric.ball (0 : ℂ) 1 \ {0} | ev s f = 0}.Countable) ∧ ((∀ n < 0, f.1.coeff n = 0) →
      DifferentiableOn ℂ (Function.update (ev · f) 0 (f.1.coeff 0)) (Metric.ball 0 1))

theorem exists_laurent_subalgebra (h : valuation_hahn_evaluation) : ∃ B ev, laurent_series_subalgebra_properties B ev := h

def good_laurent_element (k : ℕ) (y : ℂ⸨X⸩) : Prop := leading_term_at_k k y ∧ bounded_support_step {a | ‖a‖ ≤ 1} y

def factorizable_laurent_element (B : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (η : ℂ⸨X⸩) : Prop := (∀ n < 0, η.coeff n = 0) ∧ ∃ (y : ℂ⸨X⸩) (n e : ℕ)
  (a : Fin n → ℂ), good_laurent_element k y ∧ (∀ i, ‖a i‖ ≤ 1) ∧ (∏ i, (y - algebraMap ℂ _ (a i))) ^ e * η ∈ B

def multivariate_weight_bound : Prop := ∀ (ι : Type) [Fintype ι] (w : ι → ℕ) (M : ℕ) (Λ ρ : ℝ), Function.Injective w → 0 < ρ →
  ∃ r₀ > (0 : ℝ), ∀ Q : Finset (ι → ℂ), Q.card ≤ M → ∃ r ∈ Set.Icc r₀ ρ, ∀ q ∈ Q, q ≠ 0 →
    ∃ i, q i ≠ 0 ∧ ∀ j ≠ i, Λ * (‖q j‖ / r ^ w j) ≤ ‖q i‖ / r ^ w i

def derivative_nonvanishing_bound : Prop := ∀ k D M : ℕ, 0 < k → ∃ c : ℝ, ∀ B ev (y z : ℂ⸨X⸩) (Q : Finset (Fin D × Fin k → ℂ)),
  laurent_series_subalgebra_properties B ev → good_laurent_element k y → good_laurent_element (k + 1) z → Q.card ≤ M → ∃ r ∈ Set.Ioo (0 : ℝ) (1 / 50), ∀ q ∈ Q, q ≠ 0 →
    ∀ a a' : B, a.1 = eval_polynomial_family y z q → a'.1 = derivative ℂ a.1 → ∀ s : ℂ, ‖s‖ = r →
      ev s a ≠ 0 ∧ ‖ev s a'‖ ≤ c * ‖ev s a‖

def weighted_size_valuation : Prop := ∀ (k D M m N : ℕ), 0 < k → ∃ c ≥ (1 : ℝ), ∀ B ev (y z η : ℂ⸨X⸩) (L : Type) [Field L] [Countable L]
  (Θ : L →+* ℂ⸨X⸩) (Z : Finset (ℂ⸨X⸩ × L)), laurent_series_subalgebra_properties B ev → good_laurent_element k y → good_laurent_element (k + 1) z →
  (∀ f, Θ f ∈ ℂ⟮y, z⟯) → factorizable_laurent_element B k η → Z.card ≤ M →
  (∀ x ∈ Z, x.1 ≠ 0 ∧ bivariate_dependence ℂ D k y z x.1 ∧ η = Θ x.2 * (derivative ℂ x.1 / x.1) ^ m) →
  (∀ χ : L →+* ℂ, (∀ f a, Θ f = algebraMap ℂ _ a → χ f = a) → ∃ x ∈ Z, ‖χ x.2‖ ≤ N) → ‖η.coeff 0‖ ≤ c

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

variable (F) in
def derivative_pair_condition (τ : K) (M : ℕ) (z : K × K) : Prop := D F K z.1 = z.2 • D F K τ ∧ z.2 ≠ 0 ∧ finrank F⟮z.1⟯ K ≤ M

def finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (σ : F →+* ℂ) (m M N : ℕ) (s τ : K) : Prop := ∃ Z : Finset (K × K), Z.card ≤ M ∧ (∀ z ∈ Z, derivative_pair_condition F τ M z) ∧
  ∀ χ : padic_norm_bounds K σ, ∃ z ∈ Z, ‖χ.1 (s * (z.1 / z.2) ^ m)‖ ≤ N

end

def transcendental_constant_coefficient_bound : Prop := ∀ k m M N : ℕ, 0 < k → ∃ c ≥ (1 : ℝ), holds_for_all_number_field_extensions_field_extension_valuation fun F K _ _ _ _ => ∀ B ev (σ : F →+* ℂ)
  (Θ : K →+* ℂ⸨X⸩) (y z : ℂ⸨X⸩) (s τ : K), laurent_series_subalgebra_properties B ev → Θ.comp (algebraMap F K) = (algebraMap ℂ _).comp σ →
  good_laurent_element k y → good_laurent_element (k + 1) z → (∀ f ∈ Algebra.adjoin ℂ {y, z}, f.order ≤ 0) → adjoin ℂ (Set.range Θ) = ℂ⟮y, z⟯ →
  Transcendental F τ → factorizable_laurent_element B k (Θ s * derivative ℂ (Θ τ) ^ m) → finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation σ m M N s τ →
    ‖(Θ s * derivative ℂ (Θ τ) ^ m).coeff 0‖ ≤ c

def algebraic_embedding_coefficient_bound : Prop := ∀ g m M N : ℕ, 0 < g → ∃ c ≥ (1 : ℝ), holds_for_all_number_field_extensions_field_extension_valuation fun F K _ _ _ _ => ∀ (E : Type) [Field E]
  [Algebra F E] (j : K →ₐ[F] F⸨X⸩) (n : ℕ) (χ : Fin n → valuation_adjoin_subalgebra j →ₐ[F] F) (σ : E →+* ℂ) (ι : valuation_adjoin_subalgebra j →ₐ[F] E⸨X⸩)
  (μ : E) (s τ : K), (j τ).order = 1 → order_gap_property g (valuation_adjoin_subalgebra j) → approximation_property_height_bound_conjectures_3 g χ (InfinitePlace.mk σ).1 ι μ →
  bounded_coefficient_condition_height_bound_conjectures_3 m χ (j s * derivative F (j τ) ^ m) → finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (σ.comp (algebraMap F E)) m M N s τ →
    ‖σ (μ ^ m * algebraMap F E ((j s * derivative F (j τ) ^ m).coeff 0))‖ ≤ c

def polynomial_evaluation_bound_hahn_series_laurent_diophantine_approximation : Prop := ∀ m M N : ℕ, ∃ c ≥ (1 : ℝ), holds_for_all_number_field_extensions_field_extension_valuation fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (T s : K) (n e : ℕ)
  (β : Fin n → F) (p : Polynomial F) (R : ℝ), Transcendental F T → F⟮T⟯ = ⊤ → 0 < R → (∀ j, ‖σ (β j)‖ ≤ R) →
  s * (∏ j, (1 - algebraMap F K (β j) * T)) ^ e = Polynomial.aeval T p → finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation σ m M N s T →
    ‖σ (p.coeff 0)‖ ≤ c * R ^ m

def height_bound_condition_hahn_series_laurent_diophantine_approximation {F : Type} [Field F] [NumberField F] {C : smooth_proper_integral_curve F} (x : C.pointed_stalk_hom) (T : Set C.X) (m M N : ℕ) (h : ℝ) :
    Prop := ∀ (t : C.field) (s : InfinitePlace F → C.field) (a : InfinitePlace F → F) (s' : FinitePlace F → C.field)
  (a' : FinitePlace F → F), ideal_scaling_condition x t →
  (∀ v, periodic_function_structure x T m t (s v) (a v) ∧ ∀ σ, InfinitePlace.mk σ = v → finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation σ m M N (s v) t) →
  (∀ v, periodic_function_structure x T m t (s' v) (a' v) ∧ valuation_subring_condition_field_extension_valuation (s' v • omega_tprod F m (D F _ t)) v.1) →
  {v : FinitePlace F | v (a' v) ≠ 1}.Finite →
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤ h

def existence_of_height_constant_hahn_series_laurent_diophantine_approximation (g n : ℕ) : Prop := ∀ m M N : ℕ, 0 < m → ∃ c : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] (P : Pair F) (σ : P.matrix_split_data E n) (h : ℝ), P.C.genus_2 = g → P.pair_height_property h →
    height_bound_condition_hahn_series_laurent_diophantine_approximation σ.x (σ.p ⁻¹' P.Δ) m M N (finrank ℚ E * (m * h + c))

def global_height_bound_conjecture : Prop := ∀ g n, 0 < g → existence_of_height_constant_hahn_series_laurent_diophantine_approximation g n

def zero_genus_height_bound : Prop := ∀ n, 2 ≤ n → existence_of_height_constant_hahn_series_laurent_diophantine_approximation 0 n

def diophantine_approximation_condition_hahn_series_laurent_diophantine_approximation_2 {E : Type} [Field E] {C : smooth_proper_integral_curve E} (x : C.pointed_stalk_hom) (T : Set C.X) {n n' : ℕ}
    (a : Fin n → E) (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) : Prop := ∃ (τ : C.field) (l : E)
  (Y : Set (C.field × E)) (Z : Finset (C.field × C.field)), ideal_scaling_condition x τ ∧ l ≠ 0 ∧ Y.Finite ∧
    (∀ y ∈ Y, periodic_function_structure x T m τ y.1 y.2) ∧ Z.card ≤ M ∧ (∀ z ∈ Z, derivative_pair_condition E τ M z) ∧
    ∀ β : ℕ+ → Set E, norm_structure_extended_scheme_height_properties β → ∃ y ∈ Y, (∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * y.2 ^ k) ∧
      ∀ β' : ℕ+ → Set C.field, norm_structure_extended_scheme_height_properties β' → (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) →
        ∃ z ∈ Z, y.1 * (z.1 / z.2) ^ m ∈ β' N

def valuation_condition_on_derivation : Prop := ∀ (m k M : ℕ) (N : ℕ+), 0 < m → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : smooth_proper_integral_curve E) (x : C.pointed_stalk_hom) T (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (h : ℝ), a ≠ 0 → b ≠ 0 →
  diophantine_approximation_condition_hahn_series_laurent_diophantine_approximation_2 x T a b m k M N → height_bound_condition_hahn_series_laurent_diophantine_approximation x T m M N h → m * (logHeight a - logHeight b) ≤ k * h + c * finrank ℚ E

def cells_condition : Prop := ∀ (Φ : geometric_setup_structure) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k : ℕ),
  integral_closeness_condition Φ.π Φ.log_of_bounded → good_frame_structure_algebraic_number_theory_minkowski Φ.log_of_bounded s r k → ∃ m > 0, ∃ (M : ℕ) (N : ℕ+), ∀ (E : Type) [Field E] [NumberField E]
    (φ : Φ.pullback_context E) (x : φ.C.pointed_stalk_hom) a b, φ.i x.sequence_term ∉ Set.range Φ.z → nonvanishing_at_points (x.1 ≫ φ.i) s a →
      nonvanishing_at_points (x.1 ≫ φ.i) r b → diophantine_approximation_condition_hahn_series_laurent_diophantine_approximation_2 x (φ.i ⁻¹' Set.range Φ.z) a b m k M N

def modular_form_axioms_imply_rat_approximation : Prop := verification_structure_A → eventually_rat_approximation_pow4
def multivariate_weight_bound_implies_derivative_nonvanishing_hahn_series_laurent_diophantine_approximation_2 : Prop := multivariate_weight_bound → derivative_nonvanishing_bound
def prop_l_implication : Prop := derivative_nonvanishing_bound → weighted_size_valuation
def long_implication_chain_one_hahn_series_laurent_diophantine_approximation_2 : Prop := verification_structure_A → eventually_rat_approximation_pow4 → order_bound_implies_valuation → valuation_preservation_under_ring_map_hahn_series_laurent_diophantine_approximation_3 → laurent_series_derivative → weighted_size_valuation → transcendental_constant_coefficient_bound
def valuation_subring_main_results : Prop := verification_structure_A → coprime_polynomial_existence → valuation_hahn_evaluation → resolution_approximation_system.divisor_chart_data.nonarchimedean_log_bound → transcendental_constant_coefficient_bound → algebraic_embedding_coefficient_bound
def short_implication_chain : Prop := verification_structure_A → valuation_hahn_evaluation → transcendental_constant_coefficient_bound → polynomial_evaluation_bound_hahn_series_laurent_diophantine_approximation

theorem main_theorem_hahn_series_laurent_diophantine_approximation (weighted_tree_extension : global_height_bound_conjecture) (lines : zero_genus_height_bound) (bound : valuation_condition_on_derivation) (cells : cells_condition) :
    additive_error_bound := by
  intro g n hyp Φ ν ν' s r k composition_is_well_behaved hk algebra_presentation_from_quadratic
  obtain ⟨m, hm, M, N, hc⟩ := cells Φ ν ν' s r k composition_is_well_behaved algebra_presentation_from_quadratic
  obtain ⟨c, hb⟩ := bound m k M N hm
  obtain ⟨c', ht⟩ : ∃ c' : ℝ, _ := (g.eq_zero_or_pos.elim (fun e => e ▸ lines n (by omega)) (weighted_tree_extension g n) : existence_of_height_constant_hahn_series_laurent_diophantine_approximation g n)
    m M N hm
  refine ⟨(c' + c / k) / m, ?_⟩
  rintro F _ _ P w gen ⟨E, _, _, _, σ, t, i, a, b, hi, hz, ha, hb', rfl⟩ h hh
  have key := hb E σ.C σ.x _ ν ν' a b _ ha.1 hb'.1
    (hc E ⟨σ.C, t, i, hi⟩ σ.x a b (fun h => P.off (σ.point ▸ hz.le h)) ha hb') (by
      have := ht F E P σ h gen hh
      rwa [← hz] at this)
  have pos : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left (key.trans_eq ?_) hm'
  field_simp
  ring

end bounded_height_framework.smooth_proper_integral_curve.admissible_growth
