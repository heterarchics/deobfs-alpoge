import Proofs.height_approximation_bounds
import Proofs.valuation_derivation_data

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V IsLocalRing Module IntermediateField Filter Height NumberField Polynomial WithZero
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data ultraproduct_valuation_hierarchy height_bound_conjectures_2
open scoped Classical LaurentSeries

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

def compatible_extension (x : place_type_measure_minkowski_constructions K L) (u : L) (J : L →ₐ[K] K⸨X⸩) : Prop := J u = HahnSeries.single 1 1 ∧ ∀ z, (J z).order = x.to_fin_conversion z

def theta_system {A : Type} [CommRing A] [Algebra K A] {n : ℕ} (u : A) (c : Fin n → K) (q : Fin n → Fin n → Fin n → K)
    (w : Fin n → A) : Prop := ∀ i, w i = algebraMap K A (c i) + u * ∑ a, ∑ a', q i a a' • (w a * w a')

variable (K L) in
structure local_data_structure_discriminant_height_main : Type where
  n : ℕ
  u : L
  w : Fin n → L
  q : Fin n → Fin n → Fin n → K
  z : ℕ → L

structure local_data_structure_discriminant_height_main.good_function_structure_probabilistic_independence_bounds (Δ : local_data_structure_discriminant_height_main K L) (g : ℕ) (x : place_type_measure_minkowski_constructions K L) : Prop where
  ord : x.to_fin_conversion Δ.u = 1
  reg : ∀ i, x.1 (Δ.w i) ≤ 1
  sys : theta_system Δ.u (fun i => x.ev (Δ.w i)) Δ.q Δ.w
  pole : ∀ k ∈ Set.Icc (2 * g) (4 * g + 1), Δ.z k ∈ bounded_element_submodule (k • scaled_y0 x) ∧ Δ.z k * Δ.u ^ k ∈ Set.range Δ.w ∧
    x.ev (Δ.z k * Δ.u ^ k) = 1

def local_data_structure_discriminant_height_main.bounded_support_step (Δ : local_data_structure_discriminant_height_main K L) (g : ℕ) (x : place_type_measure_minkowski_constructions K L) (y : Fin m → place_type_measure_minkowski_constructions K L) (b : Set K) : Prop :=
  (∀ i, x.ev (Δ.w i) ∈ b) ∧ (∀ i a a', Δ.q i a a' ∈ b) ∧ ∀ k ∈ Set.Icc (2 * g) (4 * g + 1), ∀ j, (y j).ev (Δ.z k) ∈ b

def eventually_proj_converges (x : place_type_measure_minkowski_constructions K L) (y : Fin m → place_type_measure_minkowski_constructions K L) : Prop := x ∉ Set.range y ∧ Function.Injective y

def coefficient_boundedness_condition (g : ℕ) (x : place_type_measure_minkowski_constructions K L) (y : Fin m → place_type_measure_minkowski_constructions K L) (t : L) (z : ℕ → L) (b : Set K) : Prop := ∀ J, compatible_extension x t J →
  ∀ k ∈ Set.Icc (2 * g) (4 * g), z k ∈ bounded_element_submodule (k • scaled_y0 x) ∧ (J (z k)).coeff (-k) = 1 ∧ (∀ n, (J (z k)).coeff n ∈ b) ∧
    ∀ j, (y j).ev (z k) ∈ b

section
variable {Φ : presentation_data_field_extension_valuation} {d : Derivation K L L} (S : derivation_data_structure Φ d)

def is_upper_bound_valuation (U : Set L) (κ : L) : Prop := ∃ i, S.A i ≠ 0 ∧ ∀ j, κ ^ Φ.k * S.B j / S.A i ∈ U

def main_arithmetic_geometry_results (y : Fin m → place_type_measure_minkowski_constructions K L) : Prop := (∀ (P : place_type_measure_minkowski_constructions K L) v, P.1 v ≤ 1 → is_upper_bound_valuation S {z | P.1 z ≤ 1} (d v)) ∧
  ∀ j v, is_upper_bound_valuation S {z | (y j).1 z ≤ 1} (d v / v)

def tendsto_cubic_bound (x : place_type_measure_minkowski_constructions K L) (u : L) (b : Set K) : Prop := is_upper_bound_valuation S {z | x.1 z ≤ 1 ∧ x.ev z ∈ b} (d u)

end

section
variable {W : ValuationSubring K} {f : L} {Q : Fin m → place_type_measure_minkowski_constructions K L} (ν : counting_bound_axioms W f Q) (i : Fin m)

abbrev reference_subring : Subring L := (ν.log_val_sum_bound i).center_subring f

abbrev admissible_analytic_path (P : place_type_measure_minkowski_constructions K L) : Prop := center_subring W f (core_K_indexed W P) = reference_subring ν i

end

abbrev evaluation_residual (P : place_type_measure_minkowski_constructions K L) (f : L) : L := f - algebraMap K L (P.ev f)

def height_bound_with_places (g : ℕ) (x : place_type_measure_minkowski_constructions K L) (y : Fin m → place_type_measure_minkowski_constructions K L) (τ : L) (T : Finset (local_data_structure_discriminant_height_main K L)) (N : ℕ) (h : ℝ) : Prop :=
  ∃ s : Finset K, ∀ (E : Type) [Field E] [NumberField E] (σ : E →+* K), ↑s ⊆ Set.range σ →
    ∃ (μ : InfinitePlace E → E) (μ' : FinitePlace E → E), (∀ v, ∃ Δ ∈ T, σ (μ v) = x.ev (τ / Δ.u) ∧ ∃ χ : K →+* ℂ,
      (∀ a, ‖χ (σ a)‖ = v a) ∧ Δ.bounded_support_step g x y {a | ‖χ a‖ ≤ N}) ∧ (∀ v, ∃ Δ ∈ T, σ (μ' v) = x.ev (τ / Δ.u) ∧
        ∃ W : ValuationSubring K, (∀ a, σ a ∈ W ↔ v a ≤ 1) ∧ Δ.bounded_support_step g x y {a | (N : K) * a ∈ W}) ∧
      -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v))) ≤
        finrank ℚ E * h

variable {F : Type} [Field F] [Algebra F K]

structure subalgebra_compatibility (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (x : place_type_measure_minkowski_constructions K L) (τ : L) : Prop where
  const : ∀ c, ψ (algebraMap F A c) = algebraMap K L (algebraMap F K c)
  finite : Algebra.FiniteType F A
  param : x.to_fin_conversion τ = 1
  lead : ∀ a, x.to_fin_conversion (ψ a) = a.1.order ∧ x.ev (ψ a / τ ^ a.1.order) = algebraMap F K a.1.leadingCoeff
  reg : ∀ a, ∀ P ≠ x, P.1 (ψ a) ≤ 1
  span : ∀ k : ℕ, bounded_element_submodule (k • scaled_y0 x) ≤ Submodule.span K (Set.range ψ)

structure pair_compatibility_valuation_approximation_hierarchy (P : Pair F) (ι : P.C.field →+* L) (x : place_type_measure_minkowski_constructions K L) (y : Fin m → place_type_measure_minkowski_constructions K L) : Prop where
  const : ∀ c, ι (algebraMap F _ c) = algebraMap K L (algebraMap F K c)
  top : adjoin K (Set.range ι) = ⊤
  genus_2 : valuation_derivation_degree.V.genus_2 K L = P.C.genus_2
  degree : m = P.frame_degree
  union_translated_tiles : eventually_proj_converges x y
  point : ∀ f, x.1 (ι f) ≤ 1 ↔ f ∈ stalk_image_subring P.x.sequence_term
  divisor : ∀ f, (∀ z ∈ P.Δ, integral_element_at_point z f) → ∀ j, (y j).1 (ι f) < 1

end

section
variable (𝒰 : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)]
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (e : (∀ k, E k) →+* K) (ℓ : (∀ k, L k) →+* Ω)
  (M : IntermediateField K Ω)

variable (E) in
structure closed_under_bounded_degree : Prop where
  fn : transcendence_cone_data K M
  closed : ∀ z, IsAlgebraic M z → z ∈ M
  bounded : ∀ (n : ℕ) (w : ∀ k, L k), (∀ᶠ k in 𝒰, (monomial_weight (E k) (w k))⁻.degree ≤ n) → ℓ w ∈ M

structure ultraproduct_valuation_structure (π : (∀ k, place_type_measure_minkowski_constructions (E k) (L k)) → place_type_measure_minkowski_constructions K M) : Prop where
  surj : Function.Surjective π
  inj : ∀ P P', π P = π P' ↔ ∀ᶠ k in 𝒰, P k = P' k
  val : ∀ P (z : M) w (n : ℤ), z = ℓ w → ((π P).1 z ≤ exp n ↔ ∀ᶠ k in 𝒰, (P k).1 (w k) ≤ exp n)
  ev : ∀ P (z : M) w, z = ℓ w → (π P).ev z = e fun k => (P k).ev (w k)
  pole : ∀ P (z : M) w (n : ℕ), z = ℓ w → (z ∈ bounded_element_submodule (n • scaled_y0 (π P)) ↔ ∀ᶠ k in 𝒰, w k ∈ bounded_element_submodule (n • scaled_y0 (P k)))

end

def holds_for_all_valuations (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L], place_type_measure_minkowski_constructions K L → L → (L →ₐ[K] K⸨X⸩) → Prop) : Prop :=
  alg_closed_char_zero_extension_quantifier fun K L _ _ _ => ∀ (x : place_type_measure_minkowski_constructions K L) u J, compatible_extension x u J → P x u J

def holds_for_all_valuation_data (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
    {Q : Fin m → place_type_measure_minkowski_constructions K L}, counting_bound_axioms W f Q → Fin m → Prop) : Prop := valuation_family_quantifier fun ν => ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation → ∀ i, P ν i

def holds_for_all_ultraproducts (P : ∀ (_ : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)]
    [∀ k, Algebra (E k) (L k)] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω], ((∀ k, E k) →+* K) →
    ((∀ k, L k) →+* Ω) → ℕ → Prop) : Prop := ultraproduct_limit_property fun 𝒰 {E L} _ _ _ {K _} _ _ _ e ℓ =>
  ∀ [∀ k, IsAlgClosed (E k)] [∀ k, CharZero (E k)] [∀ k, transcendence_cone_data (E k) (L k)] [IsAlgClosed K] (g : ℕ),
    (∀ k, genus_2 (E k) (L k) = g) → P 𝒰 e ℓ g

def reduction_predicate_wrapper (P : ∀ (F K L : Type) [Field F] [NumberField F] [Field K] [Field L] [Algebra F K] [Algebra K L], Prop) :
    Prop := alg_closed_char_zero_extension_quantifier fun K L _ _ _ => ∀ (F : Type) [Field F] [NumberField F] [Algebra F K] [Algebra.IsAlgebraic F K], P F K L

def has_laurent_expansion_property : Prop := alg_closed_char_zero_extension_quantifier fun K L _ _ _ => ∀ (x : place_type_measure_minkowski_constructions K L) (u : L), (x.to_fin_conversion u = 1 ↔ ∃ J, compatible_extension x u J) ∧
  ∀ J, compatible_extension x u J → ∀ z, (∀ n : ℤ, x.1 z ≤ exp n ↔ ∀ l < -n, (J z).coeff l = 0) ∧
    (∀ n : ℤ, x.1 z ≤ exp n → (J z).coeff (-n) = x.ev (z * u ^ n)) ∧
      ∀ n l : ℤ, (J (z * u ^ n)).coeff (l + n) = (J z).coeff l

def short_element_data : Prop := holds_for_all_valuations fun {K L} _ _ _ x u J => ∀ (d : Derivation K L L) C, d ≠ 0 → derivation_valuation_condition_valuation_derivation_degree d C → ∀ φ,
  (∀ P ≠ x, P.1 φ ≤ exp (C P)) → (J (φ / d u)).coeff (-1) = 0

def has_log_norm_bound : Prop := holds_for_all_valuations fun {K L} _ _ _ x u J => ∀ (d : Derivation K L L) C, d ≠ 0 → derivation_valuation_condition_valuation_derivation_degree d C → ∀ (k : ℕ)
  (a : Fin k → K), (∀ φ ∈ bounded_element_submodule C, ∑ i, a i * (J (φ / d u)).coeff i = 0) →
    ∃ z ∈ bounded_element_submodule (k • scaled_y0 x), ∀ i : Fin k, (J z).coeff (-i - 1) = a i

def main_implication_framework : Prop := ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (W : ValuationSubring K) (n : ℕ)
  (l : Dual K V) (l' : Fin n → Dual K V), (∀ v, l v = 0 ∨ ∃ i, W.valuation (l v) ≤ W.valuation (l' i v)) →
    ∃ a : Fin n → K, (∀ i, a i ∈ W) ∧ l = ∑ i, a i • l' i

def hahn_series_coefficient_bound_valuation_approximation_hierarchy : Prop := ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (ρ : K) (c : Fin n → K)
  (q : Fin n → Fin n → Fin n → K) (w : Fin n → K⸨X⸩), 0 < N →
  theta_system (HahnSeries.single 1 ρ) c q w → (∀ i, ∀ l < 0, (w i).coeff l = 0) →
  (∀ R : Subring K, ρ = N ^ 3 → (∀ i, N * c i ∈ R) → (∀ i a a', N * q i a a' ∈ R) → ∀ i, ∀ l ≠ 0, (w i).coeff l ∈ R) ∧
    ∀ χ : K →+* ℂ, ρ = (8 * N ^ 5 : K)⁻¹ → n ≤ N → (∀ i, ‖χ (c i)‖ ≤ N) → (∀ i a a', ‖χ (q i a a')‖ ≤ N) →
      ∀ i, ∀ l ≠ 0, ‖χ ((w i).coeff l)‖ ≤ 1

def System : Prop := transcendental_element_quantifier fun {K L} _ _ _ W f => ∀ (x : place_type_measure_minkowski_constructions K L) (u : L), u ≠ 0 →
  (∀ z ∈ center_subring W f (core_K_indexed W x), evaluation_residual x z / u ∈ center_subring W f (core_K_indexed W x)) → ∀ s : Finset L, (∀ z ∈ s, z ∈ center_subring W f (core_K_indexed W x)) →
    ∃ (n : ℕ) (w : Fin n → L) (q : Fin n → Fin n → Fin n → K), ↑s ⊆ Set.range w ∧ (∀ i, w i ∈ center_subring W f (core_K_indexed W x)) ∧
      (∀ i a a', q i a a' ∈ W) ∧ theta_system u (fun i => x.ev (w i)) q w

def norm_axiomatization_property : Prop := holds_for_all_valuations fun {K _} _ _ _ _ _ J => ∀ z, ∃ s : Finset K,
  ∀ n, (J z).coeff n ∈ Subfield.closure (s : Set K)

def valuation_data_axioms : Prop := holds_for_all_valuation_data fun {K L} _ _ _ {W f _ Q} ν i => ((Q i).to_fin_conversion (evaluation_residual (Q i) f) = 1 ∧
  evaluation_residual (Q i) f ∈ reference_subring ν i ∧ (ν.log_val_sum_bound i).2.to_fin_conversion ((ν.log_val_sum_bound i).1.subgroup_map (evaluation_residual (Q i) f)) = 1) ∧
  (∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f → b.center_subring f = reference_subring ν i → b = ν.log_val_sum_bound i) ∧
  (∀ z, z ∈ reference_subring ν i ↔ z ∈ (ν.log_val_sum_bound i).1.V ∧ ∀ P : place_type_measure_minkowski_constructions K L, admissible_analytic_path ν i P → P.1 z ≤ 1) ∧
  (∀ P, admissible_analytic_path ν i P → P.to_fin_conversion (evaluation_residual P f) = 1 ∧ (P ≠ Q i → P.1 (evaluation_residual (Q i) f) = 1 ∧ P ∉ Set.range Q)) ∧
  ∀ z ∈ reference_subring ν i, (Q i).ev z ∈ W ∧ evaluation_residual (Q i) z / evaluation_residual (Q i) f ∈ reference_subring ν i ∧
    (ν.log_val_sum_bound i).2.1 ((ν.log_val_sum_bound i).1.subgroup_map z) ≤ 1 ∧ (W.valuation ((Q i).ev z) < 1 ↔ (ν.log_val_sum_bound i).2.1 ((ν.log_val_sum_bound i).1.subgroup_map z) < 1)

def bounded_depth_valuation_condition : Prop := holds_for_all_valuation_data fun {K L} _ _ _ {_ _ _ _} ν i => ∀ (D : valuation_finsupp_type K L), ∀ z ∈ bounded_element_submodule D, (ν.log_val_sum_bound i).1.V.valuation z = 1 →
  (∀ P, admissible_analytic_path ν i P → D P = 0) → (ν.log_val_sum_bound i).2.to_fin_conversion ((ν.log_val_sum_bound i).1.subgroup_map z) ≤ D.degree

def coefficient_valuation_equivalence : Prop := holds_for_all_valuation_data fun {_ _} _ _ _ {W f _ Q} ν i => ∀ J, compatible_extension (Q i) (evaluation_residual (Q i) f) J → ∀ z ∈ reference_subring ν i,
  (∀ l, (J z).coeff l ∈ W) ∧ ∀ n : ℕ, (∀ l < (n : ℤ), W.valuation ((J z).coeff l) < 1) ↔
    (ν.log_val_sum_bound i).2.1 ((ν.log_val_sum_bound i).1.subgroup_map z) ≤ exp (-n : ℤ)

def divisor_chart_data : Prop := holds_for_all_valuation_data fun {K L} _ _ _ {W f _ Q} _ i => ∀ J, compatible_extension (Q i) (evaluation_residual (Q i) f) J → ∀ k : ℕ,
  2 * genus_2 K L ≤ k → ∃ z ∈ bounded_element_submodule (k • scaled_y0 (Q i)), (J z).coeff (-k) = 1 ∧ ∀ l ≤ 0, (J z).coeff l ∈ W

def theta_map_rational_linear : Prop := holds_for_all_valuation_data fun {_ _} _ _ _ {W f _ Q} ν i => ∀ J, compatible_extension (Q i) (evaluation_residual (Q i) f) J → ∀ k : ℕ,
  ∀ z ∈ bounded_element_submodule (k • scaled_y0 (Q i)), (∀ l ≤ 0, (J z).coeff l ∈ W) → z * evaluation_residual (Q i) f ^ k ∈ reference_subring ν i ∧ ∀ j, (Q j).ev z ∈ W

def independent_pair_structure : Prop := valuation_family_quantifier fun {_ L} _ _ _ {W f _ _} ν => ∀ (c : tangent_data W f) (b : tower_solution L W), b.1 ∈ relevant_valuations_set W f → b ∉ ν.N →
  (∀ V ∈ relevant_valuations_set W f, V ≠ b.1 → 2 * V.g - 1 + ν.count_in_N V ≤ (c.E V).degree) →
  2 * b.1.g + ν.count_in_N b.1 ≤ (c.E b.1).degree ∨ b.1.g = 0 ∧ (c.E b.1).degree = 0 ∧
    (∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = b.1 → a'.1 = b.1 → a.center_subring f = a'.center_subring f → a = a') →
  ∃ z ∈ bounded_element_submodule c.D, (∀ V ∈ relevant_valuations_set W f, z ∈ V.V) ∧ b.2.1 (b.1.subgroup_map z) = exp (c.E b.1 b.2)

def quotient_etale_pderiv_vanishing : Prop := holds_for_all_valuation_data fun {K L} _ _ _ {W f m Q} ν i => ν.patching_data_valuation_ring_core → 3 < 2 * genus_2 K L + m →
  ∀ (d : Derivation K L L) C, d ≠ 0 → derivation_valuation_condition_valuation_derivation_degree d C → ∃ η ∈ bounded_element_submodule (16 • (C + ∑ j, scaled_y0 (Q j) - scaled_y0 (Q i))),
    (∀ V ∈ relevant_valuations_set W f, η / d f ^ 16 ∈ V.V) ∧ is_unit_in_subring_valuation_ring_axioms (reference_subring ν i) (η / d f ^ 16)

def holds_free_lattice_evaluation : Prop := valuation_family_quantifier fun {K L} _ _ _ {W f _ Q} ν => ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation → ν.patching_data_valuation_ring_core → ∀ (d : Derivation K L L) C, d ≠ 0 →
  derivation_valuation_condition_valuation_derivation_degree d C → ∀ η ∈ bounded_element_submodule (16 • (C + ∑ j, scaled_y0 (Q j))), (∀ V ∈ relevant_valuations_set W f, η / d f ^ 16 ∈ V.V) →
    ∀ (V : lifted_valuation L W) t, row_op_closed_property K V.V t → η / d t ^ 16 ∈ V.V

def integral_reduction_criterion : Prop := valuation_subring_quantifier fun {K} L _ _ _ W => ∀ (m : ℕ) (x : place_type_measure_minkowski_constructions K L) (y : Fin m → place_type_measure_minkowski_constructions K L) (d : Derivation K L L) C,
  eventually_proj_converges x y → 2 < 2 * genus_2 K L + m → d ≠ 0 → derivation_valuation_condition_valuation_derivation_degree d C → ∃ Δ : local_data_structure_discriminant_height_main K L, Δ.good_function_structure_probabilistic_independence_bounds (genus_2 K L) x ∧
    Δ.bounded_support_step (genus_2 K L) x y W ∧ ∃ η ∈ bounded_element_submodule (16 • (C + ∑ j, scaled_y0 (y j))), (core_K_indexed W x).valuation (η / d Δ.u ^ 16) = 1 ∧
      ∀ (V : lifted_valuation L W) t, row_op_closed_property K V.V t → η / d t ^ 16 ∈ V.V

def valuation_subring_equivalence_valuation_approximation_hierarchy : Prop := universal_derivation_property_ultraproduct_valuation_hierarchy fun {_ L} _ _ _ {_ _} S => ∀ (U : ValuationSubring L) γ κ, S.has_nat_size U γ →
  (is_upper_bound_valuation S U κ ↔ U.valuation κ ≤ U.valuation γ)

def submodule_weight_bounds : Prop := valuation_subring_quantifier fun {K} L _ _ _ W => ∀ (Φ : presentation_data_field_extension_valuation) (d : Derivation K L L) (S : derivation_data_structure Φ d) (m : ℕ)
  (x : place_type_measure_minkowski_constructions K L) (y : Fin m → place_type_measure_minkowski_constructions K L), eventually_proj_converges x y → 2 < 2 * genus_2 K L + m → main_arithmetic_geometry_results S y →
    ∃ Δ : local_data_structure_discriminant_height_main K L, Δ.good_function_structure_probabilistic_independence_bounds (genus_2 K L) x ∧ Δ.bounded_support_step (genus_2 K L) x y W ∧ tendsto_cubic_bound S x Δ.u W

def abelian_data : Prop := alg_closed_char_zero_extension_quantifier fun K L _ _ _ => ∀ (Φ : presentation_data_field_extension_valuation) (d : Derivation K L L) (S : derivation_data_structure Φ d) (m : ℕ)
  (x : place_type_measure_minkowski_constructions K L) (y : Fin m → place_type_measure_minkowski_constructions K L), eventually_proj_converges x y → 2 < 2 * genus_2 K L + m → main_arithmetic_geometry_results S y → ∃ T : Finset (local_data_structure_discriminant_height_main K L),
    (∀ Δ ∈ T, Δ.good_function_structure_probabilistic_independence_bounds (genus_2 K L) x) ∧ ∀ W : ValuationSubring K, is_fixed W →
      ∃ Δ ∈ T, Δ.bounded_support_step (genus_2 K L) x y W ∧ tendsto_cubic_bound S x Δ.u W

def Core : Prop := holds_for_all_ultraproducts fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ _ ℓ _ => ∃ M : IntermediateField K Ω, closed_under_bounded_degree 𝒰 E ℓ M

def valuation_transfer_main : Prop := holds_for_all_ultraproducts fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ e ℓ _ => ∀ M : IntermediateField K Ω, closed_under_bounded_degree 𝒰 E ℓ M →
  ∃ π, ultraproduct_valuation_structure 𝒰 e ℓ M π

def core_degree_constancy : Prop := holds_for_all_ultraproducts fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ e ℓ g => ∀ (M : IntermediateField K Ω) π,
  closed_under_bounded_degree 𝒰 E ℓ M → ultraproduct_valuation_structure 𝒰 e ℓ M π → genus_2 K M = g

def core_discriminant_transfer : Prop := holds_for_all_ultraproducts fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ e ℓ g => ∀ (M : IntermediateField K Ω) π x
  (Δ : local_data_structure_discriminant_height_main K M), closed_under_bounded_degree 𝒰 E ℓ M → ultraproduct_valuation_structure 𝒰 e ℓ M π → Δ.good_function_structure_probabilistic_independence_bounds g (π x) → ∃ Δ' : ∀ k, local_data_structure_discriminant_height_main (E k) (L k),
    (∀ k, (Δ' k).n = Δ.n) ∧ (Δ.u = ℓ fun k => (Δ' k).u) ∧ (∀ᶠ k in 𝒰, (Δ' k).good_function_structure_probabilistic_independence_bounds g (x k)) ∧ ∀ (m : ℕ)
      (y : ∀ k, Fin m → place_type_measure_minkowski_constructions (E k) (L k)) (b : Set K) (b' : ∀ k, Set (E k)), (∀ a, e a ∈ b → ∀ᶠ k in 𝒰, a k ∈ b' k) →
      Δ.bounded_support_step g (π x) (fun j => π fun k => y k j) b → ∀ᶠ k in 𝒰, (Δ' k).bounded_support_step g (x k) (y k) (b' k)

def core_derivation_lift : Prop := holds_for_all_ultraproducts fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ _ => ∀ (M : IntermediateField K Ω)
  (Φ : presentation_data_field_extension_valuation) (d : ∀ k, Derivation (E k) (L k) (L k)) (S : ∀ k, derivation_data_structure Φ (d k)), closed_under_bounded_degree 𝒰 E ℓ M →
  (∀ k, adjoin (E k) (specialization_set (S k).q) = ⊤) → ∃ (δ : Derivation K M M) (R : derivation_data_structure Φ δ), ∀ i,
    (R.A i ≠ 0 ↔ ∀ᶠ k in 𝒰, (S k).A i ≠ 0) ∧ ∀ j (v c : M) v' c', v = ℓ v' → c = ℓ c' →
      ((δ v / c) ^ Φ.k * R.B j / R.A i : M) = ℓ fun k => (d k (v' k) / c' k) ^ Φ.k * (S k).B j / (S k).A i

def bounded_height_number_field_structure : Prop := ∀ (Φ : presentation_data_field_extension_valuation) (g m : ℕ), 2 < 2 * g + m → ∃ N : ℕ+, alg_closed_char_zero_extension_quantifier fun K L _ _ _ =>
  ∀ (d : Derivation K L L) (S : derivation_data_structure Φ d) (x : place_type_measure_minkowski_constructions K L) (y : Fin m → place_type_measure_minkowski_constructions K L), genus_2 K L = g →
  adjoin K (specialization_set S.q) = ⊤ → eventually_proj_converges x y → main_arithmetic_geometry_results S y → ∃ T : Finset (local_data_structure_discriminant_height_main K L), (∀ Δ ∈ T, Δ.good_function_structure_probabilistic_independence_bounds g x ∧ Δ.n ≤ N) ∧
    ∀ β, norm_structure_extended_scheme_height_properties β → ∃ Δ ∈ T, Δ.bounded_support_step g x y (β N) ∧ tendsto_cubic_bound S x Δ.u (β N)

def valuation_ratio_factorization_valuation_approximation_hierarchy_2 : Prop := alg_closed_char_zero_extension_quantifier fun K L _ _ _ => ∀ (Φ : presentation_data_field_extension_valuation) (d : Derivation K L L) (S : derivation_data_structure Φ d) (x : place_type_measure_minkowski_constructions K L) (τ : L)
  a b, x.to_fin_conversion τ = 1 → S.has_nat_size x.1.valuationSubring (d τ) → reduction_data_structure_perturbed_var_map_bounds x.1.valuationSubring S.A a →
  reduction_data_structure_perturbed_var_map_bounds x.1.valuationSubring S.B b → ∃ l ≠ 0, ∀ u β, x.to_fin_conversion u = 1 → tendsto_cubic_bound S x u β →
    ∃ i, ∀ j, ∃ G ∈ β, l * b j = G * a i * x.ev (τ / u) ^ Φ.k

def log_height_bound_valuation_approximation_hierarchy : Prop := reduction_predicate_wrapper fun F K L _ _ _ _ _ _ => ∀ (g m n n' k : ℕ) (N : ℕ+) (x : place_type_measure_minkowski_constructions K L) (y : Fin m → place_type_measure_minkowski_constructions K L) (τ : L)
  (T : Finset (local_data_structure_discriminant_height_main K L)) (a : Fin n → F) (b : Fin n' → F) (l : K), 0 < k → a ≠ 0 → b ≠ 0 → l ≠ 0 →
  (∀ β, norm_structure_extended_scheme_height_properties β → ∃ Δ ∈ T, Δ.bounded_support_step g x y (β N) ∧ ∃ i, ∀ j, ∃ G ∈ β N,
    l * algebraMap F K (b j) = G * algebraMap F K (a i) * x.ev (τ / Δ.u) ^ k) →
    height_bound_with_places g x y τ T N ((logHeight a - logHeight b) / (k * finrank ℚ F) + 2 * Real.log N)

def scale_params : Prop := alg_closed_char_zero_extension_quantifier fun K L _ _ _ => ∀ (g m N : ℕ) (x : place_type_measure_minkowski_constructions K L) (y : Fin m → place_type_measure_minkowski_constructions K L) (Δ : local_data_structure_discriminant_height_main K L) (ρ : K),
  0 < g → 0 < N → eventually_proj_converges x y → Δ.good_function_structure_probabilistic_independence_bounds g x → (∀ R : Subring K, ρ = N ^ 3 → Δ.bounded_support_step g x y {a | (N : K) * a ∈ R} →
    coefficient_boundedness_condition g x y (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) R) ∧ ∀ χ : K →+* ℂ, ρ = (8 * N ^ 5 : K)⁻¹ → Δ.n ≤ N →
      Δ.bounded_support_step g x y {a | ‖χ a‖ ≤ N} → coefficient_boundedness_condition g x y (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) {a | ‖χ a‖ ≤ 1}

def injective_nonzero_galois_stable : Prop := reduction_predicate_wrapper fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (m : ℕ) (x : place_type_measure_minkowski_constructions K L)
  (y : Fin m → place_type_measure_minkowski_constructions K L) τ, subalgebra_compatibility A ψ x τ → eventually_proj_converges x y → ∃ s : Finset K, ∀ (E : Type) [Field E] [Algebra F E]
    (σ : E →ₐ[F] K), ↑s ⊆ Set.range σ → ∃ χ : Fin m → A →ₐ[F] E, Function.Injective χ ∧
      ∀ j a, σ (χ j a) = (y j).ev (ψ a)

def valuation_bound_existence_valuation_approximation_hierarchy : Prop := reduction_predicate_wrapper fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (g m : ℕ) (x : place_type_measure_minkowski_constructions K L)
  (y : Fin m → place_type_measure_minkowski_constructions K L) τ t z, subalgebra_compatibility A ψ x τ → eventually_proj_converges x y → x.to_fin_conversion t = 1 → ∃ s : Finset K, ∀ (E : Type) [Field E]
    [Algebra F E] (σ : E →ₐ[F] K) (χ : Fin m → A →ₐ[F] E) (v : AbsoluteValue E ℝ) (μ : E) (b : Set K),
    ↑s ⊆ Set.range σ → (∀ j a, σ (χ j a) = (y j).ev (ψ a)) → σ μ = x.ev (τ / t) → (∀ a, σ a ∈ b → v a ≤ 1) →
      coefficient_boundedness_condition g x y t z b → ∃ ι, adic_polynomial_approximation_property g χ v ι μ

def ideal_rank_bound : Prop := ∀ N : ℕ, 0 < N → ∃ c : ℝ, reduction_predicate_wrapper fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (I : Ideal A)
  (ψ : A →+* L) (g m : ℕ) (x : place_type_measure_minkowski_constructions K L) (y : Fin m → place_type_measure_minkowski_constructions K L) τ T h, 0 < g → m = finrank F (A ⧸ I) → subalgebra_compatibility A ψ x τ →
  eventually_proj_converges x y → (∀ a ∈ I, ∀ j, (y j).1 (ψ a) < 1) → (∀ Δ ∈ T, Δ.good_function_structure_probabilistic_independence_bounds g x ∧ Δ.n ≤ N) → height_bound_with_places g x y τ T N h →
    exists_height_bound_with_embeddings g I (finrank ℚ F * (h + c))

def good_family_preservation : Prop := ∀ N : ℕ, 0 < N → ∃ c : ℝ, reduction_predicate_wrapper fun F K L _ _ _ _ _ _ => ∀ (m n : ℕ) (x : place_type_measure_minkowski_constructions K L)
  (y : Fin m → place_type_measure_minkowski_constructions K L) (t : L) T h (α : Fin n → F), t ∈ bounded_element_submodule (scaled_y0 x) → x.to_fin_conversion t = -1 → eventually_proj_converges x y → (∃ i i', α i ≠ α i') →
  (∀ i, ∃ j, algebraMap F K (α i) = (y j).ev t) → (∀ Δ ∈ T, Δ.good_function_structure_probabilistic_independence_bounds 0 x) → height_bound_with_places 0 x y t⁻¹ T N h →
    pairwise_difference_log_height α ≤ finrank ℚ F * (h + c)

def pair_factorization_property_valuation_approximation_hierarchy : Prop := reduction_predicate_wrapper fun F K L _ _ _ _ _ _ => ∀ (P : Pair F) ι (m : ℕ) (x : place_type_measure_minkowski_constructions K L) (y : Fin m → place_type_measure_minkowski_constructions K L) j I,
  pair_compatibility_valuation_approximation_hierarchy P ι x y → place_order_condition P.x j → P.ideal_membership_via_integrality j I → ∃ ψ τ, subalgebra_compatibility (valuation_adjoin_subalgebra j) ψ x τ ∧
    m = finrank F (valuation_adjoin_subalgebra j ⧸ I) ∧ ∀ a ∈ I, ∀ i, (y i).1 (ψ a) < 1

def arith_definability_transfer : Prop := reduction_predicate_wrapper fun F K L _ _ _ _ _ _ => ∀ (P : Pair F) ι (m : ℕ) (x : place_type_measure_minkowski_constructions K L) (y : Fin m → place_type_measure_minkowski_constructions K L) u f,
  pair_compatibility_valuation_approximation_hierarchy P ι x y → P.monic_polynomial_divisibility_characterization u f → P.C.genus_2 = 0 ∧ ι u ∈ bounded_element_submodule (scaled_y0 x) ∧ x.to_fin_conversion (ι u) = -1 ∧
    (Function.Injective fun j => (y j).ev (ι u)) ∧ ∀ a : K, aeval a f = 0 ↔ ∃ j, a = (y j).ev (ι u)

def number_field_setup : Prop := ∀ (Φ : presentation_data_field_extension_valuation) (m : ℕ) (F K : Type) [Field F] [NumberField F] [Field K] [IsAlgClosed K]
  [Algebra F K] [Algebra.IsAlgebraic F K] (P : Pair F) (w : ℝ), Φ.height_ratio_via_pullback Φ.s Φ.r Φ.k m P w → ∃ (L : Type)
    (_ : Field L) (_ : Algebra K L) (_ : transcendence_cone_data K L) (ι : P.C.field →+* L) (x : place_type_measure_minkowski_constructions K L) (y : Fin m → place_type_measure_minkowski_constructions K L)
    (d : Derivation K L L) (S : derivation_data_structure Φ d) (E : Type) (_ : Field E) (_ : NumberField E) (σ : E →+* K) (a : Fin Φ.ν → E)
    (b : Fin Φ.ν' → E), pair_compatibility_valuation_approximation_hierarchy P ι x y ∧ adjoin K (specialization_set S.q) = ⊤ ∧ main_arithmetic_geometry_results S y ∧
      (∀ τ, x.to_fin_conversion τ = 1 → S.has_nat_size x.1.valuationSubring (d τ)) ∧ reduction_data_structure_perturbed_var_map_bounds x.1.valuationSubring S.A (σ ∘ a) ∧
      reduction_data_structure_perturbed_var_map_bounds x.1.valuationSubring S.B (σ ∘ b) ∧ w = (logHeight a - logHeight b) / (Φ.k * finrank ℚ E)

def weighted_family : Prop := exact_height_shift_field_extension_valuation_2

structure level_1_prop : Prop extends ultraproduct_valuation_hierarchy.level12_prop_structure

structure level_2_prop : Prop extends level_1_prop_2 : valuation_approximation_hierarchy.level_1_prop where
  has_laurent_expansion : valuation_approximation_hierarchy.has_laurent_expansion_property

structure level_3_prop : Prop extends level_3_prop_2 : valuation_approximation_hierarchy.level_2_prop where
  lift_shift_convexity : valuation_approximation_hierarchy.short_element_data

structure level_4_prop : Prop extends level_3_prop_3 : valuation_approximation_hierarchy.level_3_prop where
  is_trivial : valuation_approximation_hierarchy.has_log_norm_bound

structure level_5_prop : Prop extends h_level_4_prop : valuation_approximation_hierarchy.level_4_prop where
  main_implication_19 : valuation_approximation_hierarchy.main_implication_framework

structure level_6_prop : Prop extends level_6_prop_field : valuation_approximation_hierarchy.level_5_prop where
  hahn_series_bound : valuation_approximation_hierarchy.hahn_series_coefficient_bound_valuation_approximation_hierarchy

structure level_7_prop : Prop extends level_6_prop_2 : valuation_approximation_hierarchy.level_6_prop where
  h_system : valuation_approximation_hierarchy.System

structure prop_level_1 : Prop extends level_7_prop_2 : valuation_approximation_hierarchy.level_7_prop where
  norm_axiom_prop : valuation_approximation_hierarchy.norm_axiomatization_property

structure prop_level_2 : Prop extends prop_level_2_parent : valuation_approximation_hierarchy.prop_level_1 where
  valuation_data_axioms_2 : valuation_approximation_hierarchy.valuation_data_axioms

structure prop_level_3 : Prop extends h_prop_level_3 : valuation_approximation_hierarchy.prop_level_2 where
  bounded_depth_valuation : valuation_approximation_hierarchy.bounded_depth_valuation_condition

structure prop_level_4_valuation_approximation_hierarchy_2 : Prop extends h_level3 : valuation_approximation_hierarchy.prop_level_3 where
  coeff_val_equiv : valuation_approximation_hierarchy.coefficient_valuation_equivalence

structure prop_level_5_valuation_approximation_hierarchy_2 : Prop extends prop_level_5_hierarchy : valuation_approximation_hierarchy.prop_level_4_valuation_approximation_hierarchy_2 where
  divisor_chart : valuation_approximation_hierarchy.divisor_chart_data

structure prop_level_6_valuation_approximation_hierarchy_2 : Prop extends prop_level_6 : valuation_approximation_hierarchy.prop_level_5_valuation_approximation_hierarchy_2 where
  theta_map_rational_linear_2 : valuation_approximation_hierarchy.theta_map_rational_linear

structure prop_level_7_valuation_approximation_hierarchy_2 : Prop extends prop_level_7_hierarchy : valuation_approximation_hierarchy.prop_level_6_valuation_approximation_hierarchy_2 where
  independent_pair_structure_2 : valuation_approximation_hierarchy.independent_pair_structure

structure prop_level_8_valuation_approximation_hierarchy_2 : Prop extends prop_level_8_parent : valuation_approximation_hierarchy.prop_level_7_valuation_approximation_hierarchy_2 where
  monic_hom_deg_cond : valuation_approximation_hierarchy.quotient_etale_pderiv_vanishing

structure prop_level_9_valuation_approximation_hierarchy_2 : Prop extends h_level_8 : valuation_approximation_hierarchy.prop_level_8_valuation_approximation_hierarchy_2 where
  free_lattice_eval_holds : valuation_approximation_hierarchy.holds_free_lattice_evaluation

structure prop_level_10_valuation_approximation_hierarchy_2 : Prop extends prop_level_10 : valuation_approximation_hierarchy.prop_level_9_valuation_approximation_hierarchy_2 where
  integral_reduction : valuation_approximation_hierarchy.integral_reduction_criterion

structure prop_level_11_valuation_approximation_hierarchy_2 : Prop extends level_11_hierarchy : valuation_approximation_hierarchy.prop_level_10_valuation_approximation_hierarchy_2 where
  val_subring_equiv : valuation_approximation_hierarchy.valuation_subring_equivalence_valuation_approximation_hierarchy

structure prop_level_12 : Prop extends h_parent_level : valuation_approximation_hierarchy.prop_level_11_valuation_approximation_hierarchy_2 where
  submodule_weight : valuation_approximation_hierarchy.submodule_weight_bounds

structure prop_level_13 : Prop extends prop_level_13_2 : valuation_approximation_hierarchy.prop_level_12 where
  abelian_data_2 : valuation_approximation_hierarchy.abelian_data

structure prop_level_14 : Prop extends level_14_parent : valuation_approximation_hierarchy.prop_level_13 where
  core_2 : valuation_approximation_hierarchy.Core

structure prop_level_15 : Prop extends h_level_14 : valuation_approximation_hierarchy.prop_level_14 where
  ramification_filtration_2 : valuation_approximation_hierarchy.valuation_transfer_main

structure prop_level_16 : Prop extends prop_level_16_2 : valuation_approximation_hierarchy.prop_level_15 where
  core_degree_constancy_2 : valuation_approximation_hierarchy.core_degree_constancy

structure prop_level_17 : Prop extends h_prop_level_17 : valuation_approximation_hierarchy.prop_level_16 where
  core_discriminant_transfer_2 : valuation_approximation_hierarchy.core_discriminant_transfer

structure prop_level_18 : Prop extends prop_level_18_2 : valuation_approximation_hierarchy.prop_level_17 where
  core_derivation_lift_2 : valuation_approximation_hierarchy.core_derivation_lift

structure prop_level_19 : Prop extends prop_level_19_2 : valuation_approximation_hierarchy.prop_level_18 where
  bounded_height_struct : valuation_approximation_hierarchy.bounded_height_number_field_structure

structure prop_level_4_valuation_approximation_hierarchy_3 : Prop extends prop_hierarchy_ext : valuation_approximation_hierarchy.prop_level_19 where
  valuation_ratio_factor : valuation_approximation_hierarchy.valuation_ratio_factorization_valuation_approximation_hierarchy_2

structure prop_level_5_valuation_approximation_hierarchy_3 : Prop extends level_4_prop_2 : valuation_approximation_hierarchy.prop_level_4_valuation_approximation_hierarchy_3 where
  log_height_bound_5 : valuation_approximation_hierarchy.log_height_bound_valuation_approximation_hierarchy

structure prop_level_6_valuation_approximation_hierarchy_3 : Prop extends h_parent_2 : valuation_approximation_hierarchy.prop_level_5_valuation_approximation_hierarchy_3 where
  scale_params_2 : valuation_approximation_hierarchy.scale_params

structure prop_level_7_valuation_approximation_hierarchy_3 : Prop extends h_level7_extends_level6 : valuation_approximation_hierarchy.prop_level_6_valuation_approximation_hierarchy_3 where
  additive_point_functor : valuation_approximation_hierarchy.injective_nonzero_galois_stable

structure prop_level_8_valuation_approximation_hierarchy_3 : Prop extends level8_val_approx : valuation_approximation_hierarchy.prop_level_7_valuation_approximation_hierarchy_3 where
  valuation_bound_exists : valuation_approximation_hierarchy.valuation_bound_existence_valuation_approximation_hierarchy

structure prop_level_9_valuation_approximation_hierarchy_3 : Prop extends extends_level_8 : valuation_approximation_hierarchy.prop_level_8_valuation_approximation_hierarchy_3 where
  height_structure : valuation_approximation_hierarchy.ideal_rank_bound

structure prop_level_10_valuation_approximation_hierarchy_3 : Prop extends level_ten_parent : valuation_approximation_hierarchy.prop_level_9_valuation_approximation_hierarchy_3 where
  good_family_preservation_2 : valuation_approximation_hierarchy.good_family_preservation

structure prop_level_11_valuation_approximation_hierarchy_3 : Prop extends h_parent : valuation_approximation_hierarchy.prop_level_10_valuation_approximation_hierarchy_3 where
  pair_factorization_prop : valuation_approximation_hierarchy.pair_factorization_property_valuation_approximation_hierarchy

structure prop_level_12_extending_prop_level_11 : Prop extends h_parent_prop : valuation_approximation_hierarchy.prop_level_11_valuation_approximation_hierarchy_3 where
  arith_def_transfer : valuation_approximation_hierarchy.arith_definability_transfer

structure level12_prop_structure : Prop extends prop_level_12_2 : valuation_approximation_hierarchy.prop_level_12_extending_prop_level_11 where
  graded_ring_data : valuation_approximation_hierarchy.number_field_setup

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
