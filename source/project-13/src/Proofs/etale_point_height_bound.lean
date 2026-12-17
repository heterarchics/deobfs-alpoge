import Proofs.hermite_bound_matrix_data
import Proofs.polynomial_height_bounds_2
import Proofs.hensel_lift_transcendence
import Proofs.schanuel_proposition
import Proofs.field_height_bound

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.One height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework.V.graded_valuation_witt_vectors (unit_solution_condition)
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

section Defs
variable {F : Type} [Field F] [NumberField F]

def order (w : FinitePlace F) (x : F) : ℤ := -WithZero.log (w.maximalIdeal.valuation F x)

def padic_valuation_condition {ι : Type} (w : FinitePlace F) (x v : ι → F) : Prop :=
  ∃ c : F, w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ ∀ l, w (v l / x l - c * order w (x l)) ≤ 1

def auxiliary_bound_property_hensel_lift_transcendence {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → F) (V : Matrix σ ι F)
    (G : ℝ) : Prop :=
  ∃ (S : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ),
      (∀ w ∉ S, o w = 0) ∧
    finrank ℚ F * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w ∧ ∀ C : Matrix σ σ F,
        C.det ≠ 0 →
      (∀ w, (∀ a, padic_valuation_condition w x ((C * V) a)) → o w ≤ -Real.log (w C.det)) ∧
      ∀ w : InfinitePlace F, (∀ a l, w ((C * V) a l / x l) ≤ 1) → o' w ≤ -Real.log (w C.det)

def conductor_sum {γ : Type} [Fintype γ] (c : γ → F) : ℝ := 1 + ∑ k, ht (c k)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : system_data σ r) (c : 𝓛.γ → F)

def tangent_space_condition_field_jacobian_criterion_main (x v : σ ⊕ Fin r → F) : Prop :=
  ∀ i, ∑ l, eval_split_vars_hom c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure etale_point_data (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) :
    Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, eval_split_vars_hom c x (𝓛.ρ i) = 0
  h_det_ne_zero_3 : aeval x (jacobian_matrix_outside_set fun i => subst c (𝓛.ρ i)) ≠ 0
  etale : independent_extension_on_complement (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, tangent_space_condition_field_jacobian_criterion_main 𝓛 c x (V i)
  rational_independence_exponentiation : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  shift_le_x : ∀ k, tangent_space_condition_field_jacobian_criterion_main 𝓛 c x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, eval_split_vars_hom c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def submatrix_solvability_condition_field_jacobian_criterion_main_3 {s r' : ℕ} {ι : Type} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r') ι F)
    (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def sub_equiv_mapped_inductive {r' : ℕ} (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
    (Λ : ℝ) : Prop :=
  (∀ b, tangent_space_condition_field_jacobian_criterion_main 𝓛 c x (ν b)) ∧ (∀ z : σ → F, ∃ y y', ∀ i, z i =
      (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m : 𝓞 F, m ≠ 0 ∧ log_house m ≤ Λ ∧ (∀ w : FinitePlace F, submatrix_solvability_condition_field_jacobian_criterion_main_3 x A ν fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, submatrix_solvability_condition_field_jacobian_criterion_main_3 x A ν fun t => w t ≤ Real.exp Λ

def bounded_auxiliary_data (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (g : ℕ)
    (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) F),
      card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, bounded_rational_expression g (Sum.elim c' x) (ν b l)) ∧
        sub_equiv_mapped_inductive 𝓛 c x A ν Λ

def normalize_matrix_ratios {ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → F) (V : Matrix σ ι F)
    (A : Matrix (Fin s') ι F)
    (ν : Matrix (Fin r') ι F) : matrix_data_bundle ι s s' r' F :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

def scaled_difference (u : Bool × Bool → Fˣ) (b : Bool) (y : F × F × ℤ × ℤ) : F :=
  y.1 / y.2.1 * (u (false, b) : F) ^ y.2.2.1 * (u (true, b) : F) ^ y.2.2.2
end Defs

def finite_place_product_formula : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ]
    [DecidableEq σ]
  (r r' s K k D W l' : ℕ) (𝓛 : system_data σ r) (c : 𝓛.γ → F) (ε : Fin s ≃ σ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (J Λ : ℝ), 0 < r →
      s + r ≤ K → 0 < k → l' ≤ D →
  D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤ l' → etale_point_data 𝓛 c x V A → sub_equiv_mapped_inductive 𝓛 c x A ν Λ →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * (height_offset F + Λ) ≤ J → ∑ l, ht (x l) ≤ K * J →
      auxiliary_bound_property_hensel_lift_transcendence x V (J / k) →
  let z := normalize_matrix_ratios ε x V A ν
  ∃ (u : Bool × Bool → Fˣ) (infinite_place_coefficient_data : InfinitePlace F → filtration_data_structure_submodule_filtration_floor_decomposition σ s 𝓛.s r)
      (κ₁ : FinitePlace F → filtration_data_structure_submodule_filtration_floor_decomposition σ s 𝓛.s r),
    (∀ b, ht (u b : F) ≤ (6 * K + 1) * J) ∧ (∀ κ ∈ Set.range infinite_place_coefficient_data ∪ Set.range κ₁, κ.place_good_condition z W) ∧
    (∀ (w : InfinitePlace F) i, w (scaled_difference u (infinite_place_coefficient_data w).real ((infinite_place_coefficient_data w).indicator_map z i)) ≤ 1) ∧
    (∀ (w : FinitePlace F) i, w (scaled_difference u (κ₁ w).real ((κ₁ w).indicator_map z i)) ≤ 1) ∧
    finrank ℚ F * J ≤ log_absolute_value_diophantine_approximation_framework_2 (fun κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s 𝓛.s r => scaled_difference u κ.real (κ.power_param z D W l')) infinite_place_coefficient_data κ₁

variable (a : ℕ) (G : ℕ → ℕ)

def auxiliary_or_ideal_construction : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ γ' : Type) [Fintype σ]
    [DecidableEq σ] [Fintype γ']
  (s r r' δ g D W l' : ℕ) (𝓛 : system_data σ r) (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (c' : γ' → F)
  (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (Λ : ℝ), 0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤
      a ^ 3 → 𝓛.size_parameter_class g →
  card γ' ≤ g → (∀ k, ht (c' k) ≤ Λ) → (∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) →
      etale_point_data 𝓛 c₀ x V A →
  sub_equiv_mapped_inductive 𝓛 c₀ x A ν Λ → (∀ b l, bounded_rational_expression g (Sum.elim c' x) (ν b l)) →
  (height_bound_exists_diophantine_approximation_framework_2 (G g) (G g * (conductor_sum c₀ + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : auxiliary_structure_system_frame γ 𝓛.s Φ Unit)
      (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → F) (j : 𝓛.γ → γ) (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (ϑ : F) (v : Φ → F), is_basis_x (G g) 𝓜 I ∧
        𝒩.classes.size_parameter_class (G g) ∧
    ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I c ∧ (∀ k, ht (c k) ≤ G g * (conductor_sum c₀ + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I c'' →
        unit_solution_condition 𝓜 c'' T Θ v' →
      𝒩.parameter_size_constraints_complexity_degree_bounds 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    unit_solution_condition 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧
        (∀ f, ht (v f) ≤ G g * (conductor_sum c₀ + Λ + ∑ l, ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = normalize_matrix_ratios ε x V A ν ∧
    ∀ κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s 𝓛.s r, κ.place_good_condition (normalize_matrix_ratios ε x V A ν) W → κ ∈ Set.range 𝒩.pair_adjoin_ratios

def degree_bounded_height_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ]
    [DecidableEq σ] (r : ℕ) (𝓛 : system_data σ r)
  (c : 𝓛.γ → F) (K k δ l y g Q : ℕ) (x : σ ⊕ Fin r → F) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k →
      card σ + r ≤ K →
  (∀ i, (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.size_parameter_class g → etale_point_data 𝓛 c x V A →
      bounded_auxiliary_data 𝓛 c x A g Λ →
  (Q + 2) ^ G g * (conductor_sum c + Λ + height_bound_function_number_field_height_approximation (G g) F) ≤ J → ∑ l, ht (x l) ≤ K * J →
      auxiliary_bound_property_hensel_lift_transcendence x V (J / k) →
    height_bound_exists_diophantine_approximation_framework_2 (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def tower_degree_height_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L Q s r : ℕ)
    (𝓛 : system_data (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.s = s →
      𝓛.size_parameter_class (2 ^ 2 ^ L) →
  etale_point_data 𝓛 c x V A → ((Q + 2) ^ 2 ^ 2 ^ threshold_parameter K k L : ℕ) *
      (conductor_sum c + height_bound_function_number_field_height_approximation (2 ^ 2 ^ threshold_parameter K k L) F) ≤ J →
  ∑ l, ht (x l) ≤ K * J → auxiliary_bound_property_hensel_lift_transcendence x V (J / k) →
      height_bound_exists_diophantine_approximation_framework_2 (2 ^ 2 ^ threshold_parameter K k L) (J / (Q + 1)) (x ∘ .inl)

def theorem_chain_one_field_jacobian_criterion_main : Prop := auxiliary_element_existence → infinite_place_element_existence → finite_place_product_formula
def inductive_step_G_to_Gprime : Prop := polynomial_l1_norm_height → good_function_property_number_field_approximation_and_witt_vectors → ∀ a G G', four_distinct_indices.field_lifting_and_implicit_function a G G' → specialized_valuation_extension_or_structured_system a G →
    auxiliary_or_ideal_construction a G'
def inductive_step_full_chain : Prop := height_bound_monotonicity_number_field_height_approximation → good_function_property_number_field_approximation_and_witt_vectors → finite_place_product_formula → main_implication_def → ∀ a G G',
    four_distinct_indices.field_lifting_and_implicit_function a G G' →
  auxiliary_or_ideal_construction a G → prop_height_bound_statement a G → degree_bounded_height_statement a G'
def tower_exponential_bounds : Prop := height_bound_monotonicity_number_field_height_approximation → good_function_property_number_field_approximation_and_witt_vectors → (∀ a, degree_bounded_height_statement a (step_three a 8)) → tower_degree_height_statement

end bounded_height_framework.field_jacobian_criterion_main

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open Polynomial NumberField Module bounded_height_framework.One bounded_height_framework.algebraic_number_theory_minkowski
open diophantine_approximation_height_bounds (ht normalized_varying_places_height)

section Defs
variable (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

def charpoly_coeff_vector (d : ℕ) (x₀ : F) : Fin d → k := fun i => (Algebra.lmul k F x₀).charpoly.coeff i

def defect_at_b (x₀ : F) : ℝ := ht x₀ - normalized_varying_places_height x₀ - normalized_log_discriminant_algebraic_number_theory_minkowski F

variable {k} {d : ℕ}

def ratio_mod_p (x₀ : F) (u : Fin d → k) : F :=
  let μ := rootMultiplicity x₀ ((monic_poly_from_coeffs_hensel_lift_main_2 (charpoly_coeff_vector k d x₀)).map (algebraMap k F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀
      (derivative (hasseDeriv μ (monic_poly_from_coeffs_hensel_lift_main_2 (charpoly_coeff_vector k d x₀))))

def power_series_initial_conditions (t u : Fin d → k) (γ : Fin d → PowerSeries k) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ reversed_hasse_list γ, PowerSeries.coeff 0 f = 0 → f = 0

def partial_derivative_log_ratio (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ) : k :=
  (∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.aeval t f

def lifted_solution_exists {σ ι : Type} [Fintype σ] (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → k)
    (v : Matrix σ (Fin d) k) : Prop :=
  ∀ c : σ → k, ∃ γ : Fin d → PowerSeries k, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, MvPolynomial.aeval a (ξ i) = 0 →
        MvPolynomial.aeval γ (ξ i) = 0

def place_restricts_to_power (P : FinitePlace F) (w : FinitePlace k) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, P (algebraMap k F z) = w z ^ m
end Defs

def schanuel_height_assembly : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ degree_factorial_bound d ∧
  (∀ i, V.algebraic_independence_bounding.main_estimates_and_descent (degree_factorial_bound d) (ξ i)) ∧
      ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (x₀ : F) (s : ℕ) (v : Matrix (Fin s) (Fin d) k), finrank k F = d → x₀ ≠ 0 →
        x₀ ≠ 1 →
    LinearIndependent k v.row → lifted_solution_exists ξ (charpoly_coeff_vector k d x₀) v →
    auxiliary_bound_property_hensel_lift_transcendence (fun i : {i // MvPolynomial.aeval (charpoly_coeff_vector k d x₀) (ξ i) ≠ 0} =>
        MvPolynomial.aeval (charpoly_coeff_vector k d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, MvPolynomial.aeval (charpoly_coeff_vector k d x₀)
          (MvPolynomial.pderiv l (ξ i)) * v b l)
      (s * defect_at_b x₀ - degree_factorial_bound d)

def p_adic_rational_exponent : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n q : ℕ) (N : ℝ)
  (ρ : L) (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n →
      g.eval x = 0 → x ≠ 0 →
  (∀ s ∈ hasse_derivative_list n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (power_series_log_derivative_at_zero s) ≤ 1) → q.Prime → d < q →
      IsNonarchimedean w →
  w q < 1 → 1 < N → w ρ ≤ 1 →
  (∀ s ∈ hasse_derivative_list n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧
      w (power_series_log_derivative_at_zero s - ρ * e) < 1) →
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧ w (power_series_log_derivative_at_zero x - ρ * e) < 1

def power_series_factorization_lift_field_jacobian_criterion_main_3 : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Field L]
  [CharZero L] [IsAlgClosed L] [Algebra k L] (d : ℕ) (x₀ : F) (σ : Fin d ≃ (F →ₐ[k] L))
      (u : Fin d → k)
  (γ : Fin d → PowerSeries k), finrank k F = d → power_series_initial_conditions (charpoly_coeff_vector k d x₀) u γ → ∃ η : Fin d →
      PowerSeries L,
    monic_poly_from_coeffs_hensel_lift_main_2 (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (ratio_mod_p x₀ u)

def valuation_bound_on_hasse_quotient : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  (w : AbsoluteValue F ℝ) (d : ℕ) (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k),
      finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  power_series_initial_conditions (charpoly_coeff_vector k d x₀) u γ → (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (algebraMap k F (partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) u f)) ≤ 1) →
    w (ratio_mod_p x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (ratio_mod_p x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 →
          (∀ f ∈ 𝒮, MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ≠ 0 →
        ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f)) = N ^ (-e) ∧
          w (algebraMap k F (partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) u f - ρ * e)) < 1) → w x₀ = 1 →
              w (ratio_mod_p x₀ u) < 1

def determinant_nonvanishing_extension : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) k), finrank k F = d → LinearIndependent k v.row →
      (∀ b, ∃ γ, power_series_initial_conditions (charpoly_coeff_vector k d x₀) (v b) γ) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L) (ψ : Fin s → F →ₐ[k] L),
      (Matrix.of fun b a => ψ a (ratio_mod_p x₀ (v b))).det ≠ 0 ∧ ∀ C : Matrix (Fin s) (Fin s) k,
        (Matrix.of fun b a => ψ a (ratio_mod_p x₀ ((C * v) b))).det =
          algebraMap k L C.det * (Matrix.of fun b a => ψ a (ratio_mod_p x₀ (v b))).det

def place_restriction_ramification : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (ι : K →+* L),
  (∃ (below : FinitePlace L → FinitePlace K) (m : FinitePlace L → ℕ),
      (∀ W, 0 < m W ∧ ∀ z, W (ι z) = below W z ^ m W) ∧
    ∀ w, ∃ s : Finset (FinitePlace L), (∀ W, W ∈ s ↔ below W = w) ∧ finrank ℚ K * ∑ W ∈ s, m W =
        finrank ℚ L) ∧
  ∀ f : InfinitePlace K → ℝ, (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L, W.mult * f (W.comap ι) =
    finrank ℚ L * ∑ w : InfinitePlace K, w.mult * f w

def ramification_log_bound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  (s : Finset (FinitePlace F)) (e : FinitePlace F → ℤ),
  (∀ P ∈ s, ∃ (w : FinitePlace k) (π : k), place_restricts_to_power P w ∧ order w π = 1 ∧
      order P (algebraMap k F π) = e P) →
    ∑ P ∈ s, ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤
        finrank ℚ F * normalized_log_discriminant_algebraic_number_theory_minkowski F

def sum_log_min_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → y ≠ 1 →
  ∑ w : InfinitePlace F, w.mult * Real.log (min (w y) (w (1 - y))) +
    ∑ᶠ P : FinitePlace F, Real.log (min (P y) (P (1 - y))) ≤ finrank ℚ F * (2 - ht y)

def place_weighted_bound_field_jacobian_criterion_main : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ) (x₀ : F),
  finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → ∃ (s : Finset (FinitePlace F)) (lift_scale_factor : FinitePlace F → ℝ),
      (∀ P ∉ s, lift_scale_factor P = 0) ∧
    ∑ P ∈ s, lift_scale_factor P ≤ finrank ℚ F * (normalized_varying_places_height x₀ + normalized_log_discriminant_algebraic_number_theory_minkowski F + 10 * (d + 1) ^ 3) ∧
    ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), place_restricts_to_power P w →
      (∀ t : k, ∃ γ, power_series_initial_conditions (charpoly_coeff_vector k d x₀) (t • u) γ) → w c ≤
          Ideal.absNorm w.maximalIdeal.asIdeal →
      (∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
          MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ≠ 0 →
        w (partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) u f -
          c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f)) ≤ 1) →
      P (ratio_mod_p x₀ u) ≤ Real.exp (lift_scale_factor P) * min (P x₀) (P (1 - x₀))

def linear_independence_from_derivatives_field_jacobian_criterion_main : Prop := ∀ (k F ι : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s e : ℕ)
  (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k), finrank k F = d →
      x₀ ≠ 0 → x₀ ≠ 1 →
  LinearIndependent k v.row → (∀ c : Fin s → k, ∃ γ,
      power_series_initial_conditions (charpoly_coeff_vector k d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ∧
      ∀ b, V b l / x l = partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) (v b) f) →
  auxiliary_bound_property_hensel_lift_transcendence x V (s * defect_at_b x₀ - degree_factorial_bound d)

def main_implication_chain_1_field_jacobian_criterion_main : Prop := charpoly_of_algebraic_eval → power_series_monic_factorization → unit_poly_coeff_bounds → p_adic_rational_exponent
def vandermonde_dual_numbers : Prop := divisibility_height_bounds_2 → power_series_monic_factorization → power_series_factorization_lift_field_jacobian_criterion_main_3
def polynomial_evaluation_bounds : Prop := divisibility_height_bounds_2 → power_series_factorization_lift_field_jacobian_criterion_main_3 → root_valuation_bound_hensel_lift_transcendence → nonarchimedean_root_valuation_bound →
    p_adic_rational_exponent → valuation_bound_on_hasse_quotient
def linear_independence_embeddings : Prop := power_series_factorization_lift_field_jacobian_criterion_main_3 → determinant_nonvanishing_extension
def main_implication_chain_5_field_jacobian_criterion_main : Prop := valuation_bound_on_hasse_quotient → ramification_log_bound → place_weighted_bound_field_jacobian_criterion_main
def main_implication_chain_6_field_jacobian_criterion_main : Prop := valuation_bound_on_hasse_quotient → determinant_nonvanishing_extension → place_restriction_ramification → sum_log_min_bound → place_weighted_bound_field_jacobian_criterion_main → linear_independence_from_derivatives_field_jacobian_criterion_main
def aeval_scalar_compat : Prop := divisibility_height_bounds_2 → linear_independence_from_derivatives_field_jacobian_criterion_main → schanuel_height_assembly

end bounded_height_framework.field_jacobian_criterion_main

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.One bounded_height_framework.algebraic_number_theory_minkowski
  bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open diophantine_approximation_height_bounds (ht dense_subring_structure_construction)

section Defs
variable {k : Type} [Field k] {d : ℕ} (𝓛 : system_data (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
def nonvanishing_jacobian_on_embedding : Prop := independent_extension_on_complement (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
def matrix_identity_and_orthogonality (v : Matrix (Fin 𝓛.s) (Fin d) k) : Prop :=
  (∀ i j, v i (𝓛.e j) = if i = j then 1 else 0) ∧
  ∀ b, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, eval_split_vars_hom c a (pderiv (.inr l) (𝓛.R i)) * v b l = 0
end Defs

def matrix_existence_from_condition : Prop := ∀ (k : Type) [Field k] (d : ℕ) (𝓛 : system_data (Fin d) 0) (c : 𝓛.γ → k)
    (a : Fin d → k),
  nonvanishing_jacobian_on_embedding 𝓛 c a → ∃ v, matrix_identity_and_orthogonality 𝓛 c a v

def hensel_lift_divisibility : Prop := ∀ (k ι : Type) [Field k] [Fintype ι] (T : Finset ι)
    (ρ : ι → MvPolynomial ι k) (a u : ι → k),
  independent_extension_on_complement T ρ a → (∀ i ∉ T, ∑ l, u l * aeval a (pderiv l (ρ i)) = 0) → ∃ γ : ι → PowerSeries k,
    (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧ ∀ i ∉ T,
        aeval γ (ρ i) = 0

def lattice_step_extension : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : system_data (Fin d) 0)
    (c : 𝓛.γ → k) (a : Fin d → k)
  (h : ℝ), 𝓛.size_parameter_class g → nonvanishing_jacobian_on_embedding 𝓛 c a → height_bound_exists_diophantine_approximation_framework_2 g h (a ∘ 𝓛.e) →
      ∃ (witness_and_props : system_data (Fin d) 0) (c' : witness_and_props.γ → k),
    witness_and_props.size_parameter_class ((g + 2) ^ (d + 3)) ∧ nonvanishing_jacobian_on_embedding witness_and_props c' a ∧ witness_and_props.s + 1 = 𝓛.s ∧ conductor_sum c' ≤
        conductor_sum c + (g + 1) ^ d * h

variable (b : ℕ) (G : ℕ → ℕ)

def height_sum_bound_field_jacobian_criterion_main_3 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : system_data (Fin d) 0)
    (c : 𝓛.γ → k) (a : Fin d → k),
  d ≤ b → 𝓛.size_parameter_class g → nonvanishing_jacobian_on_embedding 𝓛 c a → 𝓛.s = 0 → ∑ l, ht (a l) + d < G g * conductor_sum c

def polynomial_approximation_dichotomy : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g N : ℕ)
    (𝓛 : system_data (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), d ≤ b →
      𝓛.size_parameter_class g → nonvanishing_jacobian_on_embedding 𝓛 c a →
  matrix_identity_and_orthogonality 𝓛 c a v → (∀ i, main_estimates_and_descent g (ξ i)) → height_bound_exists_diophantine_approximation_framework_2 (G g) (G g * conductor_sum c) (a ∘ 𝓛.e) ∨
      lifted_solution_exists ξ a v

def lattice_polynomial_extension_field_jacobian_criterion_main_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g e N : ℕ) (𝓛 : system_data (Fin d) 0)
    (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), 0 < e → e ≤
      g → 𝓛.size_parameter_class g →
  nonvanishing_jacobian_on_embedding 𝓛 c a → matrix_identity_and_orthogonality 𝓛 c a v → (∀ i, main_estimates_and_descent e (ξ i)) → (∀ i, a (𝓛.e i) ≠ 0) →
  ∃ (r : ℕ) (witness_and_props : system_data (Fin 𝓛.s) r) (c' : witness_and_props.γ → k) (x : Fin 𝓛.s ⊕ Fin r → k) (V : _) (A : _)
    (f : {i // aeval a (ξ i) ≠ 0} → Fin 𝓛.s ⊕ Fin r), 0 < r ∧ 𝓛.s + r ≤ d + N + 1 ∧ witness_and_props.s = 𝓛.s ∧
        witness_and_props.size_parameter_class (2 * g + 1) ∧
    conductor_sum c' = conductor_sum c ∧ etale_point_data witness_and_props c' x V A ∧ x ∘ .inl = a ∘ 𝓛.e ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * v j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, main_estimates_and_descent e P ∧ x l = aeval a P

def height_bound_power_basis_field_jacobian_criterion_main_2 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F), finrank k F = d → ht x₀ ≤ ∑ l, ht (charpoly_coeff_vector k d x₀ l) + d ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin d) ℤ), main_estimates_and_descent e P → ht (aeval (charpoly_coeff_vector k d x₀) P) ≤
        e * d ^ 2 * (ht x₀ + 1) + e

def submatrix_approximation_monotone : Prop := ∀ (k σ ι ι' : Type) [Field k] [NumberField k] [Fintype σ] [DecidableEq σ]
    (f : ι → ι') (x : ι' → k)
  (V : Matrix σ ι' k) (g g' : ℝ), g' ≤ g → auxiliary_bound_property_hensel_lift_transcendence (x ∘ f) (V.submatrix id f) g →
      auxiliary_bound_property_hensel_lift_transcendence x V g'

def tower_growth_bounds : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d n L Q : ℕ) (x₀ : F)
  (𝓛 : system_data (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.size_parameter_class (2 ^ 2 ^ L) →
  nonvanishing_jacobian_on_embedding 𝓛 c (charpoly_coeff_vector k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ defect_at_b x₀ →
  ((Q + 2) ^ 2 ^ 2 ^ tower_level_computation d n L : ℕ) * (conductor_sum c + height_bound_function_number_field_height_approximation (2 ^ 2 ^ tower_level_computation d n L) k) ≤ ht x₀ →
  height_bound_exists_diophantine_approximation_framework_2 (2 ^ 2 ^ tower_level_computation d n L) (ht x₀ / (Q + 1)) (charpoly_coeff_vector k d x₀ ∘ 𝓛.e)

def tower_growth_sequence (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => step_three d 3 (2 ^ 2 ^ L)
  | s + 1, L => (2 * (2 ^ 2 ^ tower_level_computation d n L + 1) ^ d * tower_growth_sequence d n s
                  (tower_level_computation d n L + d + 3) + 2) ^ 2 ^ 2 ^ tower_level_computation d n L

def final_bound_Q (d n : ℕ) : ℕ := 2 * tower_growth_sequence d n d (d + n + 2)
def final_bound_L (d n : ℕ) : ℕ := 2 ^ 2 ^ (fun L => tower_level_computation d n L + d + 3)^[d] (d + n + 2)

def main_implication_short : Prop := dual_extension_main_theorem.main_sieve_estimate → lattice_step_extension
def poly_degree_height_bounds : Prop := ∀ b G G', four_distinct_indices.field_lifting_and_implicit_function b G G' → parametrized_height_bounds.log_height_bounds_2 G → hilbert_17_extension_property b G →
    height_sum_bound_field_jacobian_criterion_main_3 b G'
def power_series_coeff_one : Prop := hensel_lift_divisibility → ∀ b G G', four_distinct_indices.field_lifting_and_implicit_function b G G' → height_growth_bound_algebraic_independence_bounding G →
    hilbert_17_extension_property b G →
  polynomial_approximation_dichotomy b G'
def height_degree_bounds : Prop := height_bound_monotonicity_number_field_height_approximation → good_function_property_number_field_approximation_and_witt_vectors → matrix_existence_from_condition →
    (∀ d, polynomial_approximation_dichotomy d (step_three d 3)) → lattice_polynomial_extension_field_jacobian_criterion_main_2 →
  height_bound_power_basis_field_jacobian_criterion_main_2 → submatrix_approximation_monotone → schanuel_height_assembly → tower_degree_height_statement → tower_growth_bounds
def iterated_growth_contradiction : Prop := height_bound_monotonicity_number_field_height_approximation → lattice_step_extension → (∀ d, height_sum_bound_field_jacobian_criterion_main_3 d (step_three d 3)) →
    height_bound_power_basis_field_jacobian_criterion_main_2 → tower_growth_bounds →
  ∀ d n : ℕ, height_bound_statement_field_jacobian_criterion_main d n (final_bound_Q d n) (final_bound_L d n)
def bound_growth_estimate : Prop := good_function_property_number_field_approximation_and_witt_vectors → ∀ d n : ℕ,
  final_bound_Q d n ≤ dense_subring_structure_construction 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) ∧
  final_bound_L d n ≤ dense_subring_structure_construction 2 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end bounded_height_framework.field_jacobian_criterion_main

end
