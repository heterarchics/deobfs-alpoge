module
public import Proofs.density_approximation
public import Proofs.ultrafilter_height_axioms
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.admissible_tangent_vectors
open Filter MvPolynomial bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.weighted_family

variable {n R : ℕ}

def trivial_square_zero_spec (F : Fin R → MvPolynomial (Fin n) ℤ) (x : Fin n → ℤ) (V : Fin n → ℚ) : Prop :=
  ∀ k, ∑ j, (eval x (pderiv j (F k)) : ℚ) * V j = 0

structure admissible_tangent_vector (F : Fin R → MvPolynomial (Fin n) ℤ) (par : Finset (Fin n)) (c : ℤ) (x V : Fin n → ℤ) :
    Prop where
  param : ∀ j ∈ par, V j = 0
  zero : ∀ j, x j = 0 → V j = 0
  tangent : trivial_square_zero_spec F x fun j => (V j : ℚ)
  divides : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ c → ∀ j, V j = 0 ∨ padicValInt q (x j) ≤ padicValInt q (V j)

structure bounded_solution_set (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n) (C J : ℝ)
    (r : Fin n → ℝ) (T : Set (Fin n → ℤ)) : Prop where
  zeros : ∀ x ∈ T, ∀ k, eval x (F k) = 0
  size : ∀ x ∈ T, ∀ j, |(x j : ℝ)| ≤ Real.exp (C * J)
  param : ∀ x ∈ T, ∀ y ∈ T, ∀ j ∈ par, x j = y j
  close : ∀ x ∈ T, ∀ y ∈ T, ∀ j ∈ zc, |((x j - y j : ℤ) : ℝ)| ≤ r j
  modulus : ∀ x ∈ T, x i₀ ≠ 0

def has_independent_admissible_tangents (d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
    (b : Fin n → ℝ) (x : Fin n → ℤ) : Prop :=
  ∃ V : Fin d → Fin n → ℤ, (∀ a, admissible_tangent_vector F par (x i₀) x (V a)) ∧ (∀ a, ∀ j ∈ zc, |(V a j : ℝ)| ≤ b j) ∧
    LinearIndependent ℚ fun a (j : zc) => (V a j : ℚ)

def schmidt_bound_on_projected_zeros {d : ℕ} (wronskian_det_derivation_valuation_bounds_6 : Fin d → Fin n) (D : ℕ) (δ J : ℝ) (T : Finset (Fin n → ℤ)) : Prop :=
  ∀ G : MvPolynomial (Fin d) ℚ, G ≠ 0 → G.totalDegree ≤ D →
    ((T.filter fun x => eval (fun a => (x (wronskian_det_derivation_valuation_bounds_6 a) : ℚ)) G = 0).card : ℝ) ≤ Real.exp (δ * J / 3)

def main_existence_statement_admissible_tangent_vectors : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (wronskian_det_derivation_valuation_bounds_6 : Fin d → Fin n) (C δ γ : ℝ), 0 < δ → 0 < γ → i₀ ∈ par → (∀ a, wronskian_det_derivation_valuation_bounds_6 a ∈ zc) →
    ∃ D : ℕ, ∃ J₀ : ℝ, ∀ J ≥ J₀, ∀ (r : Fin n → ℝ) (T : Finset (Fin n → ℤ)), bounded_solution_set F par zc i₀ C J r T →
      Real.exp (δ * J) ≤ T.card → schmidt_bound_on_projected_zeros wronskian_det_derivation_valuation_bounds_6 D δ J T →
        ∃ x ∈ T, has_independent_admissible_tangents d F par zc i₀ (fun j => Real.exp (γ * J) * r j) x

def algebraic_independence_with_growth_bound {σ : Type} (ρ : ℕ → ℝ) (e : ℕ) (J : ℝ) (t : σ → ℚ) : Prop := ∀ P : MvPolynomial σ ℤ, P.totalDegree ≤ e →
  (∀ a, |(P.coeff a : ℝ)| ≤ Real.exp (ρ P.totalDegree * J)) → aeval t P = 0 → P = 0

def Choice : Prop := ∀ (n d k : ℕ) (wronskian_det_derivation_valuation_bounds_6 : Fin d → Fin n), ∀ δ > (0 : ℝ), ∃ ρ : ℕ → ℝ, (∀ e, 0 < ρ e) ∧ ∀ e : ℕ,
  ∃ J₀ : ℝ, ∀ J ≥ J₀, ∀ T : Finset (Fin n → ℤ), Real.exp (δ * J) ≤ T.card → schmidt_bound_on_projected_zeros wronskian_det_derivation_valuation_bounds_6 e δ J T →
    ∃ x : Fin k → Fin n → ℤ, (∀ l, x l ∈ T) ∧ algebraic_independence_with_growth_bound ρ e J fun p : Fin k × Fin d => (x p.1 (wronskian_det_derivation_valuation_bounds_6 p.2) : ℚ)

def counterexample_configuration {d : ℕ} (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
    (wronskian_det_derivation_valuation_bounds_6 : Fin d → Fin n) (C γ : ℝ) (ρ : ℕ → ℝ) (e : ℕ) (J : ℝ) (r : Fin n → ℝ) {k : ℕ}
    (y : Fin (k + 1) → Fin n → ℤ) : Prop :=
  bounded_solution_set F par zc i₀ C J r (Set.range y) ∧
    (∀ l : Fin k, ¬ has_independent_admissible_tangents d F par zc i₀ (fun j => Real.exp (γ * J) * r j) (y l.succ)) ∧
    algebraic_independence_with_growth_bound ρ e J fun p : Fin k × Fin d => (y p.1.succ (wronskian_det_derivation_valuation_bounds_6 p.2) : ℚ)

def integral_degree_bound : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (wronskian_det_derivation_valuation_bounds_6 : Fin d → Fin n) (C γ : ℝ), 0 < γ → i₀ ∈ par → (∀ a, wronskian_det_derivation_valuation_bounds_6 a ∈ zc) → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ρ : ℕ → ℝ,
    (∀ e, 0 < ρ e) → ∃ e : ℕ, ∀ J ≥ (e : ℝ), ∀ (r : Fin n → ℝ) (y : Fin (k + 1) → Fin n → ℤ),
      ¬ counterexample_configuration F par zc i₀ wronskian_det_derivation_valuation_bounds_6 C γ ρ e J r y

structure ultraproduct_counterexample_data {d : ℕ} (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
    (wronskian_det_derivation_valuation_bounds_6 : Fin d → Fin n) (C γ : ℝ) (k : ℕ) (ρ : ℕ → ℝ) : Type 1 where
  𝒮 : setup_data
  x : Fin (k + 1) → Fin n → 𝒮.𝔸.L
  y : ℕ → Fin (k + 1) → Fin n → ℤ
  r : ℕ → Fin n → ℝ
  val : ∀ l j, ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (x l j) = y i l j
  option_condition : ∀ e : ℕ, ∀ᶠ i in 𝒮.U, counterexample_configuration F par zc i₀ wronskian_det_derivation_valuation_bounds_6 C γ ρ e (𝒮.J i) (r i) (y i)

def no_cluster_data_exists : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (wronskian_det_derivation_valuation_bounds_6 : Fin d → Fin n) (C γ : ℝ), 0 < γ → i₀ ∈ par → (∀ a, wronskian_det_derivation_valuation_bounds_6 a ∈ zc) → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ρ : ℕ → ℝ,
    (∀ e, 0 < ρ e) → IsEmpty (ultraproduct_counterexample_data F par zc i₀ wronskian_det_derivation_valuation_bounds_6 C γ k ρ)

def ultraproduct_polynomial_nonvanishing : Prop := ∀ {n R d : ℕ} (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n))
  (i₀ : Fin n) (wronskian_det_derivation_valuation_bounds_6 : Fin d → Fin n) (C γ : ℝ) (k : ℕ) (ρ : ℕ → ℝ) (Z : ultraproduct_counterexample_data F par zc i₀ wronskian_det_derivation_valuation_bounds_6 C γ k ρ),
    (∀ e, 0 < ρ e) → ∀ P : MvPolynomial (Fin k × Fin d) Z.𝒮.𝔸.L, (∀ a, Z.𝒮.𝔸.height_bound_algebraic_independence (P.coeff a)) →
      eval (fun p => Z.x p.1.succ (wronskian_det_derivation_valuation_bounds_6 p.2)) P = 0 → P = 0

def integral_dependence_integral_dependence_and_valuation {k s : ℕ} (Λ : ℝ) (y : Fin (k + 1) → Fin n → ℤ) (D : Fin s → Fin (k + 1) → Fin n → ℚ) : Prop :=
  (∀ a l j, |(D a l j : ℝ)| ≤ Real.exp Λ * |(y l j : ℝ)| ∧
    |((D a l j - D a 0 j : ℚ) : ℝ)| ≤ Real.exp Λ * |((y l j - y 0 j : ℤ) : ℝ)|) ∧
  ∀ q : Nat.Primes, ∃ ρ : Fin s → ℚ, (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ a l j,
    (y l j ≠ 0 → padicNorm q (D a l j / y l j - padicValRat q (y l j) * ρ a) ≤ 1) ∧
    (y l j ≠ y 0 j → padicNorm q ((D a l j - D a 0 j) / (y l j - y 0 j : ℤ) -
      padicValRat q ((y l j - y 0 j : ℤ) : ℚ) * ρ a) ≤ 1)

def determinant_vanishing_density_approximation_conditions : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (wronskian_det_derivation_valuation_bounds_6 : Fin d → Fin n) (C γ : ℝ), 0 < γ → i₀ ∈ par → (∀ a, wronskian_det_derivation_valuation_bounds_6 a ∈ zc) → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ η > (0 : ℝ),
    ∃ J₀ : ℝ, ∀ J ≥ J₀, ∀ (r : Fin n → ℝ) (s : ℕ) (y : Fin (k + 1) → Fin n → ℤ)
      (D : Fin s → Fin (k + 1) → Fin n → ℚ), bounded_solution_set F par zc i₀ C J r (Set.range y) → integral_dependence_integral_dependence_and_valuation (η * J) y D →
      (∀ a l, trivial_square_zero_spec F (y l) (D a l)) →
      LinearIndependent ℚ (fun (p : Fin k × Fin d) (a : Fin s) => D a p.1.succ (wronskian_det_derivation_valuation_bounds_6 p.2)) →
        ∃ l : Fin k, has_independent_admissible_tangents d F par zc i₀ (fun j => Real.exp (γ * J) * r j) (y l.succ)

def pigeonhole_box_principle : Prop := ∀ (N H M : ℕ) (cl : (Fin N → Fin (H + 1)) → Fin M), 0 < M →
  ∃ c : Fin M, (H + 1) ^ N ≤ M * (H + 1) ^ Module.finrank ℚ (Submodule.span ℚ
    {v : Fin N → ℚ | ∃ x y, cl x = c ∧ cl y = c ∧ v = fun b => ((x b : ℕ) : ℚ) - ((y b : ℕ) : ℚ)})

def submodule_projection_surjectivity : Prop := ∀ (k d : ℕ) (W : Submodule ℚ (Fin k → Fin d → ℚ)), (d - 1) * k < Module.finrank ℚ W →
  ∃ l : Fin k, W.map (LinearMap.proj l) = ⊤

def integral_rationality_criterion : Prop := ∀ (f : ℤ) (v : ℚ), f ≠ 0 → (∀ q : Nat.Primes, ∃ ρ : ℚ, padicNorm q ρ ≤ (q : ℕ) ∧
  padicNorm q (v / f - padicValRat q (f : ℚ) * ρ) ≤ 1) → v.den = 1 ∧ ∀ q : Nat.Primes, ∀ ρ : ℚ, padicNorm q ρ ≤ 1 →
    padicNorm q (v / f - padicValRat q (f : ℚ) * ρ) ≤ 1 → v = 0 ∨ padicValInt q f ≤ padicValInt q v.num

def main_statement_from_lemmas : Prop := pigeonhole_box_principle → submodule_projection_surjectivity → integral_rationality_criterion → determinant_vanishing_density_approximation_conditions
def auxiliary_implication_chain_admissible_tangent_vectors : Prop := finite_places_bijection.ultrafilter_limit_field_axioms → ultraproduct_polynomial_nonvanishing
def implication_chain_4_density_approximation_conditions : Prop := finite_places_bijection.ultrafilter_limit_field_axioms → field_generation_and_discriminant_condition → padic_matrix_existence → V.number_field_counting_bounds.linear_independence_statement → ultraproduct_polynomial_nonvanishing →
  determinant_vanishing_density_approximation_conditions → no_cluster_data_exists
def relation_to_final_conclusion : Prop := adelic_ring_exists → no_cluster_data_exists → integral_degree_bound
def choice_dependent_final_step : Prop := Choice → integral_degree_bound → main_existence_statement_admissible_tangent_vectors

theorem final_theorem_admissible_tangent_vectors (values : finite_places_bijection.ultrafilter_limit_field_axioms) (ambient_affine_space : adelic_ring_exists) (lintegral_tsum_ite_eq_change_of_vars : field_generation_and_discriminant_condition)
    (pole : padic_matrix_existence) (rank : V.number_field_counting_bounds.linear_independence_statement) (choice : Choice) (box : pigeonhole_box_principle)
    (component : submodule_projection_surjectivity) (integral : integral_rationality_criterion) (h_main_statement : main_statement_from_lemmas) (from_good : auxiliary_implication_chain_admissible_tangent_vectors)
    (sequence : implication_chain_4_density_approximation_conditions) (relation : relation_to_final_conclusion) (frames : choice_dependent_final_step) : main_existence_statement_admissible_tangent_vectors :=
  frames choice (relation ambient_affine_space (sequence values lintegral_tsum_ite_eq_change_of_vars pole rank (from_good values) (h_main_statement box component integral)))

end bounded_height_framework.divisor_bound_lattice_geometry.admissible_tangent_vectors
