import Proofs.minkowski_extension_data

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module NumberField special_subvariety_dynamical_conjectures MvPolynomial
open scoped Classical

section

variable {k : Type} [Field k] (v : k → ℝ) {s r : ℕ} (b : Fin s → k)

def distinct_unit_valuations : Prop := (∀ i, v (b i) = 1) ∧ ∀ i j, i ≠ j → v (b i - b j) = 1

def braid_vector (p : MvPolynomial (Fin s) ℤ) (i : Fin s) : k := aeval b (pderiv i p)

variable (u : Fin r → Fin s → k)

structure hyperbolic_graph_data (p : ℕ) : Prop where
  rank : ∃ (ρ : Fin r → k) (c : Fin s × Fin s → k), (∀ a, v (p * ρ a) ≤ 1) ∧ (∀ π, v (c π) ≤ 1) ∧
    ∀ a π, v (conditional_on_K_parameters b (u a) π - c π * ρ a) ≤ 1
  coord : ∀ a i, v (p * u a i) ≤ v (b i)
  unit : ∀ a i, v (b i) = 1 → v (p * u a i) < 1
  ratio : ∀ a i j l, j ≠ i → l ≠ i → v (b i - b j) = v (b i - b l) →
    v (p * (conditional_on_K_parameters b (u a) (i, j) - conditional_on_K_parameters b (u a) (i, l))) < 1

def height_bound_algebraic_independence (η : ℝ) : Prop := ∀ a, (∀ i, v (u a i / b i) ≤ Real.exp η) ∧ ∀ π, v (conditional_on_K_parameters b (u a) π) ≤ Real.exp η

end

section

variable (F : Type) [Field F] [Algebra F dual_algebraic_closure_Q] {s r : ℕ} (b : Fin s → dual_algebraic_closure_Q)

structure injective_nonzero_galois_stable : Prop where
  inj : Function.Injective b
  ne : ∀ i, b i ≠ 0
  upper_range_set_is_closed : ∀ (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) i, ∃ j, γ (b i) = b j

structure galois_compatible_bounded_structure (u : Fin r → Fin s → dual_algebraic_closure_Q) (η : ℝ) : Prop where
  r_equivariance_under_sl2z : ∀ (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) i j, γ (b i) = b j → ∀ a, γ (u a i) = u a j
  inf : ∀ σ : dual_algebraic_closure_Q →+* ℂ, height_bound_algebraic_independence (fun a => ‖σ a‖) b u η
  fin : ∀ v : AbsoluteValue dual_algebraic_closure_Q ℝ, IsNonarchimedean v → ∀ p : ℕ, p.Prime → v p < 1 → hyperbolic_graph_data v b u p

end

def matrix_split_data : Prop := ∀ d s : ℕ, ∃ D : ℕ, universally_over_number_fields fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → dual_algebraic_closure_Q, injective_nonzero_galois_stable F b →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E dual_algebraic_closure_Q), finrank ℚ E ≤ D ∧ is_rational_over F ≤ is_rational_over E ∧
    (∀ i, is_rational_over E (b i)) ∧ ∀ γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q, ∃ φ : E →+* E, ∀ a, up (φ a) = γ (up a)
def prop_j_implication : Prop := main_hypotheses_bundle_main_approximation_theorem → matrix_split_data

def vanishing_at_points : Prop := ∀ (n : ℕ) (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin n) ℤ),
  ∀ b : Fin n → dual_algebraic_closure_Q, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ braid_vector b q' ≠ 0
def theorem_type_6 : Prop := vanishing_at_points

def represents : Prop := ∀ (k : Type) [Field k] (s : ℕ),
  (∀ (n : ℕ) (g : Fin n → Fin s → k), LinearIndependent k g → ∃ (r : ℕ) (T : Fin r → Fin s), Function.Injective T ∧
    n + r = s ∧ ∀ y : Fin s → k, y ≠ 0 → (∀ i ∉ Set.range T, y i = 0) →
      LinearIndependent k (Fin.cons y g : Fin (n + 1) → Fin s → k)) ∧
  ∀ (r r' : ℕ) (u : Fin r' → Fin s → k) (T : Fin r → Fin s), (LinearIndependent k fun t a => u a (T t)) →
    ∃ σ : Fin r → Fin r', LinearIndependent k fun a => u (σ a)
def linear_independence_extension_property_alias : Prop := represents

def pole_bound_property : Prop := ∀ (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (s r : ℕ) (b : Fin s → dual_algebraic_closure_Q) (u : Fin r → Fin s → dual_algebraic_closure_Q),
  (∀ η, 0 ≤ η → height_bound_algebraic_independence v b u η → sup_det_log_bound v b u r ≤ r * (r + η)) ∧
  (∀ η, 0 ≤ η → (∀ a π, v (conditional_on_K_parameters b (u a) π) ≤ Real.exp η) → sup_det_log_bound v b u 1 ≤ η) ∧
  (IsNonarchimedean v → ∀ p : ℕ, p ≠ 0 → hyperbolic_graph_data v b u p →
    sup_det_log_bound v b u r ≤ sup_det_log_bound v b u 1 ∧ ∀ a π, v (p * conditional_on_K_parameters b (u a) π) ≤ 1)
def pole_bound_property_alias : Prop := pole_bound_property

def unit_equation_property_main_approximation_theorem : Prop := universally_over_number_fields fun F _ _ _ => ∀ (P : minkowski_data F) (s r : ℕ) (b : Fin s → dual_algebraic_closure_Q)
  (u : Fin r → Fin s → dual_algebraic_closure_Q) (η : ℝ) (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (l : FinitePlace F), injective_nonzero_galois_stable F b → galois_compatible_bounded_structure F b u η →
    weighted_homogeneous_support_condition v l → distinct_unit_valuations v b → ∀ a i, v (u a i) ≤ v (up (P.π l / P.p l))
def unit_equation_implication : Prop := main_hypotheses_bundle_main_approximation_theorem → unit_equation_property_main_approximation_theorem

def finite_place_sum_bound_property : Prop := ∀ d s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ universally_over_number_fields fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → dual_algebraic_closure_Q,
  injective_nonzero_galois_stable F b → ∃ S : Finset (FinitePlace F), ∑ l ∈ S, index_shift_fn l ≤ C * (ht b + 1) ∧
    ∀ l ∉ S, ∀ v, weighted_homogeneous_support_condition v l → distinct_unit_valuations v b
def finite_place_valuation_bounds_2 : Prop := main_hypotheses_bundle_main_approximation_theorem → matrix_split_data → finite_place_sum_bound_property

def height_bound_property_main_approximation_theorem_2 : Prop := ∀ d s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ universally_over_number_fields fun F _ _ _ => finrank ℚ F ≤ d →
  ∀ (b : Fin s → dual_algebraic_closure_Q) (r : ℕ) (u : Fin r → Fin s → dual_algebraic_closure_Q) (η : ℝ), 0 ≤ η → injective_nonzero_galois_stable F b → galois_compatible_bounded_structure F b u η →
    ∀ a, ht (u a) ≤ η + C * (ht b + safe_pair_index F + 1)
def height_bound_implication_main_approximation_theorem : Prop := main_hypotheses_bundle_main_approximation_theorem → unit_equation_property_main_approximation_theorem → finite_place_sum_bound_property → height_bound_property_main_approximation_theorem_2

structure main_theorem_hypotheses_bundle_main_approximation_theorem_2 : Prop where
  split : matrix_split_data
  chi_norm_sq_vanishes : vanishing_at_points
  coords : represents
  pole : pole_bound_property
  unit : unit_equation_property_main_approximation_theorem
  bad_locus : finite_place_sum_bound_property
  height : height_bound_property_main_approximation_theorem_2

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
