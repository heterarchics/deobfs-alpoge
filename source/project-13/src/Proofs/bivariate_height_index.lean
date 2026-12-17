import Proofs.monomial_system_indices

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system IsDedekindDomain
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

section Target
variable {F : Type} [Field F] [NumberField F]

def eval_two_var_poly {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (a b : R) : R := eval ![a, b] G

def height_sum_def (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : v.intValuation (eval_two_var_poly G a b) < max (v.intValuation a) (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F

end Target

abbrev move_type (r : ℕ) : Type := Fin 9 ⊕ Fin (r ^ 2 + 1)

namespace move_type
variable {r : ℕ}
abbrev index_zero_index_type_constructors_3 : move_type r := .inl 0
abbrev index_one_index_type_constructors_3 : move_type r := .inl 1
abbrev beta : move_type r := .inl 2
abbrev index_type_constructor : move_type r := .inl 3
abbrev eta_index : move_type r := .inl 7
abbrev theta_index : move_type r := .inl 8
end move_type

def bound_s_l_m (s l m : ℕ) : ℕ := 2 * spectral_decomposition_core m * (l + s)
def bound_s_l_m_alt (s l m : ℕ) : ℕ := spectral_decomposition_core m * (l - (2 * s + 1))
def bound_r_s_l_m (r s l m : ℕ) : ℕ := spectral_decomposition_core m * ((r - 1) * l - (s + 1) * r)
def bound_m_times_base (s l m : ℕ) : ℕ := (m + 1) * bound_s_l_m s l m
def bound_q_m (q m : ℕ) : ℕ := 4 * q * (m + 1)
def bound_q_s_l_m (q s l m : ℕ) : ℕ := bound_q_m q m * bound_s_l_m_alt s l m
def bound_with_kappa (q s l m κ : ℕ) : ℕ := bound_q_s_l_m q s l m + κ + 1
def power_sum_coefficient_sequence (d q s l m κ : ℕ) : ℕ → ℕ
  | 0 => bound_s_l_m_alt s l m
  | j + 1 => (8 * d) ^ (j + 1) * bound_with_kappa q s l m κ
def height_bound_max_expression (q r : ℕ) (τ : move_type r → ℝ) : ℝ :=
  max (τ move_type.index_zero_index_type_constructors_3) (max (τ move_type.index_one_index_type_constructors_3) ((r * τ move_type.beta + τ move_type.index_type_constructor) / q))
def recursive_sequence_definition (d q r s l m κ : ℕ) (τ : move_type r → ℝ) : ℕ → ℝ
  | 0 => d * ((bound_q_s_l_m q s l m + bound_s_l_m s l m) * height_bound_max_expression q r τ - bound_r_s_l_m r s l m * τ move_type.beta)
  | j + 1 => (d * (bound_q_s_l_m q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1),
               (power_sum_coefficient_sequence d q s l m κ (i + 1) : ℝ)) *
      height_bound_max_expression q r τ
def global_bound_constant (d q r s l m κ : ℕ) : ℕ :=
  100 * d * q * r ^ 4 * (bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence d q s l m κ (d + 1))

section certificate_definitions
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def witt_vector_pair_construction (θ : WittVector p K) (e : ℕ) : tree_lift_data p (Fin 2) (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) :=
  ![teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 0,
    WittVector.map (C : K →+* computable_with_exp_bound K (const_fin_fun 3 (m + 1))) θ * teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 0 +
      teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1 ^ e * teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2]

def evaluation_submodule_height_bound_framework_4 (θ : WittVector p K) (e : ℕ) (g : ℝ) : Submodule K (computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :=
  ⨅ I : grid_index_type (const_fin_fun 2 (m + 1)), (support_growth_submodule p K m (g - (e + m + 1) * degree_2 p 1 I)).comap
    ((ev K _ (witt_vector_pair_construction p K m θ e)).toLinearMap ∘ₗ D p K I)

def submodule_intersection_construction_height_bound_framework_4 {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ) :
    Submodule K (computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :=
  weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (2 * (T * (l + s))) ⊓
    ⨅ (v : Fin q) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r),
        evaluation_submodule_height_bound_framework_4 p K m (θ v) e (T * ((e - 1) * l - s * e))

def submodule_span_product {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s δ : ℝ) :
    Submodule K (computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ submodule_intersection_construction_height_bound_framework_4 p K m θ r l T s, ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 δ, x = P * A}

end certificate_definitions

def existence_homogeneous_polynomial (q s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p]
      (θ : Fin q → WittVector p K) (r : ℕ),
    Function.Injective (fun v => (θ v).coeff 0) → r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      map_stab p _ K h ∈ submodule_span_product p K m θ r l (8 * (m + 1) ^ 2 : ℕ) s δ

def uniform_existence_property (q s : ℕ) (coeff_lift_surjective kf : ℕ → ℕ) : Prop := ∀ l, existence_homogeneous_polynomial q s l (coeff_lift_surjective l) (kf l)

end bounded_height_framework.height_bound_framework
