module
public import Proofs.index_type_convenience

@[expose] public section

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

def height_lower_bound_property_height_bound_framework_4 (d q : ℕ) (δ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 2) (𝓞 F), G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) →
    ∀ B : ℝ, (∀ i, log_house (G.coeff i) ≤ B) → ∀ a b : 𝓞 F, b ≠ 0 → eval_two_var_poly G a b ≠ 0 →
      A * (discr_log_bound_height_bound_monomial_system F + B) ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * diophantine_approximation_height_bounds.ht ((a : F) / b) ≤ height_sum_def q G a b

abbrev move_type (r : ℕ) : Type := Fin 9 ⊕ Fin (r ^ 2 + 1)

namespace move_type
variable {r : ℕ}
abbrev index_zero_index_type_constructors_3 : move_type r := .inl 0
abbrev index_one_index_type_constructors_3 : move_type r := .inl 1
abbrev beta : move_type r := .inl 2
abbrev index_type_constructor : move_type r := .inl 3
abbrev zeta : move_type r := .inl 4
abbrev def_complement_element : move_type r := .inl 5
abbrev lead : move_type r := .inl 6
abbrev eta_index : move_type r := .inl 7
abbrev theta_index : move_type r := .inl 8
abbrev index_var (j : Fin (r ^ 2 + 1)) : move_type r := .inr j
end move_type

section Relations
variable (R : Type) [CommRing R] (r : ℕ)

def witt_vector_coefficient_evaluation (G : MvPolynomial (Fin 2) R) : MvPolynomial (move_type r) R := aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] G

def prod_X_pow_ex : MvPolynomial (move_type r) R := ∏ j, X (move_type.index_var j) ^ ex r j

def witt_product_polynomial : MvPolynomial (move_type r) R := ∏ j, X (move_type.index_var j) ^ (ex r j - 1)

def constraint_vector (K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) : Fin 5 → MvPolynomial (move_type r) R :=
  ![C s₀ ^ r * witt_vector_coefficient_evaluation R r G - X move_type.beta ^ r * X move_type.index_type_constructor,
    C n₀ * witt_vector_coefficient_evaluation R r G - prod_X_pow_ex R r * X move_type.def_complement_element,
    X move_type.zeta * X move_type.beta - C s₀,
    X move_type.lead - X move_type.index_zero_index_type_constructors_3 ^ K' * witt_product_polynomial R r,
    X move_type.eta_index * X move_type.index_zero_index_type_constructors_3 + X move_type.theta_index * X move_type.index_one_index_type_constructors_3 - C M]

end Relations

def valuation_subring_from_prime_ideal_valuation_galois_descent (r : ℕ) : ℕ → move_type r
  | 0 => move_type.lead
  | _ + 1 => move_type.index_zero_index_type_constructors_3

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
def weight_function_diophantine_complexity_bounds (d q r s l m κ : ℕ) (τ : move_type r → ℝ) : ℕ → ℝ
  | 0 => d * ((bound_q_s_l_m q s l m + bound_s_l_m s l m) * height_bound_max_expression q r τ - bound_r_s_l_m r s l m * τ move_type.beta)
  | j + 1 => (d * (bound_q_s_l_m q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), (power_sum_coefficient_sequence d q s l m κ (i + 1) : ℝ)) *
      height_bound_max_expression q r τ
def global_bound_constant (d q r s l m κ : ℕ) : ℕ :=
  100 * d * q * r ^ 4 * (bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence d q s l m κ (d + 1))

section certificate_definitions
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def weighted_object_construction (θ : WittVector p K) (e : ℕ) : triplet_structure p (Fin 2) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1))) :=
  ![teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 0,
    WittVector.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1))) θ * teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 0 +
      teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1 ^ e * teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2]

def evaluation_submodule_height_bound_framework_4 (θ : WittVector p K) (e : ℕ) (g : ℝ) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))) :=
  ⨅ I : spanning_communicator_condition (const_fin_fun 2 (m + 1)), (support_restricted_submodule_graded_ideal_witt_constructions p K m (g - (e + m + 1) * degree_2 p 1 I)).comap
    ((ev K _ (weighted_object_construction p K m θ e)).toLinearMap ∘ₗ D p K I)

def intersection_submodule_height_bound_framework_4 {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))) :=
  weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (2 * (T * (l + s))) ⊓
    ⨅ (v : Fin q) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), evaluation_submodule_height_bound_framework_4 p K m (θ v) e (T * ((e - 1) * l - s * e))

def scaled_span_submodule {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s δ : ℝ) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ intersection_submodule_height_bound_framework_4 p K m θ r l T s, ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 δ, x = P * A}

end certificate_definitions

def main_existence_property_height_bound_framework_4 (q s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (θ : Fin q → WittVector p K) (r : ℕ),
    Function.Injective (fun v => (θ v).coeff 0) → r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      conjugate_tau p _ K h ∈ scaled_span_submodule p K m θ r l (8 * (m + 1) ^ 2 : ℕ) s δ

def uniform_existence_property (q s : ℕ) (auxiliary_complex_matrix_G_result kf : ℕ → ℕ) : Prop := ∀ l, main_existence_property_height_bound_framework_4 q s l (auxiliary_complex_matrix_G_result l) (kf l)

section birational_geometry_bundle_main_implication_chain_2
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

abbrev constant_level_map : move_type r × Fin d → ℕ := fun _ => m + 1

def polynomial_evaluation_map_height_bound_framework_4 (ρ : Fin d → Fin 5 → MvPolynomial (move_type r) (WittVector p K)) :
    triplet_structure p (Fin 5 × Fin d) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (constant_level_map d r m)) :=
  fun x => eval₂ (WittVector.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (constant_level_map d r m))) (fun y => teichm_ller_lift p (constant_level_map d r m) K (y, x.2)) (ρ x.2 x.1)

def null_submodule_with_weights (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (move_type r) (WittVector p K)) (τ : move_type r → ℝ)
    (γ : ℕ → ℝ) (g : ℕ → ℕ) : ℕ → Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K (constant_level_map d r m)) :=
  null (κ := Fin 5 × Fin d) (φ := Unit) p K (m + 1) k (polynomial_evaluation_map_height_bound_framework_4 p K d r m ρ) (fun x => τ x.1) γ
    fun j _ => (∏ i, conjugate_tau p (constant_level_map d r m) K (X (valuation_subring_from_prime_ideal_valuation_galois_descent r j, i))) ^ g j

end birational_geometry_bundle_main_implication_chain_2

structure WittVectorDataStructure (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d q : ℕ) where
  lead : Fin d → WittVector p K
  root : Fin d → Fin q → WittVector p K
  witt_vector_data : Fin d → Fin 3 → WittVector p K
  lead_unit_from_inverse_and_weight : ∀ i, IsUnit (lead i)
  root_coeff_injective : ∀ i, Function.Injective fun v => (root i v).coeff 0
  valuation_algebraMap_eq_one_valuation_dominance_algebraic_indepe : ∀ i c, IsUnit (witt_vector_data i c)

def WittVectorDataStructure.four_point_cayley_matrix {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d q : ℕ} (L : WittVectorDataStructure p K d q) (i : Fin d) :
    MvPolynomial (Fin 2) (WittVector p K) :=
  C (L.lead i) * ∏ v, (X 1 - C (L.root i v) * X 0)

def WittVectorDataStructure.kernel_eval_hom {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d q : ℕ} (L : WittVectorDataStructure p K d q) (r K' : ℕ)
    (i : Fin d) : Fin 5 → MvPolynomial (move_type r) (WittVector p K) :=
  constraint_vector (WittVector p K) r K' (L.four_point_cayley_matrix i) (L.witt_vector_data i 0) (L.witt_vector_data i 1) (L.witt_vector_data i 2)

end bounded_height_framework.height_bound_framework
