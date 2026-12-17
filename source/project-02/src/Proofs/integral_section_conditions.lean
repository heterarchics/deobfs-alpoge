import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2
import Proofs.scheme_height_bounds_conjecture

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

def span_scaled_image {W : Type} [AddCommGroup W] [Module F W] (V : ValuationSubring F) (a : F) (S : Set W) : Submodule V W :=
  .span V ((a • ·) '' S)

structure Loc (V : ValuationSubring F) (N : ℕ) (κ : Fin ρ → Ω) (E G G' : Set (multiplicative_submultiplicative F ρ)) (Λ : Set (F × F))
    (p l : multiplicative_submultiplicative F ρ) (u ξ z m : F) : Prop where
  frobenius_twist_def : ξ ∈ V
  off_diagonal_block : z ^ N * ξ ^ 2 ∈ V
  mm : m ^ N / ξ ∈ V
  one : l.2 = 1
  sec : ∀ g ∈ G, g - g.2 • l ∈ span_scaled_image V (u * ξ) (insert (z • p) E)
  log : ∀ g ∈ G, valuation_subring_ring_hom_quadratic_adjoin_valuation κ g ∈ span_scaled_image V (u * ξ) Λ
  loc_membership : valuation_subring_ring_hom_quadratic_adjoin_valuation κ p ∈ span_scaled_image V m Λ
  sub : ∀ v ∈ G', v ∈ span_scaled_image V u {p} ⊔ span_scaled_image V (u * ξ) E
  gen : u • p ∈ Submodule.span V G' ⊔ span_scaled_image V (u * ξ) E

section good_function_structure_probabilistic_independence_bounds

variable (t : Ω) (E : Ext Ω F ρ r) (n N : ℕ) (b : Valuation Ω ℝ≥0) (d d' : Finset (ExtData Ω F ρ))

def log_derivative_set : Set (F × F) := {ω | ∃ i ∈ d, ω = ratio_pair E.a E.X.D i.φ}

def approximation_conditions_one_point_action_gl_transform (V : ValuationSubring F) : Prop := ∃ (u ξ z m : F) (p : Fin ρ → Ω) (l : multiplicative_submultiplicative F ρ), u ≠ 0 ∧ ξ ≠ 0 ∧
  V.valuation u = value_group_s d V ∧ sign_of_bool d V ^ 3 * level_weight t E V = V.valuation (ξ * u) ^ 3 * E.l.sup V.valuation ∧ p ∈ bounded_degree_set b d ∧
  (∃ c : Ω, ∃ p₀ ∈ e_image_finset d, p = c • p₀) ∧ Loc V N E.κ (up F '' bounded_degree_set b d) (g_image_finset d) (g_image_finset d')
    (log_derivative_set E d) (up F p) l u ξ z m

def flat_auxiliary_condition : Prop := ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∀ i ∈ d, ∀ e : Fin ρ → Ω,
  i.s • up F e ∈ energy_vector (g_image_finset d') V

variable (L) in
structure quotient_etale_pderiv_vanishing : Prop where
  adm : ext_is_good E n d
  fill : flat_auxiliary_condition d d ∧ flat_auxiliary_condition d d'
  submodule_family_from_aux : ∀ V, adjoin_simple_condition b V → approximation_conditions_one_point_action_gl_transform t E N b d d' V
  monic_degree_bound : ∃ c : L, ∀ v ∈ bounded_degree_set b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

variable (L) in
def good_function_structure_probabilistic_independence_bounds (y : ℝ) : Prop :=
  quotient_etale_pderiv_vanishing L t E n N b d d' ∧ ∃ z μ 𝒱, ext_is_approximable E b d z y ∧ bounded_depth_valuation_condition t E n b d μ 𝒱 (N ^ 2 * z)

def index_membership_condition_integral_section_main (i : ExtData Ω F ρ) : Prop := ∀ V : ValuationSubring F, adjoin_simple_condition b V → i.g ∈ energy_vector (g_image_finset d) V

end good_function_structure_probabilistic_independence_bounds

section Model

variable {S : galois_frame_structure L} (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : reduction_problem_data Ω F S) (P : Finset S.dependent_pair_type)

def threshold_power (ω : Ω) (ξ : Fin r → F →ₗ[Ω] Ω) : ℝ := (2 * genus_2 Ω F - 2) * drop (norm_closure b (eta_set_definition X b M P ω))
  (norm_closure b (eta_set_definition X b M P ω) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) +
    3 * ∑ β ∈ P, neg_log (b ω) ^ 2 / M.edge_length β

structure power_condition (ω : Ω) (N : ℕ) (k : S.dependent_pair_type → ℕ) : Prop where
  H_dominates_image : ∀ β, k (S.H_dominates_image β) = k β
  one : ∀ β, 1 ≤ k β ∧ k β ≤ N
  pow : ∀ β ∈ P, ω ≠ 0 ∧ b ω ^ N = M.v (S.H_dominates_image β).1 (M.par β) ^ k β

structure scale_constraints (ω : Ω) (io : S.dependent_pair_type → Fin ρ) (la : Fin ρ → Ω) : Prop where
  node : ∀ β ∈ P, la (io β) • (M.par β * M.par (S.H_dominates_image β)) = algebraMap Ω F ω
  one : ∀ j, (∀ β ∈ P, io β ≠ j) → la j = 1
  size : ∀ j, 1 ≤ b (la j)

def solution_point_data (β : S.dependent_pair_type) (V : ValuationSubring F) : Prop := (∀ a ∈ M.computable_with_exp_bound β, a ∈ V) ∧ par_or_unit M P (S.H_dominates_image β) / par_or_unit M P β ∈ V

def prime_subgroup (io : S.dependent_pair_type → Fin ρ) (la : Fin ρ → Ω) (β : S.dependent_pair_type) : Fin ρ → Ω :=
  if β ∈ P ∨ S.H_dominates_image β ∈ P then Pi.single (io β) (la (io β)) else 0

variable (F) in
def submodule_of_sub (la : Fin ρ → Ω) : Set (multiplicative_submultiplicative F ρ) := .range fun j => up F (Pi.single j (la j))

structure main_construction_structure_integral_section_main (τ : Ω) (lam : S.dependent_pair_type → Fin ρ → F) (G : S.dependent_pair_type → F) (k : S.dependent_pair_type → ℕ) (io : S.dependent_pair_type → Fin ρ) (la : Fin ρ → Ω)
    (d d' : Finset (ExtData Ω F ρ)) : Prop where
  analytic_factorization_through_s : (∀ i ∈ d, i.c = 1) ∧ (e_image_finset d : Set (Fin ρ → Ω)) = insert 0 (.range fun j => Pi.single j (la j))
  sum_map_inl_x : ∃ d₀, valuation_span_compatibility X M P τ lam G d₀ ∧ (∀ V, value_group_s d V = value_group_s d₀ V) ∧ ∀ i ∈ d₀, ∃ i' ∈ d, i'.φ = i.φ
  top : ∀ β V, solution_point_data M P β V → sign_of_bool d V = V.valuation (G β * par_or_unit M P β ^ k β / M.gen X β)
  sec : ∀ β V, solution_point_data M P β V → ∀ g ∈ g_image_finset d, g - g.2 • (lam β, 1) ∈
    span_scaled_image V (G β * par_or_unit M P β ^ k β) (insert ((par_or_unit M P β ^ 2)⁻¹ • up F (prime_subgroup P io (1 : Fin ρ → Ω) β)) (submodule_of_sub F la))
  fill : ∀ β V, solution_point_data M P β V → span_scaled_image V (G β * par_or_unit M P β ^ k β) (submodule_of_sub F la) ≤ energy_vector (g_image_finset d) V ⊓ energy_vector (g_image_finset d') V
  sub : ∀ β V, solution_point_data M P β V →
    energy_vector (g_image_finset d') V = span_scaled_image V (G β) {up F (prime_subgroup P io la β)} ⊔ span_scaled_image V (G β * par_or_unit M P β ^ k β) (submodule_of_sub F la)

end Model

section fibered_determinant_existence

variable {K : Type} [Field K] [Algebra Ω K]

def modular_form_existence_property (D : lattice_integral_closure K) : Prop := ∃ S : Finset K, ∀ V, integral_element_structure.weight_function_sieve_bilinear_intersection_axioms D V = S.sup V.valuation

structure localization_hypothesis {t : Ω} (A A' : Derivation ℤ K K) (κ : Fin r → Ω) (ν : ring_hom_data L t → (Fin r → Ω) → ℝ≥0)
    (P : Finset (Fin r → Ω)) (G G' : Finset (multiplicative_submultiplicative K r)) (Ψ : Finset K) (N : ℕ) (D full_reduction_construction admissible_degree_instances : lattice_integral_closure K) : Prop where
  combined_axioms : admissible_norm ν (⊤ : Submodule Ω (Fin r → Ω))
  monic_degree_bound : finite_approximation_set_exists ν κ
  pos : 0 < N
  loc : ∀ b V, adjoin_simple_condition b.1 V → ∃ u θ x z m p l, good_element_structure_derivation_valuation_approximation D V u ∧ good_element_structure_derivation_valuation_approximation full_reduction_construction V θ ∧ good_element_structure_derivation_valuation_approximation (-admissible_degree_instances) V x ∧ ν b p ≤ 1 ∧
    (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ (G.sup fun g => V.valuation g.2) = V.valuation (u * θ * x ^ N) ∧
      Loc V N κ (up K '' {v | ν b v ≤ 1}) G G' (ratio_pair A A' '' Ψ) (up K p) l u (x ^ N) z m
  flat : generic_valuation_property fun b : ring_hom_data L t => ∀ V, adjoin_simple_condition b.1 V → good_element_structure_derivation_valuation_approximation admissible_degree_instances V 1

variable (L Ω) in
def Sub (G G' : Finset (multiplicative_submultiplicative K r)) (D D' : lattice_integral_closure K) : Prop := ∀ V, Over L Ω V → ∀ u u', good_element_structure_derivation_valuation_approximation D V u → good_element_structure_derivation_valuation_approximation D' V u' →
  ∀ w : multiplicative_submultiplicative K r, u' • w ∈ energy_vector G' V ↔ w.2 = 0 ∧ u • w ∈ energy_vector G V

end fibered_determinant_existence

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup
