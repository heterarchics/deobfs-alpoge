module
public import Proofs.elimination_height_bounds_2
public import Proofs.transcendence_wronskian_heights

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence
open elimination_height_bounds diophantine_approximation_height_bounds NumberField Height MvPolynomial Module

structure System : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [h_fintype_inst : Fintype σ]
  [decidable_eq_sigma : DecidableEq σ]
  [h_fintype_nu : Fintype ν]
  [decidable_eq_2 : DecidableEq ν]
  [h_fintype_4 : Fintype B]
  [decidable_eq_b : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

attribute [instance] System.h_fintype_inst System.decidable_eq_sigma System.h_fintype_nu System.decidable_eq_2 System.h_fintype_4 System.decidable_eq_b

namespace System
variable (S : System)

def valid_induction_hypothesis {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) : Prop :=
  (∀ i, aeval x (S.ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧ ∀ s i, ∑ l, v s l * aeval x (pderiv l (S.ρ i)) = 0

def tangent_determinant {F : Type} [Field F] (v : S.σ → S.σ ⊕ S.ν → F) :
    {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} → F :=
  fun I => (Matrix.of fun s t => v s (I.1 t)).det

def rhs {F : Type} [Field F] [NumberField F] (ε : ℝ) (C : ℕ → ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, log_height_by_label S.β x (S.β (.inl s)) + ε * ∑ b, log_height_by_label S.β x b +
    C (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def bounded_algebraic_dependence {F : Type} [Field F] (e : ℕ) (x : S.σ ⊕ S.ν → F) : Prop :=
  ∃ H : MvPolynomial S.σ ℤ, H ≠ 0 ∧ MainHypothesis (S.β ∘ Sum.inl) e H ∧ aeval (x ∘ Sum.inl) H = 0

def height_bounded_by (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.valid_induction_hypothesis x v →
    S.bounded_algebraic_dependence e x ∨ logHeight (S.tangent_determinant v) ≤ S.rhs ε C x

def lead_is_section (lead : S.B → S.σ) : Prop := ∀ s, S.β (.inl (lead (S.β (.inl s)))) = S.β (.inl s)

def is_normalized_x {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) : Prop :=
  (∀ s, x (.inl s) ≠ 0) ∧ ∀ s, x (.inl (lead (S.β (.inl s)))) = 1

def growth_composition_bounds (lead : S.B → S.σ) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.valid_induction_hypothesis x v →
    S.is_normalized_x lead x → S.bounded_algebraic_dependence e x ∨ logHeight (S.tangent_determinant v) ≤ S.rhs ε C x

abbrev independent_pair_structure (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}

abbrev Frame : Type := (S.B → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) × (S.σ → Fin 3)

def frame_ratio {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (k : S.Frame) (t : S.independent_pair_structure lead) : F :=
  x (k.2.1 t) / x (k.1 (S.β (.inl t))) + ((k.2.2 t : ℕ) : F)

def regulator_determinant {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (k : S.Frame) : F :=
  (Matrix.of fun s t : S.independent_pair_structure lead =>
    (v s.1 (k.2.1 t) * x (k.1 (S.β (.inl t.1))) - x (k.2.1 t) * v s.1 (k.1 (S.β (.inl t.1)))) /
      x (k.1 (S.β (.inl t.1))) ^ 2 / S.frame_ratio lead x k t).det

structure auxiliary_polynomial_system_height_bound_transcendence (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  transcendental_poly_factorization_leading_coeff : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  x_inl_formula : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.independent_pair_structure lead
  dual : ∀ j s, P.shift_deriv j (X (.inl s)) = if (free j).1 = s then 1 else 0

def auxiliary_polynomial_system_height_bound_transcendence.gen {S : System} {lead : S.B → S.σ} (M : S.auxiliary_polynomial_system_height_bound_transcendence lead) (l : S.σ ⊕ S.ν) : Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩

def analytic_cone_surjectivity (lead : S.B → S.σ) : Prop :=
  ∃ (k : ℕ) (M : Fin k → S.auxiliary_polynomial_system_height_bound_transcendence lead), ∀ G : (j : Fin k) → Finset (M j).P.K, ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ),
    H ≠ 0 ∧ MainHypothesis (S.β ∘ Sum.inl) e H ∧ ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
      (v : S.σ → S.σ ⊕ S.ν → F), S.valid_induction_hypothesis x v → S.is_normalized_x lead x → aeval (x ∘ Sum.inl) H ≠ 0 →
      ∃ (j : Fin k) (z : pointed_stalk_hom (M j).P.K F), (∀ g ∈ G j, g ∈ z.A) ∧ (∀ q : ℚ, (q : (M j).P.K) ∈ z.A) ∧
        ∀ l, ∃ h : (M j).X l ∈ z.A, z.φ ⟨_, h⟩ = x l

end System

open System

def bounded_solvability_iteration : Prop :=
  (∀ S : System, ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ), S.height_bounded_by ε e C) → integral_closure_condition_integral_closure_valuation_correspondence

def uniform_to_system : Prop := ∀ (S : System) (ε : ℝ), 0 < ε →
  (∀ lead, S.lead_is_section lead → ∃ (e : ℕ) (C : ℕ → ℝ), S.growth_composition_bounds lead ε e C) → ∃ (e : ℕ) (C : ℕ → ℝ), S.height_bounded_by ε e C

def vanishing_on_nonbranch : Prop := ∀ (S : System) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
  S.valid_induction_hypothesis x v → ∀ l, (∀ s, S.β (.inl s) ≠ S.β l) → x l = 0

def minimal_prime_specialization : Prop := ∀ (S : System) (lead : S.B → S.σ), S.lead_is_section lead →
  ∃ (k : ℕ) (M : Fin k → S.auxiliary_polynomial_system_height_bound_transcendence lead), ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F), S.valid_induction_hypothesis x v → S.is_normalized_x lead x →
    ∃ (j : Fin k) (φ : Algebra.adjoin ℚ (Set.range (M j).X) →ₐ[ℚ] F), ∀ l, φ ((M j).gen l) = x l

def local_approximation : Prop := ∀ (S : System) (lead : S.B → S.σ), S.lead_is_section lead → ∀ (M : S.auxiliary_polynomial_system_height_bound_transcendence lead) (G : Finset M.P.K),
  ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ), H ≠ 0 ∧ MainHypothesis (S.β ∘ Sum.inl) e H ∧
    ∀ (F : Type) [Field F] [NumberField F] (φ : Algebra.adjoin ℚ (Set.range M.X) →ₐ[ℚ] F),
      aeval (fun s => φ (M.gen (.inl s))) H ≠ 0 → ∃ z : pointed_stalk_hom M.P.K F, (∀ g ∈ G, g ∈ z.A) ∧
        (∀ q : ℚ, (q : M.P.K) ∈ z.A) ∧ ∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = φ (M.gen l)

def implies_approximation_height_bound_system : Prop := minimal_prime_specialization → local_approximation → ∀ (S : System) (lead : S.B → S.σ), S.lead_is_section lead → S.analytic_cone_surjectivity lead

def height_bound_with_frames_height_bound_system : Prop := ∀ (S : System) (lead : S.B → S.σ), S.lead_is_section lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.valid_induction_hypothesis x v →
    S.is_normalized_x lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.regulator_determinant lead x v (a w) ≠ 0 ∧ ∀ t, S.frame_ratio lead x (a w) t ≠ 0) ∧
      (∀ w, S.regulator_determinant lead x v (b w) ≠ 0 ∧ ∀ t, S.frame_ratio lead x (b w) t ≠ 0) ∧
      logHeight (S.tangent_determinant v) ≤ height_sum_diophantine_approximation_framework_2_2 (S.regulator_determinant lead x v) (S.frame_ratio lead x) a b +
        ∑ s, log_height_by_label S.β x (S.β (.inl s)) + c * finrank ℚ F

def frames_satisfy_height_bound : Prop := ∀ (S : System) (lead : S.B → S.σ) (M : S.auxiliary_polynomial_system_height_bound_transcendence lead), ∀ ε > (0 : ℝ),
  ∃ G : Finset M.P.K, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : pointed_stalk_hom M.P.K F), S.valid_induction_hypothesis x v → S.is_normalized_x lead x →
      (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
      ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.regulator_determinant lead x v (a w) ≠ 0 ∧ ∀ t, S.frame_ratio lead x (a w) t ≠ 0) →
        (∀ w, S.regulator_determinant lead x v (b w) ≠ 0 ∧ ∀ t, S.frame_ratio lead x (b w) t ≠ 0) →
        height_sum_diophantine_approximation_framework_2_2 (S.regulator_determinant lead x v) (S.frame_ratio lead x) a b ≤
          ε * logHeight (fun i => z.val (M.P.x i)) + C * (1 + Real.log |(discr F : ℝ)|)

def frames_property_with_linear_growth : Prop := height_upper_bound_property_diophantine_approximation_framework_2 Set.univ (fun C L => C * (1 + L)) → frames_satisfy_height_bound

def log_height_sum_bound_height_bound_system : Prop := ∀ (ι B F : Type) [Fintype ι] [Fintype B] [DecidableEq B] [Field F] [NumberField F]
  (β : ι → B) (x : ι → F) (m : ℕ) (y : Fin (m + 1) → F), y 0 = 1 → (∀ j, y j = 1 ∨ ∃ l, y j = x l) →
    (∀ l, x l ≠ 0 → ∃ l', β l' = β l ∧ x l' = 1) → logHeight y ≤ ∑ b, log_height_by_label β x b

def main_bound_proposal : Prop := (∀ (S : System) (lead : S.B → S.σ), S.lead_is_section lead → S.analytic_cone_surjectivity lead) → height_bound_with_frames_height_bound_system →
  frames_satisfy_height_bound → log_height_sum_bound_height_bound_system → vanishing_on_nonbranch →
    ∀ (S : System) (lead : S.B → S.σ), S.lead_is_section lead → ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ),
      S.growth_composition_bounds lead ε e C

theorem main_theorem_height_bound_system (bound_with_fin_indices : uniform_finiteness_condition) (dual : dual_derivations_exist_diophantine_approximation_framework_2) (contraction : norm_preserving_commuting_map) (gate : all_degree_approximation)
    (lift_relation_to_base_field : linear_independence_from_norm_bound_implies_main_conjecture) (finite_search_yields_rational_solution : bounded_solvability_iteration) (normal : uniform_to_system) (euler : vanishing_on_nonbranch)
    (components : minimal_prime_specialization) (exit : local_approximation) (covering : implies_approximation_height_bound_system) (nonempty_extension_existence_valuation_ideal_multiplicative_properties : height_bound_with_frames_height_bound_system)
    (frames : frames_property_with_linear_growth) (filtration_shift_parameters : log_height_sum_bound_height_bound_system) (bound : main_bound_proposal) : integral_closure_condition_integral_closure_valuation_correspondence :=
  finite_search_yields_rational_solution fun S ε hε => normal S ε hε fun lead hl =>
    bound (covering components exit) nonempty_extension_existence_valuation_ideal_multiplicative_properties (frames (lift_relation_to_base_field dual contraction _ (gate bound_with_fin_indices))) filtration_shift_parameters euler
      S lead hl ε hε

end bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence
