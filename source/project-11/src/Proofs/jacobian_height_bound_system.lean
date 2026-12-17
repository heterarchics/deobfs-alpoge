import Proofs.wronskian_height_approximation
import Proofs.elimination_height_bound

noncomputable section
namespace multivariate_polynomial_homogeneous.height_bound_system
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module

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

attribute [instance] System.h_fintype_inst System.decidable_eq_sigma System.h_fintype_nu System.decidable_eq_2 System.h_fintype_4
    System.decidable_eq_b

namespace System
variable (S : System)

def system_jacobian_condition {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) : Prop :=
  (∀ i, aeval x (S.ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧
    ∀ s i, ∑ l, v s l * aeval x (pderiv l (S.ρ i)) = 0

def tangent_determinant {F : Type} [Field F] (v : S.σ → S.σ ⊕ S.ν → F) :
    {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} → F :=
  fun I => (Matrix.of fun s t => v s (I.1 t)).det

def eval_with_offset {F : Type} [Field F] [NumberField F] (ε : ℝ) (C : ℕ → ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, elimination_height_bounds.log_height_by_label S.β x (S.β (.inl s)) + ε * ∑ b, elimination_height_bounds.log_height_by_label S.β x b +
    C (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def bounded_algebraic_dependence {F : Type} [Field F] (e : ℕ) (x : S.σ ⊕ S.ν → F) : Prop :=
  ∃ H : MvPolynomial S.σ ℤ, H ≠ 0 ∧ elimination_height_bounds.size_constraints (S.β ∘ Sum.inl) e H ∧ aeval (x ∘ Sum.inl) H = 0

def height_bounded_by (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.system_jacobian_condition x v → S.bounded_algebraic_dependence e x ∨ logHeight (S.tangent_determinant v) ≤ S.eval_with_offset ε C x

def lead_is_section (lead : S.B → S.σ) : Prop := ∀ s, S.β (.inl (lead (S.β (.inl s)))) = S.β (.inl s)

def normalized_point_condition {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) : Prop :=
  (∀ s, x (.inl s) ≠ 0) ∧ ∀ s, x (.inl (lead (S.β (.inl s)))) = 1

def system_property_with_lead (lead : S.B → S.σ) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.system_jacobian_condition x v → S.normalized_point_condition lead x →
      S.bounded_algebraic_dependence e x ∨ logHeight (S.tangent_determinant v) ≤ S.eval_with_offset ε C x

abbrev independent_pair_structure (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}

abbrev Frame : Type := (S.B → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) × (S.σ → Fin 3)

def frame_element_value {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (k : S.Frame)
    (t : S.independent_pair_structure lead) : F :=
  x (k.2.1 t) / x (k.1 (S.β (.inl t))) + ((k.2.2 t : ℕ) : F)

def system_wronskian_determinant {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) (k : S.Frame) : F :=
  (Matrix.of fun s t : S.independent_pair_structure lead =>
    (v s.1 (k.2.1 t) * x (k.1 (S.β (.inl t.1))) - x (k.2.1 t) * v s.1 (k.1 (S.β (.inl t.1)))) /
      x (k.1 (S.β (.inl t.1))) ^ 2 / S.frame_element_value lead x k t).det

structure auxiliary_data_structure_house_gauss_norm_bounds (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  lead_minor_factorization : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  x_inl_formula : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.independent_pair_structure lead
  dual : ∀ j s, P.shift_deriv j (X (.inl s)) = if (free j).1 = s then 1 else 0

def auxiliary_data_structure_house_gauss_norm_bounds.generator_in_adjoin_system_jacobian_height {S : System} {lead : S.B → S.σ} (M : S.auxiliary_data_structure_house_gauss_norm_bounds lead) (l : S.σ ⊕ S.ν) :
    Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩

def analytic_cone_surjectivity (lead : S.B → S.σ) : Prop :=
  ∃ (k : ℕ) (M : Fin k → S.auxiliary_data_structure_house_gauss_norm_bounds lead), ∀ G : (j : Fin k) → Finset (M j).P.K,
    ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ), H ≠ 0 ∧ elimination_height_bounds.size_constraints (S.β ∘ Sum.inl) e H ∧
      ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
        S.system_jacobian_condition x v → S.normalized_point_condition lead x → aeval (x ∘ Sum.inl) H ≠ 0 →
        ∃ (j : Fin k) (z : bounded_height_framework.V.ring_hom_extension_data (M j).P.K F), (∀ g ∈ G j, g ∈ z.A) ∧
          (∀ q : ℚ, (q : (M j).P.K) ∈ z.A) ∧ ∀ l, ∃ h : (M j).X l ∈ z.A, z.φ ⟨_, h⟩ = x l

end System

open multivariate_polynomial_homogeneous.height_bound_system.System

def uniform_bound_implies_global : Prop :=
  (∀ S : System, ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ), S.height_bounded_by ε e C) → elimination_height_bounds.height_bound_system

def local_to_global_bound_system_height_bounds : Prop := ∀ (S : System) (ε : ℝ), 0 < ε →
  (∀ lead, S.lead_is_section lead → ∃ (e : ℕ) (C : ℕ → ℝ), S.system_property_with_lead lead ε e C) →
    ∃ (e : ℕ) (C : ℕ → ℝ), S.height_bounded_by ε e C

def _root_.bounded_height_framework.V.height_bound_system.vanishing_at_non_lead : Prop := ∀ (S : System) (F : Type) [Field F]
    (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F),
  S.system_jacobian_condition x v → ∀ l, (∀ s, S.β (.inl s) ≠ S.β l) → x l = 0

def minimal_prime_specialization : Prop := ∀ (S : System) (lead : S.B → S.σ), S.lead_is_section lead →
  ∃ (k : ℕ) (M : Fin k → S.auxiliary_data_structure_house_gauss_norm_bounds lead), ∀ (F : Type) [Field F] [NumberField F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.system_jacobian_condition x v → S.normalized_point_condition lead x →
    ∃ (j : Fin k) (φ : Algebra.adjoin ℚ (Set.range (M j).X) →ₐ[ℚ] F),
      ∀ l, φ ((M j).generator_in_adjoin_system_jacobian_height l) = x l

def polynomial_nonvanishing_specialization : Prop := ∀ (S : System) (lead : S.B → S.σ), S.lead_is_section lead →
  ∀ (M : S.auxiliary_data_structure_house_gauss_norm_bounds lead) (G : Finset M.P.K),
    ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ), H ≠ 0 ∧ elimination_height_bounds.size_constraints (S.β ∘ Sum.inl) e H ∧
      ∀ (F : Type) [Field F] [NumberField F] (φ : Algebra.adjoin ℚ (Set.range M.X) →ₐ[ℚ] F),
        aeval (fun s => φ (M.generator_in_adjoin_system_jacobian_height (.inl s))) H ≠ 0 →
          ∃ z : bounded_height_framework.V.ring_hom_extension_data M.P.K F, (∀ g ∈ G, g ∈ z.A) ∧
          (∀ q : ℚ, (q : M.P.K) ∈ z.A) ∧ ∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = φ (M.generator_in_adjoin_system_jacobian_height l)

def finiteness_from_specialization : Prop := minimal_prime_specialization → polynomial_nonvanishing_specialization →
  ∀ (S : System) (lead : S.B → S.σ), S.lead_is_section lead → S.analytic_cone_surjectivity lead

def height_bound_with_frames_system_height_bounds : Prop := ∀ (S : System) (lead : S.B → S.σ), S.lead_is_section lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.system_jacobian_condition x v → S.normalized_point_condition lead x →
    ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.system_wronskian_determinant lead x v (a w) ≠ 0 ∧ ∀ t, S.frame_element_value lead x (a w) t ≠ 0) ∧
      (∀ w, S.system_wronskian_determinant lead x v (b w) ≠ 0 ∧ ∀ t, S.frame_element_value lead x (b w) t ≠ 0) ∧
      logHeight (S.tangent_determinant v) ≤
        bounded_height_framework.V.weighted_log_height (S.system_wronskian_determinant lead x v) (S.frame_element_value lead x) a b +
        ∑ s, elimination_height_bounds.log_height_by_label S.β x (S.β (.inl s)) + c * finrank ℚ F

def height_bound_from_beta : Prop := ∀ (ι B F : Type) [Fintype ι] [Fintype B] [DecidableEq B] [Field F]
    [NumberField F] (β : ι → B) (x : ι → F) (m : ℕ) (y : Fin (m + 1) → F),
  y 0 = 1 → (∀ j, y j = 1 ∨ ∃ l, y j = x l) → (∀ l, x l ≠ 0 → ∃ l', β l' = β l ∧ x l' = 1) →
    logHeight y ≤ ∑ b, elimination_height_bounds.log_height_by_label β x b

end multivariate_polynomial_homogeneous.height_bound_system
