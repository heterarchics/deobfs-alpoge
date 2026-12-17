import Proofs.valuation_subring_extension_3
import Proofs.apply_derivations_along_list
set_option autoImplicit false
set_option maxSynthPendingDepth 3


namespace reduction_valuation_roth
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

structure differential_structure (S : graded_system dual_algebraic_closure_Q) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] where
  w : ℕ → S.ι → Ω
  on : ∀ u, S.is_pull_family (w u)
  app : ∀ u, S.ack_le_add_iter (w (u + 1)) = w u
  hom : ∀ u, Hom (witt_ideal dual_algebraic_closure_Q (w u))
  alg : Algebra.IsAlgebraic (S.subfield_gen (w 0)) Ω
  Z : Finset Ω
  is_algebraic_adjoin_2 : ∀ z ∈ Z, IsAlgebraic (adjoin dual_algebraic_closure_Q (quotient_set_of_family (w 0))) z
  t : ℕ
  good_state_pos : 0 < t
  trdeg : trace_and_rank_formula dual_algebraic_closure_Q (quotient_set_of_family (w 0)) = t
  null : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → multivariate_ideal_membership {u | aeval (w u) P = 0}
  s : ℕ → Fin (t + 1) → Ω
  basis_element_in_first_component : ∀ u a, s u a ∈ Submodule.span dual_algebraic_closure_Q (Set.range (w u))
  integer_scaling_existence : ∀ u i, IsIntegral (Algebra.adjoin dual_algebraic_closure_Q (Set.range (s u))) (w u i)
  D : ℕ → Fin (t + 1) → Derivation dual_algebraic_closure_Q Ω Ω
  dual : ∀ u a b, D u a (s u b) = if a = b then 1 else 0

namespace differential_structure
variable {S : graded_system dual_algebraic_closure_Q} {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (T : differential_structure S Ω)
def Φ (u : ℕ) : IntermediateField dual_algebraic_closure_Q Ω := adjoin dual_algebraic_closure_Q (quotient_set_of_family (T.w u) ∪ T.Z)
def field_tower_derivations (u : ℕ) : IntermediateField dual_algebraic_closure_Q Ω := adjoin dual_algebraic_closure_Q (Set.range (T.w u) ∪ T.Z)
def divisibility_by_s_power (u : ℕ) (g : Ω) (m : ℤ) : Prop := g / T.s u 0 ^ m ∈ T.Φ u
def Int (u : ℕ) (g : Ω) : Prop := IsIntegral (Algebra.adjoin dual_algebraic_closure_Q (Set.range (T.s u))) g
def A (u n : ℕ) : Submodule dual_algebraic_closure_Q Ω := Submodule.span dual_algebraic_closure_Q {x | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ),
  (∀ p ∈ L, T.Int u p.2.1 ∧ T.divisibility_by_s_power u p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ n ∧
    (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (n : ℤ) ∧ x = (L.map fun p => shift_deriv (T.D u) p.1 p.2.1).prod}
def separates_points_by_algebra_maps (u β : ℕ) : Prop := ∃ c, ∀ n (a : (Fin T.t →₀ ℕ) →₀ Ω), (∀ α ∈ a.support, α.degree + c ≤ β * n) →
  (∀ g ∈ T.A u n, (a.sum fun α r => r * shift_deriv (fun i => T.D u i.succ) α.toMultiset.toList g) = 0) → a = 0
structure good_set_condition_tower_derivations (s : Set ℕ) (E : ℕ → IntermediateField dual_algebraic_closure_Q Ω) (m β : ℕ) : Prop where
  cubic_growth_dominance : ¬ multivariate_ideal_membership s
  pos : 0 < m
  le : ∀ u ∈ s, E u ≤ T.Φ u
  tr : ∀ u ∈ s, trace_and_rank_formula (E u) (quotient_set_of_family (T.w u)) = m
  closed : ∀ u ∈ s, ∀ a ∈ T.Φ u, IsAlgebraic (E u) a → a ∈ E u
  rank : ∀ u ∈ s, ∀ n, Module.rank (E u) (Submodule.span (E u) (T.A u n : Set Ω)) ≤ ((β * n + m).choose m : ℕ)
  mono : ∀ b, multivariate_ideal_membership {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}

theorem aeval_scaled_homogeneous_tower_derivations {ι : Type} [Fintype ι] (P : MvPolynomial ι dual_algebraic_closure_Q) (d : ℕ)
    (hP : P.IsHomogeneous d) (y : ι → Ω) (c : Ω) (hc : c ≠ 0) :
    aeval (fun i => y i / c) P * c ^ d = aeval y P := by
  rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, coe_eval₂Hom, coe_eval₂Hom, eval₂_eq', eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have total_coeff_degree : ∑ i, m i = d := by
    have := hP (mem_support_iff.mp hm)
    have h2 : m.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact this
    rw [← h2, Finsupp.degree_eq_sum]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  field_simp

theorem aeval_mem_intermediate_field_tower_derivations {ι : Type} (E : IntermediateField dual_algebraic_closure_Q Ω)
    (P : MvPolynomial ι dual_algebraic_closure_Q) (y : ι → Ω) (hy : ∀ i, y i ∈ E) : aeval y P ∈ E := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact E.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact E.mul_mem hp (hy i)

theorem phi_monotone (u : ℕ) : T.Φ u ≤ T.Φ (u + 1) := by
  unfold Φ
  rw [adjoin_le_iff]
  rintro a (⟨i, j, rfl⟩ | ha)
  · set y := T.w (u + 1) with hy
    have hw : ∀ l, T.w u l = aeval y (S.F l) := fun l => by rw [← T.app u]; rfl
    by_cases hj : T.w u j = 0
    · rw [hj, _root_.div_zero]; exact zero_mem _
    obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 := by
      by_contra h
      push Not at h
      apply hj
      rw [hw j, show y = 0 from funext h, aeval_zero]
      have := (S.map_field_element j).coeff_eq_zero (d := 0) (by have := S.two_le; simp; omega)
      rw [constantCoeff, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at *
      simp [this]
    have hmem : ∀ l, (fun l => y l / y k) l ∈ adjoin dual_algebraic_closure_Q (quotient_set_of_family y ∪ T.Z) :=
      fun l => subset_adjoin _ _ (Or.inl ⟨l, k, rfl⟩)
    rw [hw i, hw j, ← aeval_scaled_homogeneous_tower_derivations (S.F i) S.d (S.map_field_element i) y (y k) hk,
      ← aeval_scaled_homogeneous_tower_derivations (S.F j) S.d (S.map_field_element j) y (y k) hk,
      _root_.mul_div_mul_right _ _ (_root_.pow_ne_zero _ hk)]
    exact div_mem (aeval_mem_intermediate_field_tower_derivations _ _ _ hmem) (aeval_mem_intermediate_field_tower_derivations _ _ _ hmem)
  · exact subset_adjoin _ _ (Or.inr ha)

theorem monotone_tower_derivations (u : ℕ) : T.field_tower_derivations u ≤ T.field_tower_derivations (u + 1) := by
  unfold field_tower_derivations
  rw [adjoin_le_iff]
  rintro a (⟨i, rfl⟩ | ha)
  · have hw : T.w u i = aeval (T.w (u + 1)) (S.F i) := by rw [← T.app u]; rfl
    rw [hw]
    exact aeval_mem_intermediate_field_tower_derivations _ _ _ fun l => subset_adjoin _           _ (Or.inl ⟨l, rfl⟩)
  · exact subset_adjoin _ _ (Or.inr ha)

theorem phi_monotone_le {u u' : ℕ} (h : u ≤ u') : T.Φ u ≤ T.Φ u' :=
  Nat.le_induction le_rfl (fun n _ ih => ih.trans (T.phi_monotone n)) u' h
theorem T_monotone_tower_derivations {u u' : ℕ} (h : u ≤ u') : T.field_tower_derivations u ≤ T.field_tower_derivations u' :=
  Nat.le_induction le_rfl (fun n _ ih => ih.trans (T.monotone_tower_derivations n)) u' h
theorem Phi_le_T (u : ℕ) : T.Φ u ≤ T.field_tower_derivations u := by
  unfold Φ field_tower_derivations
  rw [adjoin_le_iff]
  rintro a (⟨i, j, rfl⟩ | ha)
  · exact div_mem (subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)) (subset_adjoin _ _ (Or.inl ⟨j, rfl⟩))
  · exact subset_adjoin _ _ (Or.inr ha)
theorem s_mem_T (u a) : T.s u a ∈ T.field_tower_derivations u := by
  have h : Submodule.span dual_algebraic_closure_Q (Set.range (T.w u)) ≤ (T.field_tower_derivations u).toSubalgebra.toSubmodule := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
  exact h (T.basis_element_in_first_component u a)
def subtype_s_mem_T (u : ℕ) (a : Fin (T.t + 1)) : T.field_tower_derivations u := ⟨T.s u a, T.s_mem_T u a⟩
def condition_P (u : ℕ) (v : surjective_valuation_structure dual_algebraic_closure_Q (T.field_tower_derivations u)) : Prop := residue_trdeg_condition (T.subtype_s_mem_T u) v ∧ ∃ a : T.field_tower_derivations u, (a : Ω) ∈ T.Φ u ∧ v.to_fin_conversion a ≠ 0
def good_function_structure_probabilistic_independence_bounds (u J e₀ θ : ℕ) (v : surjective_valuation_structure dual_algebraic_closure_Q (T.field_tower_derivations u)) : Prop := T.condition_P u v ∧
  (∀ n (g : T.field_tower_derivations u), (g : Ω) ∈ T.A u n → v.valuation_bound_by_exp g (-(θ * n : ℕ))) ∧
  ∃ (s : Finset (surjective_valuation_structure dual_algebraic_closure_Q (T.field_tower_derivations (u + J)))) (e f : surjective_valuation_structure dual_algebraic_closure_Q (T.field_tower_derivations (u + J)) → ℕ),
    (∀ w ∈ s, ramification_index_def (inclusion (T.T_monotone_tower_derivations (Nat.le_add_right u J))) w v (e w) ∧ 2 ≤ e w ∧ e w ≤ e₀ ∧
      ∃ ψ : approximation_data_structure_inner_product_convergence v →ₐ[dual_algebraic_closure_Q] approximation_data_structure_inner_product_convergence w, (∀ a, ψ (valuation_reduced_set v a) = valuation_reduced_set w (inclusion (T.T_monotone_tower_derivations (Nat.le_add_right u J)) a)) ∧
        rank_in_subset ψ = f w) ∧ (T.field_tower_derivations u).relfinrank (T.field_tower_derivations (u + J)) ≤ e₀ * ∑ w ∈ s, e w * f w
def valuation_bound_property_tower_derivations (c : ℕ) : Prop := ∀ (u n q : ℕ) (a : Finset Ω) (g : Ω) (m : ℤ), (∀ x ∈ a, x ∈ T.A u n) → 0 < n → 0 < q → g ≠ 0 →
  T.divisibility_by_s_power u g m → ¬ ∀ O : ValuationSubring Ω, Over dual_algebraic_closure_Q O →
    O.valuation g * value_group_of_family O (T.s u) ^ (c * n * q) ≤ a.sup O.valuation ^ q
end differential_structure

end
end reduction_valuation_roth
