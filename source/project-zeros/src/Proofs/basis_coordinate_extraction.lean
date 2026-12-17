module

public import Proofs.coefficient_beta_corrections
public import Proofs.multiset_joint_multiplicity

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset Nat_index_type} {E : Finset ℝ} {j n : ℕ}
  {s : zeta_measure_structure Nat_index_type ρ κ} {τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem basis_element_injective {r r' : ρ} {i i' : κ} {ω ω' : evaluation_continuity_factorization I j}
    (h : step_case_split_with_update s I E j r i ω = step_case_split_with_update s I E j r' i' ω') :
    r = r' ∧ i = i' ∧ ω = ω' := by
  have h0 := congrFun h (.inl false)
  have h1 := congrFun h (.inl true)
  simp only [step_case_split_with_update, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h0 h1
  exact ⟨h1.1, h0.1, evaluation_continuity_factorization.map_bot_injective h0.2⟩

theorem coordinate_extraction (r : ρ) (i : κ) (ω : evaluation_continuity_factorization I j) :
    pairing_map s I E j (step_case_split_with_update s I E j r i ω) = s.v r i := by
  classical
  have key : ∀ r' i' ω', step_case_split_with_update s I E j r i ω = step_case_split_with_update s I E j r' i' ω' ↔
      r = r' ∧ i = i' ∧ ω = ω' :=
    fun _ _ _ => ⟨basis_element_injective, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  simp [pairing_map, key, ite_and]

theorem nonzero_element_is_basis {z : bool_or_finset_sum E → pair_type_definition ρ κ I j} (h : pairing_map s I E j z ≠ 0) :
    ∃ r i ω, z = step_case_split_with_update s I E j r i ω ∧ s.v r i ≠ 0 := by
  obtain ⟨r, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨ω, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨r, i, ω, by_contra fun hz => h (if_neg hz), fun e => h (by simp [e])⟩

theorem coordinate_map_is_integral : Integral (pairing_map s I E j) := by
  intro z
  by_cases h : pairing_map s I E j z = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨r, i, ω, rfl, -⟩ := nonzero_element_is_basis h
  exact ⟨_, coordinate_extraction r i ω⟩

def top_index (r : ρ) (i : κ) : bool_or_finset_sum E → κ ⊕ ρ
  | .inl false => .inl i
  | .inl true => .inr r
  | .inr _ => .inl i

def indicator_map (s : zeta_measure_structure Nat_index_type ρ κ) (E : Finset ℝ) (r : Fin n → ρ) (i : Fin n → κ) (ω : Fin n → evaluation_continuity_factorization I j)
    (v : bool_or_finset_sum E) (k : Fin n) : pair_type_definition ρ κ I j :=
  step_case_split_with_update s I E j (r k) (i k) (ω k) v

structure type_consistent_structure (s : zeta_measure_structure Nat_index_type ρ κ) (τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ) (r : Fin n → ρ) (i : Fin n → κ) :
    Prop where
  type : ∀ v, min_as_double_indicator_sum (fun a => a) (fun k => top_index (r k) (i k) v) = τ v
  ne : ∀ k, s.v (r k) (i k) ≠ 0

variable {r : Fin n → ρ} {i : Fin n → κ}

omit [Fintype ρ] [Fintype κ] in
theorem first_projection_of_basis_vector (ω : Fin n → evaluation_continuity_factorization I j) (v : bool_or_finset_sum E) :
    min_as_double_indicator_sum (fun a => a.1) (indicator_map s E r i ω v) = min_as_double_indicator_sum (fun a => a) fun k => top_index (r k) (i k) v := by
  funext l
  exact multiset_eq_iff_condition fun k => by rcases v with (_ | _) | _ <;> exact Iff.rfl

theorem type_consistent_structure.determinant_as_product_of_coefficients (h : type_consistent_structure s τ r i) (ω : Fin n → evaluation_continuity_factorization I j) :
    coeff_sum_abbreviation s I E j n τ (indicator_map s E r i ω) = ∏ k, (s.v (r k) (i k) : ℚ) :=
  (weighted_count_matches_when_fiber_equals_type _ _ fun v => (first_projection_of_basis_vector ω v).trans (h.type v)).trans
    (prod_congr rfl fun k _ => coordinate_extraction _ _ _)

theorem type_consistent_structure.multi_term_determinant_nonzero (h : type_consistent_structure s τ r i) (ω : Fin n → evaluation_continuity_factorization I j) :
    coeff_sum_abbreviation s I E j n τ (indicator_map s E r i ω) ≠ 0 := by
  rw [h.determinant_as_product_of_coefficients]
  exact prod_ne_zero_iff.2 fun k _ => Int.cast_ne_zero.2 (h.ne k)

theorem nonzero_determinant_implies_well_typed {z : bool_or_finset_sum E → Fin n → pair_type_definition ρ κ I j} (h : coeff_sum_abbreviation s I E j n τ z ≠ 0) :
    ∃ r i ω, type_consistent_structure s τ r i ∧ z = indicator_map s E r i ω := by
  choose r i ω hz boolean_component_weight using fun k =>
    nonzero_element_is_basis (prod_ne_zero_iff.1 (nonzero_weighted_count_implies_nonzero_base h) k (mem_univ k))
  obtain rfl : z = indicator_map s E r i ω := funext fun v => funext fun k => congrFun (hz k) v
  exact ⟨r, i, ω, ⟨fun v => (first_projection_of_basis_vector ω v).symm.trans (nonzero_weighted_count_implies_fiber_match h v), boolean_component_weight⟩, rfl⟩

theorem nonzero_determinant_exists_decomposition (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    ∃ (r : Fin n → ρ) (i : Fin n → κ) (_ : Fin n → evaluation_continuity_factorization I j), type_consistent_structure s τ r i := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  obtain ⟨r, i, ω, ho, -⟩ := nonzero_determinant_implies_well_typed hz
  exact ⟨r, i, ω, ho⟩

theorem determinant_map_is_integral : Integral (coeff_sum_abbreviation s I E j n τ) := by
  intro z
  by_cases h : coeff_sum_abbreviation s I E j n τ z = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨r, i, ω, ho, rfl⟩ := nonzero_determinant_implies_well_typed h
  exact ⟨_, (ho.determinant_as_product_of_coefficients ω).trans (Int.cast_prod _ _).symm⟩

omit [Fintype ρ] [Fintype κ] in
theorem type_consistent_structure.Sub_scaled (h : type_consistent_structure s τ r i) : min_as_double_indicator_sum (fun a => a) i = tau_at_kappa τ := by
  funext l
  exact (multiset_eq_iff_condition fun k => Sum.inl_injective.eq_iff.symm).trans (congrFun (h.type (.inl false)) _)

omit [Fintype ρ] [Fintype κ] in
theorem type_consistent_structure.row (h : type_consistent_structure s τ r i) : min_as_double_indicator_sum (fun a => a) r = tau_at_rho τ := by
  funext l
  exact (multiset_eq_iff_condition fun k => Sum.inr_injective.eq_iff.symm).trans (congrFun (h.type (.inl true)) _)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds
