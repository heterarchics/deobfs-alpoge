module

public import Proofs.coefficient_beta_corrections
public import Proofs.multiset_perm_invariance

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset Nat_index_type} {E : Finset ℝ} {j n : ℕ}
  {s : zeta_function_structure Nat_index_type ρ κ} {τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem single_term_injective {r r' : ρ} {i i' : κ} {ω ω' : hypothesis_bundle_cocycle_weight_difference I j}
    (h : encode_triple s I E j r i ω = encode_triple s I E j r' i' ω') : r = r' ∧ i = i' ∧ ω = ω' := by
  have ho := congrFun h (.inl false)
  have ht := congrFun h (.inl true)
  simp only [encode_triple, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at ho ht
  exact ⟨ht.1, ho.1, hypothesis_bundle_cocycle_weight_difference.eval_bot_injective ho.2⟩

theorem single_term_evaluation (r : ρ) (i : κ) (ω : hypothesis_bundle_cocycle_weight_difference I j) : pairing_map s I E j (encode_triple s I E j r i ω) = s.v r i := by
  rw [pairing_map, sum_eq_single r, sum_eq_single i, sum_eq_single ω, ite_eq_left rfl]
  · exact fun ω' _ h => ite_eq_right fun e => h (single_term_injective e).2.2.symm
  · simp
  · exact fun i' _ h => sum_eq_zero fun _ _ => ite_eq_right fun e => h (single_term_injective e).2.1.symm
  · simp
  · exact fun r' _ h => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
      ite_eq_right fun e => h (single_term_injective e).1.symm
  · simp

theorem nonzero_single_term_decomposition {z : bool_or_finset_sum E → pair_type_definition ρ κ I j} (h : pairing_map s I E j z ≠ 0) :
    ∃ r i ω, z = encode_triple s I E j r i ω ∧ s.v r i ≠ 0 := by
  obtain ⟨r, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨ω, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
  exact ⟨r, i, ω, by simpa using h3⟩

theorem single_term_is_integral : Integral (pairing_map s I E j) := fun z => by
  rcases eq_or_ne (pairing_map s I E j z) 0 with h | h
  · exact ⟨0, by simpa using h⟩
  · obtain ⟨r, i, ω, rfl, -⟩ := nonzero_single_term_decomposition h
    exact ⟨s.v r i, single_term_evaluation r i ω⟩

def top_index (r : ρ) (i : κ) : bool_or_finset_sum E → κ ⊕ ρ
  | .inl false => .inl i
  | .inl true => .inr r
  | .inr _ => .inl i

omit [Fintype ρ] [Fintype κ] in
theorem single_term_first_component_is_type_selector (r : ρ) (i : κ) (ω : hypothesis_bundle_cocycle_weight_difference I j) (v : bool_or_finset_sum E) :
    (encode_triple s I E j r i ω v).1 = top_index r i v := by
  rcases v with (_ | _) | _ <;> rfl

def indicator_map (s : zeta_function_structure Nat_index_type ρ κ) (E : Finset ℝ) (r : Fin n → ρ) (i : Fin n → κ) (ω : Fin n → hypothesis_bundle_cocycle_weight_difference I j) (v : bool_or_finset_sum E)
    (k : Fin n) : pair_type_definition ρ κ I j :=
  encode_triple s I E j (r k) (i k) (ω k) v

structure well_typed_multi_term_structure (s : zeta_function_structure Nat_index_type ρ κ) (τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ) (r : Fin n → ρ) (i : Fin n → κ) : Prop where
  type : ∀ v, haar_measure_def (fun a => a) (fun k => top_index (r k) (i k) v) = τ v
  ne : ∀ k, s.v (r k) (i k) ≠ 0

variable {r : Fin n → ρ} {i : Fin n → κ}

omit [Fintype ρ] [Fintype κ] in
theorem multi_term_first_component_type_consistency (ω : Fin n → hypothesis_bundle_cocycle_weight_difference I j) (v : bool_or_finset_sum E) :
    haar_measure_def (fun a => a.1) (indicator_map s E r i ω v) = haar_measure_def (fun a => a) fun k => top_index (r k) (i k) v :=
  funext fun _ => multiset_eq_under_morphism fun k => by rw [indicator_map, single_term_first_component_is_type_selector]

theorem well_typed_multi_term_structure.multi_term_determinant_formula (h : well_typed_multi_term_structure s τ r i) (ω : Fin n → hypothesis_bundle_cocycle_weight_difference I j) :
    coeff_sum_abbreviation s I E j n τ (indicator_map s E r i ω) = ∏ k, (s.v (r k) (i k) : ℚ) := by
  rw [coeff_sum_abbreviation, weighted_count_matches_when_type_matches _ _ fun v => (multi_term_first_component_type_consistency ω v).trans (h.type v)]
  exact prod_congr rfl fun k _ => single_term_evaluation (r k) (i k) (ω k)

theorem well_typed_multi_term_structure.multi_term_determinant_nonzero (h : well_typed_multi_term_structure s τ r i) (ω : Fin n → hypothesis_bundle_cocycle_weight_difference I j) :
    coeff_sum_abbreviation s I E j n τ (indicator_map s E r i ω) ≠ 0 := by
  rw [h.multi_term_determinant_formula]
  exact prod_ne_zero_iff.2 fun k _ => Int.cast_ne_zero.2 (h.ne k)

theorem nonzero_determinant_implies_well_typed {z : bool_or_finset_sum E → Fin n → pair_type_definition ρ κ I j} (h : coeff_sum_abbreviation s I E j n τ z ≠ 0) :
    ∃ r i ω, well_typed_multi_term_structure s τ r i ∧ z = indicator_map s E r i ω := by
  choose r i ω hz frame_derivative_formula using fun k =>
    nonzero_single_term_decomposition (prod_ne_zero_iff.1 (weighted_count_nonzero_implies_standard_nonzero h) k (mem_univ k))
  obtain rfl : z = indicator_map s E r i ω := funext fun v => funext fun k => congrFun (hz k) v
  exact ⟨r, i, ω, ⟨fun v => (multi_term_first_component_type_consistency ω v).symm.trans (weighted_count_nonzero_implies_type_match h v), frame_derivative_formula⟩, rfl⟩

theorem nonzero_determinant_exists_decomposition (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    ∃ (r : Fin n → ρ) (i : Fin n → κ) (_ : Fin n → hypothesis_bundle_cocycle_weight_difference I j), well_typed_multi_term_structure s τ r i := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  obtain ⟨r, i, ω, ho, -⟩ := nonzero_determinant_implies_well_typed hz
  exact ⟨r, i, ω, ho⟩

theorem determinant_polynomial_is_integral : Integral (coeff_sum_abbreviation s I E j n τ) := fun z => by
  rcases eq_or_ne (coeff_sum_abbreviation s I E j n τ z) 0 with h | h
  · exact ⟨0, by simpa using h⟩
  · obtain ⟨r, i, ω, ho, rfl⟩ := nonzero_determinant_implies_well_typed h
    exact ⟨∏ k, s.v (r k) (i k), by rw [ho.multi_term_determinant_formula, Int.cast_prod]⟩

omit [Fintype ρ] [Fintype κ] in
theorem well_typed_multi_term_structure.mod_index (h : well_typed_multi_term_structure s τ r i) : haar_measure_def (fun a => a) i = tau_at_kappa τ := by
  funext c
  rw [tau_at_kappa, ← h.type]
  exact multiset_eq_under_morphism fun _ => Sum.inl_injective.eq_iff.symm

omit [Fintype ρ] [Fintype κ] in
theorem well_typed_multi_term_structure.row (h : well_typed_multi_term_structure s τ r i) : haar_measure_def (fun a => a) r = tau_at_rho τ := by
  funext c
  rw [tau_at_rho, ← h.type]
  exact multiset_eq_under_morphism fun _ => Sum.inr_injective.eq_iff.symm

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds
