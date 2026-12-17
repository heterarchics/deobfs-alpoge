module
public import Proofs.algebraic_independence_preservation
public import Proofs.valuation_separating_ext

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual IntermediateField KaehlerDifferential
open scoped NNReal

namespace independence_valuation_equivalence

variable {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] {n : ℕ} (w : Valuation Ω ℝ≥0) (U : Fin n → Ω)

def polynomial_combination_property_heights_valuations_kahler (ω : Ω[Ω⁄dual_algebraic_closure_Q]) : Prop :=
  ∃ c : Fin n → Ω, (∀ i, w (c i) ≤ 1) ∧ ω = ∑ i, c i • D dual_algebraic_closure_Q Ω (U i)

variable {w U}

theorem predicate_holds_at_zero_witt_vector_predicate_closure : polynomial_combination_property_heights_valuations_kahler w U 0 := ⟨0, fun i => by simp, by simp⟩

theorem polynomial_combination_property_heights_valuations_kahler.add {ω ω' : Ω[Ω⁄dual_algebraic_closure_Q]} (h : polynomial_combination_property_heights_valuations_kahler w U ω) (h' : polynomial_combination_property_heights_valuations_kahler w U ω') : polynomial_combination_property_heights_valuations_kahler w U (ω + ω') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  exact ⟨c + c', fun i => (w.map_add_le (hc i) (hc' i)), by simp [add_smul, Finset.sum_add_distrib]⟩

theorem polynomial_combination_property_heights_valuations_kahler.smul {ω : Ω[Ω⁄dual_algebraic_closure_Q]} (h : polynomial_combination_property_heights_valuations_kahler w U ω) {c : Ω} (hc : w c ≤ 1) : polynomial_combination_property_heights_valuations_kahler w U (c • ω) := by
  obtain ⟨c', hc', rfl⟩ := h
  refine ⟨fun i => c * c' i, fun i => ?_, ?_⟩
  · rw [map_mul]
    exact mul_le_one' hc (hc' i)
  · simp [Finset.smul_sum, smul_smul]

theorem polynomial_combination_property_heights_valuations_kahler.int_neg_primrec {ω : Ω[Ω⁄dual_algebraic_closure_Q]} (h : polynomial_combination_property_heights_valuations_kahler w U ω) : polynomial_combination_property_heights_valuations_kahler w U (-ω) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨-c, fun i => by simpa using hc i, by simp [neg_smul, Finset.sum_neg_distrib]⟩

theorem predicate_closed_under_finset_sum {ι : Type} (s : Finset ι) {ω : ι → Ω[Ω⁄dual_algebraic_closure_Q]} (h : ∀ i ∈ s, polynomial_combination_property_heights_valuations_kahler w U (ω i)) :
    polynomial_combination_property_heights_valuations_kahler w U (∑ i ∈ s, ω i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using predicate_holds_at_zero_witt_vector_predicate_closure
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem generator_in_derivation_span (i : Fin n) : polynomial_combination_property_heights_valuations_kahler w U (D dual_algebraic_closure_Q Ω (U i)) := by
  refine ⟨Pi.single i 1, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_apply, hj]
  · simp [Pi.single_apply]

variable (w U) in
def derivation_subring : Subring Ω where
  carrier := {f | w f ≤ 1 ∧ polynomial_combination_property_heights_valuations_kahler w U (D dual_algebraic_closure_Q Ω f)}
  zero_mem' := ⟨by simp, by simpa using predicate_holds_at_zero_witt_vector_predicate_closure⟩
  one_mem' := ⟨by simp, by simpa using predicate_holds_at_zero_witt_vector_predicate_closure⟩
  add_mem' := fun ha hb => ⟨w.map_add_le ha.1 hb.1, by rw [map_add]; exact ha.2.add hb.2⟩
  mul_mem' := fun ha hb => ⟨by rw [map_mul]; exact mul_le_one' ha.1 hb.1, by
    rw [Derivation.leibniz]; exact (hb.2.smul ha.1).add (ha.2.smul hb.1)⟩
  neg_mem' := fun ha => ⟨by rw [Valuation.map_neg]; exact ha.1, by rw [map_neg]; exact ha.2.int_neg_primrec⟩

theorem unit_membership_closure {f b : Ω} (hf : w f ≤ 1) (hb : b ∈ derivation_subring w U) (hb1 : w b = 1)
    (hfb : f * b ∈ derivation_subring w U) : f ∈ derivation_subring w U := by
  refine ⟨hf, ?_⟩
  have corollary_Q : b ≠ 0 := by
    rintro rfl
    simp at hb1
  have hD : D dual_algebraic_closure_Q Ω f = b⁻¹ • (D dual_algebraic_closure_Q Ω (f * b) - f • D dual_algebraic_closure_Q Ω b) := by
    rw [Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ corollary_Q, one_smul]
  rw [hD, sub_eq_add_neg]
  exact (hfb.2.add (hb.2.smul hf).int_neg_primrec).smul (by rw [map_inv₀, hb1, inv_one])

theorem alg_hom_maps_into_submodule {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {g : ℕ} (a : F →ₐ[dual_algebraic_closure_Q] Ω) {T : Fin g → F}
    (hT : base_change_fiber_data (edge_point w a) T) (e : Fin g → Fin n) (he : ∀ i, U (e i) = a (T i)) {x : F}
    (hx : w (a x) ≤ 1) : a x ∈ derivation_subring w U := by
  refine ⟨hx, ?_⟩
  obtain ⟨c, hc, hD⟩ := hT.span x hx
  letI : Algebra F Ω := (a : F →+* Ω).toAlgebra
  haveI : IsScalarTower dual_algebraic_closure_Q F Ω := IsScalarTower.of_algebraMap_eq fun r => (a.commutes r).symm
  have is_unit_preserved_under_ring_map := congrArg (KaehlerDifferential.map dual_algebraic_closure_Q dual_algebraic_closure_Q F Ω) hD
  rw [KaehlerDifferential.map_D, map_sum] at is_unit_preserved_under_ring_map
  have hx' : algebraMap F Ω x = a x := rfl
  rw [hx'] at is_unit_preserved_under_ring_map
  rw [is_unit_preserved_under_ring_map]
  refine predicate_closed_under_finset_sum _ fun i _ => ?_
  rw [LinearMap.map_smul, KaehlerDifferential.map_D, ← algebraMap_smul Ω (c i)]
  have hTi : algebraMap F Ω (T i) = U (e i) := (he i).symm
  rw [hTi]
  exact (generator_in_derivation_span (e i)).smul (hc i)

theorem main_result_dual_derivations_frobenius (hA : primitive_element_extension_property_separating_extensions_and_derivations_3) (hB : separating_extension_property) : implication_chain_to_independence_valuation_equivalence := by
  intro facts _ h_intro_24 _ h_intro_40
  intro F E Ω _ _ _ _ _ _ a b s w hw g g' T T' H_product_rule pos_log_bound hT hT'
  constructor
  · intro h_generic
    have fraction_surj := (h_intro_40 F E Ω a b s w hw g H_product_rule ⟨T, hT⟩ h_generic).1
    set U := Fin.append (a ∘ T) (b ∘ T')
    have hsub : Subring.closure (a '' {x | w (a x) ≤ 1} ∪ b '' {x | w (b x) ≤ 1}) ≤ derivation_subring w U := by
      rw [Subring.closure_le]
      rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact alg_hom_maps_into_submodule a hT.frame (Fin.castAdd g') (fun i => by simp [U, Fin.append_left]) hx
      · exact alg_hom_maps_into_submodule b hT'.frame (Fin.natAdd g) (fun i => by simp [U, Fin.append_right]) hy
    refine ⟨hA F E Ω a b g g' T T' H_product_rule hT.frame.basis hT'.frame.basis, fun i => ?_, fun f hf => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa [U, Fin.append_left] using hT.frame.mem i
      · simpa [U, Fin.append_right] using hT'.frame.mem i
    · obtain ⟨α, hα, β, hβ, one_le_exp_beta, hfb⟩ := fraction_surj f (Set.mem_univ f) hf
      exact (unit_membership_closure hf (hsub hβ) one_le_exp_beta (hfb ▸ hsub hα)).2
  · intro hframe
    have hG := facts.dual_independence_from_valuation_theorem Ω s w (g + g') _ pos_log_bound hframe
    exact h_intro_24 F E Ω a b s w hw g T ⟨T, hT⟩ (hB F E Ω a b s w hw g g' T T' hT' hG)

end independence_valuation_equivalence

public theorem main_unconditional_implication_chain : implication_chain_to_independence_valuation_equivalence := independence_valuation_equivalence.main_result_dual_derivations_frobenius independence_valuation_equivalence.primitive_element_extension_property_separating_extensions_and_derivations_2 separating_extension_property_holds

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
