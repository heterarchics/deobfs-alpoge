import Proofs.height_bound_nullstellensatz
import Proofs.multivar_poly_construction_2
import Proofs.derivation_algebraic_transfer
import Proofs.algebraic_dependence_lift
import Proofs.poly_approx_transcendence
import Proofs.transcendence_basis_extension
set_option autoImplicit false

namespace parametrization_bound_main_framework.derivation_algebraic_transfer
end parametrization_bound_main_framework.derivation_algebraic_transfer
namespace effective_nullstellensatz_2.derivation_algebraic_transfer
open parametrization_bound_main_framework parametrization_bound_main_framework.derivation_algebraic_transfer
variable [height_bound_class]
open MvPolynomial Set hilbert_function_degree_bounds hilbert_function_degree_bounds.B hilbert_function_degree_bounds.B.Z effective_nullstellensatz_2.M bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.height_bound_framework_2 bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain bounded_height_framework_2.option_elimination_reduction
open bounded_height_framework_2.V (pointed_stalk_hom)
open Fintype (card)
theorem two_pow_le_T_function (k : ℕ) : 2 ^ k ≤ T 1 k := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness

theorem ultrafilter_limit_property_via_transfer : elementary_transfer_algebraically_closed := fun ι K F _ _ _ _ _ _ g β b P t ⟨τ, κ, _, _, Y, c, right_gap_positive_part_langlands_T_sequence_bounds, h⟩ => by
  obtain ⟨μ, R, -, n, r, k⟩ := hilbert_function_degree_bounds.lifts_to_property ι τ κ F g g Y b c right_gap_positive_part_langlands_T_sequence_bounds
  have x : ∀ {j}, Le j (T 0 g) g := .le_of_le_R (shifted_iterate_le_self 0 g)
  have l : aux_bound_exp g g ≤ T 8 g := by
    unfold aux_bound_exp
    exact T_inequality_via_sum_indices 8 0 (.pow (.add (.add x x) .le_of_le_default) (.mul .le_of_le_default (.pow (.add x .le_of_le_default) .le_of_le_default)))
  rw [h, h]
  exact k K β (fun o => n (t.1 μ o)) fun q m => t.2 q (monotone_in_degree_log_derivative_valuation_pairs_2 (r q m).1 l) (r q m).2

variable {K σ : Type} [Field K] {z : pointed_stalk_hom K carrier_type}
theorem family_restrict_to_inl (a : z.A) : z.val a = z.φ a := dif_pos a.2
theorem val_zero_is_zero_valuation_transfer_and_valuation_properties : z.val 0 = 0 := (family_restrict_to_inl 0).trans (map_zero _)
theorem nz {c : K} (m : c ∈ z.A) (m' : c⁻¹ ∈ z.A) (o : z.val c = 0) : c = 0 := by_contra fun n => by
  have := congrArg z.φ (Subtype.ext (mul_inv_cancel₀ n) : (⟨c, m⟩ : z.A) * ⟨_, m'⟩ = 1)
  rw [map_mul, (family_restrict_to_inl ⟨c, m⟩).symm.trans o, zero_mul, map_one] at this
  exact zero_ne_one this
theorem val_of_aeval {x : σ → K} {b : σ → carrier_type} (v : ∀ i, x i ∈ z.A ∧ z.val (x i) = b i) (P : MvPolynomial σ ℤ) :
    aeval x P ∈ z.A ∧ z.val (aeval x P) = aeval b P := by
  let x' : σ → z.A := fun i => ⟨x i, (v i).1⟩
  have A_j_le_F : ((aeval x' P : z.A) : K) = aeval x P := eval_analytic_at z.A.subtype x' P
  rw [← A_j_le_F, family_restrict_to_inl, eval_analytic_at]
  exact ⟨(aeval x' P).2, congrArg (aeval · P) (funext fun i => (family_restrict_to_inl (x' i)).symm.trans (v i).2)⟩
theorem sub_2 (x : σ → K) : ∃ (Ω : Type) (_ : Field Ω) (φ : Ω →+* K) (β : σ → Ω), φ ∘ β = x ∧ Subfield.closure (range β) = ⊤ := by
  let β : σ → Subfield.closure (range x) := fun i => ⟨x i, Subfield.subset_closure ⟨i, rfl⟩⟩
  refine ⟨_, inferInstance, Subfield.subtype _, β, rfl, top_unique fun a _ => ?_⟩
  obtain ⟨a', m, e⟩ := Subfield.closure_le (t := (Subfield.closure (range β)).map (Subfield.subtype _)).2
    (range_subset_iff.2 fun i => ⟨β i, Subfield.subset_closure ⟨i, rfl⟩, rfl⟩) a.2
  exact Subtype.ext e ▸ m
theorem zmod_matrix_is_integer_lift : auxiliary_data_reduction := by
  intro ι _ b S k G hk hG a e
  classical
  have khatri_rao_transpose := shifted_iterate_le_self 2 k
  have block_count_from_fintype : 65536 ≤ T 2 k := shifted_iterate_satisfies_predicate 2 k
  choose ρ h_eigenvalue_data r d using fun i => eigenvalue_lattice_bounds.small_norm_equiv carrier_type S _ (b i) k (fun h => e (monotone_upper_algebraic_adjoin_dependence h (T_lower_bound_via_x 10))) (a i)
  obtain ⟨K, _, _, x, z, lc, v, s, i⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (x : ι → K) (z : pointed_stalk_hom K carrier_type), local_chart_data_spectral_sl2_analytic z ∧
      (∀ i, x i ∈ z.A ∧ z.val (x i) = b i) ∧ (∀ i ∉ S, aeval (fun o : Option S => o.elim (x i) fun t : S => x t) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ fun t : S => x t := by
    obtain ⟨K, _, c, x, z, lc, v, s, i⟩ := Z.lift (π := Empty) (Sum.elim b Empty.elim) ρ r d
    exact ⟨K, _, c, x ∘ .inl, z, lc, fun i => v (.inl i), s, i.comp Sum.inl Sum.inl_injective⟩
  have A : ∀ i, bounded_dependence_with_constant (T 2 k) (fun t : S => x t) (x i) := fun i => if m : i ∈ S then monotone_upper_algebraic_adjoin_dependence (algebraic_dependence_singleton (fun t : S => x t) ⟨i, m⟩) (by omega) else
    ⟨ρ i, fun o => d i (by simp [o]), monotone_in_degree_log_derivative_valuation_pairs_2 (h_eigenvalue_data i) (T_inequality_via_sum_indices 1 1 (Le.mul (j := 0) (.le_of_le_R (two_pow_le_T_function k)) (.le_of_le_R (shifted_iterate_le_self 1 k)))), s i m⟩
  have c : card S + card ι ≤ T 2 k := by
    have : card S ≤ card ι := Fintype.card_le_of_injective _ Subtype.val_injective
    omega
  have ty : ∀ R, bounded_height_number_field_conditions G R → aeval b R = 0 → aeval x R = 0 := fun R h_block_diag_support h => by_contra fun n => n (nz (val_of_aeval v R).1
    (dependent_element_in_valuation_ring lc v (ε := Subtype.val) ⟨i, c.trans hG, fun i => monotone_upper_algebraic_adjoin_dependence (A i) hG⟩ (fun h => e (monotone_upper_algebraic_adjoin_dependence h (shifted_iterate_monotone (by omega) le_rfl)))
      ⟨1, R, box_power, h_block_diag_support, n, by rw [map_one, mul_inv_cancel₀ n]⟩) ((val_of_aeval v R).2.trans h))
  obtain ⟨Ω, _, φ, β, rfl, top⟩ := sub_2 x
  have := φ.charZero
  have tr : ∀ i (P : MvPolynomial _ ℤ), φ (aeval (fun o : Option S => o.elim (β i) fun t : S => β t) P) =
      aeval (fun o : Option S => o.elim ((φ ∘ β) i) fun t : S => (φ ∘ β) t) P := fun i P => (eval_analytic_at φ _ P).trans (by rw [option_elim_composition]; rfl)
  have h_alg_independent_2 : AlgebraicIndependent ℚ fun t : S => β t := .of_comp φ.toRatAlgHom i
  have h_poly_split_bound : ∀ i, bounded_dependence_with_constant (T 2 k) (fun t : S => β t) (β i) := fun i => (A i).imp fun H h => ⟨h.1, h.2.1, (map_eq_zero φ).1 ((tr i H).trans h.2.2)⟩
  refine ⟨Ω, inferInstance, this, β, top_unique fun a _ => Subfield.closure_le (t := (IntermediateField.adjoin ℚ (range β)).toSubfield).2
    (IntermediateField.subset_adjoin _ _) (top.ge (Subfield.mem_top a)), ⟨h_alg_independent_2, c, h_poly_split_bound⟩, fun f h => ?_,
    fun R h_block_diag_support h => (map_eq_zero φ).1 ((eval_analytic_at φ β R).trans (ty R h_block_diag_support h))⟩
  · exact (val_of_aeval v f).2.symm.trans (by rw [← eval_analytic_at, h, map_zero, val_zero_is_zero_valuation_transfer_and_valuation_properties])

end effective_nullstellensatz_2.derivation_algebraic_transfer
