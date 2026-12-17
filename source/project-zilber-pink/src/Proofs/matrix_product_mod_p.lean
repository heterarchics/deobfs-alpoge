module
public import Proofs.galois_index_mod_p_subset
public import Proofs.automorphism_vector_independence
public import Proofs.gauss_sum_measure_construction
public import Proofs.lattice_embedding_injective

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.matrix_modular_equivalence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {Y : ℕ} {ζ : ℝ}
  (T : w.bounded_ideal_data ω Y ζ)

theorem matrix_product_equivalence_mod_p (β : L ≃ₐ[ℚ] L) {H' : ℕ} {G : Subgroup equiv_relabeling_as_monodromy_matrix} {Hn : ℕ} {t₀ lam σ : ℝ}
    (D : matrix_data_structure_field_galois_approximation w Hn t₀ lam σ) (y : Fin D.k → (Bool × (w.D → Fin H')) × G)
    (h_cond : ∀ i, D.parameterized_level_map i = !![1, -T.negated_fin_embedding (w.lipschitz_selection_map β (y i).1); 0, 1]) {P : Nat.Primes} {n : ℕ} (hIn : w.monotone_predicate_le ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {N'' : Finset (ZMod P)}
    (hoff : ∀ b : Bool × (w.D → Fin H'), ((T.fiber_set_bounded_dependence_structure P n (w.lipschitz_selection_map β b) : ℤ) : ZMod P) ∉ N'') :
    D.good_function_structure_probabilistic_independence_bounds P ↔ injective_classification_in_set (field_data.character_evaluation_onepoint (P : ℕ) (T.fiber_set_bounded_dependence_structure P n ∘ w.lipschitz_selection_map β) G) (field_data.complement_set_one_point (P : ℕ) N'') y := by
  classical
  have hSp : P ∈ w.multiplicative_submultiplicative := hIn hP
  have hι : ∀ x, w.reduce_mod_p_field_sieve_construction P x = w.ι P hSp x := fun x => by simp [main_construction_data_additive_combinatorics_sieve.reduce_mod_p_field_sieve_construction, hSp]
  set κ : algebraic_closure_zmod P := (((T.entropy_bound_function P n).val : ℕ) : algebraic_closure_zmod P) with hκ
  have h_nonneg_expression : κ ≠ 0 := by
    obtain ⟨u, hu⟩ := (T.teichmuller_unit_and_lift_identity hIn hP hn).1
    have hcop : Nat.Coprime (T.entropy_bound_function P n).val ((P : ℕ) ^ (n + 1)) := by
      rw [← hu]; exact ZMod.val_coe_unit_coprime u
    have hcp : Nat.Coprime (T.entropy_bound_function P n).val (P : ℕ) :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) hcop
    rw [hκ, Ne, CharP.cast_eq_zero_iff (algebraic_closure_zmod P) (P : ℕ)]
    intro hd
    exact P.2.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcp.symm hd)
  let f : Fin D.k → ZMod (P : ℕ) := fun i => ((T.fiber_set_bounded_dependence_structure P n (w.lipschitz_selection_map β (y i).1) : ℤ) : ZMod (P : ℕ))
  let e : ZMod (P : ℕ) → OnePoint (algebraic_closure_zmod P) := fun c =>
    ((κ * algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P) c : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))
  have he : Function.Injective e := fun a b h =>
    (algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P)).injective (mul_right_injective₀ h_nonneg_expression (OnePoint.coe_injective h))
  have extended_node_to_base : D.negated_fin_embedding P = e ∘ f := by
    funext i
    simp only [matrix_data_structure_field_galois_approximation.negated_fin_embedding, h_cond i, Function.comp_apply, e, f]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, hι, map_one, map_neg, one_ne_zero,
      if_false, div_one, neg_neg, T.iota_of_product_formula hIn hP hn, map_intCast]
    rfl
  let r : ZMod (P : ℕ) → OnePoint (positive_valuation_set (P : ℕ)) := fun c => proportional_entries_from (K := positive_valuation_set (P : ℕ)) (P : ℕ) (c : OnePoint (ZMod (P : ℕ)))
  have hr : Function.Injective r := fun a b h => OnePoint.coe_injective ((proportional_entries_from (K := positive_valuation_set (P : ℕ)) (P : ℕ)).injective h)
  have hd : field_data.character_evaluation_onepoint (P : ℕ) (T.fiber_set_bounded_dependence_structure P n ∘ w.lipschitz_selection_map β) G ∘ y = r ∘ f := rfl
  unfold matrix_data_structure_field_galois_approximation.good_function_structure_probabilistic_independence_bounds injective_classification_in_set
  rw [extended_node_to_base, hd]
  refine and_congr ((he.of_comp_iff f).trans (hr.of_comp_iff f).symm) (forall_congr' fun i => ?_)
  have h0 : ((0 : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = e 0 := by simp [e]
  rw [h0, Function.comp_apply, he.ne_iff]
  show f i ≠ 0 ↔ r (f i) ∈ field_data.complement_set_one_point (P : ℕ) N''
  constructor
  · intro h
    exact ⟨f i, rfl, hoff _, h⟩
  · rintro ⟨c, hc, -, hc0⟩ h
    exact hc0 ((hr hc).symm.trans h)

end additive_combinatorics_sieve.Field.field_galois_approximation.matrix_modular_equivalence
