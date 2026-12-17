import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds
import Proofs.extension_inverse_action

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E
open bounded_height_framework.E.ultrafilter_data (canonical_choice)
open bounded_height_framework.G (partition_block almost_commutes_with_matrix)

namespace near_identity_condition_sieve_bilinear_intersection_axioms

theorem prime_is_unit_mod_prime_pow_prime_unit_zmod_and_sigma_equiv {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have kernel_nonzero : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 kernel_nonzero)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

end near_identity_condition_sieve_bilinear_intersection_axioms

theorem implication_h_holds_main_implication_chain_2 : implication_h_sieve_bilinear_intersection_axioms := by
  intro h_intro_81 h_intro_var_31 h_degree_bound_13 mid_bound A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨h_first_component_2, -, -, -, obtain_component, -, -, -, -, -, -, -, -, -, -, -, -, h_component, witness_p,
    -, -, -, -, h_trivial_instance, -, w_trivial_opaque, -⟩ := all_axioms_conjunction_holds
  have h_lift_result_3 : ultraproduct_transfer_framework.independent_extension_over_finite_field_axioms_hypotheses_approximation_properties := ultraproduct_transfer_framework.approximation_transfer_3.zmod_equidistribution_main.independent_extension_over_finite_field_extension_inverse_action_properties all_axioms_conjunction_holds
  have weber_addition_relation_holds := h_intro_var_31 K dep τ hN hS
  have sl := h_degree_bound_13 K dep τ hN hS
  have hπ : 0 < K.π := hN.normalized_squared_norm.1
  let e₀ : almost_commutes_with_matrix dep × K.C ↪ extended_index_type_sieve_bilinear_intersection_axioms K dep × K.C :=
    Function.Embedding.inr.prodMap (Function.Embedding.refl _)
  have h_trans_basis : realizes_L (R.Z ∘ e₀) (K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep ∘ Sum.inr)) 0 :=
    h_first_component_2 R.Z (K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep)) 0 R.indexed_family_indep e₀
  have weighted_monomial_function := ((mid_bound K hN).2 (R.Z ∘ e₀) (weight_function_sieve_bilinear_intersection_axioms K dep ∘ Sum.inr) h_trans_basis weber_addition_relation_holds.card.2.2).1
    (fun α => (weber_addition_relation_holds.size (.inr α)).2) 1 le_rfl
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : almost_commutes_with_matrix dep × K.C → integer_valued_function := fun β ω => canonical_choice (reindex_valuation (polynomial_evaluation_step K dep τ u)) R.Z (lift_to_extended_index K dep τ β.1, β.2) ω
  have twisted_steps_complement_2 : twisted_all_steps_in_complement L (transformed_process g R.F) (K.π / 4) :=
    h_trivial_instance _ _ _ (obtain_component _ _ _ hoff fun (β : almost_commutes_with_matrix dep × K.C) v => v (lift_to_extended_index K dep τ β.1, β.2))
  change K.S.almost_every_def 1 _
  refine (h_intro_81 K.S).mono ((h_intro_81 K.S).ne q) le_rfl fun P hP h_pow_bound_3 => ?_
  obtain ⟨E₀, h_disjoint_surj_2⟩ := weighted_monomial_function P hP
  obtain ⟨E, hE, hind⟩ :=
    h_lift_result_3 _ (R.Z ∘ e₀) R.I R.I' E₀ _ (fun α => R.depends_on_z α.1 α.2) R.disjoint_spans_preserved h_disjoint_surj_2
  have hq : IsUnit (((q : ℕ) : ZMod ((P.1 : ℕ) ^ n))) :=
    near_identity_condition_sieve_bilinear_intersection_axioms.prime_is_unit_mod_prime_pow_prime_unit_zmod_and_sigma_equiv h_pow_bound_3 n
  let U : (ZMod ((P.1 : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : partition_block dep → (index_pair_type_sieve_bilinear_intersection_axioms K dep → ℤ) → ℤ := fun β => (sl.dep_compat u β).choose
  let Y : probabilistic_independence_bounds.independent_family_measure.dependent_fin_family_type R.I → K.C → index_pair_type_sieve_bilinear_intersection_axioms K dep → ℤ :=
    fun c I x => R.Z (.inl x, I) (e_inv_mono R.I c)
  let w : almost_commutes_with_matrix dep × K.C → (ZMod ((P.1 : ℕ) ^ n))ˣ := fun α =>
    if α.1.2 then 1 else U ^ threshold_count K τ (G.partition_block.fst_2 α.1.1)
  let s : probabilistic_independence_bounds.independent_family_measure.dependent_fin_family_type R.I → almost_commutes_with_matrix dep × K.C → ZMod ((P.1 : ℕ) ^ n) := fun c α =>
    if α.1.2 then 0 else ((fs α.1.1 (Y c α.2) : ℤ) : ZMod ((P.1 : ℕ) ^ n))
  let e : probabilistic_independence_bounds.independent_family_measure.dependent_fin_family_type R.I →
      (almost_commutes_with_matrix dep × K.C → ZMod ((P.1 : ℕ) ^ n)) ≃ (almost_commutes_with_matrix dep × K.C → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P.1 : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := probabilistic_independence_bounds.Indep.shear_map hE.1 hind e
  let E₁ : almost_commutes_with_matrix dep × K.C → product_finite_type → ZMod ((P.1 : ℕ) ^ n) := fun α ω =>
    e (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (e₀ α) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨⟨β, b⟩, I⟩ := β
    cases b
    · have hl := (sl.dep_compat u β).choose_spec (fun α => R.Z (α, I) ω)
      have hY : Y (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds R.I ω) I = (fun α => R.Z (α, I) ω) ∘ Sum.inl :=
        funext fun x => probabilistic_independence_bounds.independent_family_measure.depends_on_reindex_eq (R.depends_on_inl x I) ω
      have hw : ((w ((β, false), I) : (ZMod ((P.1 : ℕ) ^ n))ˣ) : ZMod ((P.1 : ℕ) ^ n)) =
          ((u ^ threshold_count K τ (G.partition_block.fst_2 β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [w, U, u, Bool.false_eq_true, ite_false, Units.val_pow_eq_pow_val,
          IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds R.I ω) ((β, false), I) =
          ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, ite_false, hY]
      calc E₁ ((β, false), I) ω = s (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds R.I ω) ((β, false), I) +
            (w ((β, false), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, false), I) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) +
            ((u ^ threshold_count K τ (G.partition_block.fst_2 β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          rw [hs, hw, h ((β, false), I)]
          rfl
        _ = ((L ((β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          change _ = ((polynomial_evaluation_step K dep τ u (fun α => R.Z (α, I) ω) (lift_to_extended_index K dep τ (β, false)) : ℤ) :
            ZMod ((P.1 : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ ((β, true), I) ω = s (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds R.I ω) ((β, true), I) +
            (w ((β, true), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, true), I) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          simp only [s, w, ite_true, Units.val_one, one_mul, zero_add, h ((β, true), I)]
          rfl
        _ = _ := rfl
  have h_approx_condition : good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) L E₁ ((1 : ℕ) * K.π) := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have h_prob_indep_bound : good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) (transformed_process g R.F) E₁ ((1 : ℕ) * K.π + K.π / 4) :=
    h_component _ _ _ E₁ _ (K.π / 4) h_approx_condition twisted_steps_complement_2
  have hloc : ∀ β, Loc (transformed_process g R.F β) := fun β => (R.indexed_family_indep.1 (lift_to_extended_index K dep τ β.1, β.2)).loc_rename g
  have w_unipotent := witness_p _ (transformed_process g R.F) E₁ _ h_prob_indep_bound hloc g⁻¹
  have h_rk_apply : transformed_process g⁻¹ (transformed_process g R.F) = R.F := by
    funext β
    change loc_rename (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [h_rk_apply] at w_unipotent
  refine ⟨fun α => loc_rename g⁻¹ (E₁ α), w_trivial_opaque _ _ _ _ _ w_unipotent (by push_cast; linarith), ?_⟩
  have hfix : (fun ω α => loc_rename g ((fun α => loc_rename g⁻¹ (E₁ α)) α) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change loc_rename (g * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [mul_inv_cancel]
    rfl
  rw [hfix]
  exact hI

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
