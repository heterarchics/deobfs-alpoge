import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_data
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block almost_commutes_with_matrix)

theorem prime_is_unit_mod_prime_pow_prime_unit_zmod_and_sigma_equiv {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have kernel_nonzero : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 kernel_nonzero)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

theorem implication_h_holds_main_implication_chain_2 : implication_h_sieve_bilinear_intersection_axioms := by
  intro trivial_opaque_structure_instance h_intro_var_31 h_degree_bound_13 bounded_submodule_family A d n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨h_first_component_2, -, -, -, obtain_component, -, -, -, -, -, -, -, -, -, -, -, -, h_component, witness_p, -, -, -, -,
    h_trivial_instance, -, w_trivial_opaque, -⟩ := trivial_opaque_structure_instance.var
  obtain ⟨-, -, -, -, -, -, h_lift_result_3, -⟩ := trivial_opaque_structure_instance.lift_to_QD
  have weber_addition_relation_holds := h_intro_var_31 K dep τ hN hS
  have sl := h_degree_bound_13 K dep τ hN hS
  have hπ : 0 < K.π := hN.normalized_squared_norm.1
  have h_trans_basis : realizes_L (R.Z ∘ Sum.inr) (weight_function_sieve_bilinear_intersection_axioms K dep ∘ Sum.inr) 0 :=
    h_first_component_2 R.Z (weight_function_sieve_bilinear_intersection_axioms K dep) 0 R.indexed_family_indep Function.Embedding.inr
  obtain ⟨B, hB, cubic_diophantine_bound_for_helper_fn⟩ := (bounded_submodule_family K hN (R.Z ∘ Sum.inr) (R.Z ∘ Sum.inr) (weight_function_sieve_bilinear_intersection_axioms K dep ∘ Sum.inr) 1 h_trans_basis
    (fun α => (weber_addition_relation_holds.size (.inr α)).2) weber_addition_relation_holds.card.2.2).1
  have twisted_steps_complement_2 : twisted_all_steps_in_complement (fun β ω => canonical_choice (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (lift_to_extended_index K dep τ β) ω) (transformed_process g R.F)
      (K.π / 4) :=
    h_trivial_instance _ _ _ (obtain_component _ _ _ hoff fun β v => v (lift_to_extended_index K dep τ β))
  refine ⟨insert q B, ?_, fun P hP theta_in_nonunits => ?_⟩
  · have h1 : ((insert q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le q B
    linarith
  have h_pow_bound_3 : P ≠ q := fun e => theta_in_nonunits (e ▸ Finset.mem_insert_self q B)
  have h_not_in_b : P ∉ B := fun h => theta_in_nonunits (Finset.mem_insert_of_mem h)
  obtain ⟨E₀, h_disjoint_surj_2⟩ := cubic_diophantine_bound_for_helper_fn P hP h_not_in_b
  obtain ⟨E, hE, hind⟩ := h_lift_result_3 _ (R.Z ∘ Sum.inr) R.I R.I' E₀ K.π (fun α => R.depends_on_z α) R.disjoint_spans_preserved h_disjoint_surj_2
  have hq : IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ n))) := prime_is_unit_mod_prime_pow_prime_unit_zmod_and_sigma_equiv h_pow_bound_3 n
  let U : (ZMod ((P : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : partition_block dep → (index_pair_type_sieve_bilinear_intersection_axioms K dep → ℤ) → ℤ := fun β => (sl.dep_compat (((q : ℕ) : ℤ) ^ m) β).choose
  let Y : probabilistic_independence_bounds.independent_family_measure.dependent_fin_family_type R.I → index_pair_type_sieve_bilinear_intersection_axioms K dep → ℤ := fun c x => R.Z (.inl x) (e_inv_mono R.I c)
  let w : almost_commutes_with_matrix dep → (ZMod ((P : ℕ) ^ n))ˣ := fun α => if α.2 then 1 else U ^ threshold_count K τ (G.partition_block.fst_2 α.1)
  let s : probabilistic_independence_bounds.independent_family_measure.dependent_fin_family_type R.I → almost_commutes_with_matrix dep → ZMod ((P : ℕ) ^ n) := fun c α =>
    if α.2 then 0 else ((fs α.1 (Y c) : ℤ) : ZMod ((P : ℕ) ^ n))
  let e : probabilistic_independence_bounds.independent_family_measure.dependent_fin_family_type R.I → (almost_commutes_with_matrix dep → ZMod ((P : ℕ) ^ n)) ≃ (almost_commutes_with_matrix dep → ZMod ((P : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := probabilistic_independence_bounds.Indep.shear_map hE.1 hind e
  let E₁ : almost_commutes_with_matrix dep → product_finite_type → ZMod ((P : ℕ) ^ n) := fun α ω => e (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (Sum.inr α) ω : ℤ) : ZMod ((P : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((canonical_choice (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (lift_to_extended_index K dep τ β) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨β, b⟩ := β
    cases b
    · have hl := (sl.dep_compat (((q : ℕ) : ℤ) ^ m) β).choose_spec (fun α => R.Z α ω)
      have hY : Y (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds R.I ω) = (fun α => R.Z α ω) ∘ Sum.inl :=
        funext fun x => probabilistic_independence_bounds.independent_family_measure.depends_on_reindex_eq (R.depends_on_inl x) ω
      have hw : ((w (β, false) : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) =
          (((((q : ℕ) : ℤ) ^ m) ^ threshold_count K τ (G.partition_block.fst_2 β) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
        simp only [w, U, Bool.false_eq_true, if_false, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds R.I ω) (β, false) =
          ((fs β ((fun α => R.Z α ω) ∘ Sum.inl) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, if_false, hY]
      calc E₁ (β, false) ω = s (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds R.I ω) (β, false) +
            (w (β, false) : ZMod ((P : ℕ) ^ n)) * E (β, false) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z α ω) ∘ Sum.inl) : ℤ) : ZMod ((P : ℕ) ^ n)) +
            (((((q : ℕ) : ℤ) ^ m) ^ threshold_count K τ (G.partition_block.fst_2 β) : ℤ) : ZMod ((P : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
          rw [hs, hw, h (β, false)]
        _ = ((canonical_choice (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (lift_to_extended_index K dep τ (β, false)) ω : ℤ) :
              ZMod ((P : ℕ) ^ n)) := by
          show _ = ((polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m) (fun α => R.Z α ω) (lift_to_extended_index K dep τ (β, false)) : ℤ) :
            ZMod ((P : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ (β, true) ω = s (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds R.I ω) (β, true) +
            (w (β, true) : ZMod ((P : ℕ) ^ n)) * E (β, true) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
          simp only [s, w, if_true, Units.val_one, one_mul, zero_add, h (β, true)]
        _ = _ := rfl
  have h_approx_condition : good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) (fun β ω => canonical_choice (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (lift_to_extended_index K dep τ β) ω)
      E₁ K.π := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_setOf_eq] at hω ⊢
    by_contra hc
    push_neg at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have h_prob_indep_bound : good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) (transformed_process g R.F) E₁ (K.π + K.π / 4) := h_component _ _ _ E₁ K.π (K.π / 4) h_approx_condition twisted_steps_complement_2
  have hloc : ∀ β, Loc (transformed_process g R.F β) := fun β => (R.indexed_family_indep.1 (lift_to_extended_index K dep τ β)).loc_rename g
  have w_unipotent := witness_p _ (transformed_process g R.F) E₁ _ h_prob_indep_bound hloc g⁻¹
  have h_rk_apply : transformed_process g⁻¹ (transformed_process g R.F) = R.F := by
    funext β
    show loc_rename (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [h_rk_apply] at w_unipotent
  refine ⟨fun α => loc_rename g⁻¹ (E₁ α), w_trivial_opaque _ _ _ _ _ w_unipotent (by linarith), ?_⟩
  have hfix : (fun ω α => loc_rename g⁻¹⁻¹ (loc_rename g⁻¹ (E₁ α)) ω) = fun ω α => E₁ α ω := by
    funext ω α
    show loc_rename (g⁻¹⁻¹ * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [inv_mul_cancel]
    rfl
  rw [hfix]
  exact hI

end bounded_height_framework.E.ultrafilter_data
