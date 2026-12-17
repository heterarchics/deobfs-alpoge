import Proofs.sieve_bilinear_axioms
import Proofs.q_power_monotonicity
import Proofs.unit_determinant_dependence
import Proofs.axiom_conjunction_holds
import Proofs.extension_inverse_action

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E
open bounded_height_framework.E.scale_params (canonical_choice)
open bounded_height_framework.G (partition_block is_norm_on_R2)

namespace prime_unit_zmod_and_sigma_equiv

theorem prime_is_unit_mod_prime_pow_prime_unit_zmod_and_sigma_equiv {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have kernel_nonzero : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 kernel_nonzero)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

def equiv_sigma_nonempty_finset_to_function (σ M : Type) (r : ℕ) :
    (σ → M) × ({l : σ × Finset (Fin r) // l.2 ≠ ∅} → M) ≃ (σ × Finset (Fin r) → M) where
  toFun p l := if h : l.2 = ∅ then p.1 l.1 else p.2 ⟨l, h⟩
  invFun f := (fun α => f (α, ∅), fun s => f s.1)
  left_inv _ := Prod.ext (funext fun _ => by simp) (funext fun s => dif_neg s.2)
  right_inv f := funext fun l => by
    dsimp only
    split_ifs with h
    exacts [congrArg f (Prod.ext rfl h.symm), rfl]

end prime_unit_zmod_and_sigma_equiv

theorem implication_h_result : implication_h_prop := by
  intro h_intro_124 hNames h_intro_var_44 h_degree_bound_18 mid_bound A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨h_first_component_2, -, -, -, obtain_component_2, -, -, -, -, -, -, -, -, -, -, -, -, h_component_2, witness_p,
    -, -, -, -, h_trivial_instance, -, w_trivial_opaque, -⟩ := all_axioms_conjunction_holds
  have h_lift_result_7 : ultraproduct_transfer_framework.independent_extension_over_finite_field_axioms_hypotheses_approximation_properties := ultraproduct_transfer_framework.approximation_transfer_3.zmod_equidistribution_main.independent_extension_over_finite_field_extension_inverse_action_properties all_axioms_conjunction_holds
  have nat_literal_bound := h_intro_var_44 K dep τ hN hS
  have sl := h_degree_bound_18 K dep τ hN hS
  have hπ : 0 < K.π := hN.normalized_squared_norm.1
  have reindex_depends := probabilistic_independence_bounds.independent_family_measure.reindex_depends_on
  have card : Fintype.card (is_norm_on_R2 dep) ≤ K.Q ^ 60 :=
    nat_literal_bound.card.2.2.trans (Nat.pow_le_pow_right (by linarith [hN.q_lower_bound]) (by norm_num))
  have seminorm_bound_3 := ((mid_bound K hN).1 _ _ 1 (h_first_component_2 R.Z _ 0 R.indexed_family_indep ⟨fun α : is_norm_on_R2 dep => (.inr α, ∅), fun _ _ h => by simpa using h⟩)
    (fun _ => le_max_left _ _) (card.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))) le_rfl).1
  have h_subtype_embedding := ((mid_bound K hN).1 _ _ 1 (h_first_component_2 _ _ 0 R.transcendence_basis_2 (Function.Embedding.subtype fun l => l.2 ≠ ∅))
    (fun _ => le_max_left _ _) ((Fintype.card_subtype_le _).trans (by
      rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ card)) le_rfl).1
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : is_norm_on_R2 dep × K.C → integer_valued_function := fun β ω => canonical_choice (extend_value_with_phi (recursive_sum_transform K dep τ u)) R.Z (lift_to_extended_index K dep τ β.1, β.2) ω
  have twisted_steps_complement_2 : twisted_all_steps_in_complement L (transformed_process g R.F) (K.π / 4) :=
    h_trivial_instance _ _ _ (obtain_component_2 _ _ _ hoff fun (β : is_norm_on_R2 dep × K.C) v => v (lift_to_extended_index K dep τ β.1, β.2))
  have L₀ : ∀ α ω, L (α, ∅) ω = recursive_sum_transform K dep τ u (fun x => R.Z (x, ∅) ω) (lift_to_extended_index K dep τ α) := fun _ _ => by
    simp [L, canonical_choice, extend_value_with_phi]
  have L₁ : ∀ l ω, l.2 ≠ ∅ → L l ω = R.F l ω := fun _ _ h => if_neg h
  change K.S.almost_every_def 1 _
  refine (h_intro_124 K.S).mono ((h_intro_124 K.S).ne q) le_rfl fun P hP h_pow_bound_3 => ?_
  obtain ⟨S₀, h_regulator_bound⟩ := h_subtype_embedding P hP
  obtain ⟨S, J, hS₁, corrected_q_module_map, multi_convolution_from_vector⟩ := hNames _ _ (R.I \ R.I₀ ∪ R.I') R.I₀ S₀ _ (fun l => R.side.2.1 _ _ l.2)
    (Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, (R.disjoint_spans_preserved.mono_left R.side.1).symm⟩) h_regulator_bound
  rw [Finset.disjoint_union_left] at corrected_q_module_map
  obtain ⟨E₀, h_disjoint_surj_2⟩ := seminorm_bound_3 P hP
  obtain ⟨E, hE, hind⟩ := h_lift_result_7 _ _ (R.I ∪ J) R.I' E₀ _ R.depends_on_z (Finset.disjoint_union_left.2 ⟨R.disjoint_spans_preserved, corrected_q_module_map.2.symm⟩) h_disjoint_surj_2
  have hq : IsUnit ((q : ℕ) : ZMod ((P.1 : ℕ) ^ n)) := prime_unit_zmod_and_sigma_equiv.prime_is_unit_mod_prime_pow_prime_unit_zmod_and_sigma_equiv h_pow_bound_3 n
  choose fs bilinear_form_sub_left using sl.dep_compat u
  let e : probabilistic_independence_bounds.independent_family_measure.dependent_fin_family_type (R.I ∪ J) → (is_norm_on_R2 dep → ZMod ((P.1 : ℕ) ^ n)) ≃ (is_norm_on_R2 dep → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => if α.2 then Equiv.refl _ else
      (Units.mulLeft ((hq.unit ^ m) ^ top K τ (G.partition_block.fst_2 α.1))).trans
        (Equiv.addLeft (fs α.1 fun x => R.Z (.inl x, ∅) (cast_succ_2 (R.I ∪ J) c) : ℤ))
  obtain ⟨hU, hI⟩ := probabilistic_independence_bounds.Indep.shear_map hE.1 hind e
  generalize h_approx_condition : (fun ω => e (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds (R.I ∪ J) ω) fun α => E α ω) = E₁ at hU hI
  have key : ∀ ω, (∀ α, E α ω = (R.Z (.inr α, ∅) ω : ℤ)) → ∀ α, E₁ ω α = (L (α, ∅) ω : ℤ) := by
    rintro ω h ⟨β, _ | _⟩
    · have hY : (fun x => R.Z (.inl x, ∅) (cast_succ_2 (R.I ∪ J) (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds (R.I ∪ J) ω))) =
          (fun α => R.Z (α, ∅) ω) ∘ Sum.inl := funext fun x => probabilistic_independence_bounds.independent_family_measure.depends_on_reindex_eq
            ((R.depends_on_inl x ∅).mono (Finset.coe_subset.2 Finset.subset_union_left)) ω
      rw [L₀, bilinear_form_sub_left, ← h_approx_condition, ← hY]
      simp [e, u, h]
    · rw [L₀, ← h_approx_condition]
      exact h _
  have measurable_wrt_coord : probabilistic_independence_bounds.measurable_wrt (fun ω l => S l ω) (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds (R.I ∪ J)) := fun _ _ e => funext fun l =>
    depends_on_subset ((multi_convolution_from_vector l).mono (Finset.coe_subset.2 Finset.subset_union_right)) _ _ e
  let H : is_norm_on_R2 dep × K.C → product_finite_type → ZMod ((P.1 : ℕ) ^ n) := fun l ω => prime_unit_zmod_and_sigma_equiv.equiv_sigma_nonempty_finset_to_function _ _ _ (E₁ ω, fun l => S l ω) l
  have hH : good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) L H ((1 : ℕ) * K.π + (1 : ℕ) * K.π) := by
    refine ⟨probabilistic_independence_bounds.independent_family_measure.measurable_comp_equiv (probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hU, hS₁.1, hI.mono (fun _ _ e => e) measurable_wrt_coord⟩)
      (prime_unit_zmod_and_sigma_equiv.equiv_sigma_nonempty_finset_to_function _ _ _), le_trans (le_trans (MeasureTheory.measureReal_mono fun ω hω => ?_)
        (MeasureTheory.measureReal_union_le _ _)) (add_le_add hE.2 hS₁.2)⟩
    by_contra hc
    obtain ⟨h₁, h₂⟩ := not_or.1 hc
    obtain ⟨⟨α, c⟩, hl⟩ := hω
    by_cases h : c = ∅
    · subst h
      exact hl (by simpa [H, prime_unit_zmod_and_sigma_equiv.equiv_sigma_nonempty_finset_to_function] using key ω (fun α => not_not.1 fun hα => h₁ ⟨α, hα⟩) α)
    · exact h₂ ⟨⟨(α, c), h⟩, fun hs => hl ((dif_neg h).trans (hs.trans (congrArg _ (L₁ (α, c) ω h).symm)))⟩
  have h_prob_indep_bound := h_component_2 _ _ _ H _ (K.π / 4) hH twisted_steps_complement_2
  have hloc : ∀ β, Loc (transformed_process g R.F β) := fun β => (R.indexed_family_indep.1 (lift_to_extended_index K dep τ β.1, β.2)).loc_rename g
  have w_unipotent := witness_p _ (transformed_process g R.F) H _ h_prob_indep_bound hloc g⁻¹
  have h_rk_apply : transformed_process g⁻¹ (transformed_process g R.F) = R.F := by
    funext β
    change loc_rename (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [h_rk_apply] at w_unipotent
  refine ⟨fun l => loc_rename g⁻¹ (H l), w_trivial_opaque _ _ _ _ _ w_unipotent (by push_cast; linarith), _,
    probabilistic_independence_bounds.prod_mk_2 E₁ (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds (J \ R.I)), ((hI.mono (fun _ _ e => e) fun _ _ e => Prod.ext
      (depends_on_subset ((reindex_depends _).mono (Finset.coe_subset.2 (Finset.sdiff_subset.trans Finset.subset_union_right))) _ _ e)
      (depends_on_subset ((reindex_depends _).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)).shift_assoc
      (probabilistic_independence_bounds.indep_of_disjoint_supports_probabilistic_independence_bounds (reindex_depends _) (reindex_depends _) Finset.sdiff_disjoint)).1, fun h k hV l => ?_⟩
  have h_l_times_q_pow : is_fixed_by_group_element J h := funext fun ω => funext fun x => by
    by_cases hx : x.1 ∈ R.I
    · exact congrFun (congrFun k ω) ⟨x, not_not.1 fun h₀ =>
        Finset.disjoint_left.1 corrected_q_module_map.1 (Finset.mem_sdiff.2 ⟨hx, h₀⟩) x.2⟩
    · exact congrFun (congrArg Prod.snd (congrFun hV ω)) ⟨x, Finset.mem_sdiff.2 ⟨x.2, hx⟩⟩
  rw [show loc_rename g (loc_rename g⁻¹ (H l)) = H l from congrArg (loc_rename · (H l)) (mul_inv_cancel g)]
  exact funext fun ω => congrArg (prime_unit_zmod_and_sigma_equiv.equiv_sigma_nonempty_finset_to_function _ _ _ · l)
    (Prod.ext (congrArg Prod.fst (congrFun hV ω) :) (funext fun s => congrFun (h_l_times_q_pow.renaming_fixes_disjoint (multi_convolution_from_vector s)) ω))

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
