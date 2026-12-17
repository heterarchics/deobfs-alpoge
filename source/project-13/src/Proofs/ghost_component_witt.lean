import Proofs.witt_vector_fundamentals

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace smul_approx_ghost_component

section Lattice
variable {L : Type} [valued_complete_lattice L]

theorem smul_assoc_nnreal (e : val_preserving_equiv_subgroup L) (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : e • (t • x) = t • (e • x) :=
  step_function_structure_entropy_decomposition_determinant.projection_smul _ _ _ t x

theorem smul_zero_endomorphism (e : val_preserving_equiv_subgroup L) : e • (0 : step_function_structure_entropy_decomposition_determinant L) = 0 :=
  step_function_structure_entropy_decomposition_determinant.projection_zero _ _ _

theorem smul_distrib_finset_sum (e : val_preserving_equiv_subgroup L) {σ : Type} (s : Finset σ) (x : σ → step_function_structure_entropy_decomposition_determinant L) :
    e • probabilistic_independence_bounds.box_finset_sum s x = probabilistic_independence_bounds.box_finset_sum s fun α => e • x α := by
  simp only [probabilistic_independence_bounds.box_finset_sum]
  induction s.toList with
  | nil => exact smul_zero_endomorphism e
  | cons b l ih => simp only [List.map_cons, List.foldr_cons]; rw [val_preserving_equiv_subgroup.smul_sup_2, ih]

theorem approx_scaling_ghost_component_approximation {x y : step_function_structure_entropy_decomposition_determinant L} {c : ℝ} (h : witt_congruence_pair x y c) (t : ℝ≥0) :
    witt_congruence_pair (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [step_function_structure_entropy_decomposition_determinant.admissible_smul_unfold, step_function_structure_entropy_decomposition_determinant.admissible_smul_unfold, step_function_structure_entropy_decomposition_determinant.scalar_zero_is_constant_zero, step_function_structure_entropy_decomposition_determinant.scalar_zero_is_constant_zero, NNReal.coe_zero, zero_mul]
    exact witt_congruence_pair.Le_refl _ le_rfl
  · have key : ∀ a : ℝ, (a - t * c) / t = a / t - c := fun a => by
      have : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht
      field_simp
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div ht, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div ht, key]
      exact h.1 _
    · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div ht, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div ht, key]
      exact h.2 _

theorem cond_ineq_sum_product {σ : Type} (s : Finset σ) {x y : σ → step_function_structure_entropy_decomposition_determinant L} {c : ℝ}
    (h : ∀ α, witt_congruence_pair (x α) (y α) c) :
    witt_congruence_pair (probabilistic_independence_bounds.box_finset_sum s x) (probabilistic_independence_bounds.box_finset_sum s y) (s.card * c) := by
  have lists : ∀ l : List σ, witt_congruence_pair ((l.map x).foldr (· ⊞₂ ·) 0) ((l.map y).foldr (· ⊞₂ ·) 0)
      (l.length * c) := by
    intro l
    induction l with
    | nil => simpa using witt_congruence_pair.Le_refl (0 : step_function_structure_entropy_decomposition_determinant L) le_rfl
    | cons b l ih =>
      simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
      exact ((h b).box ih).mono (le_of_eq (by ring))
  simpa [probabilistic_independence_bounds.box_finset_sum, Finset.length_toList] using lists s.toList
end Lattice

section auxiliary_structure_hensel_lift_main_2
variable {p : ℕ} [Fact p.Prime] {A : Type} [Fintype A]

theorem coeff_expansion_as_sum (r : A → witt_vector_over_Zp p) (n : ℕ) : finsupp_sum_from_function r n = ∑ k, if decode_node A k =
    n then r k else 0 := by
  unfold finsupp_sum_from_function
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]

theorem reindex_at_position (r : A → witt_vector_over_Zp p) (k : A) : finsupp_sum_from_function r (decode_node A k) = r k := by
  rw [coeff_expansion_as_sum, Finset.sum_eq_single k (fun k' _ hk' => by simp [(decode_node A).injective.ne hk'])
    (fun hk => absurd (Finset.mem_univ k) hk)]
  simp

theorem single_apply_outside_support (r : A → witt_vector_over_Zp p) {n : ℕ} (hn : ∀ k, decode_node A k ≠ n) : finsupp_sum_from_function r n = 0 := by
  rw [coeff_expansion_as_sum]
  simp [hn]

theorem index_ne_zero_x (k : A) : decode_node A k ≠ 0 := by
  simp [decode_node]

theorem teichmuller_update_witt_map [DecidableEq A] {σ : Type} (l : A) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ)
    (w : Matrix σ A (witt_vector_over_Zp p)) (α : σ) :
    finsupp_sum_from_function (teichmuller_column_update_algebraic_number_theory_minkowski_3 l t w α) = (finsupp_sum_from_function (w α)).update (decode_node A l)
      (WittVector.teichmuller p (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * finsupp_sum_from_function (w α) (decode_node A l)) := by
  ext n
  rw [Finsupp.update_apply]
  by_cases hn : ∃ k, decode_node A k = n
  · obtain ⟨k, rfl⟩ := hn
    simp only [reindex_at_position, (decode_node A).injective.eq_iff]
    by_cases hk : k = l
    · subst hk
      simp [teichmuller_column_update_algebraic_number_theory_minkowski_3]
    · simp [teichmuller_column_update_algebraic_number_theory_minkowski_3, hk]
  · push Not at hn
    rw [single_apply_outside_support _ hn, single_apply_outside_support _ hn, ite_eq_right_iff.2 fun e => absurd e.symm (hn l)]

theorem ghost_component {σ : Type} {w : Matrix σ A (witt_vector_over_Zp p)} (hw : matrix_submodule_retraction w) (α : σ) :
    (finsupp_sum_from_function (w α)).witt_vector_is_unit_coeff := by
  have ne : (fun l => (w α l).coeff 0) ≠ 0 := LinearIndependent.ne_zero α hw
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ne
  exact ⟨decode_node A l, by rw [reindex_at_position]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

omit [Fintype A] in
theorem matrix_transform_preserves_condition [NeZero p] {σ : Type} [DecidableEq A] (l : A) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ)
    {w : Matrix σ A (witt_vector_over_Zp p)}
    (hw : matrix_submodule_retraction w) : matrix_submodule_retraction (teichmuller_column_update_algebraic_number_theory_minkowski_3 l t w) := by
  let f : (A → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →ₗ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] (A → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
    { toFun := fun v k => if k = l then (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have eval2_hom_from_base := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using eval2_hom_from_base
    · simpa [f, hk] using eval2_hom_from_base
  have prodLift_x : (fun α k => (teichmuller_column_update_algebraic_number_theory_minkowski_3 l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, teichmuller_column_update_algebraic_number_theory_minkowski_3, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, teichmuller_column_update_algebraic_number_theory_minkowski_3, hk]
  unfold matrix_submodule_retraction
  rw [prodLift_x]
  exact hw.map' f ker
end auxiliary_structure_hensel_lift_main_2

end smul_approx_ghost_component

open smul_approx_ghost_component in
theorem witt_teichmuller_section_determinant_twist_result : smul_approx_ghost_component := by
  intro h_intro_move move p _ _ W _ D S U lam m hU hI ok R A _ _ Z h g l morphism_evaluation_at_points hg0 hgh h_sigma_4 σ _ w a t hw
  set H := module_action_property m Z with h_height_def
  have hH := h_intro_move p m Z morphism_evaluation_at_points
  let B : Matrix σ A (witt_vector_over_Zp p) → R.Ω.F := fun u => probabilistic_independence_bounds.box_finset_sum Finset.univ fun α =>
    probabilistic_independence_bounds.box_finset_sum Finset.univ fun j : Fin (m + 1) =>
        a (α, j) • R.Λ.line (finsupp_sum_from_function (u α)) ((j : ℕ) + 1)
  have hj : ∀ j : Fin (m + 1), (j : ℕ) + 1 ≤ m + 1 := fun j => by omega
  have cons_le_sum_pairs : ∀ r : A → witt_vector_over_Zp p, finsupp_sum_from_function r 0 = 0 := fun r => single_apply_outside_support r fun k => index_ne_zero_x k
  have term : ∀ u : Matrix σ A (witt_vector_over_Zp p), matrix_submodule_retraction u → ∀ α (j : Fin (m + 1)),
      H • map_field_element R.hφ (R.Λ.line (finsupp_sum_from_function (u α)) ((j : ℕ) + 1)) =
        h • map_field_element R.hφ (R.X.a g • R.Λ.line (finsupp_sum_from_function (u α)) ((j : ℕ) + 1)) := by
    intro u hu α j
    rw [R.Λ.witt_unit_coeff g _ _ (cons_le_sum_pairs _) (ghost_component hu α) (hj j) hg0 hgh]
    refine move p W D S U lam m hU hI ok R h H g _ _ (cons_le_sum_pairs _) (ghost_component hu α)
        (hj j) hg0 hgh ?_
    intro n hn
    by_cases hk : ∃ k, decode_node A k = n
    · obtain ⟨k, rfl⟩ := hk
      rw [hH k, h_sigma_4 k]
    · push Not at hk
      exact absurd (single_apply_outside_support _ hk) hn
  have expand : ∀ u : Matrix σ A (witt_vector_over_Zp p), matrix_submodule_retraction u →
      evaluate_operator_expansion R Z u a = map_field_element (R.hφ.comp (W.log_bound_invariant h)) (R.X.a g • B u) := by
    intro u hu
    show H • _ = h • map_field_element R.hφ (R.X.a g • B u)
    simp only [B, smul_distrib_finset_sum, smul_assoc_nnreal]
    show map_field_element (W.log_bound_invariant H) _ = map_field_element (W.log_bound_invariant h) (map_field_element R.hφ _)
    simp only [probabilistic_independence_bounds.map_preserves_finset_sum, finite_strict_complete_distance.isometry_preserves_smul_matroid_filtration_valuation]
    refine congrArg _ (funext fun α => congrArg _ (funext fun j => congrArg _ ?_))
    exact term u hu α j
  have pull : ∀ (hensel_lift_main : ℕ) (s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) (Y : R.Ω.F),
      units_to_order_iso ((lifted_group_action_element R h g (decode_node A l)).tor p hensel_lift_main s) • map_field_element (R.hφ.comp (W.log_bound_invariant h))
          (R.X.a g • Y) =
        map_field_element (R.hφ.comp (W.log_bound_invariant h)) (R.X.a g •
            (units_to_order_iso ((R.X.coordinate_cell (decode_node A l)).tor p hensel_lift_main s) • Y)) := by
    intro hensel_lift_main s Y
    have fin_prod_embedding : lifted_group_action_element R h g (decode_node A l) =
        filtration_pair.map (R.hφ.comp (W.log_bound_invariant h)) (R.X.busemann_linf_action g (R.X.coordinate_cell (decode_node A l))) := rfl
    rw [fin_prod_embedding, ← filtration_pair.torus_map_commutes_with_homomorphism _ (R.hφ.comp (W.log_bound_invariant h)), ← map_field_element_smul_units, smul_smul, ← R.X.tor_action_commute,
        mul_smul]
  have line : ∀ i : σ × Fin (m + 1), cauchy_seq_witt_vector p
      (fun hensel_lift_main => units_to_order_iso ((R.X.coordinate_cell (decode_node A l)).tor p hensel_lift_main (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 hensel_lift_main t)) •
        R.Λ.line (finsupp_sum_from_function (w i.1)) ((i.2 : ℕ) + 1))
      (R.Λ.line (finsupp_sum_from_function (teichmuller_column_update_algebraic_number_theory_minkowski_3 l t w i.1)) ((i.2 : ℕ) + 1)) := by
    intro i
    rw [teichmuller_update_witt_map]
    exact R.Λ.witt_unit_coeff_prop _ t _ _ (index_ne_zero_x l) (cons_le_sum_pairs _) (ghost_component hw i.1) (hj i.2)
  choose c hc using line
  set C : ℝ := ∑ i, |c i| with hC
  set consistency_condition_masking_complexity_framework : ℝ := ∑ i, (a i : ℝ) with h_key_result
  have valuation_compat_2 : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hci : ∀ i, c i ≤ C := fun i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i))
  have hai : ∀ i, (a i : ℝ) ≤ consistency_condition_masking_complexity_framework := fun i =>
    Finset.single_le_sum (f := fun i => (a i : ℝ)) (fun i _ => (a i).2) (Finset.mem_univ i)
  refine ⟨(Finset.univ : Finset σ).card *
      ((Finset.univ : Finset (Fin (m + 1))).card * (consistency_condition_masking_complexity_framework * C)), ?_⟩
  filter_upwards [eventually_all.2 hc] with hensel_lift_main hD
  have h_dvd_discr : (0 : ℝ) < (p : ℝ) ^ hensel_lift_main := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have hCD : 0 ≤ C / (p : ℝ) ^ hensel_lift_main := div_nonneg valuation_compat_2 h_dvd_discr.le
  rw [expand w hw, expand _ (matrix_transform_preserves_condition l t hw), pull]
  refine (preserved_under_map_module_map_teichmuller_2 _).2 (witt_congruence_pair.smul _ ?_)
  simp only [B, smul_distrib_finset_sum, smul_assoc_nnreal]
  have inner : ∀ α, witt_congruence_pair
      (probabilistic_independence_bounds.box_finset_sum Finset.univ fun j : Fin (m + 1) => a (α, j) •
        (units_to_order_iso ((R.X.coordinate_cell (decode_node A l)).tor p hensel_lift_main (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 hensel_lift_main t)) • R.Λ.line (finsupp_sum_from_function (w α))
            ((j : ℕ) + 1)))
      (probabilistic_independence_bounds.box_finset_sum Finset.univ fun j : Fin (m + 1) => a (α, j) •
        R.Λ.line (finsupp_sum_from_function (teichmuller_column_update_algebraic_number_theory_minkowski_3 l t w α)) ((j : ℕ) + 1))
      ((Finset.univ : Finset (Fin (m + 1))).card * (consistency_condition_masking_complexity_framework * (C / (p : ℝ) ^ hensel_lift_main))) := by
    intro α
    refine cond_ineq_sum_product _ fun j => ?_
    refine (approx_scaling_ghost_component_approximation ((hD (α, j)).mono (div_le_div_of_nonneg_right (hci _) h_dvd_discr.le)) _).mono ?_
    exact mul_le_mul_of_nonneg_right (hai _) hCD
  refine (cond_ineq_sum_product _ inner).mono (le_of_eq ?_)
  ring

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
