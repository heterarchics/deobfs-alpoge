module

public import Proofs.witt_vector_conditions
public import Proofs.inner_product_sum_bounds
public import Proofs.independent_family_isomorphism
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.lattice_eval_orthogonal
public import Proofs.convex_cone_partial_sums
public import Proofs.step_function_symmetry
public import Proofs.complete_metric_smul_module
public import Proofs.cone_isometry_preservation
public import Proofs.measurable_function_basics

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open spectral_character_approximation.witt_vector_p_adic_framework entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace verschiebung_condition

section Lattice
variable {L : Type} [valued_complete_lattice L]

theorem smul_assoc_nnreal (e : val_preserving_equiv_subgroup L) (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : e • (t • x) = t • (e • x) :=
  step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps _ _ _ t x

theorem smul_zero_endomorphism (e : val_preserving_equiv_subgroup L) : e • (0 : step_function_structure_entropy_decomposition_determinant L) = 0 :=
  step_function_structure_entropy_decomposition_determinant.map_zero_orthogonal_pair_lattice_steps _ _ _

theorem smul_distrib_finset_sum (e : val_preserving_equiv_subgroup L) {σ : Type} (s : Finset σ) (x : σ → step_function_structure_entropy_decomposition_determinant L) :
    e • probabilistic_independence_bounds.span_of_finset_pairwise s x = probabilistic_independence_bounds.span_of_finset_pairwise s fun α => e • x α := by
  simp only [probabilistic_independence_bounds.span_of_finset_pairwise]
  induction s.toList with
  | nil => exact smul_zero_endomorphism e
  | cons b l ih => simp only [List.map_cons, List.foldr_cons]; rw [val_preserving_equiv_subgroup.smul_dist_add, ih]

theorem approx_smul_compat {x y : step_function_structure_entropy_decomposition_determinant L} {c : ℝ} (h : corner_distance_structure x y c) (t : ℝ≥0) : corner_distance_structure (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [step_function_structure_entropy_decomposition_determinant.smul_eq_smul_def, step_function_structure_entropy_decomposition_determinant.smul_eq_smul_def, step_function_structure_entropy_decomposition_determinant.smul_zero_const, step_function_structure_entropy_decomposition_determinant.smul_zero_const, NNReal.coe_zero, zero_mul]
    exact corner_distance_structure.norm_self_le _ le_rfl
  · have key : ∀ a : ℝ, (a - t * c) / t = a / t - c := fun a => by
      have : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht
      field_simp
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht, key]
      exact h.1 _
    · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht, key]
      exact h.2 _

theorem approx_finset_sum_bound {σ : Type} (s : Finset σ) {x y : σ → step_function_structure_entropy_decomposition_determinant L} {c : ℝ} (h : ∀ α, corner_distance_structure (x α) (y α) c) :
    corner_distance_structure (probabilistic_independence_bounds.span_of_finset_pairwise s x) (probabilistic_independence_bounds.span_of_finset_pairwise s y) (s.card * c) := by
  have lists : ∀ l : List σ, corner_distance_structure ((l.map x).foldr (· ⊞₂ ·) 0) ((l.map y).foldr (· ⊞₂ ·) 0) (l.length * c) := by
    intro l
    induction l with
    | nil => simpa using corner_distance_structure.norm_self_le (0 : step_function_structure_entropy_decomposition_determinant L) le_rfl
    | cons b l ih =>
      simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
      exact ((h b).box ih).mono (le_of_eq (by ring))
  simpa [probabilistic_independence_bounds.span_of_finset_pairwise, Finset.length_toList] using lists s.toList
end Lattice

section permutation_encoding_structure
variable {p : ℕ} [Fact p.Prime] {A : Type} [Fintype A]

theorem coeff_as_sum_indicator (r : A → witt_vector_over_Zp p) (n : ℕ) : witt_vector_finsupp_sum r n = ∑ k, if decode_node A k = n then r k else 0 := by
  unfold witt_vector_finsupp_sum
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]

theorem finfun_eval_at_index (r : A → witt_vector_over_Zp p) (k : A) : witt_vector_finsupp_sum r (decode_node A k) = r k := by
  rw [coeff_as_sum_indicator, Finset.sum_eq_single k (fun k' _ hk' => by simp [(decode_node A).injective.ne hk'])
    (fun hk => absurd (Finset.mem_univ k) hk)]
  simp

theorem finfun_eval_outside_range (r : A → witt_vector_over_Zp p) {n : ℕ} (hn : ∀ k, decode_node A k ≠ n) : witt_vector_finsupp_sum r n = 0 := by
  rw [coeff_as_sum_indicator]
  simp [hn]

theorem index_ne_zero_2 (k : A) : decode_node A k ≠ 0 := by
  simp [decode_node]

theorem ghost_component_of_row_operation [DecidableEq A] {σ : Type} (l : A) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) (w : Matrix σ A (witt_vector_over_Zp p)) (α : σ) :
    witt_vector_finsupp_sum (teichmuller_column_update_algebraic_number_theory_minkowski_2 l t w α) = (witt_vector_finsupp_sum (w α)).update (decode_node A l)
      (WittVector.teichmuller p (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) * witt_vector_finsupp_sum (w α) (decode_node A l)) := by
  ext n
  rw [Finsupp.update_apply]
  by_cases hn : ∃ k, decode_node A k = n
  · obtain ⟨k, rfl⟩ := hn
    simp only [finfun_eval_at_index, (decode_node A).injective.eq_iff]
    by_cases hk : k = l
    · subst hk
      simp [teichmuller_column_update_algebraic_number_theory_minkowski_2]
    · simp [teichmuller_column_update_algebraic_number_theory_minkowski_2, hk]
  · push Not at hn
    rw [finfun_eval_outside_range _ hn, finfun_eval_outside_range _ hn, ite_eq_right_iff.2 fun e => absurd e.symm (hn l)]

theorem ghost_component {σ : Type} {w : Matrix σ A (witt_vector_over_Zp p)} (hw : matrix_linear_independent w) (α : σ) :
    (witt_vector_finsupp_sum (w α)).witt_vector_is_unit_coeff := by
  have ne : (fun l => (w α l).coeff 0) ≠ 0 := LinearIndependent.ne_zero α hw
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ne
  exact ⟨decode_node A l, by rw [finfun_eval_at_index]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

omit [Fintype A] in
theorem row_operation_preserves [NeZero p] {σ : Type} [DecidableEq A] (l : A) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) {w : Matrix σ A (witt_vector_over_Zp p)}
    (hw : matrix_linear_independent w) : matrix_linear_independent (teichmuller_column_update_algebraic_number_theory_minkowski_2 l t w) := by
  let f : (A → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) →ₗ[algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p] (A → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :=
    { toFun := fun v k => if k = l then (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have eval2_hom_from_base := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using eval2_hom_from_base
    · simpa [f, hk] using eval2_hom_from_base
  have diagonal_product : (fun α k => (teichmuller_column_update_algebraic_number_theory_minkowski_2 l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, teichmuller_column_update_algebraic_number_theory_minkowski_2, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, teichmuller_column_update_algebraic_number_theory_minkowski_2, hk]
  unfold matrix_linear_independent
  rw [diagonal_product]
  exact hw.map' f ker
end permutation_encoding_structure

end verschiebung_condition

open verschiebung_condition in
theorem witt_vector_namespace_exists_witt_vector_fundamentals : verschiebung_condition := by
  intro h_intro_move move p _ _ W _ D S U lam m hU hI ok R A _ _ Z h g l one_point_weighted_sum_probabilistic_independence_bounds hg0 hgh h_sigma_4 σ _ w a t hw
  set H := equivariant_homomorphism_construction m Z with h_height_def
  have hH := h_intro_move p m Z one_point_weighted_sum_probabilistic_independence_bounds
  let B : Matrix σ A (witt_vector_over_Zp p) → R.Ω.F := fun u => probabilistic_independence_bounds.span_of_finset_pairwise Finset.univ fun α =>
    probabilistic_independence_bounds.span_of_finset_pairwise Finset.univ fun j : Fin (m + 1) => a (α, j) • R.Λ.line (witt_vector_finsupp_sum (u α)) ((j : ℕ) + 1)
  have hj : ∀ j : Fin (m + 1), (j : ℕ) + 1 ≤ m + 1 := fun j => by omega
  have cons_le_sum_pairs : ∀ r : A → witt_vector_over_Zp p, witt_vector_finsupp_sum r 0 = 0 := fun r => finfun_eval_outside_range r fun k => index_ne_zero_2 k
  have term : ∀ u : Matrix σ A (witt_vector_over_Zp p), matrix_linear_independent u → ∀ α (j : Fin (m + 1)),
      H • transported_element R.hφ (R.Λ.line (witt_vector_finsupp_sum (u α)) ((j : ℕ) + 1)) =
        h • transported_element R.hφ (R.X.a g • R.Λ.line (witt_vector_finsupp_sum (u α)) ((j : ℕ) + 1)) := by
    intro u hu α j
    rw [R.Λ.witt_unit_coeff g _ _ (cons_le_sum_pairs _) (ghost_component hu α) (hj j) hg0 hgh]
    refine move p W D S U lam m hU hI ok R h H g _ _ (cons_le_sum_pairs _) (ghost_component hu α) (hj j) hg0 hgh ?_
    intro n hn
    by_cases hk : ∃ k, decode_node A k = n
    · obtain ⟨k, rfl⟩ := hk
      rw [hH k, h_sigma_4 k]
    · push Not at hk
      exact absurd (finfun_eval_outside_range _ hk) hn
  have expand : ∀ u : Matrix σ A (witt_vector_over_Zp p), matrix_linear_independent u →
      build_multilinear_map_from_structure R Z u a = transported_element (R.hφ.comp (W.log_bound_invariant h)) (R.X.a g • B u) := by
    intro u hu
    show H • _ = h • transported_element R.hφ (R.X.a g • B u)
    simp only [B, smul_distrib_finset_sum, smul_assoc_nnreal]
    show transported_element (W.log_bound_invariant H) _ = transported_element (W.log_bound_invariant h) (transported_element R.hφ _)
    simp only [probabilistic_independence_bounds.flat_rep_sum_commutes, finite_strict_complete_distance.map_preserves_smul]
    refine congrArg _ (funext fun α => congrArg _ (funext fun j => congrArg _ ?_))
    exact term u hu α j
  have pull : ∀ (hensel_lift_main : ℕ) (s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) (Y : R.Ω.F),
      units_to_order_iso_sub ((def_witt_vector_rep R h g (decode_node A l)).tor p hensel_lift_main s) • transported_element (R.hφ.comp (W.log_bound_invariant h)) (R.X.a g • Y) =
        transported_element (R.hφ.comp (W.log_bound_invariant h)) (R.X.a g • (units_to_order_iso_sub ((R.X.coordinate_cell (decode_node A l)).tor p hensel_lift_main s) • Y)) := by
    intro hensel_lift_main s Y
    have rep_affine_floor : def_witt_vector_rep R h g (decode_node A l) =
        filtration_pair.map (R.hφ.comp (W.log_bound_invariant h)) (R.X.map_submodule_by_action g (R.X.coordinate_cell (decode_node A l))) := rfl
    rw [rep_affine_floor, ← filtration_pair.tor_map_naturality _ (R.hφ.comp (W.log_bound_invariant h)), ← map_field_element_smul_units, smul_smul, ← R.X.tor_commute_a, mul_smul]
  have line : ∀ i : σ × Fin (m + 1), cauchy_seq_witt_vector p
      (fun hensel_lift_main => units_to_order_iso_sub ((R.X.coordinate_cell (decode_node A l)).tor p hensel_lift_main (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 hensel_lift_main t)) •
        R.Λ.line (witt_vector_finsupp_sum (w i.1)) ((i.2 : ℕ) + 1))
      (R.Λ.line (witt_vector_finsupp_sum (teichmuller_column_update_algebraic_number_theory_minkowski_2 l t w i.1)) ((i.2 : ℕ) + 1)) := by
    intro i
    rw [ghost_component_of_row_operation]
    exact R.Λ.witt_unit_coeff_prop _ t _ _ (index_ne_zero_2 l) (cons_le_sum_pairs _) (ghost_component hw i.1) (hj i.2)
  choose c hc using line
  set C : ℝ := ∑ i, |c i| with hC
  set scaled_power_matrix : ℝ := ∑ i, (a i : ℝ) with h_key_result_3
  have valuation_compat_3 : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hci : ∀ i, c i ≤ C := fun i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  have hai : ∀ i, (a i : ℝ) ≤ scaled_power_matrix := fun i =>
    Finset.single_le_sum (f := fun i => (a i : ℝ)) (fun i _ => (a i).2) (Finset.mem_univ i)
  refine ⟨(Finset.univ : Finset σ).card * ((Finset.univ : Finset (Fin (m + 1))).card * (scaled_power_matrix * C)), ?_⟩
  filter_upwards [eventually_all.2 hc] with hensel_lift_main hD
  have h_dvd_discr : (0 : ℝ) < (p : ℝ) ^ hensel_lift_main := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have hCD : 0 ≤ C / (p : ℝ) ^ hensel_lift_main := div_nonneg valuation_compat_3 h_dvd_discr.le
  rw [expand w hw, expand _ (row_operation_preserves l t hw), pull]
  refine (transported_distance_eq _).2 (corner_distance_structure.smul _ ?_)
  simp only [B, smul_distrib_finset_sum, smul_assoc_nnreal]
  have inner : ∀ α, corner_distance_structure
      (probabilistic_independence_bounds.span_of_finset_pairwise Finset.univ fun j : Fin (m + 1) => a (α, j) •
        (units_to_order_iso_sub ((R.X.coordinate_cell (decode_node A l)).tor p hensel_lift_main (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 hensel_lift_main t)) • R.Λ.line (witt_vector_finsupp_sum (w α)) ((j : ℕ) + 1)))
      (probabilistic_independence_bounds.span_of_finset_pairwise Finset.univ fun j : Fin (m + 1) => a (α, j) •
        R.Λ.line (witt_vector_finsupp_sum (teichmuller_column_update_algebraic_number_theory_minkowski_2 l t w α)) ((j : ℕ) + 1))
      ((Finset.univ : Finset (Fin (m + 1))).card * (scaled_power_matrix * (C / (p : ℝ) ^ hensel_lift_main))) := by
    intro α
    refine approx_finset_sum_bound _ fun j => ?_
    refine (approx_smul_compat ((hD (α, j)).mono (div_le_div_of_nonneg_right (hci _) h_dvd_discr.le)) _).mono ?_
    exact mul_le_mul_of_nonneg_right (hai _) hCD
  refine (approx_finset_sum_bound _ inner).mono (le_of_eq ?_)
  ring

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
