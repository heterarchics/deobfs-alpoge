module

public import Proofs.tau_nonnegativity
public import Proofs.shift_sublattice_action

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant
universe u
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub FullRankSubmoduleExpression

namespace matroid_structure_entropy_decomposition_determinant_2.Sub
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem span_from_cols_decomposition_submodule_lattice_operations (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    matrix_image (Matrix.fromCols v v') (Sum.elim U U') = matrix_image v U ⊔ matrix_image v' U' := by
  rw [matrix_image, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem span_pointwise_join_submodule_lattice_operations_2 (v : Matrix ρ κ R) (U U' : κ → M.Sub Unit) :
    matrix_image v (fun i => U i ⊔ U' i) = matrix_image v U ⊔ matrix_image v U' := by
  rw [matrix_image_eq_map, matrix_image_eq_map, matrix_image_eq_map, sub_sup_sup_commute]
  exact Sub.map_sup_2 _ _ _

theorem span_constant_submodule_is_pow {v : Matrix ρ κ R} (h : surjective_pair_condition v) (V : M.Sub Unit) : matrix_image v (fun _ => V) = V.pow ρ := by
  have hpi : Sub_prod (fun _ : κ => V) = V.pow (Unit × κ) :=
    sub_ext_iff_mem fun x => by simp only [mem_sub_iSup, mem_sub_pow, Prod.forall, Unique.forall_iff]
  obtain ⟨s, hs⟩ := h
  rw [matrix_image_eq_map, hpi]
  refine sub_pow_map_eq_pow ⟨fun p j => s p.2 j, fun j j' => Eq.trans ?_ (hs j j')⟩ V
  exact (Fintype.sum_prod_type _).trans (Fintype.sum_unique _)
end matroid_structure_entropy_decomposition_determinant_2.Sub

namespace rank_function_structure_entropy_decomposition_determinant_2
variable {T : Type} [Preorder T] {τ : rank_function_structure_entropy_decomposition_determinant_2 T}

def shift_pair_action (τ : rank_function_structure_entropy_decomposition_determinant_2 T) (ϑ : ℝ) (p : T × ℝ) : T × ℝ := (τ.sh ϑ p.1, p.2 - ϑ)

namespace integer_matroid_realization
variable (R : τ.integer_matroid_realization) {ρ κ : Type} [Fintype ρ] [Fintype κ]

def computable_with_exp_bound (φ : ℝ) : R.N.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit := R.U (τ.sh (-φ) τ.o)
def zeta_map_vanishes_at_point (p : T × ℝ) : R.N.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit := R.U p.1 ⊔ R.computable_with_exp_bound p.2

theorem shift_composition_additive_vertical_submodule_shift_measure (ϑ threshold_val : ℝ) (l : T) : R.U (τ.sh threshold_val (τ.sh ϑ l)) = R.U (τ.sh (ϑ + threshold_val) l) :=
  le_antisymm (R.mono (τ.shift_additive_bounds ϑ threshold_val l).1) (R.mono (τ.shift_additive_bounds ϑ threshold_val l).2)

theorem shift_zero_identity_vertical_submodule_shift_measure (l : T) : R.U (τ.sh 0 l) = R.U l :=
  le_antisymm (R.mono (τ.zero_shift_leq_id l)) (R.mono (τ.nonneg_shift_geq_id 0 le_rfl l))

theorem as_shifted_origin (φ ϑ : ℝ) : R.computable_with_exp_bound (φ - ϑ) = R.U (τ.sh ϑ (τ.sh (-φ) τ.o)) := by
  rw [shift_composition_additive_vertical_submodule_shift_measure, computable_with_exp_bound, neg_sub, sub_eq_neg_add]

theorem antitone_vertical_submodule_shift_measure_2 : Antitone R.computable_with_exp_bound := fun φ φ' h => by
  have := R.mono (τ.nonneg_shift_geq_id (φ' - φ) (sub_nonneg.2 h) (τ.sh (-φ') τ.o))
  rwa [← as_shifted_origin, sub_sub_cancel] at this

theorem shift_decomposition_vertical_submodule_shift_measure_2 (ϑ : ℝ) (p : T × ℝ) : R.zeta_map_vanishes_at_point (τ.shift_pair_action ϑ p) = R.U (τ.sh ϑ p.1) ⊔ R.computable_with_exp_bound (p.2 - ϑ) := rfl

theorem shift_origin (ϑ : ℝ) : R.zeta_map_vanishes_at_point (τ.shift_pair_action ϑ (τ.o, 0)) = R.computable_with_exp_bound (-ϑ) := by
  rw [shift_decomposition_vertical_submodule_shift_measure_2, zero_sub, computable_with_exp_bound, neg_neg, sup_idem]

theorem at_origin : R.zeta_map_vanishes_at_point (τ.o, 0) = R.computable_with_exp_bound 0 := by
  rw [zeta_map_vanishes_at_point, computable_with_exp_bound, neg_zero, shift_zero_identity_vertical_submodule_shift_measure, sup_idem]

theorem relation_power_formula {φ φ' : ℝ} (h : φ ≤ φ') (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.N.rel (matrix_image v (fun i => R.U (l i)) ⊔ (R.computable_with_exp_bound φ).pow ρ) ((R.computable_with_exp_bound φ').pow ρ) =
      ENNReal.ofReal (τ.r φ v l + Fintype.card ρ * (φ' - φ)) := by
  classical
  rw [← τ.rank_column_extension_formula φ φ' h, ← R.value, ← span_constant_submodule_is_pow (v := 1) (is_unit_iff_right_inverse.2 ⟨1, one_mul _⟩),
    ← span_from_cols_decomposition_submodule_lattice_operations]
  congr 2
  funext i
  cases i <;> rfl

theorem rel_pow_eq_card_mul_diff {φ φ' : ℝ} (h : φ ≤ φ') :
    R.N.rel ((R.computable_with_exp_bound φ).pow ρ) ((R.computable_with_exp_bound φ').pow ρ) = ENNReal.ofReal (Fintype.card ρ * (φ' - φ)) := by
  simpa [matrix_image, τ.empty_index_sum_is_zero] using R.relation_power_formula h (0 : Matrix ρ Empty ℤ) Empty.elim

theorem rel_eq_diff {φ φ' : ℝ} (h : φ ≤ φ') : R.N.rel (R.computable_with_exp_bound φ) (R.computable_with_exp_bound φ') = ENNReal.ofReal (φ' - φ) := by
  simpa [sub_pow_unit_eq_id] using R.rel_pow_eq_card_mul_diff (ρ := Unit) h

theorem rel_ne_infinity_vertical_submodule_shift_measure_2 (φ φ' : ℝ) : R.N.rel (R.computable_with_exp_bound φ) (R.computable_with_exp_bound φ') ≠ ∞ := by
  rcases le_total φ φ' with h | h
  · rw [R.rel_eq_diff h]; exact ENNReal.ofReal_ne_top
  · rw [R.N.rel_eq_zero_of_le_modular_lattice_metric (R.antitone_vertical_submodule_shift_measure_2 h)]; exact ENNReal.zero_ne_top

theorem rel_toReal_equals_f_minus_theta (φ : ℝ) (l : T) :
    R.N.rel (R.U l) (R.computable_with_exp_bound φ) = ENNReal.ofReal (τ.r φ (fun _ _ : Unit => 1) fun _ => l) := by
  have h : surjective_pair_condition (Matrix.of fun _ _ : Unit => (1 : ℤ)) := ⟨Matrix.of fun _ _ => 1, by simp [Matrix.mul_apply]⟩
  have boolean_component_weight := R.value φ (Matrix.of fun _ _ : Unit => (1 : ℤ)) fun _ => l
  rwa [span_constant_submodule_is_pow h, sub_pow_unit_eq_id, sub_pow_unit_eq_id] at boolean_component_weight

theorem rel_matrix_pow_eq_tau_r_vertical_submodule_shift_measure_2 (ϑ φ : ℝ) (v : Matrix ρ κ ℤ) (a : κ → T × ℝ) :
    R.N.rel (matrix_image v fun i => R.zeta_map_vanishes_at_point (τ.shift_pair_action ϑ (a i))) ((R.computable_with_exp_bound (φ - ϑ)).pow ρ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols v v) (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) := by
  rw [← τ.shift_labels_preserves_sum φ ϑ, ← R.value]
  simp only [shift_decomposition_vertical_submodule_shift_measure_2, span_pointwise_join_submodule_lattice_operations_2, ← span_from_cols_decomposition_submodule_lattice_operations]
  congr 2
  funext i
  cases i
  exacts [rfl, R.as_shifted_origin _ _]

theorem shift_dominates_shifted (ϑ : ℝ) (p : T × ℝ) : ∀ᶠ φ in atTop, R.computable_with_exp_bound (φ - ϑ) ≤ R.zeta_map_vanishes_at_point (τ.shift_pair_action ϑ p) :=
  (eventually_ge_atTop p.2).mono fun _ h => (R.antitone_vertical_submodule_shift_measure_2 (sub_le_sub_right h ϑ)).trans le_sup_right

theorem eval_rel_finite_eventually (e : FullRankSubmoduleExpression ℤ (T × ℝ) ρ) : ∃ c : ℝ → ℝ≥0∞, ∀ ϑ, ∀ᶠ φ in atTop, c φ ≠ ∞ ∧
    R.N.rel (e.eval (R.zeta_map_vanishes_at_point ∘ τ.shift_pair_action ϑ)) ((R.computable_with_exp_bound (φ - ϑ)).pow ρ) = c φ := by
  obtain ⟨n, m, a, k, p, h_normal_form, he⟩ := e.normal_form.{0}
  have h_deformation : ∀ {μ : Type} [Fintype μ] (v : Matrix μ (Unit × Fin n) ℤ), ∃ c : ℝ → ℝ, ∀ ϑ φ,
      R.N.rel ((Sub_prod fun j => R.zeta_map_vanishes_at_point (τ.shift_pair_action ϑ (a j))).map v) ((R.computable_with_exp_bound (φ - ϑ)).pow μ) = ENNReal.ofReal (c φ) :=
    fun v => ⟨_, fun ϑ φ => (congrArg (R.N.rel · _) (matrix_image_eq_map (fun j i => v j ((), i)) _).symm).trans
      (R.rel_matrix_pow_eq_tau_r_vertical_submodule_shift_measure_2 ϑ φ _ a)⟩
  obtain ⟨c, hc⟩ := h_deformation (Matrix.fromRows k p)
  obtain ⟨c', hc'⟩ := h_deformation k
  refine ⟨fun φ => ENNReal.ofReal (c φ) - ENNReal.ofReal (c' φ), fun ϑ => ?_⟩
  refine (eventually_all.2 fun j => R.shift_dominates_shifted ϑ (a j)).mono fun φ hφ =>
    ⟨ENNReal.sub_ne_top ENNReal.ofReal_ne_top, ?_⟩
  have hle : (R.computable_with_exp_bound (φ - ϑ)).pow (Unit × Fin n) ≤ Sub_prod fun j => R.zeta_map_vanishes_at_point (τ.shift_pair_action ϑ (a j)) :=
    fun x hx => mem_sub_iSup.2 fun j => hφ j (mem_sub_pow.1 hx ((), j))
  have h := R.N.relation_map_decompose h_normal_form hle
  rw [hc, hc'] at h
  rw [he]
  exact ENNReal.eq_sub_of_add_eq' ENNReal.ofReal_ne_top ((add_comm _ _).trans h.symm)

theorem eval_rel_shift_invariant (ϑ threshold_val : ℝ) (e e' : FullRankSubmoduleExpression ℤ (T × ℝ) ρ) :
    R.N.rel (e.eval (R.zeta_map_vanishes_at_point ∘ τ.shift_pair_action ϑ)) (e'.eval (R.zeta_map_vanishes_at_point ∘ τ.shift_pair_action ϑ)) =
      R.N.rel (e.eval (R.zeta_map_vanishes_at_point ∘ τ.shift_pair_action threshold_val)) (e'.eval (R.zeta_map_vanishes_at_point ∘ τ.shift_pair_action threshold_val)) := by
  classical
  obtain ⟨c, hc⟩ := R.eval_rel_finite_eventually e
  obtain ⟨c', hc'⟩ := R.eval_rel_finite_eventually (.mixed_transform 1 e e')
  have key : ∀ ϑ, ∀ᶠ φ in atTop,
      R.N.rel (e.eval (R.zeta_map_vanishes_at_point ∘ τ.shift_pair_action ϑ)) (e'.eval (R.zeta_map_vanishes_at_point ∘ τ.shift_pair_action ϑ)) = c φ - c' φ := fun ϑ => by
    filter_upwards [hc ϑ, hc' ϑ, (FullRankSubmoduleExpression.mixed_transform 1 e e').eval_eventually_ge_pow (U := fun _ => R.zeta_map_vanishes_at_point ∘ τ.shift_pair_action ϑ)
      (R.shift_dominates_shifted ϑ)] with φ h h' hle
    rw [eval, Sub.sub_comap_one] at h' hle
    rw [← h.2, R.N.rel_add hle inf_le_left, h'.2, ENNReal.add_sub_cancel_right h'.1, R.N.rel_inf_eq_rel]
  obtain ⟨φ, h, h'⟩ := ((key ϑ).and (key threshold_val)).exists
  rw [h, h']

theorem tau_shift_zero_id (p : T × ℝ) : R.zeta_map_vanishes_at_point (τ.shift_pair_action 0 p) = R.zeta_map_vanishes_at_point p := by
  rw [shift_decomposition_vertical_submodule_shift_measure_2, shift_zero_identity_vertical_submodule_shift_measure, sub_zero, zeta_map_vanishes_at_point]

def product_measure_structure : flow_structure R.N (T × ℝ) where
  U := R.zeta_map_vanishes_at_point
  o := (τ.o, 0)
  σ := τ.shift_pair_action
  isom s _ _ e e' := by
    rw [R.eval_rel_shift_invariant s 0, show R.zeta_map_vanishes_at_point ∘ τ.shift_pair_action 0 = R.zeta_map_vanishes_at_point from funext R.tau_shift_zero_id]
  flow_composition s t p := by
    simp only [zeta_map_vanishes_at_point, shift_pair_action, shift_composition_additive_vertical_submodule_shift_measure, sub_sub, add_comm s t]
  flow_inv_invariant := R.tau_shift_zero_id
  fin p := by
    rw [at_origin]
    refine ⟨ne_top_of_le_ne_top ?_ (by simpa [zeta_map_vanishes_at_point] using R.N.rel_sup_sup_le (R.U p.1) (R.computable_with_exp_bound 0) (R.computable_with_exp_bound p.2) (R.computable_with_exp_bound 0)),
      ne_top_of_le_ne_top (R.rel_ne_infinity_vertical_submodule_shift_measure_2 0 p.2) (R.N.rel_antimono_right _ le_sup_right)⟩
    exact ENNReal.add_ne_top.2 ⟨R.rel_toReal_equals_f_minus_theta 0 p.1 ▸ ENNReal.ofReal_ne_top, R.rel_ne_infinity_vertical_submodule_shift_measure_2 _ _⟩
  chain s hs p := sup_le_sup (R.mono (τ.nonneg_shift_geq_id s hs _)) (R.antitone_vertical_submodule_shift_measure_2 (sub_le_self _ hs))
  rel_eq_of_real s hs := by rw [shift_origin, at_origin, R.rel_eq_diff (neg_nonpos.2 hs), zero_sub, neg_neg]

theorem tendsto_atTop_vertical_submodule_shift_measure (p : T × ℝ) : R.N.witt_congruence_pair atTop (fun _ => R.zeta_map_vanishes_at_point p) fun φ : ℝ => R.computable_with_exp_bound (-φ) := by
  refine distance_structure_entropy_decomposition_determinant.witt_congruence_pair.deg_submodular_inequality ?_ (.weight_dominate ((eventually_ge_atTop (-p.2)).mono fun φ h => R.antitone_vertical_submodule_shift_measure_2 (neg_le.1 h)))
  simpa only [distance_structure_entropy_decomposition_determinant.witt_congruence_pair, rel_toReal_equals_f_minus_theta, ENNReal.ofReal_zero, Function.comp_def] using
    ENNReal.tendsto_ofReal ((τ.rank_tends_to_zero_at_bot p.1).comp tendsto_neg_atTop_atBot)

theorem chain_from_atTop_convergence : R.product_measure_structure.construct_metric_structure.recursive_splitting_tree := by
  refine R.product_measure_structure.chain_from_atTop_convergence (fun p => ?_) fun p => .weight_dominate ((eventually_ge_atTop p.2).mono fun φ h => ?_)
  · simpa only [product_measure_structure, shift_origin] using R.tendsto_atTop_vertical_submodule_shift_measure p
  · simp only [product_measure_structure, shift_origin, neg_neg]
    exact (R.antitone_vertical_submodule_shift_measure_2 h).trans le_sup_right

theorem eq_shift_neg_pow (φ : ℝ) (ρ : Type) [Fintype ρ] : R.product_measure_structure.construct_metric_structure.shifted_tail φ ρ = (R.computable_with_exp_bound φ).pow ρ := by
  refine (R.product_measure_structure.eq_shift_neg_pow φ ρ).trans (congrArg (pow ρ) ?_)
  simp only [product_measure_structure, shift_origin, neg_neg]

theorem product_measure_rel_eq_tau_r_minus_card (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.product_measure_structure.construct_metric_structure.atom_2 (matrix_image v (fun i => R.U (l i)) ⊔ (R.computable_with_exp_bound φ).pow ρ) = τ.r φ v l - Fintype.card ρ * φ := by
  set S := matrix_image v (fun i => R.U (l i)) ⊔ (R.computable_with_exp_bound φ).pow ρ
  set ψ := max φ 0
  have hφ : φ ≤ ψ := le_max_left _ _
  have h₀ : 0 ≤ ψ := le_max_right _ _
  have hle : (R.computable_with_exp_bound ψ).pow ρ ≤ S ⊓ (R.computable_with_exp_bound 0).pow ρ :=
    le_inf ((submodule_unit_pow_mono (R.antitone_vertical_submodule_shift_measure_2 hφ)).trans le_sup_right) (submodule_unit_pow_mono (R.antitone_vertical_submodule_shift_measure_2 h₀))
  have h₁ := (R.relation_power_formula hφ v l).symm.trans (R.N.rel_add hle inf_le_left)
  have h₂ := (R.rel_pow_eq_card_mul_diff h₀).symm.trans (R.N.rel_add hle inf_le_right)
  rw [R.N.rel_inf_eq_rel] at h₁
  rw [inf_comm S, R.N.rel_inf_eq_rel, inf_comm] at h₂
  obtain ⟨f₁, f⟩ := ENNReal.add_ne_top.1 (h₁ ▸ ENNReal.ofReal_ne_top)
  obtain ⟨f₂, -⟩ := ENNReal.add_ne_top.1 (h₂ ▸ ENNReal.ofReal_ne_top)
  have e₁ := congrArg ENNReal.toReal h₁
  have e₂ := congrArg ENNReal.toReal h₂
  rw [ENNReal.toReal_add f₁ f, ENNReal.toReal_ofReal
    (add_nonneg (τ.tau_nonnegativity φ v l) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hφ)))] at e₁
  rw [ENNReal.toReal_add f₂ f, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 h₀))] at e₂
  change (R.N.rel S ((R.zeta_map_vanishes_at_point (τ.o, 0)).pow ρ)).toReal - (R.N.rel ((R.zeta_map_vanishes_at_point (τ.o, 0)).pow ρ) S).toReal = _
  rw [at_origin]
  linarith
end integer_matroid_realization
end rank_function_structure_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
