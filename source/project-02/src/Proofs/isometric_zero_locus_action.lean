module

public import Proofs.isometry_preservation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant
open normed_smul_metric_space

namespace valuation_subring_data_reduced_basis_valuation
variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : valuation_subring_data_reduced_basis_valuation 𝔏)

theorem nonunit_iff_has_zero_is_continuous : Continuous v.scale_selection :=
  (LipschitzWith.mk_one fun y y' => (v.norm_map_lipschitz_and_bilinear_bounds y y').1.trans (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance v.sub_unit_has_trivial_valuation y y')).continuous

theorem lipschitz_bound_b (y y' : step_function_structure_entropy_decomposition_determinant 𝔏) {n} (hn : v.atom_2 n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n chain_of_boxes.o := by
  have h := (v.norm_map_lipschitz_and_bilinear_bounds y y').2.2.2.2 n chain_of_boxes.o hn v.rank_of_zero_is_zero
  rw [v.bilinear_form_at_zero, v.bilinear_form_at_zero, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance v.sub_unit_has_trivial_valuation y y') dist_nonneg)

theorem continuous_b_in_y {n} (hn : v.atom_2 n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n chain_of_boxes.o) fun y y' =>
    (v.lipschitz_bound_b y y' hn).trans_eq (mul_comm _ _)).continuous
end valuation_subring_data_reduced_basis_valuation

namespace measure_minkowski_constructions.ramification_data_hahn_series_order_ramification
variable {R : ultrafilter_growth_data} {S : ramification_data_hahn_series_order_ramification R} {u : ℕ → ℕ} (P : S.d.ultrafilter_limit_structure_height_and_prime_bounds R.U u S.lam)

abbrev zero_subtype : Type := {n ∈ P.v.B | P.v.atom_2 n = 0}

theorem mv_preserves_zero (g : ideal_saturation_main_theorems) (n : zero_subtype P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.atom_2 n = 0} :=
  ⟨P.matvec_mem_S g _ n.2.1, (P.lub_invariant_under_mv g _).trans n.2.2⟩

instance : MulAction ideal_saturation_main_theorems (zero_subtype P) where
  smul g n := ⟨P.mv g n.1, mv_preserves_zero P g n⟩
  one_smul n := Subtype.ext (by change P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by change P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)

instance : IsIsometricSMul ideal_saturation_main_theorems (zero_subtype P) := ⟨fun g n n' => (P.mv g).isometry n.1 n'.1⟩

def def_from_map (ι : S.X → step_function_structure_entropy_decomposition_determinant P.𝔏) : S.embedding_data_witness_weighted_valuation_2 :=
  haveI := P.v.level_set_is_closed.quasi_convex_implies_geodesic
  { B := zero_subtype P
    ν := fun x => ⟨P.v.scale_selection (ι x), P.v.in_ball _, (P.v.norm_map_lipschitz_and_bilinear_bounds (ι x) (ι x)).2.1⟩
    eval_right_branch := fun x n => P.v.b (ι x) n.1 }

variable {P} {ι : S.X → step_function_structure_entropy_decomposition_determinant P.𝔏} (h : isometry_2 ι) (shift_by_neg_mean : ∀ x, (ι x).shift_by_neg_mean = ι x)
  (val : ∀ (x : S.X) c y, S.homogeneous_eval_membership_relation y x.1 → S.A.cubic_dominated S.lam c y → ι x = P.cls y)

include h shift_by_neg_mean val in
theorem prop_holds_witness_weighted_valuation : (def_from_map P ι).entropy_admissibility := by
  have cont : Continuous ι := (Isometry.of_dist_eq h.dist_preserved).continuous
  have base : ((def_from_map P ι).ν 0).1 = chain_of_boxes.o := by
    change P.v.scale_selection (ι 0) = chain_of_boxes.o
    rw [h.zero_2, P.v.zero_is_origin]
  have cubic_dominated_2 : ∀ (g : ideal_saturation_main_theorems) (x : S.X) c y, S.homogeneous_eval_membership_relation y x.1 → S.A.cubic_dominated S.lam c y →
      ι (g • x) = P.cls fun i => S.A.toadmissible_structure_entropy_decomposition_determinant.map_4 (g i) (y i) := fun g x c y hy sl =>
    val (g • x) c _ (hy.map_4 g).1 (monotonicity_and_action_preservation.filtration_preserved_under_pointwise_group_action sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine continuous_functions_agree_via_filtration (f := fun x => P.v.scale_selection (ι (g • x))) (g := fun x => P.mv g (P.v.scale_selection (ι x)))
      (P.v.nonunit_iff_has_zero_is_continuous.comp (cont.comp (group_action_is_isometry_witness_weighted_valuation g).continuous))
      ((P.mv g).continuous.comp (P.v.nonunit_iff_has_zero_is_continuous.comp cont)) (fun x c y hy sl => ?_) x
    rw [cubic_dominated_2 g x c y hy sl, val x c y hy sl, P.equivariant_linear_map c y g sl]
  · exact (P.v.norm_map_lipschitz_and_bilinear_bounds (ι x) (ι y)).1.trans_eq (by rw [shift_by_neg_mean, shift_by_neg_mean, h.dist_preserved])
  · change dist (P.v.scale_selection (ι x)) ((def_from_map P ι).ν 0).1 = _
    rw [base, P.v.norm_map_distance_to_origin, shift_by_neg_mean, h.norm_from_origin]
  · have := P.v.b_is_additive (ι x) p.1 q.1 t ht
    rwa [← P.v.level_set_is_closed.subtype_geodesic_coercion p q ht] at this
  · change P.v.b (ι x) ((def_from_map P ι).ν 0).1 = 0
    rw [base, P.v.bilinear_form_at_zero]
  · change P.v.b (ι (t • x)) p.1 = t * P.v.b (ι x) p.1
    rw [h.smul, ← P.v.b_scalar_linearity t 0, step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps]
  · refine continuous_functions_agree_via_filtration (f := fun x => P.v.b (ι (g • x)) (P.mv g p.1)) (g := fun x => P.v.b (ι x) p.1)
      ((P.v.continuous_b_in_y (g • p).2.2).comp (cont.comp (group_action_is_isometry_witness_weighted_valuation g).continuous))
      ((P.v.continuous_b_in_y p.2.2).comp cont) (fun x c y hy sl => ?_) x
    rw [cubic_dominated_2 g x c y hy sl, val x c y hy sl, P.b_group_invariance c y g _ sl]
  · have := (P.v.norm_map_lipschitz_and_bilinear_bounds (ι x) (ι y)).2.2.2.2 p.1 q.1 p.2.2 q.2.2
    rw [shift_by_neg_mean, shift_by_neg_mean, h.dist_preserved] at this
    exact (le_abs_self _).trans this
  · have := (P.v.parallelogram_and_inner_product_inequality (ι x) (ι z)).1
    rwa [shift_by_neg_mean, shift_by_neg_mean, h.inner_product_form] at this
  · have := (P.v.parallelogram_and_inner_product_inequality (ι x) (ι x)).2 p.1 p.2.2
    rwa [shift_by_neg_mean, h.norm_from_origin, ← base] at this

include h val in
theorem subadditivity_structure_holds_for_embedding_data : subadditivity_structure u (def_from_map P ι) := by
  classical
  refine ⟨fun x z y y' ρ ρ' c t ξ hy hy' good lim => ?_, fun x z y y' c e hy hy' good n => ?_⟩
  · let G : ℕ → Prop := fun i => (ρ i : ℝ) ≤ c * S.lam i ∧ (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|
    have hG : ∀ᶠ i in (R.U : Filter ℕ), G i := good.mono fun i hi => hi.2.2
    have bound : ∀ i (r : ℕ), (G i → (r : ℝ) ≤ c * S.lam i) → (if G i then r else 0) ≤ ⌈c⌉₊ * S.lam i := by
      intro i r hr
      split_ifs with hi
      · exact_mod_cast (hr hi).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))
      · exact Nat.zero_le _
    obtain ⟨w, hw, approximation_step_frobenius_approximation_convergence, sl, e⟩ := hy.exists_filtration_extension (ρ := fun i => if G i then ρ i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.1) fun i => bound i _ fun hi => hi.1
    obtain ⟨w', hw', extend_indexed_option, sl', e'⟩ := hy'.exists_filtration_extension (ρ := fun i => if G i then ρ' i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.2.1) fun i => bound i _ fun hi => hi.2.1
    have := P.h_entropy_bound_3 ⌈c⌉₊ w w' _ _ (fun i => if G i then t i else 1) ξ
      (fun i => ⟨(sl i).1, (sl' i).1, approximation_step_frobenius_approximation_convergence i, extend_indexed_option i, bound i _ fun hi => hi.1, bound i _ fun hi => hi.2.1, ?_⟩)
      (lim.congr' (hG.mono fun i hi => by simp only [ite_eq_left hi]))
    · change Tendsto _ _ (𝓝 (P.v.b (ι x) (P.v.scale_selection (ι (ξ • z)))))
      rw [h.smul, val x _ w hw sl, val z _ w' hw' sl']
      refine this.congr' ?_
      filter_upwards [hG, e, e'] with i hi e e'
      simp only [ite_eq_left hi, e, e']
    · split_ifs with hi
      exacts [hi.2.2, by simp]
  · obtain ⟨w, hw, -, sl, e₁⟩ := hy.exists_filtration_extension (c := c) (good.mono fun i hi => hi.1) fun i => le_rfl
    obtain ⟨w', hw', -, sl', e₂⟩ := hy'.exists_filtration_extension (c := c) (good.mono fun i hi => hi.2.1) fun i => le_rfl
    change P.v.b (ι x) n.1 + P.v.b (ι z) n.1 - e ≤ P.v.b (ι (x ⊞ z)) n.1
    rw [h.box, val x _ w hw sl, val z _ w' hw' sl']
    refine P.cubic_dominated_unique c w w' e sl sl' ?_ n.1 n.2.1 n.2.2
    filter_upwards [good, e₁, e₂] with i hi e₁ e₂
    rw [e₁, e₂]
    exact hi.2.2
end measure_minkowski_constructions.ramification_data_hahn_series_order_ramification

end entropy_decomposition_determinant
