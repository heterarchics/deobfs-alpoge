module
public import Proofs.isometry_distance_preservation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant
open normed_smul_metric_space

namespace theory_with_continuous_lub
variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏)

theorem valuation_one_implies_continuity : Continuous v.nonunit_iff_valuation_lt_one :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
    simpa using (v.g_lipschitz_and_bilinear_bound y y').1.trans (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist v.sub_unit_trivial y y')).continuous

theorem lipschitz_bound_b_two_variables (y y' : step_function_structure_entropy_decomposition_determinant 𝔏) {n} (hn : v.atom_2 n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n chain_of_boxes.o := by
  have key := (v.g_lipschitz_and_bilinear_bound y y').2.2.2.2 n chain_of_boxes.o hn v.rank_zero_eq_zero
  simp only [v.b_at_origin_is_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist v.sub_unit_trivial y y') dist_nonneg)

theorem continuity_of_b_in_y {n} (hn : v.atom_2 n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n chain_of_boxes.o) fun y y' => by
    simpa only [Real.dist_eq, mul_comm] using v.lipschitz_bound_b_two_variables y y' hn).continuous
end theory_with_continuous_lub

namespace measure_minkowski_constructions.mirror_pair_structure
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {u : ℕ → ℕ} (P : S.d.ultrafilter_limit_structure_height_and_prime_bounds R.U u S.lam)

abbrev zero_subtype : Type := {n ∈ P.v.B | P.v.atom_2 n = 0}

theorem mv_preserves_zero (g : ideal_saturation_main_theorems) (n : zero_subtype P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.atom_2 n = 0} :=
  ⟨P.matvec_mem_S g _ n.2.1, (P.lub_invariant_under_mv g _).trans n.2.2⟩

instance : MulAction ideal_saturation_main_theorems (zero_subtype P) where
  smul g n := ⟨P.mv g n.1, mv_preserves_zero P g n⟩
  one_smul n := Subtype.ext (by show P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by show P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)

instance : IsIsometricSMul ideal_saturation_main_theorems (zero_subtype P) :=
  ⟨fun g => Isometry.of_dist_eq fun n m => (P.mv g).dist_eq n.1 m.1⟩

def def_from_map (ι : S.X → step_function_structure_entropy_decomposition_determinant P.𝔏) : S.embedding_data_witness_weighted_valuation_2 :=
  haveI := P.v.level_set_zero_is_nonempty.L_is_katet_metric_space
  { B := zero_subtype P
    ν := fun x => ⟨P.v.nonunit_iff_valuation_lt_one (ι x), P.v.g_maps_into_B _, (P.v.g_lipschitz_and_bilinear_bound (ι x) (ι x)).2.1⟩
    eval_right_branch := fun x n => P.v.b (ι x) n.1 }

variable {P} {ι : S.X → step_function_structure_entropy_decomposition_determinant P.𝔏} (h : isometry_2 ι) (is_rat_of : ∀ x, (ι x).is_rat_of = ι x)
  (val : ∀ (x : S.X) c y, S.structure_lt_m y x.1 → S.A.cubic_dominated_by_u_approximate_embedding_pairing S.lam c y → ι x = P.cls y)

include h is_rat_of val in
theorem property_witness_weighted_valuation_2 : (def_from_map P ι).entropy_admissibility := by
  have h_cont_diff_2 : Continuous ι := (Isometry.of_dist_eq h.preserves_distance_isometry_preservation).continuous
  have card_fin_m_fintype {x : S.X} {c y} (g : ideal_saturation_main_theorems) (hy : S.structure_lt_m y x.1) (sl : S.A.cubic_dominated_by_u_approximate_embedding_pairing S.lam c y) :
      ι (g • x) = P.cls fun i => S.A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear (g i) (y i) :=
    val (g • x) c _ (structure_lt_m.map_submodule_by_linear hy g).1 (monotonicity_and_action_preservation.action_preserves_bound_monotonicity_and_action_preservation sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine continuous_functions_agree (f := fun x => P.v.nonunit_iff_valuation_lt_one (ι (g • x))) (g := fun x => P.mv g (P.v.nonunit_iff_valuation_lt_one (ι x)))
      (P.v.valuation_one_implies_continuity.comp (h_cont_diff_2.comp (scalar_action_is_isometry g).continuous))
      ((P.mv g).continuous.comp (P.v.valuation_one_implies_continuity.comp h_cont_diff_2)) (fun x c y hy sl => ?_) x
    simp only [card_fin_m_fintype g hy sl, val x c y hy sl, P.equivariant_linear_map c y g sl]
  · show dist (P.v.nonunit_iff_valuation_lt_one (ι x)) (P.v.nonunit_iff_valuation_lt_one (ι y)) ≤ dist x y
    exact (P.v.g_lipschitz_and_bilinear_bound _ _).1.trans_eq (by rw [is_rat_of, is_rat_of, h.preserves_distance_isometry_preservation])
  · show dist (P.v.nonunit_iff_valuation_lt_one (ι x)) (P.v.nonunit_iff_valuation_lt_one (ι 0)) = p_adic_norm_formula x
    rw [h.integrable_zero_2, P.v.norm_zero_eq_zero_integer_to_real_norm_bounds, P.v.dist_projection_to_origin_eq_norm, is_rat_of, h.p_adic_norm_formula]
  · have key := P.v.bilinear_form_is_continuous (ι x) p.1 q.1 t ht
    rwa [← P.v.level_set_zero_is_nonempty.geodesic_in_subtype_eq_geodesic p q ht] at key
  · show P.v.b (ι x) (P.v.nonunit_iff_valuation_lt_one (ι 0)) = 0
    rw [h.integrable_zero_2, P.v.norm_zero_eq_zero_integer_to_real_norm_bounds, P.v.b_at_origin_is_zero]
  · show P.v.b (ι (t • x)) p.1 = t * P.v.b (ι x) p.1
    rw [h.smul, ← P.v.b_scales_linearly t 0, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
  · refine continuous_functions_agree (f := fun x => P.v.b (ι (g • x)) (P.mv g p.1)) (g := fun x => P.v.b (ι x) p.1)
      ((P.v.continuity_of_b_in_y ((P.lub_invariant_under_mv g _).trans p.2.2)).comp (h_cont_diff_2.comp (scalar_action_is_isometry g).continuous))
      ((P.v.continuity_of_b_in_y p.2.2).comp h_cont_diff_2) (fun x c y hy sl => ?_) x
    simp only [card_fin_m_fintype g hy sl, val x c y hy sl, P.field_ext_b_invariant c y g p.1 sl]
  · have key := le_of_abs_le ((P.v.g_lipschitz_and_bilinear_bound (ι x) (ι y)).2.2.2.2 p.1 q.1 p.2.2 q.2.2)
    rwa [is_rat_of, is_rat_of, h.preserves_distance_isometry_preservation] at key
  · have key := (P.v.inner_product_and_distance_inequality (ι x) (ι z)).1
    rwa [is_rat_of, is_rat_of, h.fin_sum_inclusion] at key
  · have key := (P.v.inner_product_and_distance_inequality (ι x) (ι x)).2 p.1 p.2.2
    show dist p.1 (P.v.nonunit_iff_valuation_lt_one (ι x)) ^ 2 ≤ dist p.1 (P.v.nonunit_iff_valuation_lt_one (ι 0)) ^ 2 + p_adic_norm_formula x ^ 2 - 2 * P.v.b (ι x) p.1
    rw [is_rat_of] at key
    rwa [h.integrable_zero_2, P.v.norm_zero_eq_zero_integer_to_real_norm_bounds, ← h.p_adic_norm_formula]

private theorem structure_lt_m.truncation_preserves_convergence {x : S.weighted_l1_ball} {y : ℕ → S.A.M.F} (hy : S.structure_lt_m y x) {ρ : ℕ → ℕ} {c : ℝ}
    (ev : ∀ᶠ i in (R.U : Filter ℕ), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (ρ i) ∧ (ρ i : ℝ) ≤ c * S.lam i) :
    ∃ w, S.structure_lt_m w x ∧ (∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (w i) (min (ρ i) (⌈c⌉₊ * S.lam i))) ∧ S.A.cubic_dominated_by_u_approximate_embedding_pairing S.lam ⌈c⌉₊ w ∧
      ∀ᶠ i in (R.U : Filter ℕ), w i = y i ∧ min (ρ i) (⌈c⌉₊ * S.lam i) = ρ i := by
  have eq : ∀ᶠ i in (R.U : Filter ℕ), min (ρ i) (⌈c⌉₊ * S.lam i) = ρ i := ev.mono fun i hi => by
    refine min_eq_left (Nat.cast_le (α := ℝ).1 ?_)
    push_cast
    exact hi.2.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))
  obtain ⟨w, hw, lw, swap_flag, embed_torsion⟩ := hy.modify_sequence_preserving_bound (ρ := fun i => min (ρ i) (⌈c⌉₊ * S.lam i)) (c := ⌈c⌉₊)
    ((ev.and eq).mono fun i hi => by rw [hi.2]; exact hi.1.1) fun i => min_le_right _ _
  exact ⟨w, hw, lw, swap_flag, embed_torsion.and eq⟩

include h val in
theorem property_witness_weighted_valuation_3 : height_pairing_axioms u (def_from_map P ι) := by
  refine ⟨fun x z y y' ρ ρ' c t ξ hy hy' ev ht => ?_, fun x z y y' c e hy hy' ev n => ?_⟩
  · obtain ⟨w, hw, lw, swap_flag, embed_torsion⟩ := hy.truncation_preserves_convergence (ev.mono fun i hi => ⟨hi.1, hi.2.2.1⟩)
    obtain ⟨w', hw', lw', h_log_house_bound_2, w_prime_eq⟩ := hy'.truncation_preserves_convergence (ev.mono fun i hi => ⟨hi.2.1, hi.2.2.2.1⟩)
    let t₁ : ℕ → ℚ := fun i => if 1 ≤ |t i| then t i else 1
    have etale_and_subring : ∀ᶠ i in (R.U : Filter ℕ), t₁ i = t i := ev.mono fun i hi => by simp [t₁, hi.2.2.2.2]
    have one (i : ℕ) : 1 ≤ |t₁ i| := by
      by_cases hi : 1 ≤ |t i| <;> simp [t₁, hi]
    have lim := P.h_entropy_bound_3 ⌈c⌉₊ w w' _ _ t₁ ξ
      (fun J => ⟨(swap_flag J).1, (h_log_house_bound_2 J).1, lw J, lw' J, min_le_right _ _, min_le_right _ _, one J⟩)
      (ht.congr' (etale_and_subring.mono fun i hi => by simp only [hi]))
    rw [← val x _ w hw swap_flag, ← val z _ w' hw' h_log_house_bound_2, ← h.smul] at lim
    refine lim.congr' ((embed_torsion.and (w_prime_eq.and etale_and_subring)).mono fun i hi => ?_)
    simp only [hi.1.1, hi.1.2, hi.2.1.1, hi.2.1.2, hi.2.2]
  · obtain ⟨w, hw, -, swap_flag, embed_torsion⟩ := hy.modify_sequence_preserving_bound (ρ := fun i => c * S.lam i) (ev.mono fun i hi => hi.1) fun _ => le_rfl
    obtain ⟨w', hw', -, h_log_house_bound_2, w_prime_eq⟩ := hy'.modify_sequence_preserving_bound (ρ := fun i => c * S.lam i) (ev.mono fun i hi => hi.2.1) fun _ => le_rfl
    have key := P.cubic_dominated_unique c w w' e swap_flag h_log_house_bound_2
      ((ev.and (embed_torsion.and w_prime_eq)).mono fun i hi => by rw [hi.2.1, hi.2.2]; exact hi.1.2.2) n.1 n.2.1 n.2.2
    rwa [← val x c w hw swap_flag, ← val z c w' hw' h_log_house_bound_2, ← h.box] at key
end measure_minkowski_constructions.mirror_pair_structure

end entropy_decomposition_determinant
