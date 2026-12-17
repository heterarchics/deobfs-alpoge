module

public import Proofs.filtration_step_bound
public import Proofs.modular_action_structure

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace filtration_discrepancy_bounds
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

section Closed
variable {T : ring_like_structure_on_relation} {ρ : Type} [Fintype ρ]

theorem valuation_preserves_cone (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) : U.mod_index v ∈ T.C ρ := T.map_preserves _ U h

theorem pow_in_class : T.o ∈ T.C Unit := by
  have h : T.o.pow Unit ∈ T.C Unit := ring_like_structure_on_relation.pow_in_class
  rwa [sub_pow_unit_eq_id] at h

theorem transform_commutes_with (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) :
    T.power_sum_product_bound t (U.mod_index v) = (T.power_sum_product_bound t U).mod_index v := ring_like_structure_on_relation.shift_map_shift_lift_convexity t _ h

theorem rel_shift_decomposition {P P' V : T.Sub ρ} (hP : T.is_admissible_sub P) (hP' : T.is_admissible_sub P') (hV : V ∈ T.C ρ) (hVo : V ≤ T.o.pow ρ)
    {φ ϑ : ℝ} (hφ : 0 ≤ φ) (h_threshold_pos : 0 ≤ ϑ) : T.rel P' (T.shift_join ϑ (P ⊔ V)) =
      T.rel (T.power_sum_product_bound φ P') (P ⊔ (T.power_sum_product_bound φ V ⊔ T.power_sum_product_bound (φ + ϑ) (T.o.pow ρ))) := by
  have ho : T.o.pow ρ ∈ T.C ρ := ring_like_structure_on_relation.pow_in_class
  have h_power_in_span := T.power_in_span ϑ _ ho
  have prime_lift : P ⊔ V ∈ T.C ρ := (T.C ρ).sup_mem hP.1 hV
  have hX : T.power_sum_product_bound φ V ⊔ T.power_sum_product_bound (φ + ϑ) (T.o.pow ρ) ≤ T.power_sum_product_bound φ (T.o.pow ρ) :=
    sup_le ((ring_like_structure_on_relation.shift_le_iff φ hV ho).2 hVo) (ring_like_structure_on_relation.shift_antitone_in_t (by linarith) ho)
  have e : (P ⊔ (T.power_sum_product_bound φ V ⊔ T.power_sum_product_bound (φ + ϑ) (T.o.pow ρ))) ⊓ T.power_sum_product_bound φ (T.o.pow ρ) = T.power_sum_product_bound φ (T.shift_join ϑ (P ⊔ V)) := by
    rw [sup_comm P, sup_inf_assoc_of_le _ hX, hP.2.2 φ hφ, ring_like_structure_on_relation.shift_join, ring_like_structure_on_relation.shift_sup_x φ prime_lift h_power_in_span,
      ring_like_structure_on_relation.shift_sup_x φ hP.1 hV, ring_like_structure_on_relation.sum_le_exp_ge_two φ ϑ ho]
    ac_rfl
  have hle : T.power_sum_product_bound φ P' ≤ T.power_sum_product_bound φ (T.o.pow ρ) := (ring_like_structure_on_relation.shift_le_iff φ hP'.1 ho).2 hP'.2.1
  have h_ball_bound : T.shift_join ϑ (P ⊔ V) ∈ T.C ρ := (T.C ρ).sup_mem prime_lift h_power_in_span
  rw [← ring_like_structure_on_relation.rel_scaled_by_t φ hP'.1 h_ball_bound, ← e]
  refine T.todistance_structure_entropy_decomposition_determinant.rel_eq_of_inf_eq ?_
  rw [inf_comm _ (T.power_sum_product_bound φ (T.o.pow ρ)), ← inf_assoc, inf_eq_left.2 hle]

def low {n : ℕ} (P : T.Sub ρ) (V : Fin n → T.Sub ρ) (ϑ : ℝ) : T.Sub ρ :=
  (P ⊔ Finset.univ.sup fun i : Fin n => T.power_sum_product_bound (ϑ * ((i : ℕ) + 1)) (V i)) ⊔ T.power_sum_product_bound (ϑ * (n + 1)) (T.o.pow ρ)

theorem sum_rel_bounded_by_low_filtration_discrepancy_bounds_2 {n : ℕ} {P : ℕ → T.Sub ρ} {V : Fin n → T.Sub ρ} (hP : ∀ k, T.is_admissible_sub (P k))
    (mono : ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV : ∀ i, V i ∈ T.C ρ) (v_dvd_p : ∀ i : Fin n, V i ≤ P (i + 1))
    {ϑ : ℝ} (h_threshold_pos : 0 ≤ ϑ) {B : T.Sub ρ} (hB : ∀ k ≤ n, T.power_sum_product_bound (ϑ * k) (P k) ≤ B) :
    ∑ i : Fin n, T.rel (P (i + 1)) (T.shift_join ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho : T.o.pow ρ ∈ T.C ρ := ring_like_structure_on_relation.pow_in_class
  have hVo : ∀ i, V i ≤ T.o.pow ρ := fun i => (v_dvd_p i).trans (hP _).2.1
  set N := low (P 0) V ϑ with hN
  let A : ℕ → T.Sub ρ := fun k => N ⊔ (Finset.range (k + 1)).sup fun i => T.power_sum_product_bound (ϑ * i) (P i)
  have hA : Monotone A := fun k k' h =>
    sup_le_sup_left (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))) N
  have up : ∀ i : Fin n, A i ≤ P i ⊔ (T.power_sum_product_bound (ϑ * ((i : ℕ) + 1)) (V i) ⊔
      T.power_sum_product_bound (ϑ * ((i : ℕ) + 1) + ϑ) (T.o.pow ρ)) := fun i => by
    have tail_span : ∀ m : ℕ, (i : ℕ) < m → T.power_sum_product_bound (ϑ * (m + 1)) (T.o.pow ρ) ≤ T.power_sum_product_bound (ϑ * ((i : ℕ) + 1) + ϑ) (T.o.pow ρ) :=
      fun m hm => ring_like_structure_on_relation.shift_antitone_in_t (by
        have : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hm
        nlinarith) ho
    refine sup_le (sup_le (sup_le (le_sup_of_le_left (mono 0 i i.1.zero_le i.2.le)) (Finset.sup_le fun k _ => ?_))
      (le_sup_of_le_right (le_sup_of_le_right (tail_span n i.2)))) (Finset.sup_le fun k hk => le_sup_of_le_left ?_)
    · rcases lt_trichotomy k i with h | rfl | h
      · exact le_sup_of_le_left ((T.pow_le_pow_of_le_exponent_algebraic_independence_heights_3 _ (by positivity) _ (hV k)).trans ((v_dvd_p k).trans (mono _ _ h i.2.le)))
      · exact le_sup_of_le_right le_sup_left
      · exact le_sup_of_le_right (le_sup_of_le_right (((ring_like_structure_on_relation.shift_le_iff _ (hV k) ho).2 (hVo k)).trans (tail_span k h)))
    · exact (T.pow_le_pow_of_le_exponent_algebraic_independence_heights_3 _ (by positivity) _ (hP k).1).trans
        (mono k i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) i.2.le)
  have term : ∀ i : Fin n, T.rel (P (i + 1)) (T.shift_join ϑ (P i ⊔ V i)) ≤ T.rel (A (i + 1)) (A i) := fun i => by
    rw [rel_shift_decomposition (hP i) (hP (i + 1)) (hV i) (hVo i) (φ := ϑ * ((i : ℕ) + 1)) (by positivity) h_threshold_pos]
    refine (T.todistance_structure_entropy_decomposition_determinant.rel_antimono_right _ (up i)).trans (T.todistance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_2 (le_sup_of_le_right ?_) _)
    have h := Finset.le_sup (f := fun k : ℕ => T.power_sum_product_bound (ϑ * k) (P k)) (Finset.self_mem_range_succ (i + 1))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  calc _ ≤ ∑ i : Fin n, T.rel (A (i + 1)) (A i) := Finset.sum_le_sum fun i _ => term i
    _ = T.rel (A n) (A 0) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => T.rel (A (i + 1)) (A i)), rel_telescoping_monotone T.todistance_structure_entropy_decomposition_determinant hA]
    _ ≤ T.rel (N ⊔ B) N := (T.todistance_structure_entropy_decomposition_determinant.rel_antimono_right _ le_sup_left).trans <| T.todistance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_2
      (sup_le_sup_left (Finset.sup_le fun k hk => hB k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) N) N
    _ = _ := T.todistance_structure_entropy_decomposition_determinant.rel_join_left B N

theorem valuation_sub_multiplicative {M : finite_strict_complete_distance.{0} ℚ} (b : sub_module_morphism_entropy_decomposition_determinant M T) (v : ρ → ℤ) (U : M.Sub Unit) :
    (b.d_minus U).mod_index v ≤ b.d_minus (U.mod_index fun j => (v j : ℚ)) := b.map (Matrix.of fun j _ => v j) U
end Closed

variable {Z : normalization_structure} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.modular_action_structure ℓ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem z_function_decomposition {s : graded_system pair_index_type_entropy_decomposition_determinant ρ κ} (hs : s.good_hypotheses path_2.exact_normal_structure) : Z.J s = integrated_counting_function s.v (fun i => Z.F (s.x i)) s.β :=
  (Z.rep.deg s hs).symm.trans (integral_equiv_reindex Z.F s)

include hℓ in
theorem integral_exists_in_L {s : graded_system pair_index_type_entropy_decomposition_determinant ρ κ} (hs : s.good_hypotheses path_2.exact_normal_structure) : ∃ B : D.R.T.Sub ρ,
    (∀ a, D.R.T.power_sum_product_bound (-a) (D.T_structure_bundle.d_minus (scaled_y0_plus_theta s.v (fun i => Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (matrix_image s.v fun i => D.R.T.power_sum_product_bound (-s.β i) (D.R.U (s.x i))) = ENNReal.ofReal (Z.J s - Z.Δ ℓ s) := by
  have ratio_le_sum_cross : has_standard_column_property s.v := hs.2
  have hrk : (fun a => D.R.T.rank_in_subset (D.T_structure_bundle.d_minus (scaled_y0_plus_theta s.v (fun i => Z.F (s.x i)) s.β a)) -
      if a < 0 then (Fintype.card ρ : ℝ) else 0) = counting_function_with_offset s.v (fun i => Z.F (s.x i)) s.β :=
    funext fun a => by rw [step_count_formula, (D.T_structure_bundle.pure _).2]
  obtain ⟨B, h_alg_indep_basis, hB, hvol⟩ := ring_like_structure_on_relation.exists_lub_full_integral
    (A := fun a => D.T_structure_bundle.d_minus (scaled_y0_plus_theta s.v (fun i => Z.F (s.x i)) s.β a)) (fun a => (D.T_structure_bundle.pure _).1)
    (fun _ _ h => D.T_structure_bundle.d_minus.monotone (antitone_of_weighted_step_bound s.v (fun i => Z.F (s.x i)) s.β h))
    (by rw [hrk]; exact integrable_weighted_sum Z.rep.mass ratio_le_sum_cross _ _)
  have homogeneous_poly_norm_bound_variety_ideal_tools := fun a => hB.2.1 _ ⟨a, rfl⟩
  have h_intro_127 : ∀ i, D.R.U (s.x i) ∈ D.R.T.L Unit := fun i => D.R.unit_in_M (hs.1 i)
  have hn := D.R.T.tonorm_structure_entropy_decomposition_determinant.span_target_in_B (integer_matrix_condition_implies ratio_le_sum_cross) fun i => ring_like_structure_on_relation.eval_of_le_member_in_le (-s.β i) (h_intro_127 i)
  have hle : (matrix_image s.v fun i => D.R.T.power_sum_product_bound (-s.β i) (D.R.U (s.x i))) ≤ B := sup_column_spans_le fun i => by
    have hU := D.R.T.pointwise_bound _ (h_intro_127 i)
    have hsup := D.R.rate_range_dense_in_dual is_closed_entropy_decomposition_determinant_3 (Z.model.prime_power_valuation_bound hℓ).f_is_additive (Z.delta_satisfies_condition_modular_action_jacobian_2 hℓ D.R) (hs.1 i)
    have hB' := D.R.T.power_in_span (s.β i) _ hB.1
    have h₁ : D.R.U (s.x i) ≤ D.R.U (s.x i) ⊓ (D.R.T.power_sum_product_bound (s.β i) B).reindex_T (Matrix.of fun j _ => s.v j i) := by
      refine hsup.2.2 _ (D.R.T.inf_map_2 _ _ hU _ hB') ?_
      rintro _ ⟨a, rfl⟩
      refine le_inf (hsup.2.1 _ ⟨a, rfl⟩) (sub_map_le_iff_le_comap.1 ?_)
      have hb := (D.T_structure_bundle.pure ((Z.F (s.x i)).step a)).1.1
      have hS := (D.T_structure_bundle.pure (scaled_y0_plus_theta s.v (fun i => Z.F (s.x i)) s.β (a + s.β i))).1.1
      have h₂ : (D.T_structure_bundle.d_minus ((Z.F (s.x i)).step a)).mod_index (fun j => s.v j i) ≤
          D.T_structure_bundle.d_minus (scaled_y0_plus_theta s.v (fun i => Z.F (s.x i)) s.β (a + s.β i)) := by
        refine (valuation_sub_multiplicative D.T_structure_bundle _ _).trans (D.T_structure_bundle.d_minus.monotone ?_)
        simpa only [add_sub_cancel_right] using step_bound_le_weighted_sum s.v (fun i => Z.F (s.x i)) s.β (a + s.β i) i
      calc mod_index (fun j => s.v j i) (D.R.T.power_sum_product_bound (-a) (D.R.upper_set (s.x i) a))
          = D.R.T.power_sum_product_bound (-a) ((D.T_structure_bundle.d_minus ((Z.F (s.x i)).step a)).mod_index fun j => s.v j i) := by
            rw [transform_commutes_with _ _ hb, D.uniform_avg_eq_upper _ _ (hs.1 i)]
        _ ≤ D.R.T.power_sum_product_bound (-a) (D.T_structure_bundle.d_minus (scaled_y0_plus_theta s.v (fun i => Z.F (s.x i)) s.β (a + s.β i))) :=
            (ring_like_structure_on_relation.shift_le_iff _ (valuation_preserves_cone _ hb) hS).2 h₂
        _ = D.R.T.power_sum_product_bound (s.β i) (D.R.T.power_sum_product_bound (-(a + s.β i)) _) := by
            rw [← ring_like_structure_on_relation.sum_le_exp_ge_two _ _ hS]
            congr 1
            ring
        _ ≤ _ := (ring_like_structure_on_relation.shift_le_iff _ (D.R.T.power_in_span _ _ hS) hB.1).2 (homogeneous_poly_norm_bound_variety_ideal_tools _)
    have h₃ : (D.R.U (s.x i)).mod_index (fun j => s.v j i) ≤ D.R.T.power_sum_product_bound (s.β i) B := sub_map_le_iff_le_comap.2 (h₁.trans inf_le_right)
    rw [← transform_commutes_with _ _ hU]
    refine ((ring_like_structure_on_relation.shift_le_iff _ (valuation_preserves_cone _ hU) hB').2 h₃).trans_eq ?_
    rw [← ring_like_structure_on_relation.sum_le_exp_ge_two _ _ hB.1, neg_add_cancel, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hB.1]
  refine ⟨B, homogeneous_poly_norm_bound_variety_ideal_tools, ?_⟩
  have hidx := ring_like_structure_on_relation.as_difference_of_potential h_alg_indep_basis hn
  rw [ring_like_structure_on_relation.top_index, D.R.T.rel_eq_zero_of_le_modular_lattice_metric hle, ENNReal.toReal_zero, sub_zero, D.R.value s hs, hvol, hrk, ← integrated_counting_function,
    ← z_function_decomposition hs] at hidx
  have hfin := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨(D.R.T.fin B h_alg_indep_basis).1, (D.R.T.fin _ hn).2⟩) (D.R.T.todistance_structure_entropy_decomposition_determinant.rel_triangle_inequality_modular_lattice_metric_3 _ _ _)
  rw [← hidx, ENNReal.ofReal_toReal hfin]

end filtration_discrepancy_bounds
end entropy_decomposition_determinant
