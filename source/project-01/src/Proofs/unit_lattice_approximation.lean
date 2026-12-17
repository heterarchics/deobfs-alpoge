module

public import Proofs.continuous_lub_selection
public import Proofs.valuation_lattice_convexity
public import Proofs.telescoping_integral_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

namespace ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {A B n : T.Sub Unit}

theorem rel_finite_for_unit_elements (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : T.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin A hA).1, (T.fin B hB).2⟩) (T.rel_triangle_inequality_modular_lattice_metric_3 A _ B)

theorem antisymmetry_via_relation (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) (h : A ≤ B)
    (ratio_le_sum_cross : T.tonorm_structure_entropy_decomposition_determinant.atom_2 B ≤ T.tonorm_structure_entropy_decomposition_determinant.atom_2 A) : A = B := by
  have le : (⟨A, hA⟩ : T.L Unit) ≤ ⟨B, hB⟩ := h
  exact congrArg Subtype.val (le.eq_or_lt.resolve_right fun lt => (T.rank_strictMono_x Unit lt).not_ge ratio_le_sum_cross)

theorem le_of_rel_le_all_eps (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) : A ≤ B := by
  refine T.strict ((ENNReal.toReal_eq_zero_iff _).1 ?_ |>.resolve_right hfin)
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using h ε hε) ENNReal.toReal_nonneg

theorem shift_relation_value (hn : n ∈ T.L Unit) {ε : ℝ} (hε : 0 ≤ ε) : (T.rel (T.power_sum_product_bound (-ε) n) n).toReal = ε := by
  have hC := T.pointwise_bound _ hn
  have le : n ≤ T.power_sum_product_bound (-ε) n := (shift_zero_eq_id_shift_lift_convexity hC).ge.trans (shift_antitone_in_t (by linarith) hC)
  have := as_difference_of_potential (eval_of_le_member_in_le (-ε) hn) hn
  rw [top_index, T.rel_eq_zero_of_le_modular_lattice_metric le, eval_shifts_degree_by_card _ hn] at this
  simpa using this

theorem approximation_from_below (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.power_sum_product_bound (-ε) n) : A ≤ n := by
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.power_sum_product_bound (-ε) n) n := fun ε hε =>
    (T.rel_triangle_inequality_modular_lattice_metric_3 A _ n).trans (by rw [T.rel_eq_zero_of_le_modular_lattice_metric (h ε hε), zero_add])
  have fin := fun ε => rel_finite_for_unit_elements (eval_of_le_member_in_le (-ε) hn) hn
  exact le_of_rel_le_all_eps (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε =>
    (ENNReal.toReal_mono (fin ε) (key ε hε)).trans (shift_relation_value hn hε.le).le

theorem bounded_height_number_field_conditions.power_sum_product_bound {φ : ℝ} (h : T.bounded_height_number_field_conditions n φ) (hn : n ∈ T.C Unit) (t : ℝ) : T.bounded_height_number_field_conditions (T.power_sum_product_bound t n) (φ + |t|) := by
  have ho := fun s => T.power_in_span s _ (zero_in_cone (T := T))
  constructor
  · refine (shift_antitone_in_t (show t + φ ≤ _ by linarith [le_abs_self t]) zero_in_cone).trans ?_
    rw [sum_le_exp_ge_two _ _ zero_in_cone]
    exact (shift_le_iff t (ho _) hn).2 h.1
  · refine le_trans ?_ (shift_antitone_in_t (show _ ≤ t + -φ by linarith [neg_abs_le t]) zero_in_cone)
    rw [sum_le_exp_ge_two _ _ zero_in_cone]
    exact (shift_le_iff t hn (ho _)).2 h.2
end ring_like_structure_on_relation

namespace surjective_valuation_structure
variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : surjective_valuation_structure 𝔏) {y : step_function_structure_entropy_decomposition_determinant 𝔏} {R φ δ : ℝ}

theorem exists_large_M_bound (hy : y.bounded_support_step R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.power_sum_product_bound (-β) (v.d_minus (y.step β)) ≤ n) : (v.step_function_map y).pt.1 ≤ n := by
  refine ring_like_structure_on_relation.le_of_rel_le_all_eps (ring_like_structure_on_relation.rel_finite_for_unit_elements (v.step_function_map y).pt.2 hn) fun δ hδ => ?_
  have le : (v.step_function_map (y.is_unit_modulation δ 0 hδ)).pt.1 ≤ n := by
    refine (v.range_finite_x _ (hy.round_step_finite_range hδ)).2 ?_
    rintro _ ⟨β, rfl⟩
    exact ((ring_like_structure_on_relation.shift_le_iff _ (v.pure _).1 (v.pure _).1).2 (v.d_minus.mono (step_function_structure_entropy_decomposition_determinant.step_round_le_step y hδ β))).trans (h β)
  have h₁ : v.T.rel (v.step_function_map y).pt.1 n ≤ v.T.rel (v.step_function_map y).pt.1 (v.step_function_map (y.is_unit_modulation δ 0 hδ)).pt.1 :=
    (v.T.rel_triangle_inequality_modular_lattice_metric_3 _ _ n).trans (by rw [v.T.rel_eq_zero_of_le_modular_lattice_metric le, add_zero])
  have h₂ := v.embedding_is_lipschitz_one.dist_le_mul y (y.is_unit_modulation δ 0 hδ)
  have h₃ := step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound (θ := 0) hδ y
  rw [v.sub_unit_has_trivial_valuation, Real.sqrt_one, mul_one] at h₃
  rw [NNReal.coe_one, one_mul] at h₂
  exact (ENNReal.toReal_mono (ring_like_structure_on_relation.rel_finite_for_unit_elements (v.step_function_map y).pt.2 (v.step_function_map _).pt.2) h₁).trans
    ((ring_like_structure_on_relation.rel_bounded_by_dist _ _).trans (h₂.trans h₃))

theorem b_lipschitz_in_y_continuous_lub_embedding_2 (y y' : step_function_structure_entropy_decomposition_determinant 𝔏) {n} (h0 : v.atom_2 n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n chain_of_boxes.o := by
  have h := (v.norm_map_lipschitz_and_bilinear_bounds y y').2.2.2.2 n chain_of_boxes.o h0 v.rank_of_zero_is_zero
  rw [v.bilinear_form_at_zero, v.bilinear_form_at_zero, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (step_function_structure_entropy_decomposition_determinant.dist_round_le_two_dist v.sub_unit_has_trivial_valuation y y') dist_nonneg)

theorem b_lipschitz_in_n_continuous_lub_embedding_2 (y : step_function_structure_entropy_decomposition_determinant 𝔏) {n n'} (h0 : v.atom_2 n = 0) (k_nonneg_2 : v.atom_2 n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * hermitian_norm y * dist n n' := by
  have zero : ∀ n, v.b 0 n = 0 := fun n => by simpa using v.b_scalar_linearity 0 0 0 n
  have h := (v.norm_map_lipschitz_and_bilinear_bounds y 0).2.2.2.2 n n' h0 k_nonneg_2
  rw [zero, zero, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (step_function_structure_entropy_decomposition_determinant.dist_round_le_two_dist v.sub_unit_has_trivial_valuation y 0) dist_nonneg)

theorem eval_bot_eq_zero (n : v.T.tonorm_structure_entropy_decomposition_determinant.X) : v.T.limit_under_at_top_def (v.d_minus ⊥) n.pt.1 = 0 := by
  rw [v.lattice_map_bot_is_bot, ring_like_structure_on_relation.limit_of_bottom_is_zero n.pt.2]

theorem eval_top_eq_zero_when_vanishes {n : v.T.tonorm_structure_entropy_decomposition_determinant.X} (h0 : v.atom_2 n = 0) : v.T.limit_under_at_top_def (v.d_minus ⊤) n.pt.1 = 0 := by
  have := ring_like_structure_on_relation.limit_of_full_space (ι := Unit) n.pt.2
  rw [ring_like_structure_on_relation.sub_pow_unit_eq_id] at this
  rw [v.colon_top_eq_top, this]
  exact mul_eq_zero_of_right _ h0

theorem eval_difference_bound {n : v.T.tonorm_structure_entropy_decomposition_determinant.X} (hb : v.T.bounded_height_number_field_conditions n.pt.1 φ) {S S' : 𝔏} (h : S ≤ S') :
    |v.T.limit_under_at_top_def (v.d_minus S') n.pt.1 - v.T.limit_under_at_top_def (v.d_minus S) n.pt.1| ≤ φ * (val S' - val S) := by
  rw [← v.h_rank_eq_val, ← v.h_rank_eq_val]
  exact ring_like_structure_on_relation.bounded_difference_under_order (v.pure S) (v.pure S') (v.d_minus.mono h) n.pt.2 hb

theorem riemann_sum_approximation_bound (hy : y.bounded_support_step R) (hδ : 0 < δ) (hφ : 0 ≤ φ) {n : v.T.tonorm_structure_entropy_decomposition_determinant.X} (h0 : v.atom_2 n = 0)
    (hb : v.T.bounded_height_number_field_conditions n.pt.1 φ) {C : ℤ → 𝔏} (low : ∀ i : ℤ, y.step ((i + 1 : ℤ) * δ) ≤ C i)
    (high : ∀ i : ℤ, C i ≤ y.step (i * δ)) {K : ℕ} (hK : R + δ ≤ K * δ) :
    |v.b y n - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limit_under_at_top_def (v.d_minus (C i)) n.pt.1| ≤
      δ * (2 * dist n chain_of_boxes.o + φ) := by
  have h₁ := v.b_lipschitz_in_y_continuous_lub_embedding_2 y (y.is_unit_modulation δ 0 hδ) h0
  have h₂ := step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound (θ := 0) hδ y
  rw [v.sub_unit_has_trivial_valuation, Real.sqrt_one, mul_one] at h₂
  rw [v.bilinear_form_integral_representation _ (hy.round_step_finite_range hδ) n h0, hy.round_integral_equals_sum hδ (fun S => v.T.limit_under_at_top_def (v.d_minus S) n.pt.1)
    (v.eval_bot_eq_zero n) (v.eval_top_eq_zero_when_vanishes h0) hK] at h₁
  have h₃ : |∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limit_under_at_top_def (v.d_minus (y.step (i * δ))) n.pt.1 -
      ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limit_under_at_top_def (v.d_minus (C i)) n.pt.1| ≤ φ := by
    have derivative_valuation_bound_derivative_valuation_height := telescoping_sum_Ioc_entropy_decomposition_determinant_2 (fun i => val (y.step (i * δ))) (-K) (2 * K)
    rw [show -(K : ℤ) + (2 * K : ℕ) = K by push_cast; ring] at derivative_valuation_bound_derivative_valuation_height
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, φ * (val (y.step (i * δ)) - val (y.step ((i + 1 : ℤ) * δ))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ =>
            (v.eval_difference_bound hb (high i)).trans <|
              mul_le_mul_of_nonneg_left (sub_le_sub_left (valued_lattice.val_monotone_modular_lattice_metric_2 (low i)) _) hφ
      _ ≤ φ := by
          rw [← Finset.mul_sum, derivative_valuation_bound_derivative_valuation_height]
          refine mul_le_of_le_one_right hφ ?_
          linarith [valued_complete_lattice.val_le_top (y.step ((-K + 1 : ℤ) * δ)), valued_complete_lattice.padic_val_nonneg_from_norm_bound (y.step ((K + 1 : ℤ) * δ)),
            v.sub_unit_has_trivial_valuation]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hδ.le
  rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, mul_sub] at h₄
  have h₅ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := n) (y := chain_of_boxes.o))
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₄).trans ?_)
  linarith
end surjective_valuation_structure

end entropy_decomposition_determinant
