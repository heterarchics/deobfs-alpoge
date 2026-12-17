module

public import Proofs.energy_state_construction
public import Proofs.height_convexity_trigamma

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetric_structure_construction
open Flat (eval_subst_valuation)

variable (F : Flat) {A : Type} [Fintype A] (c u : weighted_family A) (n : ℕ) (l : ℝ) (q : grid_pair)

def sym : flat_instance_indexed_norm_entropy_fiber :=
  { property_analytic_covering 0 (tree_product_construction c n 0 0) u with
    y := Sum.elim (Sum.elim (fun b => bif b then !₂[0, l] else q) fun p => c.d p.2) u.d }

abbrev bottom_vertex : (sym c u n l q).V := .inl (.inl false)

section cone_target_map
variable {c u n l q} (z : ∀ v, (sym c u n l q).X v)
def property_R_monotone_with_params : Fin (n + 1) := z (.inl (.inl false))
def top : Fin (n + 1) → A := z (.inl (.inl true))
def c_vertex_element (p : Fin n) (v : c.L) : c.X v := z (.inl (.inr (p, v)))
def conditional_mid (v : u.L) : u.X v := z (.inr v)

theorem sym_transpose_eq_self : (sym c u n l q).T z =
    u.T (top z (property_R_monotone_with_params z)) (conditional_mid z) * ∏ p, c.T (top z ((property_R_monotone_with_params z).succAbove p)) (c_vertex_element z p) := by
  refine (tensor_product_T_decomposition_symmetric_structure_construction_3 0 _ u z).trans ((sum_congr rfl fun ω _ => ?_).trans ((sum_indicator_singleton_left (top z (property_R_monotone_with_params z)) fun ω =>
    (∏ p, c.T (top z ((property_R_monotone_with_params z).succAbove p)) (c_vertex_element z p)) * u.T ω (conditional_mid z)).trans (mul_comm ..)))
  exact (congrArg (· * _) (indicator_mul_rational _)).trans (mul_assoc ..)

theorem sym_decomposition_symmetric_structure_construction_2 : (sym c u n l q).step_integral z = u.step_integral (conditional_mid z) + ∑ p, c.step_integral (c_vertex_element z p) := by
  refine (bifunctor_section_eval 0 (tree_product_construction c n 0 0) u (fun β α => Z_F_family (β = α)) z).trans ((add_comm ..).trans (congrArg _ ?_))
  refine (congrArg (· + n * c.w_is_grade_zero) (Fintype.sum_sum_type
    fun v => (tree_product_construction c n 0 0).wt v (z (.inl v)))).trans ?_
  have h₁ : ∑ b : Bool, (tree_product_construction c n 0 0).wt (.inl b) (z (.inl (.inl b))) = 0 := sum_const_zero
  have h₂ : ∑ p : Fin n × c.L, (tree_product_construction c n 0 0).wt (.inr p) (z (.inl (.inr p))) =
      ∑ p, ∑ v, c.wt v (c_vertex_element z p v) := Fintype.sum_prod_type _
  rw [h₁, h₂]
  simp [weighted_family.step_integral, sum_add_distrib]
end cone_target_map

variable {c u} in
theorem sym_T_nonzero_symmetric_structure_construction_2 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hc
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  obtain ⟨ω', h_omega_ge_half⟩ := hu
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 h_omega_ge_half
  let z : ∀ v, (sym c u n l q).X v := Sum.rec (Sum.rec
    (fun b => Bool.rec (0 : Fin (n + 1)) (Fin.cons ω' fun _ => ω : Fin (n + 1) → A) b) fun p => x p.2) x'
  exact Function.ne_iff.2 ⟨z, (sym_transpose_eq_self z).trans_ne (mul_ne_zero hx' (prod_ne_zero_iff.2 fun _ _ => hx))⟩

theorem sym_equals (δ h : ℝ) : property_analytic_covering δ (tree_product_construction c n δ h) u = sym c u n (δ + h) !₂[0, δ] := by
  refine config_congruence (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact zero_add _
  · exact (trigamma_addition h δ).trans (by rw [add_comm]; rfl)
  · exact sub_add_cancel ..
  · rfl

theorem sym_shift_commutes (δ h : ℝ) :
    (property_analytic_covering 0 (tree_product_construction c n δ h) u).shift !₂[0, δ] = sym c (u.shift !₂[0, δ]) n (δ + h) !₂[0, δ] := by
  have h0 (p : grid_pair) : p + !₂[0, 0] + !₂[0, δ] = p + !₂[0, δ] := by rw [dirac_zero_eq_zero, add_zero]
  refine config_congruence (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact (h0 _).trans (zero_add _)
  · exact (h0 _).trans ((trigamma_addition h δ).trans (by rw [add_comm]; rfl))
  · exact (h0 _).trans (sub_add_cancel ..)
  · rfl

variable {c u} in
theorem sym_perturbation_bound (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) (q' : grid_pair) :
    (sym c u n l q').int_to_real_add_hom F ≤ (sym c u n l q).int_to_real_add_hom F + dist q q' * Real.log (n + 1) := by
  have h := height_bound_single_perturbation F (sym c u n l q) (sym_T_nonzero_symmetric_structure_construction_2 n l q hc hu) (bottom_vertex c u n l q) (sym c u n l q').y (by
    rintro (((_ | _) | p) | v) boolean_component_weight
    exacts [absurd rfl boolean_component_weight, rfl, rfl, rfl])
  have e : Fintype.card ((sym c u n l q).X (bottom_vertex c u n l q)) = n + 1 := Fintype.card_fin (n + 1)
  rw [e, Nat.cast_succ] at h
  exact h

theorem sym_property : (sym c u n l !₂[0, l]).structure_dominance_transitive_closure ((property_analytic_covering l (weighted_family.pair_bounded A) u).mul (tensor_balance_indicator l c n)) := by
  refine height_order_morphism (fun z => Sum.rec (delta_object l u (top z (property_R_monotone_with_params z)) (conditional_mid z))
    (tensor_power_X_construction l c (fun p => top z ((property_R_monotone_with_params z).succAbove p)) (c_vertex_element z))) ?_ (fun z => ?_) fun z _ => ?_
  · have hloc (x₁ x₂ : ∀ v, (sym c u n l !₂[0, l]).X v)
        (h : ∀ v, (sym c u n l !₂[0, l]).y v = 0 + !₂[0, l] → x₁ v = x₂ v) : top x₁ = top x₂ ∧ property_R_monotone_with_params x₁ = property_R_monotone_with_params x₂ :=
      ⟨h (.inl (.inl true)) (zero_add _).symm, h (.inl (.inl false)) (zero_add _).symm⟩
    rintro ((_ | v) | ⟨p, _ | v⟩) x₁ x₂ h
    · exact congr($((hloc x₁ x₂ h).1) $((hloc x₁ x₂ h).2))
    · exact h (.inr v) rfl
    · exact congr($((hloc x₁ x₂ h).1) (Fin.succAbove $((hloc x₁ x₂ h).2) p))
    · exact h (.inl (.inr (p, v))) rfl
  · exact (sym_transpose_eq_self z).trans (congrArg₂ (· * ·) (tensor_product_T_preserved l u ..) (multi_tensor_T_product_formula l c n ..)).symm
  · exact ((sym_decomposition_symmetric_structure_construction_2 z).trans
      ((flat_instance_fiber_sigma.mul_eval_add ..).trans (congrArg₂ (· + ·) (tensor_product_preserved l u ..) (multi_tensor_sum_formula l c n ..))).symm).le

variable {c u} in
theorem sym_bound (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l !₂[0, l]).int_to_real_add_hom F ≤
    (property_analytic_covering l (weighted_family.pair_bounded A) u).int_to_real_add_hom F + n * (property_analytic_covering l (weighted_family.pair_bounded A) c).int_to_real_add_hom F := by
  have h := (sym_property c u n l).dominates_entropy_le F (sym_T_nonzero_symmetric_structure_construction_2 n l _ hc hu)
  rwa [flat_instance_indexed_norm_entropy_fiber.mul_entropy_additive F (tensor_product_T_nonzero l hu) (multi_tensor_T_nonzero l n hc), multi_tensor_entropy_scaling F l n hc] at h

abbrev sym_self_map : flat_instance_indexed_norm_entropy_fiber := (sym c c n l 0).tensor_X_extension (M := Fin (n + 1)) (bottom_vertex c c n l 0) (fun i => i) c.d

abbrev image_finset_under_embedding_dense_module_evaluation : flat_instance_indexed_norm_entropy_fiber := flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance (Fin (n + 1)) fun o : Option c.L => o.elim 0 c.d

theorem weight_mul_bound : (sym_self_map c n l).structure_dominance_transitive_closure ((image_finset_under_embedding_dense_module_evaluation c n).mul (tensor_balance_indicator l c (n + 1))) := by
  let s (z : ∀ v, (sym_self_map c n l).X v) : ∀ v, (sym c c n l 0).X v := fun v => z (.inl v)
  let i (z : ∀ v, (sym_self_map c n l).X v) (v : c.L) : Fin (n + 1) := z (.inr v)
  let w (z : ∀ v, (sym_self_map c n l).X v) (j : Fin (n + 1)) (v : c.L) : c.X v :=
    Fin.insertNth (α := fun _ => c.X v) (i z v) (conditional_mid (s z) v) (fun p => c_vertex_element (s z) p v) j
  have hw (z) (h : ∀ v, i z v = property_R_monotone_with_params (s z)) :
      w z (property_R_monotone_with_params (s z)) = conditional_mid (s z) ∧ ∀ p, w z ((property_R_monotone_with_params (s z)).succAbove p) = c_vertex_element (s z) p :=
    ⟨funext fun v => by simp only [w, h v, Fin.insertNth_apply_same],
      fun p => funext fun v => by simp only [w, h v, Fin.insertNth_apply_succAbove]⟩
  have hT (z) : (sym_self_map c n l).T z = Z_F_family (∀ v, i z v = property_R_monotone_with_params (s z)) * (sym c c n l 0).T (s z) := indicator_mul_rational _
  refine height_order_morphism (fun z => Sum.rec (Option.rec (property_R_monotone_with_params (s z)) (i z)) (tensor_power_X_construction l c (top (s z)) (w z)))
    ?_ (fun z => ?_) fun z hz => ?_
  · rintro ((_ | v) | ⟨j, _ | v⟩) x₁ x₂ h
    · exact h (.inl (.inl (.inl false))) rfl
    · exact h (.inr v) rfl
    · exact congrFun (h (.inl (.inl (.inl true))) (zero_add _).symm) j
    · have h₁ : i x₁ v = i x₂ v := h (.inr v) rfl
      have h₂ : conditional_mid (s x₁) v = conditional_mid (s x₂) v := h (.inl (.inr v)) rfl
      have h₃ (p) : c_vertex_element (s x₁) p v = c_vertex_element (s x₂) p v := h (.inl (.inl (.inr (p, v)))) rfl
      change w x₁ j v = w x₂ j v
      simp only [w, h₁, h₂, h₃]
  · have hU : (image_finset_under_embedding_dense_module_evaluation c n).T (Option.rec (property_R_monotone_with_params (s z)) (i z)) = Z_F_family (∀ v, i z v = property_R_monotone_with_params (s z)) := by
      refine (indicator_mul_rational 1).trans ((mul_one _).trans (congrArg Z_F_family (propext ⟨fun h v => h (some v) none, ?_⟩)))
      rintro h (_ | v) (_ | v')
      exacts [rfl, (h v').symm, h v, (h v).trans (h v').symm]
    refine (hT z).trans (Eq.symm ((congrArg₂ (· * ·) hU (multi_tensor_T_product_formula l c (n + 1) ..)).trans ?_))
    by_cases h : ∀ v, i z v = property_R_monotone_with_params (s z)
    · rw [sym_transpose_eq_self, Fin.prod_univ_succAbove _ (property_R_monotone_with_params (s z)), (hw z h).1]
      simp only [(hw z h).2]
    · rw [indicator_false_eq_zero_indexed_norm_entropy_fiber h, zero_mul, zero_mul]
  · have h : ∀ v, i z v = property_R_monotone_with_params (s z) := indicator_nonzero_iff.1 (left_ne_zero_of_mul ((hT z).symm.trans_ne hz))
    have hU (x) : (image_finset_under_embedding_dense_module_evaluation c n).step_integral x = 0 := (add_zero _).trans sum_const_zero
    refine (flat_instance_indexed_norm_entropy_fiber.extend_of _ _ _ _ z).trans_le (ge_of_eq
      ((flat_instance_fiber_sigma.mul_eval_add ..).trans ((congrArg₂ (· + ·) (hU _) (multi_tensor_sum_formula l c (n + 1) ..)).trans ?_)))
    rw [zero_add, Fin.sum_univ_succAbove _ (property_R_monotone_with_params (s z)), (hw z h).1]
    simp only [(hw z h).2]
    exact (sym_decomposition_symmetric_structure_construction_2 (s z)).symm

variable {c} in
theorem sym_entropy_upper_bound (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.max_distance ≤ R) : (sym c c n l 0).int_to_real_add_hom F ≤
    (n + 1) * (property_analytic_covering l (weighted_family.pair_bounded A) c).int_to_real_add_hom F + Real.pi * R * Real.log (n + 1) := by
  have h := ((flat_instance_indexed_norm_entropy_fiber.extend_dominates_original ..).trans (weight_mul_bound c n l)).dominates_entropy_le F (sym_T_nonzero_symmetric_structure_construction_2 n l 0 hc hc)
  have h0 : 0 ≤ R := c.norm_nonneg_tensor_product_filtration.trans hR
  have hU : (image_finset_under_embedding_dense_module_evaluation c n).T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (0 : Fin (n + 1)),
    ((indicator_mul_rational 1).trans (mul_one _)).trans_ne (indicator_nonzero_iff.2 fun _ _ => rfl)⟩
  have hV : eval_subst_valuation (fun o : Option c.L => o.elim 0 c.d) ≤ Real.pi * R := by
    refine (approx_bound_indexed_norm_entropy_fiber _ (fun _ => 0) h0 ?_).trans_eq (by rw [constant_zero_indexed_norm_entropy_fiber, zero_add])
    rintro (_ | v)
    exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.norm_bounded_by_max_distance v).trans hR)]
  rw [flat_instance_indexed_norm_entropy_fiber.mul_entropy_additive F hU (multi_tensor_T_nonzero l _ hc), multi_tensor_entropy_scaling F l _ hc, flat_instance_indexed_norm_entropy_fiber.constant_map_entropy_formula, Fintype.card_fin, Nat.cast_succ] at h
  have hl : 0 ≤ Real.log (n + 1) := Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg)
  linarith [mul_le_mul_of_nonneg_right hV hl]

variable {c} in
theorem sym_entropy_convexity (hc : ∃ ω, c.T ω ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (sym c (c.scaling s) n l !₂[0, t * l]).int_to_real_add_hom F ≤
      s * (sym c c n l 0).int_to_real_add_hom F + t * (sym c (c.scaling 0) n l !₂[0, l]).int_to_real_add_hom F := by
  let b := sym c (c.scaling 0) n l !₂[0, l]
  refine le_of_eq_of_le (congrArg (flat_instance_indexed_norm_entropy_fiber.int_to_real_add_hom F) (config_congruence (sym c c n l 0) (funext ?_) (funext ?_) ?_))
    (height_convexity F (sym c c n l 0) (sym_T_nonzero_symmetric_structure_construction_2 n l 0 hc hc) _ b.y _ b.wt _ b.w_is_grade_zero hs ht hst)
  · rintro (((_ | _) | p) | v)
    · change !₂[0, t * l] = s • (0 : grid_pair) + t • !₂[0, l]
      rw [smul_zero, zero_add, smul_dirac_eq_dirac_scaled]
    · exact (Convex.combo_self hst _).symm
    · exact (Convex.combo_self hst _).symm
    · change s • c.d v = s • c.d v + t • (0 : ℝ) • c.d v
      rw [zero_smul, smul_zero, add_zero]
  · rintro (v | v)
    · exact (Convex.combo_self hst _).symm
    · funext x
      change s * c.wt v x = s * c.wt v x + t * (0 * c.wt v x)
      ring
  · change n * c.w_is_grade_zero + s * c.w_is_grade_zero = s * (n * c.w_is_grade_zero + c.w_is_grade_zero) + t * (n * c.w_is_grade_zero + 0 * c.w_is_grade_zero)
    linear_combination -(n * c.w_is_grade_zero) * hst

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetric_structure_construction
