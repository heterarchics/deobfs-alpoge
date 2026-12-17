module

public import Proofs.ultrafilter_energy_states
public import Proofs.convexity_path_bounds

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetric_structure_construction
open Flat (eval_subst_valuation)

variable (F : Flat) {A : Type} [Fintype A] (c u : weighted_family A) (n : ℕ) (l : ℝ) (q : euclidean_plane)

def sym : flat_instance_indexed_norm_entropy_fiber :=
  { combined_evaluation_function 0 (tree_product_construction c n 0 0) u with
    y := Sum.elim (Sum.elim (fun b => bif b then !₂[0, l] else q) fun p => c.d p.2) u.d }

abbrev bottom_vertex : (sym c u n l q).V := .inl (.inl false)

section three_component_tuple
variable {c u n l q} (z : ∀ v, (sym c u n l q).X v)
def top_index : Fin (n + 1) := z (.inl (.inl false))
def top : Fin (n + 1) → A := z (.inl (.inl true))
def c_vertex_element (p : Fin n) (v : c.L) : c.X v := z (.inl (.inr (p, v)))
def conditional_mid (v : u.L) : u.X v := z (.inr v)

theorem sym_T_decomposition_symmetric_structure_construction_2 : (sym c u n l q).T z =
    u.T (top z (top_index z)) (conditional_mid z) * ∏ p, c.T (top z ((top_index z).succAbove p)) (c_vertex_element z p) := by
  refine (tensor_product_T_decomposition_symmetric_structure_construction_2 0 _ u z).trans ((sum_congr rfl fun ω _ => ?_).trans ((sum_indicator_eq_at_symm_indexed_norm_entropy_fiber (top z (top_index z)) fun ω =>
    (∏ p, c.T (top z ((top_index z).succAbove p)) (c_vertex_element z p)) * u.T ω (conditional_mid z)).trans (mul_comm ..)))
  exact (congrArg (· * _) (prop_indicator_mul_c _)).trans (mul_assoc ..)

theorem sym_decomposition_symmetric_structure_construction_2 : (sym c u n l q).step_integral z = u.step_integral (conditional_mid z) + ∑ p, c.step_integral (c_vertex_element z p) := by
  refine (sum_selection_value 0 (tree_product_construction c n 0 0) u (fun β α => finset_sum_zf (β = α)) z).trans ((add_comm ..).trans (congrArg _ ?_))
  refine (congrArg (· + n * c.kronecker_delta_index) (Fintype.sum_sum_type
    fun v => (tree_product_construction c n 0 0).wt v (z (.inl v)))).trans ?_
  have h₁ : ∑ b : Bool, (tree_product_construction c n 0 0).wt (.inl b) (z (.inl (.inl b))) = 0 := sum_const_zero
  have h₂ : ∑ p : Fin n × c.L, (tree_product_construction c n 0 0).wt (.inr p) (z (.inl (.inr p))) =
      ∑ p, ∑ v, c.wt v (c_vertex_element z p v) := Fintype.sum_prod_type _
  rw [h₁, h₂]
  simp [weighted_family.step_integral, sum_add_distrib]
end three_component_tuple

variable {c u} in
theorem sym_T_nonzero_symmetric_structure_construction_2 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hc
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  obtain ⟨ω', h_omega_ge_half⟩ := hu
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 h_omega_ge_half
  let z : ∀ v, (sym c u n l q).X v := Sum.rec (Sum.rec
    (fun b => Bool.rec (0 : Fin (n + 1)) (Fin.cons ω' fun _ => ω : Fin (n + 1) → A) b) fun p => x p.2) x'
  exact Function.ne_iff.2 ⟨z, (sym_T_decomposition_symmetric_structure_construction_2 z).trans_ne (mul_ne_zero hx' (prod_ne_zero_iff.2 fun _ _ => hx))⟩

theorem sym_equals (δ h : ℝ) : combined_evaluation_function δ (tree_product_construction c n δ h) u = sym c u n (δ + h) !₂[0, δ] := by
  refine congruence_symmetric_structure_construction (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact zero_add _
  · exact (path_additivity_property h δ).trans (by rw [add_comm]; rfl)
  · exact sub_add_cancel ..
  · rfl

theorem sym_shift_commutes (δ h : ℝ) :
    (combined_evaluation_function 0 (tree_product_construction c n δ h) u).shift !₂[0, δ] = sym c (u.shift !₂[0, δ]) n (δ + h) !₂[0, δ] := by
  have h0 (p : euclidean_plane) : p + !₂[0, 0] + !₂[0, δ] = p + !₂[0, δ] := by rw [path_zero_segment_vanishes, add_zero]
  refine congruence_symmetric_structure_construction (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact (h0 _).trans (zero_add _)
  · exact (h0 _).trans ((path_additivity_property h δ).trans (by rw [add_comm]; rfl))
  · exact (h0 _).trans (sub_add_cancel ..)
  · rfl

variable {c u} in
theorem sym_perturbation_bound (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) (q' : euclidean_plane) :
    (sym c u n l q').flat_energy F ≤ (sym c u n l q).flat_energy F + dist q q' * Real.log (n + 1) := by
  have h := single_vertex_perturbation_bound F (sym c u n l q) (sym_T_nonzero_symmetric_structure_construction_2 n l q hc hu) (bottom_vertex c u n l q) (sym c u n l q').y (by
    rintro (((_ | _) | p) | v) boolean_component_weight
    exacts [absurd rfl boolean_component_weight, rfl, rfl, rfl])
  have e : Fintype.card ((sym c u n l q).X (bottom_vertex c u n l q)) = n + 1 := Fintype.card_fin (n + 1)
  rw [e, Nat.cast_succ] at h
  exact h

theorem sym_property : (sym c u n l !₂[0, l]).structure_dominance_transitive_closure ((combined_evaluation_function l (weighted_family.delta_family A) u).mul (tensor_balance_indicator l c n)) := by
  refine witness_criterion (fun z => Sum.rec (delta_object l u (top z (top_index z)) (conditional_mid z))
    (tensor_power_X_construction l c (fun p => top z ((top_index z).succAbove p)) (c_vertex_element z))) ?_ (fun z => ?_) fun z _ => ?_
  · have hloc (x₁ x₂ : ∀ v, (sym c u n l !₂[0, l]).X v)
        (h : ∀ v, (sym c u n l !₂[0, l]).y v = 0 + !₂[0, l] → x₁ v = x₂ v) : top x₁ = top x₂ ∧ top_index x₁ = top_index x₂ :=
      ⟨h (.inl (.inl true)) (zero_add _).symm, h (.inl (.inl false)) (zero_add _).symm⟩
    rintro ((_ | v) | ⟨p, _ | v⟩) x₁ x₂ h
    · exact congr($((hloc x₁ x₂ h).1) $((hloc x₁ x₂ h).2))
    · exact h (.inr v) rfl
    · exact congr($((hloc x₁ x₂ h).1) (Fin.succAbove $((hloc x₁ x₂ h).2) p))
    · exact h (.inl (.inr (p, v))) rfl
  · exact (sym_T_decomposition_symmetric_structure_construction_2 z).trans (congrArg₂ (· * ·) (tensor_unit_T_simplicity l u ..) (tensor_power_T_product l c n ..)).symm
  · exact ((sym_decomposition_symmetric_structure_construction_2 z).trans
      ((flat_instance_fiber_sigma.mul_expectation ..).trans (congrArg₂ (· + ·) (tensor_unit_simplicity l u ..) (tensor_power_sum l c n ..))).symm).le

variable {c u} in
theorem sym_bound (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l !₂[0, l]).flat_energy F ≤
    (combined_evaluation_function l (weighted_family.delta_family A) u).flat_energy F + n * (combined_evaluation_function l (weighted_family.delta_family A) c).flat_energy F := by
  have h := (sym_property c u n l).counting_at_N_bound F (sym_T_nonzero_symmetric_structure_construction_2 n l _ hc hu)
  rwa [flat_instance_indexed_norm_entropy_fiber.weight_mul_additive F (tensor_unit_T_nonzero l hu) (tensor_power_T_nonzero l n hc), tensor_power_scales F l n hc] at h

abbrev sym_self_map : flat_instance_indexed_norm_entropy_fiber := (sym c c n l 0).flat_glue_vertex (M := Fin (n + 1)) (bottom_vertex c c n l 0) (fun i => i) c.d

abbrev identity_basis : flat_instance_indexed_norm_entropy_fiber := flat_instance_indexed_norm_entropy_fiber.stdBasis_2 (Fin (n + 1)) fun o : Option c.L => o.elim 0 c.d

theorem weight_mul_bound : (sym_self_map c n l).structure_dominance_transitive_closure ((identity_basis c n).mul (tensor_balance_indicator l c (n + 1))) := by
  let s (z : ∀ v, (sym_self_map c n l).X v) : ∀ v, (sym c c n l 0).X v := fun v => z (.inl v)
  let i (z : ∀ v, (sym_self_map c n l).X v) (v : c.L) : Fin (n + 1) := z (.inr v)
  let w (z : ∀ v, (sym_self_map c n l).X v) (j : Fin (n + 1)) (v : c.L) : c.X v :=
    Fin.insertNth (α := fun _ => c.X v) (i z v) (conditional_mid (s z) v) (fun p => c_vertex_element (s z) p v) j
  have hw (z) (h : ∀ v, i z v = top_index (s z)) :
      w z (top_index (s z)) = conditional_mid (s z) ∧ ∀ p, w z ((top_index (s z)).succAbove p) = c_vertex_element (s z) p :=
    ⟨funext fun v => by simp only [w, h v, Fin.insertNth_apply_same],
      fun p => funext fun v => by simp only [w, h v, Fin.insertNth_apply_succAbove]⟩
  have hT (z) : (sym_self_map c n l).T z = finset_sum_zf (∀ v, i z v = top_index (s z)) * (sym c c n l 0).T (s z) := prop_indicator_mul_c _
  refine witness_criterion (fun z => Sum.rec (Option.rec (top_index (s z)) (i z)) (tensor_power_X_construction l c (top (s z)) (w z)))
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
  · have hU : (identity_basis c n).T (Option.rec (top_index (s z)) (i z)) = finset_sum_zf (∀ v, i z v = top_index (s z)) := by
      refine (prop_indicator_mul_c 1).trans ((mul_one _).trans (congrArg finset_sum_zf (propext ⟨fun h v => h (some v) none, ?_⟩)))
      rintro h (_ | v) (_ | v')
      exacts [rfl, (h v').symm, h v, (h v).trans (h v').symm]
    refine (hT z).trans (Eq.symm ((congrArg₂ (· * ·) hU (tensor_power_T_product l c (n + 1) ..)).trans ?_))
    by_cases h : ∀ v, i z v = top_index (s z)
    · rw [sym_T_decomposition_symmetric_structure_construction_2, Fin.prod_univ_succAbove _ (top_index (s z)), (hw z h).1]
      simp only [(hw z h).2]
    · rw [prop_indicator_false h, zero_mul, zero_mul]
  · have h : ∀ v, i z v = top_index (s z) := prop_indicator_ne_zero_iff.1 (left_ne_zero_of_mul ((hT z).symm.trans_ne hz))
    have hU (x) : (identity_basis c n).step_integral x = 0 := (add_zero _).trans sum_const_zero
    refine (flat_instance_indexed_norm_entropy_fiber.extend_eval _ _ _ _ z).trans_le (ge_of_eq
      ((flat_instance_fiber_sigma.mul_expectation ..).trans ((congrArg₂ (· + ·) (hU _) (tensor_power_sum l c (n + 1) ..)).trans ?_)))
    rw [zero_add, Fin.sum_univ_succAbove _ (top_index (s z)), (hw z h).1]
    simp only [(hw z h).2]
    exact (sym_decomposition_symmetric_structure_construction_2 (s z)).symm

variable {c} in
theorem sym_entropy_upper_bound (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.max_distance ≤ R) : (sym c c n l 0).flat_energy F ≤
    (n + 1) * (combined_evaluation_function l (weighted_family.delta_family A) c).flat_energy F + Real.pi * R * Real.log (n + 1) := by
  have h := ((flat_instance_indexed_norm_entropy_fiber.fiber_extension_preserves_property ..).trans (weight_mul_bound c n l)).counting_at_N_bound F (sym_T_nonzero_symmetric_structure_construction_2 n l 0 hc hc)
  have h0 : 0 ≤ R := c.norm_nonneg_tensor_product_filtration.trans hR
  have hU : (identity_basis c n).T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (0 : Fin (n + 1)),
    ((prop_indicator_mul_c 1).trans (mul_one _)).trans_ne (prop_indicator_ne_zero_iff.2 fun _ _ => rfl)⟩
  have hV : eval_subst_valuation (fun o : Option c.L => o.elim 0 c.d) ≤ Real.pi * R := by
    refine (length_perturbation_bound _ (fun _ => 0) h0 ?_).trans_eq (by rw [length_constant_map_zero, zero_add])
    rintro (_ | v)
    exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.component_norm_le_norm v).trans hR)]
  rw [flat_instance_indexed_norm_entropy_fiber.weight_mul_additive F hU (tensor_power_T_nonzero l _ hc), tensor_power_scales F l _ hc, flat_instance_indexed_norm_entropy_fiber.weight_of_constant_assignment, Fintype.card_fin, Nat.cast_succ] at h
  have hl : 0 ≤ Real.log (n + 1) := Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg)
  linarith [mul_le_mul_of_nonneg_right hV hl]

variable {c} in
theorem sym_entropy_convexity (hc : ∃ ω, c.T ω ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (sym c (c.loc_scale s) n l !₂[0, t * l]).flat_energy F ≤
      s * (sym c c n l 0).flat_energy F + t * (sym c (c.loc_scale 0) n l !₂[0, l]).flat_energy F := by
  let b := sym c (c.loc_scale 0) n l !₂[0, l]
  refine le_of_eq_of_le (congrArg (flat_instance_indexed_norm_entropy_fiber.flat_energy F) (congruence_symmetric_structure_construction (sym c c n l 0) (funext ?_) (funext ?_) ?_))
    (convexity_bound F (sym c c n l 0) (sym_T_nonzero_symmetric_structure_construction_2 n l 0 hc hc) _ b.y _ b.wt _ b.kronecker_delta_index hs ht hst)
  · rintro (((_ | _) | p) | v)
    · change !₂[0, t * l] = s • (0 : euclidean_plane) + t • !₂[0, l]
      rw [smul_zero, zero_add, path_scalar_multiplication_property]
    · exact (Convex.combo_self hst _).symm
    · exact (Convex.combo_self hst _).symm
    · change s • c.d v = s • c.d v + t • (0 : ℝ) • c.d v
      rw [zero_smul, smul_zero, add_zero]
  · rintro (v | v)
    · exact (Convex.combo_self hst _).symm
    · funext x
      change s * c.wt v x = s * c.wt v x + t * (0 * c.wt v x)
      ring
  · change n * c.kronecker_delta_index + s * c.kronecker_delta_index = s * (n * c.kronecker_delta_index + c.kronecker_delta_index) + t * (n * c.kronecker_delta_index + 0 * c.kronecker_delta_index)
    linear_combination -(n * c.kronecker_delta_index) * hst

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetric_structure_construction
