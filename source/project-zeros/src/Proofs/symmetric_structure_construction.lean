module

public import Proofs.energy_state_construction
public import Proofs.height_convexity_trigamma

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

section lift_to_zmod_power
variable {c u n l q} (z : ∀ v, (sym c u n l q).X v)
def top_index : Fin (n + 1) := z (.inl (.inl false))
def top : Fin (n + 1) → A := z (.inl (.inl true))
def lift_zmod_pair (p : Fin n) (v : c.L) : c.X v := z (.inl (.inr (p, v)))
def conditional_mid (v : u.L) : u.X v := z (.inr v)

theorem sym_T_decomposition_symmetric_structure_construction_3 : (sym c u n l q).T z =
    u.T (top z (top_index z)) (conditional_mid z) * ∏ p, c.T (top z ((top_index z).succAbove p)) (lift_zmod_pair z p) := by
  refine (tensor_product_T_decomposition_symmetric_structure_construction_3 0 (tree_product_construction c n 0 0) u z).trans ?_
  simp only [tree_product_construction, indicator_mul_rational, mul_assoc, sum_indicator_singleton_left]
  exact mul_comm _ _

theorem sym_decomposition_symmetric_structure_construction_3 : (sym c u n l q).step_integral z = u.step_integral (conditional_mid z) + ∑ p, c.step_integral (lift_zmod_pair z p) := by
  refine (bifunctor_section_eval 0 (tree_product_construction c n 0 0) u (fun β α => Z_F_family (β = α)) z).trans ?_
  rw [add_comm]
  congr 1
  refine (congrArg (· + _) (Fintype.sum_sum_type (α₁ := Bool) (α₂ := Fin n × c.L) _)).trans ?_
  simp [weighted_family.step_integral, tree_product_construction, lift_zmod_pair, Fintype.sum_prod_type, sum_add_distrib]
end lift_to_zmod_power

variable {c u} in
theorem sym_T_nonzero_symmetric_structure_construction_3 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, h⟩ := hc
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h
  obtain ⟨ω', h'⟩ := hu
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 h'
  refine Function.ne_iff.2 ⟨fun
    | .inl (.inl false) => (0 : Fin (n + 1))
    | .inl (.inl true) => (Fin.cons ω' fun _ => ω : Fin (n + 1) → A)
    | .inl (.inr p) => x p.2
    | .inr v => x' v, ?_⟩
  rw [sym_T_decomposition_symmetric_structure_construction_3]
  refine mul_ne_zero hx' (prod_ne_zero_iff.2 fun p _ => ?_)
  exact hx

theorem sym_shift_identity (δ h : ℝ) : combined_evaluation_function δ (tree_product_construction c n δ h) u = sym c u n (δ + h) !₂[0, δ] := by
  refine config_congruence (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | _) | _)
  · exact zero_add _
  · show !₂[0, h] + !₂[0, δ] = !₂[0, δ + h]
    rw [trigamma_addition, add_comm h δ]
  · exact sub_add_cancel _ _
  · rfl

theorem shift_sym_commute (δ h : ℝ) :
    (combined_evaluation_function 0 (tree_product_construction c n δ h) u).shift !₂[0, δ] = sym c (u.shift !₂[0, δ]) n (δ + h) !₂[0, δ] := by
  refine config_congruence (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | _) | _)
  · show 0 + !₂[0, 0] + !₂[0, δ] = !₂[0, δ]
    rw [dirac_zero_eq_zero, zero_add, zero_add]
  · show !₂[0, h] + !₂[0, 0] + !₂[0, δ] = !₂[0, δ + h]
    rw [dirac_zero_eq_zero, add_zero, trigamma_addition, add_comm h δ]
  · show c.d _ - !₂[0, δ] + !₂[0, 0] + !₂[0, δ] = c.d _
    rw [dirac_zero_eq_zero, add_zero, sub_add_cancel]
  · rfl

variable {c u} in
theorem sym_lipschitz (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) (q' : euclidean_plane) :
    (sym c u n l q').flat_energy F ≤ (sym c u n l q).flat_energy F + dist q q' * Real.log (n + 1) := by
  refine (height_bound_single_perturbation F (sym c u n l q) (sym_T_nonzero_symmetric_structure_construction_3 n l q hc hu) (bottom_vertex c u n l q) (sym c u n l q').y
    (by rintro (((_ | _) | _) | _) h <;> first | exact (h rfl).elim | rfl)).trans_eq ?_
  show _ + dist q q' * Real.log (Fintype.card (Fin (n + 1))) = _
  rw [Fintype.card_fin, Nat.cast_succ]

theorem sym_mul_identity : (sym c u n l !₂[0, l]).structure_dominance_transitive_closure ((combined_evaluation_function l (weighted_family.pair_bounded A) u).mul (tensor_balance_indicator l c n)) := by
  refine height_order_morphism (fun z v => match v with
    | .inl v => delta_object l u (top z (top_index z)) (conditional_mid z) v
    | .inr v => tensor_power_X_construction l c (fun p => top z ((top_index z).succAbove p)) (lift_zmod_pair z) v) ?_
    (fun z => (sym_T_decomposition_symmetric_structure_construction_3 z).trans (congrArg₂ (· * ·) (tensor_product_T_preserved l u _ _).symm (multi_tensor_T_product_formula l c n _ _).symm))
    fun z _ => by
      rw [flat_instance_fiber_sigma.mul_eval_add, sym_decomposition_symmetric_structure_construction_3]
      exact (congrArg₂ (· + ·) (tensor_product_preserved l u (top z (top_index z)) (conditional_mid z))
        (multi_tensor_sum_formula l c n (fun p => top z ((top_index z).succAbove p)) (lift_zmod_pair z))).ge
  rintro ((⟨⟩ | v) | ⟨p, ⟨⟩ | v⟩) x₁ x₂ h
  · show top x₁ (top_index x₁) = top x₂ (top_index x₂)
    exact congr (h (.inl (.inl true)) (zero_add _).symm) (h (.inl (.inl false)) (zero_add _).symm)
  · exact h (.inr v) rfl
  · show top x₁ ((top_index x₁).succAbove p) = top x₂ ((top_index x₂).succAbove p)
    exact congr (h (.inl (.inl true)) (zero_add _).symm)
      (congrArg (fun i : Fin (n + 1) => i.succAbove p) (h (.inl (.inl false)) (zero_add _).symm))
  · exact h (.inl (.inr (p, v))) rfl

variable {c u} in
theorem sym_seminorm_triangle_ineq (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l !₂[0, l]).flat_energy F ≤
    (combined_evaluation_function l (weighted_family.pair_bounded A) u).flat_energy F + n * (combined_evaluation_function l (weighted_family.pair_bounded A) c).flat_energy F :=
  ((sym_mul_identity c u n l).dominates_entropy_le F (sym_T_nonzero_symmetric_structure_construction_3 n l _ hc hu)).trans_eq (by
    rw [flat_instance_indexed_norm_entropy_fiber.mul_entropy_additive F (tensor_product_T_nonzero l hu) (multi_tensor_T_nonzero l n hc), multi_tensor_entropy_scaling F l n hc])

abbrev sym_self_map : flat_instance_indexed_norm_entropy_fiber := (sym c c n l 0).tensor_X_extension (M := Fin (n + 1)) (bottom_vertex c c n l 0) (fun i => i) c.d

abbrev identity_basis : flat_instance_indexed_norm_entropy_fiber := flat_instance_indexed_norm_entropy_fiber.stdBasis_x (Fin (n + 1)) fun o : Option c.L => o.elim 0 c.d

theorem mul_identity : (sym_self_map c n l).structure_dominance_transitive_closure ((identity_basis c n).mul (tensor_balance_indicator l c (n + 1))) := by
  classical
  let w (z : ∀ v, (sym_self_map c n l).X v) (j : Fin (n + 1)) (v : c.L) : c.X v :=
    Fin.insertNth (α := fun _ => c.X v) (z (.inr v)) (z (.inl (.inr v)))
      (fun p => z (.inl (.inl (.inr (p, v))))) j
  have hw (z : ∀ v, (sym_self_map c n l).X v)
      (hz : ∀ v, z (.inr v) = z (.inl (.inl (.inl false)))) :
      w z (z (.inl (.inl (.inl false)))) = (fun v => z (.inl (.inr v))) ∧
        ∀ p, w z (Fin.succAbove (z (.inl (.inl (.inl false)))) p) =
          fun v => z (.inl (.inl (.inr (p, v)))) :=
    ⟨funext fun v => by simp only [w, hz v]; exact Fin.insertNth_apply_same _ _ _,
      fun p => funext fun v => by simp only [w, hz v]; exact Fin.insertNth_apply_succAbove _ _ _ _⟩
  refine height_order_morphism (fun z v => match v with
    | .inl o => o.elim (z (.inl (.inl (.inl false)))) fun v => z (.inr v)
    | .inr v => tensor_power_X_construction l c (z (.inl (.inl (.inl true)))) (w z) v) ?_ (fun z => ?_) fun z h0 => ?_
  · rintro ((_ | v) | ⟨j, ⟨⟩ | v⟩) x₁ x₂ h
    · exact h (.inl (.inl (.inl false))) rfl
    · exact h (.inr v) rfl
    · exact congrFun (h (.inl (.inl (.inl true))) (zero_add _).symm) j
    · have eval_rename_sum_inr_eq_aeval_map : ∀ p, x₁ (.inl (.inl (.inr (p, v)))) = x₂ (.inl (.inl (.inr (p, v)))) :=
        fun p => h _ rfl
      show w x₁ j v = w x₂ j v
      simp only [w, h (.inr v) rfl, h (.inl (.inr v)) rfl, eval_rename_sum_inr_eq_aeval_map]
  · show (if _ then _ else _) = (if _ then _ else _) * (tensor_balance_indicator l c (n + 1)).T (tensor_power_X_construction l c _ (w z))
    refine Eq.trans ?_ (congrArg (_ * ·) (multi_tensor_T_product_formula l c (n + 1) _ _).symm)
    split_ifs with hA hB hB
    · obtain ⟨h1, h2⟩ := hw z hA
      rw [one_mul]
      refine (sym_T_decomposition_symmetric_structure_construction_3 _).trans ?_
      rw [Fin.prod_univ_succAbove _ (z (.inl (.inl (.inl false)))), h1]
      simp only [h2]
      rfl
    · refine absurd ?_ hB
      rintro (_ | a) (_ | b)
      exacts [rfl, (hA b).symm, hA a, (hA a).trans (hA b).symm]
    · exact (hA fun v => hB (some v) none).elim
    · rw [zero_mul]
  · have hz : ∀ v, z (.inr v) = z (.inl (.inl (.inl false))) := by
      by_contra hz
      exact h0 (by
        show (if _ then _ else _) = _
        split_ifs with h <;> first | rfl | exact (hz h).elim)
    obtain ⟨h1, h2⟩ := hw z hz
    refine le_of_eq (((flat_instance_indexed_norm_entropy_fiber.extend_of _ _ _ _ z).trans (sym_decomposition_symmetric_structure_construction_3 _)).trans
      (Eq.trans ?_ (flat_instance_fiber_sigma.mul_eval_add _ _ _).symm))
    refine Eq.trans ?_ ((congrArg (· + _)
      (by simp [identity_basis, flat_instance_indexed_norm_entropy_fiber.step_integral, flat_instance_indexed_norm_entropy_fiber.stdBasis_x] : (identity_basis c n).step_integral _ = 0)).trans (zero_add _)).symm
    refine Eq.trans ?_ (multi_tensor_sum_formula l c (n + 1) (z (.inl (.inl (.inl true)))) (w z)).symm
    rw [Fin.sum_univ_succAbove _ (z (.inl (.inl (.inl false)))), h1]
    simp only [h2]
    rfl

variable {c} in
theorem sym_self_seminorm_bound (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.max_distance ≤ R) : (sym c c n l 0).flat_energy F ≤
    (n + 1) * (combined_evaluation_function l (weighted_family.pair_bounded A) c).flat_energy F + Real.pi * R * Real.log (n + 1) := by
  have r_nonneg : 0 ≤ R := c.norm_nonneg_tensor_product_filtration.trans hR
  have hL : 0 ≤ Real.log (n + 1) := Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg)
  have hV : eval_subst_valuation (fun o : Option c.L => o.elim 0 c.d) ≤ Real.pi * R := by
    refine (approx_bound_indexed_norm_entropy_fiber _ (fun _ => 0) r_nonneg ?_).trans_eq (by rw [constant_zero_indexed_norm_entropy_fiber, zero_add])
    rintro (_ | v)
    · simpa using r_nonneg
    · simpa using (c.norm_bounded_by_max_distance v).trans hR
  have kernel_nonzero_2 : (identity_basis c n).T ≠ 0 :=
    Function.ne_iff.2 ⟨fun _ => (0 : Fin (n + 1)), by simp [identity_basis, flat_instance_indexed_norm_entropy_fiber.stdBasis_x]; exact one_ne_zero⟩
  have h1 := ((flat_instance_indexed_norm_entropy_fiber.extend_dominates_original (sym c c n l 0) (bottom_vertex c c n l 0) (fun i : Fin (n + 1) => i)
    c.d).trans (mul_identity c n l)).dominates_entropy_le F (sym_T_nonzero_symmetric_structure_construction_3 n l 0 hc hc)
  rw [flat_instance_indexed_norm_entropy_fiber.mul_entropy_additive F kernel_nonzero_2 (multi_tensor_T_nonzero l (n + 1) hc), flat_instance_indexed_norm_entropy_fiber.constant_map_entropy_formula F, multi_tensor_entropy_scaling F l (n + 1) hc,
    Fintype.card_fin, Nat.cast_succ] at h1
  linarith [mul_le_mul_of_nonneg_right hV hL]

variable {c} in
theorem sym_convexity_inequality (hc : ∃ ω, c.T ω ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (sym c (c.scaling s) n l !₂[0, t * l]).flat_energy F ≤
      s * (sym c c n l 0).flat_energy F + t * (sym c (c.scaling 0) n l !₂[0, l]).flat_energy F := by
  refine le_of_eq_of_le (congrArg (flat_instance_indexed_norm_entropy_fiber.flat_energy F) (config_congruence (sym c c n l 0) (funext ?_) (funext ?_) ?_))
    (height_convexity F (sym c c n l 0) (sym_T_nonzero_symmetric_structure_construction_3 n l 0 hc hc) _ (sym c (c.scaling 0) n l !₂[0, l]).y _
      (sym c (c.scaling 0) n l !₂[0, l]).wt _ (sym c (c.scaling 0) n l !₂[0, l]).kronecker_delta_index hs ht hst)
  · rintro (((_ | _) | _) | v)
    · show !₂[0, t * l] = s • (0 : euclidean_plane) + t • !₂[0, l]
      rw [smul_zero, zero_add, smul_dirac_eq_dirac_scaled]
    · exact (Convex.combo_self hst _).symm
    · exact (Convex.combo_self hst _).symm
    · show s • c.d v = s • c.d v + t • (0 : ℝ) • c.d v
      rw [zero_smul, smul_zero, add_zero]
  · rintro (((_ | _) | ⟨p, v⟩) | v) <;> funext x
    · show (0 : ℝ) = s * 0 + t * 0
      ring
    · show (0 : ℝ) = s * 0 + t * 0
      ring
    · show c.wt v x = s * c.wt v x + t * c.wt v x
      linear_combination (-c.wt v x) * hst
    · show s * c.wt v x = s * c.wt v x + t * (0 * c.wt v x)
      ring
  · show (n : ℝ) * c.kronecker_delta_index + s * c.kronecker_delta_index = s * (n * c.kronecker_delta_index + c.kronecker_delta_index) + t * (n * c.kronecker_delta_index + 0 * c.kronecker_delta_index)
    linear_combination (-(n * c.kronecker_delta_index)) * hst

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetric_structure_construction
