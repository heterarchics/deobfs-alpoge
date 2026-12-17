module

public import Proofs.tensor_norm_entailment
public import Proofs.matrix_exponent_subadditivity
public import Proofs.sigma_fiber_construction

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetric_structure_construction
open Flat (eval_subst_valuation)

variable (F : Flat) {A : Type} [Fintype A]

theorem witness_criterion {a b : flat_instance_indexed_norm_entropy_fiber} (ψ : (∀ v, a.X v) → ∀ v, b.X v)
    (hψ : ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → ψ x₁ v' = ψ x₂ v') (hT : ∀ x, a.T x = b.T (ψ x))
    (hw : ∀ x, a.T x ≠ 0 → a.step_integral x ≤ b.step_integral (ψ x)) : a.structure_dominance_transitive_closure b := by
  refine (flat_instance_indexed_norm_entropy_fiber.kernel_induced_morphism (K := fun x x' => finset_sum_zf (x' = ψ x)) (conjunctive_kernel_mem b.y (fun v x x' => x' v = ψ x v)
    (fun v _ _ _ _ h h' => by simp only [hψ v _ _ h, h' v rfl]) fun _ _ => funext_iff) (fun x => ?_)
    fun x x' h h' => ?_).mapped_sub
  · rw [sum_indicator_eq_at_indexed_norm_entropy_fiber, hT]
  · obtain rfl : x' = ψ x := prop_indicator_ne_zero_iff.1 h'
    exact hw x (hT x ▸ h)

theorem single_vertex_perturbation_bound (a : flat_instance_indexed_norm_entropy_fiber) (h0 : a.T ≠ 0) (v : a.V) (y : a.V → euclidean_plane) (hy : ∀ u, u ≠ v → y u = a.y u) :
    (a.flat_set_fields y a.wt a.kronecker_delta_index).flat_energy F ≤ a.flat_energy F + dist (a.y v) (y v) * Real.log (Fintype.card (a.X v)) := by
  have h := entropy_update_bound_indexed_norm_entropy_fiber F.tovaluation_class_entropy_decomposition_determinant_2 h0 a.y a.wt v (y v) univ fun _ _ => mem_univ _
  rw [F.dist_eq_2, card_univ, ← Function.eq_update_iff.2 ⟨rfl, hy⟩] at h
  change (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 y).sup_valuation_ratio a.T a.wt + a.kronecker_delta_index ≤ (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 a.y).sup_valuation_ratio a.T a.wt + a.kronecker_delta_index + _
  linarith

private theorem exponential_to_additive_bound {a b : flat_instance_indexed_norm_entropy_fiber} (ha : a.T ≠ 0) (hb : b.T ≠ 0) {s : ℝ}
    (h : a.ex F 1 ≤ b.ex F 1 * Real.exp (s / 1)) : a.flat_energy F ≤ b.flat_energy F + s := by
  rw [flat_instance_indexed_norm_entropy_fiber.ex_formula_nonzero F 1 ha, flat_instance_indexed_norm_entropy_fiber.ex_formula_nonzero F 1 hb, ← Real.exp_add, Real.exp_le_exp] at h
  simpa only [div_one] using h

theorem quantifier_insertion_bound {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : flat_instance_indexed_norm_entropy_fiber) (h0 : a.T ≠ 0) (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → euclidean_plane) {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) :
    (a.flat_glue_vertex v₀ c q).flat_energy F ≤ a.flat_energy F + Real.pi * R * Real.log (Fintype.card M) :=
  exponential_to_additive_bound F ((flat_instance_indexed_norm_entropy_fiber.fiber_extension_preserves_property a v₀ c q).ne_zero_of_equiv h0) h0 (flat_instance_indexed_norm_entropy_fiber.extension_entropy_bound F a v₀ c q hR hq one_pos)

theorem convexity_bound (a : flat_instance_indexed_norm_entropy_fiber) (h0 : a.T ≠ 0) (y y' : a.V → euclidean_plane) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.flat_set_fields (s • y + t • y') (s • w + t • w') (s * c + t * c')).flat_energy F ≤
      s * (a.flat_set_fields y w c).flat_energy F + t * (a.flat_set_fields y' w' c').flat_energy F := by
  have h := (entropy_convex_on_univ F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  change (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 (s • y + t • y')).sup_valuation_ratio a.T (s • w + t • w') ≤
    s * (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 y).sup_valuation_ratio a.T w + t * (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 y').sup_valuation_ratio a.T w' at h
  change (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 (s • y + t • y')).sup_valuation_ratio a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 y).sup_valuation_ratio a.T w + c) + t * ((entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 y').sup_valuation_ratio a.T w' + c')
  linarith

theorem congruence_symmetric_structure_construction (a : flat_instance_indexed_norm_entropy_fiber) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.flat_set_fields y w c = a.flat_set_fields y' w' c' := by rw [hy, hw, hc]

theorem path_additivity_property (s t : ℝ) : (!₂[0, s] : euclidean_plane) + !₂[0, t] = !₂[0, s + t] := by
  ext i
  fin_cases i <;> simp

theorem path_scalar_multiplication_property (s t : ℝ) : s • (!₂[0, t] : euclidean_plane) = !₂[0, s * t] := by
  ext i
  fin_cases i <;> simp

theorem path_zero_segment_vanishes : (!₂[0, 0] : euclidean_plane) = 0 := by
  ext i
  fin_cases i <;> simp

theorem path_segment_nonneg_norm_equals_endpoint {s : ℝ} (hs : 0 ≤ s) : ‖(!₂[0, s] : euclidean_plane)‖ = s := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]

def combined_evaluation_function (s : ℝ) (t u : weighted_family A) : flat_instance_indexed_norm_entropy_fiber := disjoint_sum_with_coupling s t u fun β α => finset_sum_zf (β = α)

theorem offset_by_log_cardinality (s : ℝ) (t u : weighted_family A) :
    (computable_pair_computable_function_closure_5_2 s t u).flat_energy F + s * Real.log (Fintype.card A) = (combined_evaluation_function s t u).flat_energy F :=
  (congrArg (· + _) (flat_instance_indexed_norm_entropy_fiber.weight_shift_by_up F (combined_evaluation_function s t u) _)).trans (neg_add_cancel_right ..)

theorem tensor_product_T_decomposition_symmetric_structure_construction_2 (s : ℝ) (t u : weighted_family A) (z) :
    (combined_evaluation_function s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) :=
  sum_congr rfl fun β _ => (sum_congr rfl fun _ _ => mul_assoc ..).trans (sum_indicator_eq_at_symm_indexed_norm_entropy_fiber β _)

theorem unit_T_is_indicator (ω : A) (z) : (weighted_family.delta_family A).T ω z = finset_sum_zf (z () = ω) := (prop_indicator_mul_c 1).trans (mul_one _)

theorem unit_is_zero (z) : (weighted_family.delta_family A).step_integral z = 0 := (add_zero _).trans sum_const_zero

theorem unit_T_nonzero [Nonempty A] : ∃ ω, (weighted_family.delta_family A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, Function.ne_iff.2
    ⟨fun _ => Classical.arbitrary A, (unit_T_is_indicator ..).trans_ne (prop_indicator_ne_zero_iff.2 rfl)⟩⟩

def delta_object (s : ℝ) (u : weighted_family A) (ω : A) (x : ∀ v, u.X v) : ∀ v, (combined_evaluation_function s (weighted_family.delta_family A) u).X v := Sum.rec (fun _ => ω) x

theorem tensor_unit_T_simplicity (s : ℝ) (u : weighted_family A) (ω x) : (combined_evaluation_function s (weighted_family.delta_family A) u).T (delta_object s u ω x) = u.T ω x :=
  (tensor_product_T_decomposition_symmetric_structure_construction_2 ..).trans ((sum_congr rfl fun _ _ => congrArg (· * _) (unit_T_is_indicator ..)).trans (sum_indicator_eq_at_symm_indexed_norm_entropy_fiber _ _))

theorem tensor_unit_simplicity (s : ℝ) (u : weighted_family A) (ω x) : (combined_evaluation_function s (weighted_family.delta_family A) u).step_integral (delta_object s u ω x) = u.step_integral x :=
  (sum_selection_value ..).trans ((congrArg (· + _) (unit_is_zero _)).trans (zero_add _))

theorem tensor_unit_T_nonzero (s : ℝ) {u : weighted_family A} (hu : ∃ ω, u.T ω ≠ 0) : (combined_evaluation_function s (weighted_family.delta_family A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  exact Function.ne_iff.2 ⟨delta_object s u ω x, (tensor_unit_T_simplicity ..).trans_ne hx⟩

section tensor_balance_indicator
variable (s : ℝ) (u : weighted_family A) (m : ℕ)

def tensor_balance_indicator : flat_instance_indexed_norm_entropy_fiber := flat_instance_fiber_sigma.Sub_prod fun _ : Fin m => combined_evaluation_function s (weighted_family.delta_family A) u

variable {m} in
def tensor_power_X_construction (ω : Fin m → A) (x : Fin m → ∀ v, u.X v) : ∀ v, (tensor_balance_indicator s u m).X v :=
  fun p => delta_object s u (ω p.1) (x p.1) p.2

theorem tensor_power_T_product (ω x) : (tensor_balance_indicator s u m).T (tensor_power_X_construction s u ω x) = ∏ p, u.T (ω p) (x p) :=
  Fintype.prod_congr (fun p => (combined_evaluation_function s (weighted_family.delta_family A) u).T (delta_object s u (ω p) (x p))) _ fun p => tensor_unit_T_simplicity s u (ω p) (x p)

theorem tensor_power_sum (ω x) : (tensor_balance_indicator s u m).step_integral (tensor_power_X_construction s u ω x) = ∑ p, u.step_integral (x p) :=
  (flat_instance_fiber_sigma.pi_expectation ..).trans (sum_congr rfl fun p _ => tensor_unit_simplicity s u (ω p) (x p))

variable {u}
theorem tensor_power_T_nonzero (hu : ∃ ω, u.T ω ≠ 0) : (tensor_balance_indicator s u m).T ≠ 0 := flat_instance_fiber_sigma.sigma_nonzero_of_all_nonzero fun _ => tensor_unit_T_nonzero s hu

theorem tensor_power_scales (hu : ∃ ω, u.T ω ≠ 0) : (tensor_balance_indicator s u m).flat_energy F = m * (combined_evaluation_function s (weighted_family.delta_family A) u).flat_energy F := by
  rw [tensor_balance_indicator, flat_instance_fiber_sigma.sigma_weighted_count_sum F _ fun _ => tensor_unit_T_nonzero s hu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
end tensor_balance_indicator

theorem unit_tensor_unit_log [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (combined_evaluation_function s (weighted_family.delta_family A) (weighted_family.delta_family A)).flat_energy F = s * Real.log (Fintype.card A) := by
  have h := ex_of_scaled_pair_eq_one (A := A) F hs 1
  rw [flat_instance_indexed_norm_entropy_fiber.ex_formula_nonzero F 1 (a := computable_pair_computable_function_closure_5_2 s _ _) (tensor_unit_T_nonzero s unit_T_nonzero), div_one, Real.exp_eq_one_iff] at h
  rw [← offset_by_log_cardinality, h, zero_add]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetric_structure_construction
