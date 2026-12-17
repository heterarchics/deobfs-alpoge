module

public import Proofs.weighted_family_properties
public import Proofs.matrix_weight_decomposition_2
public import Proofs.flat_instance_sigma_decomposition

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetric_structure_construction
open Flat (eval_subst_valuation)

variable (F : Flat) {A : Type} [Fintype A]

theorem height_order_morphism {a b : flat_instance_indexed_norm_entropy_fiber} (ψ : (∀ v, a.X v) → ∀ v, b.X v)
    (hψ : ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → ψ x₁ v' = ψ x₂ v')
    (hT : ∀ x, a.T x = b.T (ψ x))
    (hw : ∀ x, a.T x ≠ 0 → a.step_integral x ≤ b.step_integral (ψ x)) : a.structure_dominance_transitive_closure b := by
  refine (flat_instance_indexed_norm_entropy_fiber.kernel_implies_morphism (K := fun x x' => Z_F_family (x' = ψ x)) ?_ (fun x => ?_) ?_).g_S_bound
  · refine kernel_contains_indicator_of_intersection b.y (fun j x x' => x' j = ψ x j) (fun j x₁ x₂ x₁' x₂' h h' => ?_)
      fun _ _ => funext_iff
    show (x₁' j = ψ x₁ j) = (x₂' j = ψ x₂ j)
    rw [h' j rfl, hψ j x₁ x₂ h]
  · rw [hT, sum_indicator_singleton_right]
  · intro x x' hb hK
    obtain rfl := indicator_nonzero_iff.1 hK
    exact hw x (hT x ▸ hb)

theorem height_bound_single_perturbation (a : flat_instance_indexed_norm_entropy_fiber) (h0 : a.T ≠ 0) (v : a.V) (y : a.V → grid_pair)
    (hy : ∀ u, u ≠ v → y u = a.y u) :
    (a.update_fields y a.wt a.w_is_grade_zero).int_to_real_add_hom F ≤ a.int_to_real_add_hom F + dist (a.y v) (y v) * Real.log (Fintype.card (a.X v)) := by
  have hu : y = Function.update a.y v (y v) := Function.eq_update_iff.2 ⟨rfl, hy⟩
  have := entropy_update_bound_indexed_norm_entropy_fiber F.tovaluation_class_entropy_decomposition_determinant_3 h0 a.y a.wt v (y v) univ fun _ _ => mem_univ _
  rw [card_univ, F.dist_eq_3, ← hu, mul_comm] at this
  change (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 y).sup_valuation_ratio a.T a.wt + a.w_is_grade_zero ≤ (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 a.y).sup_valuation_ratio a.T a.wt + a.w_is_grade_zero + _
  linarith

theorem height_bound_bounded_perturbation {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : flat_instance_indexed_norm_entropy_fiber)
    (h0 : a.T ≠ 0) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → grid_pair) {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) :
    (a.tensor_X_extension v₀ c q).int_to_real_add_hom F ≤ a.int_to_real_add_hom F + Real.pi * R * Real.log (Fintype.card M) := by
  have h := flat_instance_indexed_norm_entropy_fiber.entropy_bound_with_perturbation F a v₀ c q hR hq one_pos
  rw [flat_instance_indexed_norm_entropy_fiber.ex_eq_exp_when_nonzero F 1 ((a.extend_dominates_original v₀ c q).equiv_nonzero_T h0), flat_instance_indexed_norm_entropy_fiber.ex_eq_exp_when_nonzero F 1 h0,
    ← Real.exp_add, Real.exp_le_exp] at h
  simpa using h

theorem height_convexity (a : flat_instance_indexed_norm_entropy_fiber) (h0 : a.T ≠ 0) (y y' : a.V → grid_pair) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.update_fields (s • y + t • y') (s • w + t • w') (s * c + t * c')).int_to_real_add_hom F ≤
      s * (a.update_fields y w c).int_to_real_add_hom F + t * (a.update_fields y' w' c').int_to_real_add_hom F := by
  have h := (entropy_convex_on_univ F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
  change (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 (s • y + t • y')).sup_valuation_ratio a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 y).sup_valuation_ratio a.T w + c) + t * ((entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 y').sup_valuation_ratio a.T w' + c')
  linarith

theorem config_congruence (a : flat_instance_indexed_norm_entropy_fiber) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.update_fields y w c = a.update_fields y' w' c' := by
  subst hy hw hc; rfl

theorem trigamma_addition (s t : ℝ) : (!₂[0, s] : grid_pair) + !₂[0, t] = !₂[0, s + t] := by
  ext i; fin_cases i <;> simp

theorem smul_dirac_eq_dirac_scaled (s t : ℝ) : s • (!₂[0, t] : grid_pair) = !₂[0, s * t] := by
  ext i; fin_cases i <;> simp

theorem dirac_zero_eq_zero : (!₂[0, 0] : grid_pair) = 0 := by
  ext i; fin_cases i <;> simp

theorem norm_dirac_nonneg {s : ℝ} (hs : 0 ≤ s) : ‖(!₂[0, s] : grid_pair)‖ = s := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq hs]

def property_analytic_covering (s : ℝ) (t u : weighted_family A) : flat_instance_indexed_norm_entropy_fiber := opaque_ext_implies_bound s t u fun β α => Z_F_family (β = α)

theorem entropy_shift_by_card_log (s : ℝ) (t u : weighted_family A) :
    (pair_height_add s t u).int_to_real_add_hom F + s * Real.log (Fintype.card A) = (property_analytic_covering s t u).int_to_real_add_hom F := by
  simp only [pair_height_add, flat_instance_indexed_norm_entropy_fiber.up_shifts, neg_add_cancel_right]; rfl

theorem tensor_product_T_decomposition_symmetric_structure_construction_3 (s : ℝ) (t u : weighted_family A) (z) :
    (property_analytic_covering s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  simp only [property_analytic_covering, opaque_ext_implies_bound, mul_assoc]
  exact sum_congr rfl fun β _ => sum_indicator_singleton_left β fun α => t.T β _ * u.T α _

theorem unit_T_eq_indicator (ω : A) (z) : (weighted_family.pair_bounded A).T ω z = Z_F_family (z () = ω) := by
  rfl

theorem unit_eq_zero (z) : (weighted_family.pair_bounded A).step_integral z = 0 := by
  simp [weighted_family.step_integral, weighted_family.pair_bounded]

theorem unit_T_nonzero_exists [Nonempty A] : ∃ ω, (weighted_family.pair_bounded A).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty A›
  exact ⟨ω, Function.ne_iff.2 ⟨fun _ => ω, show Z_F_family (ω = ω) ≠ 0 by simp [Z_F_family]⟩⟩

def delta_object (s : ℝ) (u : weighted_family A) (ω : A) (x : ∀ v, u.X v) : ∀ v, (property_analytic_covering s (weighted_family.pair_bounded A) u).X v :=
  Sum.rec (fun _ => ω) x

theorem tensor_product_T_preserved (s : ℝ) (u : weighted_family A) (ω x) : (property_analytic_covering s (weighted_family.pair_bounded A) u).T (delta_object s u ω x) = u.T ω x := by
  rw [tensor_product_T_decomposition_symmetric_structure_construction_3]
  simp only [delta_object]
  exact sum_indicator_singleton_left ω fun ω' => u.T ω' x

theorem tensor_product_preserved (s : ℝ) (u : weighted_family A) (ω x) :
    (property_analytic_covering s (weighted_family.pair_bounded A) u).step_integral (delta_object s u ω x) = u.step_integral x := by
  exact (bifunctor_section_eval s _ u _ (delta_object s u ω x)).trans
    ((congrArg (· + _) (unit_eq_zero _)).trans (zero_add _))

theorem tensor_product_T_nonzero (s : ℝ) {u : weighted_family A} (hu : ∃ ω, u.T ω ≠ 0) : (property_analytic_covering s (weighted_family.pair_bounded A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  exact Function.ne_iff.2 ⟨delta_object s u ω x, by rwa [tensor_product_T_preserved]⟩

section tensor_balance_indicator
variable (s : ℝ) (u : weighted_family A) (m : ℕ)

def tensor_balance_indicator : flat_instance_indexed_norm_entropy_fiber := flat_instance_fiber_sigma.iInf_mem_x fun _ : Fin m => property_analytic_covering s (weighted_family.pair_bounded A) u

variable {m} in
def tensor_power_X_construction (ω : Fin m → A) (x : Fin m → ∀ v, u.X v) : ∀ v, (tensor_balance_indicator s u m).X v :=
  fun p => delta_object s u (ω p.1) (x p.1) p.2

theorem multi_tensor_T_product_formula (ω x) : (tensor_balance_indicator s u m).T (tensor_power_X_construction s u ω x) = ∏ p, u.T (ω p) (x p) := by
  show ∏ p, (property_analytic_covering s (weighted_family.pair_bounded A) u).T (delta_object s u (ω p) (x p)) = _
  exact prod_congr rfl fun p _ => tensor_product_T_preserved s u (ω p) (x p)

theorem multi_tensor_sum_formula (ω x) : (tensor_balance_indicator s u m).step_integral (tensor_power_X_construction s u ω x) = ∑ p, u.step_integral (x p) := by
  exact (flat_instance_fiber_sigma.sigma_type_weight_decomposition _ (tensor_power_X_construction s u ω x)).trans
    (sum_congr rfl fun p _ => tensor_product_preserved s u (ω p) (x p))

variable {u}
theorem multi_tensor_T_nonzero (hu : ∃ ω, u.T ω ≠ 0) : (tensor_balance_indicator s u m).T ≠ 0 := by
  exact flat_instance_fiber_sigma.pi_nonzero fun _ => tensor_product_T_nonzero s hu

theorem multi_tensor_entropy_scaling (hu : ∃ ω, u.T ω ≠ 0) : (tensor_balance_indicator s u m).int_to_real_add_hom F = m * (property_analytic_covering s (weighted_family.pair_bounded A) u).int_to_real_add_hom F := by
  unfold tensor_balance_indicator
  rw [flat_instance_fiber_sigma.sigma_sum_x F _ fun _ => tensor_product_T_nonzero s hu, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
end tensor_balance_indicator

theorem entropy_of_uniform_eq_log_card [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (property_analytic_covering s (weighted_family.pair_bounded A) (weighted_family.pair_bounded A)).int_to_real_add_hom F = s * Real.log (Fintype.card A) := by
  have h := bilinear_form_trivial_expectation F (A := A) hs 1
  unfold flat_instance_indexed_norm_entropy_fiber.ex at h
  split_ifs at h with hT
  · norm_num at h
  rw [div_one, Real.exp_eq_one_iff] at h
  rw [← entropy_shift_by_card_log, h, zero_add]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetric_structure_construction
