module

public import Proofs.dual_lift_valuation_span

@[expose] public section

open Polynomial TensorProduct Matrix
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] {m : ℕ}

def matrix_entries_in_valuation_ring (s : OnePoint K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop := ∀ i j, g i j ∈ computable_with_exp_bound s
abbrev card_le_pow_self (g : SpecialLinearGroup (Fin 2) K) : SpecialLinearGroup (Fin 2) (RatFunc K) :=
  SpecialLinearGroup.map (algebraMap K (RatFunc K)) g
def unit_from_element_power (c : K) (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (teichm_ller_lift c ^ n) (pow_ne_zero n (ne_zero_filtration_weighted_representation c))
def unit_X_power (K : Type) [Field K] (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (RatFunc.X ^ n) (pow_ne_zero n RatFunc.X_ne_zero)

structure perm_preserves_agreement_sets {k : ℕ} (b : Fin k → K) (κ : Fin k → SpecialLinearGroup (Fin 2) K) (n : Fin k → ℕ) (G : ℕ)
    (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop where
  node : ∀ v, ∃ r, matrix_entries_in_valuation_ring (b v : OnePoint K) r ∧ g = card_le_pow_self (κ v) * diagonal_unit (unit_from_element_power (b v) (n v)) * r
  off : ∀ s : K, (∀ v, s ≠ b v) → matrix_entries_in_valuation_ring (s : OnePoint K) g
  infty : ∃ r, matrix_entries_in_valuation_ring OnePoint.infty r ∧ g = r * diagonal_unit (unit_X_power K G)

structure homogeneous_eval_membership_relation (K W : Type) [Field K] [AddCommGroup W] [Module K W] (m : ℕ) extends sl2_representation_data K W m where
  idem : ∀ i, π i * π i = π i
  greedy_orthogonal_outside : ∀ i j, i ≠ j → π i * π j = 0
  out : ∀ i ∉ Finset.Ico (-(m : ℤ)) m, π i = 0
  pi_commute : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ
  eval_base_change : ∀ g, (ϱ (card_le_pow_self g)).1 = (ρ g).1.baseChange (RatFunc K)
  eval_eq_sum_2 : ∀ β, (ϱ (upper_unipotent_probabilistic_independence_bounds β)).1 = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • (V l).baseChange (RatFunc K)
  eval_eq_2 : ∀ t : (RatFunc K)ˣ, (ϱ (diagonal_unit t)).1 =
    ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (t : RatFunc K) ^ (-2 * i - 1) • (π i).baseChange (RatFunc K)
  h_preserves_span : ∀ s g, matrix_entries_in_valuation_ring s g → ∀ S, tosl2_representation_data.filter_structure_shift_lift_convexity S → ∀ w ∈ regular_span_submodule s S, (ϱ g).1 w ∈ regular_span_submodule s S
  eval_membership_cond : ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
    (∀ i j, regular_at_point (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
    ∀ w x, approximation_at_point_probabilistic_independence_bounds c w x → approximation_at_point_probabilistic_independence_bounds c ((ϱ g).1 w) ((ρ g₀).1 x)

namespace homogeneous_eval_membership_relation
variable (R : homogeneous_eval_membership_relation K W m)
abbrev pi_base_change (i : ℤ) : Module.End (RatFunc K) (RatFunc K ⊗[K] W) := (R.π i).baseChange (RatFunc K)

theorem rho_mul_graded_representation_weighted_orthogonality (g g' : SpecialLinearGroup (Fin 2) (RatFunc K)) (w) :
    (R.ϱ (g * g')).1 w = (R.ϱ g).1 ((R.ϱ g').1 w) := by rw [map_mul]; rfl
theorem top_is_admissible : R.tosl2_representation_data.filter_structure_shift_lift_convexity ⊤ := fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
theorem pi_orthogonality (i j : ℤ) (w) : R.pi_base_change i (R.pi_base_change j w) = if i = j then R.pi_base_change j w else 0 := by
  rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul]
  split_ifs with h
  · rw [h, R.idem]
  · simp [R.greedy_orthogonal_outside i j h]

theorem rho_diag_action (t : (RatFunc K)ˣ) {i : ℤ} {w} (h : R.pi_base_change i w = w) :
    (R.ϱ (diagonal_unit t)).1 w = (t : RatFunc K) ^ (-2 * i - 1) • w := by
  by_cases hi : i ∈ Finset.Ico (-(m : ℤ)) m
  · rw [R.eval_eq_2, LinearMap.sum_apply, Finset.sum_eq_single_of_mem i hi, LinearMap.smul_apply, h]
    intro j _ hj
    rw [← h, LinearMap.smul_apply, R.pi_orthogonality, ite_eq_right hj, smul_zero]
  · obtain rfl : w = 0 := by rw [← h, pi_base_change, R.out i hi]; simp
    simp

variable {R}
theorem rho_preserves_weighted_span {c : K} {z : ℤ → Submodule K W} (hz : ∀ a, R.tosl2_representation_data.filter_structure_shift_lift_convexity (z a)) {g}
    (hg : matrix_entries_in_valuation_ring (c : OnePoint K) g) {w} (hw : w ∈ fiber_weighted_sum c z) : (R.ϱ g).1 w ∈ fiber_weighted_sum c z :=
  filtration_induction _ _ (fun a _ hr _ hx => eigenspace_element_in_filtration a (R.h_preserves_span _ g hg _ (hz a) _ (tensor_element_in_span hr hx))) hw

theorem rho_maps_between_weighted_spans {c : K} {z z' : ℤ → Submodule K W} {κ : SpecialLinearGroup (Fin 2) K} {n : ℕ}
    (hz : ∀ a i, ∀ x ∈ z a, (R.ρ κ).1 (R.π i x) ∈ z' (a + n * (2 * i + 1))) {w} (hw : w ∈ fiber_weighted_sum c z) :
    (R.ϱ (card_le_pow_self κ * diagonal_unit (unit_from_element_power c n))).1 w ∈ fiber_weighted_sum c z' := by
  refine filtration_induction _ _ (fun a r hr x hx => ?_) hw
  rw [R.rho_mul_graded_representation_weighted_orthogonality, R.eval_eq_2, R.eval_base_change, LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  have e : teichm_ller_lift c ^ (-a) * ((unit_from_element_power c n : (RatFunc K)ˣ) : RatFunc K) ^ (-2 * i - 1) =
      teichm_ller_lift c ^ (-(a + n * (2 * i + 1))) := by
    rw [unit_from_element_power, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (ne_zero_filtration_weighted_representation c)]
    congr 1; ring
  rw [LinearMap.smul_apply, map_smul, smul_smul, e, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  exact generator_in_filtration _ hr (hz a i x hx)

variable {k : ℕ} {b : Fin k → K} {κ : Fin k → SpecialLinearGroup (Fin 2) K} {n : Fin k → ℕ} {G : ℕ}
  {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {z z' : Fin k → ℤ → Submodule K W}

theorem rho_preserves_generalized_weighted (hg : perm_preserves_agreement_sets b κ n G g) (hs : ∀ v a, R.tosl2_representation_data.filter_structure_shift_lift_convexity (z v a))
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) {c i : ℤ} {w}
    (hw : poly_degree_bound_structure b z c w) (hi : R.pi_base_change i w = w) : poly_degree_bound_structure b z' (c + G * (2 * i + 1)) ((R.ϱ g).1 w) := by
  refine ⟨fun v => ?_, fun s h => R.h_preserves_span _ g (hg.off s h) _ R.top_is_admissible _ (hw.off s h), ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hg.node v
    rw [R.rho_mul_graded_representation_weighted_orthogonality]
    exact rho_maps_between_weighted_spans (hz v) (rho_preserves_weighted_span (hs v) hr (hw.node v))
  · obtain ⟨r, hr, rfl⟩ := hg.infty
    have e : (RatFunc.X : RatFunc K) ^ (c + G * (2 * i + 1)) * ((unit_X_power K G : (RatFunc K)ˣ) : RatFunc K) ^ (-2 * i - 1) =
        RatFunc.X ^ c := by
      rw [unit_X_power, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero]
      congr 1; ring
    rw [R.rho_mul_graded_representation_weighted_orthogonality, R.rho_diag_action _ hi, ← map_smul, smul_smul, e]
    exact R.h_preserves_span _ r hr _ R.top_is_admissible _ hw.infty

variable (R b z) in
def graded_component_graded_representation_weighted_orthogonality (G : ℕ) (c : ℤ) : Submodule (RatFunc K) (RatFunc K ⊗[K] W) :=
  Submodule.span (RatFunc K) {w | ∃ i : ℤ, poly_degree_bound_structure b z (c - G * (2 * i + 1)) w ∧ R.pi_base_change i w = w}

theorem pi_maps_graded_component (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    R.pi_base_change i w ∈ R.graded_component_graded_representation_weighted_orthogonality b z G (c + G * (2 * i + 1)) := by
  refine (Submodule.span_le (p := (R.graded_component_graded_representation_weighted_orthogonality b z G _).comap (R.pi_base_change i))).2 (fun w hw => ?_) hw
  refine Submodule.subset_span ⟨i, ?_, by rw [R.pi_orthogonality, ite_eq_left rfl]⟩
  rw [add_sub_cancel_right]
  exact poly_degree_bound_structure.endomorphism_preserves_multi_point_filtration hw _ fun v a => hπ v a i

theorem rho_preserves_graded_component (hs : ∀ v a, R.tosl2_representation_data.filter_structure_shift_lift_convexity (z v a)) (t : (RatFunc K)ˣ) (β : RatFunc K) {c : ℤ} {w}
    (hw : w ∈ R.graded_component_graded_representation_weighted_orthogonality b z G c) : (R.ϱ (diagonal_unit t * upper_unipotent_probabilistic_independence_bounds β)).1 w ∈ R.graded_component_graded_representation_weighted_orthogonality b z G c := by
  have hV (l : ℕ) : ∀ w ∈ R.graded_component_graded_representation_weighted_orthogonality b z G c, (R.V l).baseChange (RatFunc K) w ∈ R.graded_component_graded_representation_weighted_orthogonality b z G c := by
    refine (Submodule.span_le (p := (R.graded_component_graded_representation_weighted_orthogonality b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    refine Submodule.subset_span ⟨i + l, (hw.endomorphism_preserves_multi_point_filtration _ fun v a => (hs v a l).2).complement_antitone ?_, ?_⟩
    · have : (0 : ℤ) ≤ G * l := by positivity
      linarith
    · rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul, R.pi_commute, LinearMap.baseChange_mul,
        Module.End.mul_apply, hi]
  have hd : ∀ w ∈ R.graded_component_graded_representation_weighted_orthogonality b z G c, (R.ϱ (diagonal_unit t)).1 w ∈ R.graded_component_graded_representation_weighted_orthogonality b z G c := by
    refine (Submodule.span_le (p := (R.graded_component_graded_representation_weighted_orthogonality b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, R.rho_diag_action t hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hw, hi⟩)
  rw [R.rho_mul_graded_representation_weighted_orthogonality, R.eval_eq_sum_2, LinearMap.sum_apply]
  exact hd _ (sum_mem fun l _ => Submodule.smul_mem _ _ (hV l w hw))

theorem rho_pi_maps_graded (hg : perm_preserves_agreement_sets b κ n G g) (hs : ∀ v a, R.tosl2_representation_data.filter_structure_shift_lift_convexity (z v a))
    (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a)
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) (t : (RatFunc K)ˣ)
    (β : RatFunc K) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    (R.ϱ (g * (diagonal_unit t * upper_unipotent_probabilistic_independence_bounds β))).1 (R.pi_base_change i w) ∈ gen b z' (c + G * (2 * i + 1)) := by
  rw [R.rho_mul_graded_representation_weighted_orthogonality]
  refine (Submodule.span_le (p := (gen b z' _).comap (R.ϱ g).1)).2 ?_
    (rho_preserves_graded_component hs t β (pi_maps_graded_component (G := G) hπ i hw))
  rintro u ⟨j, hu, hj⟩
  have := rho_preserves_generalized_weighted hg hs hz hu hj
  rw [sub_add_cancel] at this
  exact Submodule.subset_span this
end homogeneous_eval_membership_relation

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
