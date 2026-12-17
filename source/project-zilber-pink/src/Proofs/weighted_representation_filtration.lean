module
public import Proofs.tensor_valuation_module

@[expose] public section

open Polynomial TensorProduct Matrix
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] {m : ℕ}

def matrix_entries_in_valuation_ring (s : OnePoint K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop := ∀ i j, g i j ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 s
abbrev ring_hom_agreement_on_vanishing_elements (g : SpecialLinearGroup (Fin 2) K) : SpecialLinearGroup (Fin 2) (RatFunc K) :=
  SpecialLinearGroup.map (algebraMap K (RatFunc K)) g
def unit_from_element_power (c : K) (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (teichm_ller_lift c ^ n) (pow_ne_zero n (ne_zero_filtration_weighted_representation c))
def unit_X_power (K : Type) [Field K] (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (RatFunc.X ^ n) (pow_ne_zero n RatFunc.X_ne_zero)

structure perm_preserves_agreement_sets {k : ℕ} (b : Fin k → K) (κ : Fin k → SpecialLinearGroup (Fin 2) K) (n : Fin k → ℕ) (G : ℕ)
    (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop where
  node : ∀ v, ∃ r, matrix_entries_in_valuation_ring (b v : OnePoint K) r ∧ g = ring_hom_agreement_on_vanishing_elements (κ v) * diag_embed_units (unit_from_element_power (b v) (n v)) * r
  off : ∀ s : K, (∀ v, s ≠ b v) → matrix_entries_in_valuation_ring (s : OnePoint K) g
  infty : ∃ r, matrix_entries_in_valuation_ring OnePoint.infty r ∧ g = r * diag_embed_units (unit_X_power K G)

structure structure_lt_m (K W : Type) [Field K] [AddCommGroup W] [Module K W] (m : ℕ) extends sl2_representation_data K W m where
  idem : ∀ i, π i * π i = π i
  multidim_character_sum : ∀ i j, i ≠ j → π i * π j = 0
  out : ∀ i ∉ Finset.Ico (-(m : ℤ)) m, π i = 0
  pi_commute : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ
  eval_base_change : ∀ g, (ϱ (ring_hom_agreement_on_vanishing_elements g)).1 = (ρ g).1.baseChange (RatFunc K)
  eval_eq_sum_4 : ∀ β, (ϱ (upper_unipotent_probabilistic_independence_bounds β)).1 = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • (V l).baseChange (RatFunc K)
  eval_eq_3 : ∀ t : (RatFunc K)ˣ, (ϱ (diag_embed_units t)).1 =
    ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (t : RatFunc K) ^ (-2 * i - 1) • (π i).baseChange (RatFunc K)
  h_preserves_span : ∀ s g, matrix_entries_in_valuation_ring s g → ∀ S, tosl2_representation_data.filter_structure_shift_lift_convexity S → ∀ w ∈ regular_span_submodule s S, (ϱ g).1 w ∈ regular_span_submodule s S
  eval_membership_cond : ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
    (∀ i j, is_regular_at_point (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
    ∀ w x, approximation_at_point_probabilistic_independence_bounds c w x → approximation_at_point_probabilistic_independence_bounds c ((ϱ g).1 w) ((ρ g₀).1 x)

namespace structure_lt_m
variable (R : structure_lt_m K W m)
abbrev pi_base_change (i : ℤ) : Module.End (RatFunc K) (RatFunc K ⊗[K] W) := (R.π i).baseChange (RatFunc K)

theorem rep_is_multiplicative_graded_representation_weighted_orthogonality (g g' : SpecialLinearGroup (Fin 2) (RatFunc K)) (w) :
    (R.ϱ (g * g')).1 w = (R.ϱ g).1 ((R.ϱ g').1 w) := by
  rw [map_mul]; rfl
theorem top_is_admissible : R.tosl2_representation_data.filter_structure_shift_lift_convexity ⊤ := fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
theorem weight_space_orthogonality (i j : ℤ) (w) : R.pi_base_change i (R.pi_base_change j w) = if i = j then R.pi_base_change j w else 0 := by
  rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul]
  split_ifs with h
  · rw [h, R.idem]
  · rw [R.multidim_character_sum i j h, LinearMap.baseChange_zero]; rfl

theorem torus_action_on_weight (t : (RatFunc K)ˣ) {i : ℤ} {w} (h : R.pi_base_change i w = w) :
    (R.ϱ (diag_embed_units t)).1 w = (t : RatFunc K) ^ (-2 * i - 1) • w := by
  have key : ∀ i', R.pi_base_change i' w = if i' = i then w else 0 := fun i' => by
    conv_lhs => rw [← h]
    rw [R.weight_space_orthogonality, h]
  simp only [R.eval_eq_3, LinearMap.sum_apply, LinearMap.smul_apply, key, smul_ite, smul_zero, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [← h]
    show 0 = _ • (R.π i).baseChange (RatFunc K) w
    rw [R.out i hi, LinearMap.baseChange_zero, LinearMap.zero_apply, smul_zero]

variable {R}
theorem rep_preserves_generated_submodule {c : K} {z : ℤ → Submodule K W} (hz : ∀ a, R.tosl2_representation_data.filter_structure_shift_lift_convexity (z a)) {g}
    (hg : matrix_entries_in_valuation_ring (c : OnePoint K) g) {w} (hw : w ∈ transfer_structure_linear_algebra_transfer c z) : (R.ϱ g).1 w ∈ transfer_structure_linear_algebra_transfer c z :=
  linear_map_mem_of_filtration (R.ϱ g).1 (transfer_structure_linear_algebra_transfer c z) (fun a _ hr _ hx => neg_power_smul_mem a
    (R.h_preserves_span _ g hg _ (hz a) _ (tensor_valuation_membership hr hx))) hw

theorem rep_maps_between_generated_submodules {c : K} {z z' : ℤ → Submodule K W} {κ : SpecialLinearGroup (Fin 2) K} {n : ℕ}
    (hz : ∀ a i, ∀ x ∈ z a, (R.ρ κ).1 (R.π i x) ∈ z' (a + n * (2 * i + 1))) {w} (hw : w ∈ transfer_structure_linear_algebra_transfer c z) :
    (R.ϱ (ring_hom_agreement_on_vanishing_elements κ * diag_embed_units (unit_from_element_power c n))).1 w ∈ transfer_structure_linear_algebra_transfer c z' := by
  refine linear_map_mem_of_filtration _ (transfer_structure_linear_algebra_transfer c z') (fun a r hr x hx => ?_) hw
  simp only [R.rep_is_multiplicative_graded_representation_weighted_orthogonality, R.eval_eq_3, R.eval_base_change, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul, LinearMap.baseChange_tmul]
  refine Submodule.sum_mem _ fun i _ => ?_
  have e : teichm_ller_lift c ^ (-a) * (unit_from_element_power c n : RatFunc K) ^ (-2 * i - 1) = teichm_ller_lift c ^ (-(a + n * (2 * i + 1))) := by
    rw [unit_from_element_power, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (ne_zero_filtration_weighted_representation c)]
    congr 1; ring
  rw [e]
  exact generator_in_filtration _ hr (hz a i x hx)

variable {k : ℕ} {b : Fin k → K} {κ : Fin k → SpecialLinearGroup (Fin 2) K} {n : Fin k → ℕ} {G : ℕ}
  {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {z z' : Fin k → ℤ → Submodule K W}

theorem rep_shifts_generated_submodule (hg : perm_preserves_agreement_sets b κ n G g) (hs : ∀ v a, R.tosl2_representation_data.filter_structure_shift_lift_convexity (z v a))
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) {c i : ℤ} {w}
    (hw : poly_degree_bound_structure b z c w) (hi : R.pi_base_change i w = w) : poly_degree_bound_structure b z' (c + G * (2 * i + 1)) ((R.ϱ g).1 w) where
  node v := by
    obtain ⟨r, hr, e⟩ := hg.node v
    rw [e, R.rep_is_multiplicative_graded_representation_weighted_orthogonality]
    exact rep_maps_between_generated_submodules (hz v) (rep_preserves_generated_submodule (hs v) hr (hw.node v))
  off s hb := R.h_preserves_span _ g (hg.off s hb) ⊤ R.top_is_admissible _ (hw.off s hb)
  infty := by
    obtain ⟨r, hr, e⟩ := hg.infty
    have hX : (RatFunc.X : RatFunc K) ^ (c + G * (2 * i + 1)) * (unit_X_power K G : RatFunc K) ^ (-2 * i - 1) =
        RatFunc.X ^ c := by
      rw [unit_X_power, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero]
      congr 1; ring
    have := R.h_preserves_span _ r hr ⊤ R.top_is_admissible _ hw.infty
    rw [map_smul] at this
    rwa [e, R.rep_is_multiplicative_graded_representation_weighted_orthogonality, R.torus_action_on_weight _ hi, map_smul, smul_smul, hX]

variable (R b z) in
def graded_component_graded_representation_weighted_orthogonality (G : ℕ) (c : ℤ) : Submodule (RatFunc K) (RatFunc K ⊗[K] W) :=
  Submodule.span (RatFunc K) {w | ∃ i : ℤ, poly_degree_bound_structure b z (c - G * (2 * i + 1)) w ∧ R.pi_base_change i w = w}

theorem projection_in_generated_span (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    R.pi_base_change i w ∈ R.graded_component_graded_representation_weighted_orthogonality b z G (c + G * (2 * i + 1)) := by
  have key : gen b z c ≤ (R.graded_component_graded_representation_weighted_orthogonality b z G (c + G * (2 * i + 1))).comap (R.pi_base_change i) := by
    rw [gen, Submodule.span_le]
    intro u (hu : poly_degree_bound_structure b z c u)
    rw [SetLike.mem_coe, Submodule.mem_comap, graded_component_graded_representation_weighted_orthogonality]
    refine Submodule.subset_span ⟨i, ?_, by rw [R.weight_space_orthogonality]; simp⟩
    rw [add_sub_cancel_right]
    exact hu.base_change_end _ fun v a x hx => hπ v a i x hx
  exact key hw

theorem unit_rational_function_preserves_set_membership (hs : ∀ v a, R.tosl2_representation_data.filter_structure_shift_lift_convexity (z v a)) (t : (RatFunc K)ˣ) (β : RatFunc K) {c : ℤ} {w}
    (hw : w ∈ R.graded_component_graded_representation_weighted_orthogonality b z G c) : (R.ϱ (diag_embed_units t * upper_unipotent_probabilistic_independence_bounds β)).1 w ∈ R.graded_component_graded_representation_weighted_orthogonality b z G c := by
  have key : R.graded_component_graded_representation_weighted_orthogonality b z G c ≤ (R.graded_component_graded_representation_weighted_orthogonality b z G c).comap (R.ϱ (diag_embed_units t * upper_unipotent_probabilistic_independence_bounds β)).1 := by
    conv_lhs => rw [graded_component_graded_representation_weighted_orthogonality]
    rw [Submodule.span_le]
    rintro u ⟨i, hu, hui⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, R.rep_is_multiplicative_graded_representation_weighted_orthogonality, R.eval_eq_sum_4]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    have hc : R.pi_base_change (i + l) ((R.V l).baseChange (RatFunc K) u) = (R.V l).baseChange (RatFunc K) u := by
      have := congrArg (fun f : Module.End K W => f.baseChange (RatFunc K) u) (R.pi_commute i l)
      have h_base_change_eq : (R.π i).baseChange (RatFunc K) u = u := hui
      simpa only [LinearMap.baseChange_mul, Module.End.mul_apply, h_base_change_eq] using this
    rw [R.torus_action_on_weight t hc, graded_component_graded_representation_weighted_orthogonality]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i + l, (hu.base_change_end _ fun v a x hx =>
      (hs v a l).2 x hx).mono_order ?_, hc⟩)
    have : (0 : ℤ) ≤ G * l := by positivity
    linarith
  exact key hw

theorem shifted_element_preserves_generalized_set_membership (hg : perm_preserves_agreement_sets b κ n G g) (hs : ∀ v a, R.tosl2_representation_data.filter_structure_shift_lift_convexity (z v a))
    (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a)
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) (t : (RatFunc K)ˣ)
    (β : RatFunc K) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    (R.ϱ (g * (diag_embed_units t * upper_unipotent_probabilistic_independence_bounds β))).1 (R.pi_base_change i w) ∈ gen b z' (c + G * (2 * i + 1)) := by
  have key : R.graded_component_graded_representation_weighted_orthogonality b z G (c + G * (2 * i + 1)) ≤ (gen b z' (c + G * (2 * i + 1))).comap (R.ϱ g).1 := by
    rw [graded_component_graded_representation_weighted_orthogonality, Submodule.span_le]
    rintro u ⟨j, hu, uj_nonzero⟩
    have := rep_shifts_generated_submodule hg hs hz hu uj_nonzero
    rw [sub_add_cancel] at this
    exact Submodule.subset_span this
  rw [R.rep_is_multiplicative_graded_representation_weighted_orthogonality]
  exact key (unit_rational_function_preserves_set_membership hs t β (projection_in_generated_span hπ i hw))
end structure_lt_m

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
