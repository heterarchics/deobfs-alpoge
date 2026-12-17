module

public import Proofs.sl2_matrix_fundamentals
import Proofs.valuation_subring_local_ring
import Proofs.exponential_valuation_tensor

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open Matrix TensorProduct
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

structure sl2_representation_data (K W : Type) [Field K] [AddCommGroup W] [Module K W] (n : ℕ) where
  π : ℤ → Module.End K W
  U : ℕ → Module.End K W
  V : ℕ → Module.End K W
  ρ : SpecialLinearGroup (Fin 2) K →* (Module.End K W)ˣ
  h_rho_lower_tri : ∀ α, (ρ (special_linear_group_lower_triangular α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • U l
  upper_unipotent_action_eq : ∀ β, (ρ (upper_unipotent_probabilistic_independence_bounds β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • V l
  diag_unit_action : ∀ t : Kˣ, (ρ (diagonal_unit t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : K) ^ (-2 * i - 1) • π i
def regular_at_point (s : OnePoint K) (r : RatFunc K) : Prop := s.elim (r.intDegree ≤ 0) fun c => r.denom.eval c ≠ 0
def regular_span_submodule (s : OnePoint K) (S : Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ r x, regular_at_point s r ∧ x ∈ S ∧ w = r ⊗ₜ x}
def approximation_at_point_probabilistic_independence_bounds (c : K) (w : RatFunc K ⊗[K] W) (x : W) : Prop :=
  ∃ w' ∈ regular_span_submodule (c : OnePoint K) (⊤ : Submodule K W), w = 1 ⊗ₜ x + (RatFunc.X - RatFunc.C c) • w'
private theorem regular_at_point_iff_valuation_subring_membership {s : OnePoint K} {r : RatFunc K} : regular_at_point s r ↔ r ∈ sl2_valuation_lifts.truncated_weighted_vector s := sl2_valuation_lifts.mem_local_ring_iff.symm
private theorem tensor_element_in_span {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ sl2_valuation_lifts.truncated_weighted_vector s)
    (hx : x ∈ S) : r ⊗ₜ x ∈ regular_span_submodule s S := Submodule.subset_span ⟨r, x, regular_at_point_iff_valuation_subring_membership.2 hr, hx, rfl⟩
private theorem dual_eval_preserves_valuation_module {s : OnePoint K} {S : Submodule K W} (f : Module.Dual K W) {w : RatFunc K ⊗[K] W}
    (hw : w ∈ regular_span_submodule s S) : sl2_valuation_lifts.dual_base_change (RatFunc K) f w ∈ sl2_valuation_lifts.truncated_weighted_vector s := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r, x, hr, -, rfl⟩ := hw
    rw [sl2_valuation_lifts.dual_base_change_tmul]
    exact sl2_valuation_lifts.smul_mem_local_ring _ (regular_at_point_iff_valuation_subring_membership.1 hr)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul k a _ ha => rw [LinearMap.map_smul_of_tower]; exact sl2_valuation_lifts.smul_mem_local_ring _ ha
theorem approximation_at_point_probabilistic_independence_bounds.unique_2 {c : K} {w : RatFunc K ⊗[K] W} {x x' : W} (h : approximation_at_point_probabilistic_independence_bounds c w x) (h' : approximation_at_point_probabilistic_independence_bounds c w x') :
    x = x' := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', e⟩ := h'
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro f
  have e' := congrArg (sl2_valuation_lifts.dual_base_change (RatFunc K) f) e
  simp only [map_add, map_smul, sl2_valuation_lifts.dual_base_change_tmul, smul_eq_mul, RatFunc.smul_eq_C_mul, mul_one] at e'
  refine sl2_valuation_lifts.no_torsion_in_local_ring (c := c) (sub_mem (dual_eval_preserves_valuation_module f hu') (dual_eval_preserves_valuation_module f hu)) ?_
  rw [map_sub, map_sub]
  linear_combination e'
def sl2_representation_data.filter_structure_shift_lift_convexity {n : ℕ} (R : sl2_representation_data K W n) (S : Submodule K W) : Prop :=
  ∀ l, (∀ x ∈ S, R.U l x ∈ S) ∧ ∀ x ∈ S, R.V l x ∈ S
private theorem endomorphism_preserves_valuation_module {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ sl2_valuation_lifts.truncated_weighted_vector s)
    {T : Module.End K W} (hT : ∀ x ∈ S, T x ∈ S) {w : RatFunc K ⊗[K] W} (hw : w ∈ regular_span_submodule s S) :
    r • T.baseChange (RatFunc K) w ∈ regular_span_submodule s S := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r', x, hr', hx, rfl⟩ := hw
    rw [LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul]
    exact tensor_element_in_span (mul_mem hr (regular_at_point_iff_valuation_subring_membership.1 hr')) (hT x hx)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, smul_add]; exact add_mem ha hb
  | smul k a _ ha => rw [LinearMap.map_smul_of_tower, smul_comm]; exact Submodule.smul_mem _ _ ha
private theorem sum_endomorphism_preserves_valuation_module {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ sl2_valuation_lifts.truncated_weighted_vector s) (N : ℕ)
    {T : ℕ → Module.End K W} (hT : ∀ l, ∀ x ∈ S, T l x ∈ S) {w : RatFunc K ⊗[K] W} (hw : w ∈ regular_span_submodule s S) :
    (∑ l ∈ Finset.range N, r ^ l • (T l).baseChange (RatFunc K)) w ∈ regular_span_submodule s S := by
  rw [LinearMap.sum_apply]
  exact sum_mem fun l _ => endomorphism_preserves_valuation_module (pow_mem hr l) (hT l) hw
private theorem approximation_at_point_probabilistic_independence_bounds.zero_2 (c : K) : approximation_at_point_probabilistic_independence_bounds c (0 : RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
private theorem approximation_at_point_probabilistic_independence_bounds.add {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W} (h : approximation_at_point_probabilistic_independence_bounds c w x) (h' : approximation_at_point_probabilistic_independence_bounds c w' x') :
    approximation_at_point_probabilistic_independence_bounds c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [tmul_add, smul_add]; abel⟩
private theorem approximation_at_point_probabilistic_independence_bounds.evaluation_scalar_endomorphism {c : K} (r : sl2_valuation_lifts.truncated_weighted_vector (c : OnePoint K)) (T : Module.End K W)
    {w : RatFunc K ⊗[K] W} {x : W} (h : approximation_at_point_probabilistic_independence_bounds c w x) :
    approximation_at_point_probabilistic_independence_bounds c (r.1 • T.baseChange (RatFunc K) w) (sl2_valuation_lifts.ev c r • T x) := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨r', hr', e⟩ := sl2_valuation_lifts.local_ring_taylor_decomposition r
  refine ⟨r' ⊗ₜ T x + r.1 • T.baseChange (RatFunc K) u,
    add_mem (tensor_element_in_span hr' trivial) (endomorphism_preserves_valuation_module r.2 (fun _ _ => Submodule.mem_top) hu), ?_⟩
  have e' : r.1 • ((1 : RatFunc K) ⊗ₜ[K] T x) = 1 ⊗ₜ (sl2_valuation_lifts.ev c r • T x) + (RatFunc.X - RatFunc.C c) • (r' ⊗ₜ T x) := by
    rw [← smul_tmul, smul_tmul', smul_tmul', ← add_tmul, RatFunc.smul_eq_C_mul, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one, ← e]
  rw [map_add, map_smul, LinearMap.baseChange_tmul, smul_add, smul_add, e', smul_comm r.1, add_assoc]
private theorem approximation_at_point_probabilistic_independence_bounds.system_power_series {c : K} (r : sl2_valuation_lifts.truncated_weighted_vector (c : OnePoint K)) (N : ℕ) (T : ℕ → Module.End K W)
    {w : RatFunc K ⊗[K] W} {x : W} (h : approximation_at_point_probabilistic_independence_bounds c w x) :
    approximation_at_point_probabilistic_independence_bounds c ((∑ l ∈ Finset.range N, r.1 ^ l • (T l).baseChange (RatFunc K)) w)
      ((∑ l ∈ Finset.range N, sl2_valuation_lifts.ev c r ^ l • T l) x) := by
  induction N with
  | zero => simpa using approximation_at_point_probabilistic_independence_bounds.zero_2 c
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.add_apply]
    have := h.evaluation_scalar_endomorphism (r ^ N) (T N)
    rw [map_pow] at this
    exact ih.add this
private theorem sl2_local_ring_generation {A : Type} [CommRing A] [IsLocalRing A]
    {p : SpecialLinearGroup (Fin 2) A → Prop} (hl : ∀ a, p (special_linear_group_lower_triangular a)) (hu : ∀ a, p (upper_unipotent_probabilistic_independence_bounds a))
    (hm : ∀ g h, p g → p h → p (g * h)) (g : SpecialLinearGroup (Fin 2) A) : p g := by
  have h₀ : special_linear_group_lower_triangular (0 : A) = 1 := by simpa using sl2_valuation_lifts.additive_to_multiplicative_sl2_valuation_lifts_2 (0 : A) 0
  have h₀' : upper_unipotent_probabilistic_independence_bounds (0 : A) = 1 := by simpa using sl2_valuation_lifts.additive_to_multiplicative_sl2_valuation_lifts_3 (0 : A) 0
  have hg : g ∈ Subgroup.closure (Set.range (special_linear_group_lower_triangular (A := A)) ∪ Set.range upper_unipotent_probabilistic_independence_bounds) := by
    rw [sl2_generated_by_elementary_over_local_ring_probabilistic_independence_bounds_2]; trivial
  induction hg using Subgroup.closure_induction'' with
  | mem x hx => obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hx; exacts [hl a, hu a]
  | inv_mem x hx =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hx
    · rw [inv_eq_of_mul_eq_one_right (b := special_linear_group_lower_triangular (-a)) (by rw [← sl2_valuation_lifts.additive_to_multiplicative_sl2_valuation_lifts_2, add_neg_cancel, h₀])]
      exact hl _
    · rw [inv_eq_of_mul_eq_one_right (b := upper_unipotent_probabilistic_independence_bounds (-a)) (by rw [← sl2_valuation_lifts.additive_to_multiplicative_sl2_valuation_lifts_3, add_neg_cancel, h₀'])]
      exact hu _
  | one => exact h₀ ▸ hl 0
  | mul x y _ _ hx hy => exact hm x y hx hy
private theorem ring_hom_factorization_derivation_valuation_restriction_tools_dup {s : OnePoint K} (g : SpecialLinearGroup (Fin 2) (RatFunc K))
    (hg : ∀ i j, regular_at_point s (g i j)) :
    ∃ g' : SpecialLinearGroup (Fin 2) (sl2_valuation_lifts.truncated_weighted_vector s), SpecialLinearGroup.map (sl2_valuation_lifts.truncated_weighted_vector s).subtype g' = g := by
  refine ⟨⟨Matrix.of fun i j => ⟨g i j, regular_at_point_iff_valuation_subring_membership.1 (hg i j)⟩, ?_⟩, rfl⟩
  apply (sl2_valuation_lifts.truncated_weighted_vector s).subtype_injective
  rw [RingHom.map_det, map_one]
  exact g.det_coe
private def sl2_representation_data.rep {n : ℕ} (R : sl2_representation_data K W n) : sl2_valuation_lifts.homogeneous_eval_membership_relation K (Module.End K W) where
  ρ := R.ρ
  u := ⟨2 * n + 1, R.U, fun a => R.ρ (special_linear_group_lower_triangular a), fun a b => by rw [sl2_valuation_lifts.additive_to_multiplicative_sl2_valuation_lifts_2, map_mul], R.h_rho_lower_tri⟩
  v := ⟨2 * n + 1, R.V, fun a => R.ρ (upper_unipotent_probabilistic_independence_bounds a), fun a b => by rw [sl2_valuation_lifts.additive_to_multiplicative_sl2_valuation_lifts_3, map_mul], R.upper_unipotent_action_eq⟩
  eval_eq_rho _ := rfl
  eval_eq_rho_2 _ := rfl
private theorem sl2_representation_data.representation_base_change_existence [Infinite K] {n : ℕ} (R : sl2_representation_data K W n) (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (Module.End F (F ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K F) g)).1 = (R.ρ g).1.baseChange F) ∧
      (∀ α, (ϱ (special_linear_group_lower_triangular α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • (R.U l).baseChange F) ∧
      (∀ β, (ϱ (upper_unipotent_probabilistic_independence_bounds β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange F) ∧
      ∀ t : Fˣ, (ϱ (diagonal_unit t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : F) ^ (-2 * i - 1) • (R.π i).baseChange F := by
  obtain ⟨ϱ, hu, boolean_component_weight, hd, hc⟩ := R.rep.existence_bounded_section F
  let Θ := LinearMap.tensorProductEnd K F W
  have hΘ : ∀ (r : F) (T : Module.End K W), Θ (r ⊗ₜ T) = r • T.baseChange F := fun _ _ => rfl
  have h_kernel_cond : ∀ g, (((Units.map (Θ : _ →* Module.End F (F ⊗[K] W))).comp ϱ) g).1 = Θ (ϱ g).1 := fun _ => rfl
  refine ⟨(Units.map (Θ : _ →* Module.End F (F ⊗[K] W))).comp ϱ, fun g => ?_, fun a => ?_, fun b => ?_, fun t => ?_⟩
  · rw [h_kernel_cond, hc, sl2_valuation_lifts.units_const_include_right_coe, hΘ, one_smul]; rfl
  · rw [h_kernel_cond, hu, sl2_valuation_lifts.exponential_valuation_structure.unit_of_embedding_val, sl2_valuation_lifts.exponential_valuation_structure.eval_exponential_tensor, map_sum]
    exact Finset.sum_congr rfl fun l _ => hΘ _ _
  · rw [h_kernel_cond, boolean_component_weight, sl2_valuation_lifts.exponential_valuation_structure.unit_of_embedding_val, sl2_valuation_lifts.exponential_valuation_structure.eval_exponential_tensor, map_sum]
    exact Finset.sum_congr rfl fun l _ => hΘ _ _
  · rw [h_kernel_cond, hd, R.rep.h0_expansion_formula _ (fun i => -2 * i - 1) R.π R.diag_unit_action, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hΘ, Units.val_zpow_eq_zpow_val]
theorem sl2_representation_data.existence_bounded_section [Infinite K] {n : ℕ} (R : sl2_representation_data K W n) :
    ∃ ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K (RatFunc K)) g)).1 = (R.ρ g).1.baseChange (RatFunc K)) ∧
      (∀ β, (ϱ (upper_unipotent_probabilistic_independence_bounds β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange (RatFunc K)) ∧
      (∀ t : (RatFunc K)ˣ, (ϱ (diagonal_unit t)).1 =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : RatFunc K) ^ (-2 * i - 1) • (R.π i).baseChange (RatFunc K)) ∧
      (∀ s (g : SpecialLinearGroup (Fin 2) (RatFunc K)), (∀ i j, regular_at_point s (g i j)) → ∀ S, R.filter_structure_shift_lift_convexity S →
        ∀ w ∈ regular_span_submodule s S, (ϱ g).1 w ∈ regular_span_submodule s S) ∧
      ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
        (∀ i j, regular_at_point (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
        ∀ w x, approximation_at_point_probabilistic_independence_bounds c w x → approximation_at_point_probabilistic_independence_bounds c ((ϱ g).1 w) ((R.ρ g₀).1 x) := by
  obtain ⟨ϱ, hc, hu, boolean_component_weight, hd⟩ := R.representation_base_change_existence (RatFunc K)
  refine ⟨ϱ, hc, boolean_component_weight, hd, fun s g hg S hS => ?_, fun c g g₀ hg => ?_⟩
  · obtain ⟨g, rfl⟩ := ring_hom_factorization_derivation_valuation_restriction_tools_dup g hg
    clear hg
    induction g using sl2_local_ring_generation with
    | hl a =>
      intro w hw
      rw [sl2_valuation_lifts.map_commutes_sl2_valuation_lifts_2, hu]
      exact sum_endomorphism_preserves_valuation_module a.2 _ (fun l => (hS l).1) hw
    | hu a =>
      intro w hw
      rw [sl2_valuation_lifts.map_commutes_sl2_valuation_lifts_3, boolean_component_weight]
      exact sum_endomorphism_preserves_valuation_module a.2 _ (fun l => (hS l).2) hw
    | hm g h hg hh =>
      intro w hw
      rw [map_mul, map_mul]
      exact hg _ (hh w hw)
  · obtain ⟨g, rfl⟩ := ring_hom_factorization_derivation_valuation_restriction_tools_dup g fun i j => (hg i j).1
    obtain rfl : g₀ = SpecialLinearGroup.map (sl2_valuation_lifts.ev c) g := by
      ext i j
      exact (hg i j).2
    clear hg
    induction g using sl2_local_ring_generation with
    | hl a =>
      intro w x hw
      rw [sl2_valuation_lifts.map_commutes_sl2_valuation_lifts_2, sl2_valuation_lifts.map_commutes_sl2_valuation_lifts_2, hu, R.h_rho_lower_tri]
      exact hw.system_power_series a _ _
    | hu a =>
      intro w x hw
      rw [sl2_valuation_lifts.map_commutes_sl2_valuation_lifts_3, sl2_valuation_lifts.map_commutes_sl2_valuation_lifts_3, boolean_component_weight, R.upper_unipotent_action_eq]
      exact hw.system_power_series a _ _
    | hm g h hg hh =>
      intro w x hw
      rw [map_mul, map_mul, map_mul, map_mul]
      exact hg _ _ (hh w x hw)
end entropy_decomposition_determinant.probabilistic_independence_bounds
