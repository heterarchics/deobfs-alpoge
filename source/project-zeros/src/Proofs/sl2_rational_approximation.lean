module

public import Proofs.sl2_matrix_entries
import Proofs.valuation_subring_ratfunc
import Proofs.units_tensor_characters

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
  diag_unit_action : ∀ t : Kˣ, (ρ (diag_embed_units t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : K) ^ (-2 * i - 1) • π i
def is_regular_at_point (s : OnePoint K) (r : RatFunc K) : Prop :=
  s.elim (r.intDegree ≤ 0) fun c => r.denom.eval c ≠ 0
def regular_span_submodule (s : OnePoint K) (S : Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ r x, is_regular_at_point s r ∧ x ∈ S ∧ w = r ⊗ₜ x}
def approximation_at_point_probabilistic_independence_bounds (c : K) (w : RatFunc K ⊗[K] W) (x : W) : Prop :=
  ∃ w' ∈ regular_span_submodule (c : OnePoint K) (⊤ : Submodule K W), w = 1 ⊗ₜ x + (RatFunc.X - RatFunc.C c) • w'
private theorem is_regular_iff_mem_local_ring {s : OnePoint K} {r : RatFunc K} :
    is_regular_at_point s r ↔ r ∈ sl2_valuation_lifts.basis_matrix_lift s :=
  sl2_valuation_lifts.mem_local_ring_iff_eval.symm
private theorem tensor_valuation_membership {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W}
    (hr : r ∈ sl2_valuation_lifts.basis_matrix_lift s) (hx : x ∈ S) : r ⊗ₜ x ∈ regular_span_submodule s S :=
  Submodule.subset_span ⟨r, x, is_regular_iff_mem_local_ring.2 hr, hx, rfl⟩
private theorem dual_map_preserves_local_ring {s : OnePoint K} {S : Submodule K W} (f : Module.Dual K W)
    {w : RatFunc K ⊗[K] W} (hw : w ∈ regular_span_submodule s S) :
    sl2_valuation_lifts.dual_base_change (RatFunc K) f w ∈ sl2_valuation_lifts.basis_matrix_lift s := by
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r, x, hr, -, rfl⟩ := h
    rw [sl2_valuation_lifts.dual_base_change_tmul]
    exact sl2_valuation_lifts.scalar_mul_preserves_local_ring _ (is_regular_iff_mem_local_ring.1 hr)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul a _ _ h => rw [LinearMap.map_smul_of_tower]; exact sl2_valuation_lifts.scalar_mul_preserves_local_ring a h
theorem approximation_at_point_probabilistic_independence_bounds.unique_2 {c : K} {w : RatFunc K ⊗[K] W} {x x' : W} (h : approximation_at_point_probabilistic_independence_bounds c w x)
    (h' : approximation_at_point_probabilistic_independence_bounds c w x') : x = x' := by
  obtain ⟨v, boolean_component_weight, rfl⟩ := h
  obtain ⟨v', hv', e⟩ := h'
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro f
  have e := congrArg (sl2_valuation_lifts.dual_base_change (RatFunc K) f) e
  simp only [map_add, map_smul, sl2_valuation_lifts.dual_base_change_tmul, smul_eq_mul,
    RatFunc.smul_eq_C_mul, mul_one] at e
  refine sl2_valuation_lifts.constant_times_local_ring_element_zero (sub_mem (dual_map_preserves_local_ring f hv') (dual_map_preserves_local_ring f boolean_component_weight)) ?_
  rw [map_sub, map_sub]; linear_combination e
def sl2_representation_data.descent_target_property {n : ℕ} (R : sl2_representation_data K W n) (S : Submodule K W) : Prop :=
  ∀ l, (∀ x ∈ S, R.U l x ∈ S) ∧ ∀ x ∈ S, R.V l x ∈ S
private theorem base_change_endomorphism_preserves_twisted_module {s : OnePoint K} {S : Submodule K W} {r : RatFunc K}
    (hr : r ∈ sl2_valuation_lifts.basis_matrix_lift s) {T : Module.End K W} (hT : ∀ x ∈ S, T x ∈ S)
    {w : RatFunc K ⊗[K] W} (hw : w ∈ regular_span_submodule s S) : r • T.baseChange (RatFunc K) w ∈ regular_span_submodule s S := by
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r', x, hr', hx, rfl⟩ := h
    rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]
    exact tensor_valuation_membership (mul_mem hr (is_regular_iff_mem_local_ring.1 hr')) (hT x hx)
  | zero => simp
  | add _ _ _ _ h h' => rw [map_add, smul_add]; exact add_mem h h'
  | smul a _ _ h => rw [LinearMap.map_smul_of_tower, smul_comm]; exact Submodule.smul_mem _ a h
private theorem sum_of_powers_preserves_twisted_module {s : OnePoint K} {S : Submodule K W} {r : RatFunc K}
    (hr : r ∈ sl2_valuation_lifts.basis_matrix_lift s) (N : ℕ) {T : ℕ → Module.End K W}
    (hT : ∀ l, ∀ x ∈ S, T l x ∈ S) {w : RatFunc K ⊗[K] W} (hw : w ∈ regular_span_submodule s S) :
    (∑ l ∈ Finset.range N, r ^ l • (T l).baseChange (RatFunc K)) w ∈ regular_span_submodule s S := by
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun l _ => base_change_endomorphism_preserves_twisted_module (pow_mem hr l) (hT l) hw
private theorem approximation_at_point_probabilistic_independence_bounds.zero_2 (c : K) : approximation_at_point_probabilistic_independence_bounds c (0 : RatFunc K ⊗[K] W) 0 :=
  ⟨0, zero_mem _, by simp⟩
private theorem approximation_at_point_probabilistic_independence_bounds.add {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W} (h : approximation_at_point_probabilistic_independence_bounds c w x)
    (h' : approximation_at_point_probabilistic_independence_bounds c w' x') : approximation_at_point_probabilistic_independence_bounds c (w + w') (x + x') := by
  obtain ⟨v, boolean_component_weight, rfl⟩ := h
  obtain ⟨v', hv', rfl⟩ := h'
  exact ⟨v + v', add_mem boolean_component_weight hv', by rw [TensorProduct.tmul_add, smul_add]; abel⟩
private theorem approximation_at_point_probabilistic_independence_bounds.eval_smul_endomorphism {c : K} (r : sl2_valuation_lifts.basis_matrix_lift (c : OnePoint K))
    (T : Module.End K W) {w : RatFunc K ⊗[K] W} {x : W} (h : approximation_at_point_probabilistic_independence_bounds c w x) :
    approximation_at_point_probabilistic_independence_bounds c (r.1 • T.baseChange (RatFunc K) w) (sl2_valuation_lifts.ev c r • T x) := by
  obtain ⟨v, boolean_component_weight, rfl⟩ := h
  obtain ⟨r', hr', hr⟩ := sl2_valuation_lifts.local_ring_taylor_expansion r
  have key : r.1 ⊗ₜ[K] T x =
      1 ⊗ₜ (sl2_valuation_lifts.ev c r • T x) + (RatFunc.X - RatFunc.C c) • (r' ⊗ₜ T x) := by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', RatFunc.smul_eq_C_mul, mul_one,
      TensorProduct.smul_tmul', smul_eq_mul, ← add_tmul, ← hr]
  refine ⟨r' ⊗ₜ T x + r.1 • T.baseChange (RatFunc K) v, add_mem
    (tensor_valuation_membership hr' Submodule.mem_top)
    (base_change_endomorphism_preserves_twisted_module r.2 (fun _ _ => Submodule.mem_top) boolean_component_weight), ?_⟩
  rw [map_add, map_smul, LinearMap.baseChange_tmul, smul_add, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one, key, smul_comm r.1, smul_add, add_assoc]
private theorem approximation_at_point_probabilistic_independence_bounds.power_series_sum_definition {c : K} (r : sl2_valuation_lifts.basis_matrix_lift (c : OnePoint K)) (N : ℕ)
    (T : ℕ → Module.End K W) {w : RatFunc K ⊗[K] W} {x : W} (h : approximation_at_point_probabilistic_independence_bounds c w x) :
    approximation_at_point_probabilistic_independence_bounds c ((∑ l ∈ Finset.range N, r.1 ^ l • (T l).baseChange (RatFunc K)) w)
      ((∑ l ∈ Finset.range N, sl2_valuation_lifts.ev c r ^ l • T l) x) := by
  induction N with
  | zero => simpa using approximation_at_point_probabilistic_independence_bounds.zero_2 (W := W) c
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.add_apply]
    simpa [map_pow] using ih.add (h.eval_smul_endomorphism (r ^ N) (T N))
private theorem sl2_local_ring_generated {A : Type} [CommRing A] [IsLocalRing A]
    {p : SpecialLinearGroup (Fin 2) A → Prop} (hl : ∀ a, p (special_linear_group_lower_triangular a)) (hu : ∀ a, p (upper_unipotent_probabilistic_independence_bounds a))
    (hm : ∀ g h, p g → p h → p (g * h)) (g : SpecialLinearGroup (Fin 2) A) : p g := by
  have h0 : special_linear_group_lower_triangular (0 : A) = 1 :=
    sl2_valuation_lifts.sl2_eq_of_matrix_eq (by simp [sl2_valuation_lifts.lower_triangular_matrix, Matrix.one_fin_two])
  have hu0 : upper_unipotent_probabilistic_independence_bounds (0 : A) = 1 :=
    sl2_valuation_lifts.sl2_eq_of_matrix_eq (by simp [sl2_valuation_lifts.upper_triangular_matrix, Matrix.one_fin_two])
  have hg : g ∈ Subgroup.closure (Set.range (special_linear_group_lower_triangular (A := A)) ∪ Set.range upper_unipotent_probabilistic_independence_bounds) := by
    rw [sl2_generated_by_elementary_over_local_ring_probabilistic_independence_bounds_3]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction'' with
  | mem x hx => rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩; exacts [hl a, hu a]
  | inv_mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [inv_eq_of_mul_eq_one_right
        (by rw [← sl2_valuation_lifts.add_mul_sl2_valuation_lifts_2, add_neg_cancel, h0])]
      exact hl (-a)
    · rw [inv_eq_of_mul_eq_one_right
        (by rw [← sl2_valuation_lifts.add_mul_sl2_valuation_lifts_3, add_neg_cancel, hu0])]
      exact hu (-a)
  | one => exact h0 ▸ hl 0
  | mul _ _ _ _ hx hy => exact hm _ _ hx hy
private theorem iterate_shift_by_k {s : OnePoint K} (g : SpecialLinearGroup (Fin 2) (RatFunc K))
    (hg : ∀ i j, is_regular_at_point s (g i j)) :
    ∃ g' : SpecialLinearGroup (Fin 2) (sl2_valuation_lifts.basis_matrix_lift s),
      SpecialLinearGroup.map (sl2_valuation_lifts.basis_matrix_lift s).subtype g' = g := by
  let M : Matrix (Fin 2) (Fin 2) (sl2_valuation_lifts.basis_matrix_lift s) :=
    fun i j => ⟨g i j, is_regular_iff_mem_local_ring.1 (hg i j)⟩
  have hM : (sl2_valuation_lifts.basis_matrix_lift s).subtype.mapMatrix M = g := Matrix.ext fun _ _ => rfl
  refine ⟨⟨M, Subtype.ext ?_⟩, sl2_valuation_lifts.sl2_eq_of_matrix_eq hM⟩
  show (sl2_valuation_lifts.basis_matrix_lift s).subtype M.det = 1
  rw [RingHom.map_det, hM, g.2]
private def sl2_representation_data.rep {n : ℕ} (R : sl2_representation_data K W n) :
    sl2_valuation_lifts.homogeneous_eval_membership_relation K (Module.End K W) where
  ρ := R.ρ
  u := ⟨2 * n + 1, R.U, fun a => R.ρ (special_linear_group_lower_triangular a),
    fun a b => by rw [sl2_valuation_lifts.add_mul_sl2_valuation_lifts_2, map_mul], R.h_rho_lower_tri⟩
  v := ⟨2 * n + 1, R.V, fun a => R.ρ (upper_unipotent_probabilistic_independence_bounds a),
    fun a b => by rw [sl2_valuation_lifts.add_mul_sl2_valuation_lifts_3, map_mul], R.upper_unipotent_action_eq⟩
  eval_eq_rho _ := rfl
  eval_eq_rho_2 _ := rfl
private def end_base_change_alg_hom (F : Type) [Field F] [Algebra K F] :
    F ⊗[K] Module.End K W →ₐ[F] Module.End F (F ⊗[K] W) :=
  Algebra.TensorProduct.lift (Algebra.ofId F _) (Module.End.baseChangeHom K F W)
    fun _ _ => Algebra.commute_algebraMap_left _ _
private theorem end_base_change_alg_hom_tmul (F : Type) [Field F] [Algebra K F] (a : F) (T : Module.End K W) :
    end_base_change_alg_hom F (a ⊗ₜ T) = a • T.baseChange F := by simp only [end_base_change_alg_hom, Algebra.smul_def]; rfl
private theorem sl2_representation_data.rep_base_change_extension [Infinite K] {n : ℕ} (R : sl2_representation_data K W n) (F : Type)
    [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (Module.End F (F ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K F) g)).1 = (R.ρ g).1.baseChange F) ∧
      (∀ α, (ϱ (special_linear_group_lower_triangular α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • (R.U l).baseChange F) ∧
      (∀ β, (ϱ (upper_unipotent_probabilistic_independence_bounds β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange F) ∧
      ∀ t : Fˣ, (ϱ (diag_embed_units t)).1 =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : F) ^ (-2 * i - 1) • (R.π i).baseChange F := by
  obtain ⟨ϱ, hl, hu, hd, hc⟩ := (sl2_representation_data.rep R).rep_ratfunc_extension F
  refine ⟨(Units.map (end_base_change_alg_hom (K := K) (W := W) F : F ⊗[K] Module.End K W →* _)).comp ϱ,
    fun g => ?_, fun α => ?_, fun β => ?_, fun t => ?_⟩
  · simp [hc, end_base_change_alg_hom_tmul]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hl, sl2_valuation_lifts.exponential_valuation_structure.unit_of_embedding_val,
      sl2_valuation_lifts.exponential_valuation_structure.eval_exponential_tensor, MonoidHom.coe_coe, map_sum, end_base_change_alg_hom_tmul]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hu, sl2_valuation_lifts.exponential_valuation_structure.unit_of_embedding_val,
      sl2_valuation_lifts.exponential_valuation_structure.eval_exponential_tensor, MonoidHom.coe_coe, map_sum, end_base_change_alg_hom_tmul]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hd, MonoidHom.coe_coe,
      (sl2_representation_data.rep R).h0_tensor_expansion _ (fun i => -2 * i - 1) R.π R.diag_unit_action t, map_sum, end_base_change_alg_hom_tmul,
      Units.val_zpow_eq_zpow_val]
theorem sl2_representation_data.rep_ratfunc_extension [Infinite K] {n : ℕ} (R : sl2_representation_data K W n) :
    ∃ ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →*
        (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K (RatFunc K)) g)).1 =
          (R.ρ g).1.baseChange (RatFunc K)) ∧
      (∀ β, (ϱ (upper_unipotent_probabilistic_independence_bounds β)).1 =
        ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange (RatFunc K)) ∧
      (∀ t : (RatFunc K)ˣ, (ϱ (diag_embed_units t)).1 =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n,
          (t : RatFunc K) ^ (-2 * i - 1) • (R.π i).baseChange (RatFunc K)) ∧
      (∀ s (g : SpecialLinearGroup (Fin 2) (RatFunc K)), (∀ i j, is_regular_at_point s (g i j)) →
        ∀ S, R.descent_target_property S →
        ∀ w ∈ regular_span_submodule s S, (ϱ g).1 w ∈ regular_span_submodule s S) ∧
      ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K))
        (g₀ : SpecialLinearGroup (Fin 2) K),
        (∀ i j, is_regular_at_point (c : OnePoint K) (g i j) ∧
          g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
        ∀ w x, approximation_at_point_probabilistic_independence_bounds c w x → approximation_at_point_probabilistic_independence_bounds c ((ϱ g).1 w) ((R.ρ g₀).1 x) := by
  obtain ⟨ϱ, hc, hl, hu, hd⟩ := R.rep_base_change_extension (RatFunc K)
  refine ⟨ϱ, hc, hu, hd, fun s g hg S hS => ?_, fun c g g₀ hg => ?_⟩
  · obtain ⟨g', rfl⟩ := iterate_shift_by_k g hg
    clear hg
    induction g' using sl2_local_ring_generated with
    | hl a =>
      intro w hw; rw [sl2_valuation_lifts.sl2_map_sl2_valuation_lifts_2, hl]
      exact sum_of_powers_preserves_twisted_module a.2 _ (fun l => (hS l).1) hw
    | hu a =>
      intro w hw; rw [sl2_valuation_lifts.sl2_map_sl2_valuation_lifts_3, hu]
      exact sum_of_powers_preserves_twisted_module a.2 _ (fun l => (hS l).2) hw
    | hm g h hg hh =>
      intro w hw; rw [map_mul, map_mul, Units.val_mul, Module.End.mul_apply]; exact hg _ (hh w hw)
  · obtain ⟨g', rfl⟩ := iterate_shift_by_k g fun i j => (hg i j).1
    obtain rfl : g₀ = SpecialLinearGroup.map (sl2_valuation_lifts.ev c) g' :=
      sl2_valuation_lifts.sl2_eq_of_matrix_eq (Matrix.ext fun i j => (hg i j).2)
    clear hg
    induction g' using sl2_local_ring_generated with
    | hl a =>
      intro w x h; simp only [sl2_valuation_lifts.sl2_map_sl2_valuation_lifts_2, hl, R.h_rho_lower_tri]; exact h.power_series_sum_definition a _ _
    | hu a =>
      intro w x h; simp only [sl2_valuation_lifts.sl2_map_sl2_valuation_lifts_3, hu, R.upper_unipotent_action_eq]; exact h.power_series_sum_definition a _ _
    | hm g h hg hh =>
      intro w x hw; simp only [map_mul, Units.val_mul, Module.End.mul_apply]
      exact hg _ _ (hh _ _ hw)
end entropy_decomposition_determinant.probabilistic_independence_bounds
