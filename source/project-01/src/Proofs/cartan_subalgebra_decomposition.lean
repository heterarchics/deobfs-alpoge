import Mathlib
import Proofs.period_matrix_transforms
import Proofs.tau_matrix_decomposition
import Proofs.matrix_linear_map_lift
import Proofs.real_complex_matrix_embedding

noncomputable section
namespace matrix_quadratic_form_bounds.cartan_decomposition
open Matrix Complex matrix_quadratic_form_bounds.real_to_complex_matrix_embedding
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem lie_elements_are_pos_def {𝔩 : Lie g} (h : anti_commuting_with_J 𝔩) {Y : real_matrix g ℝ} (hY : Y ∈ real_span_lie 𝔩) : subring_second_projection_condition Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have left_kernel_of_one_minus_eps : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply, apply_ite]
    have h0 : (Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A).map (Rat.castHom ℝ) = 0 := by
      rw [h A hA]; simp
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map] at h0
    unfold subring_second_projection_condition
    simpa [left_kernel_of_one_minus_eps, toR] using h0
  | zero => simp [subring_second_projection_condition]
  | add x y _ _ hx hy =>
    unfold subring_second_projection_condition at *
    rw [transpose_add, add_mul, mul_add]
    calc xᵀ * J (Fin g) ℝ + yᵀ * J (Fin g) ℝ + (J (Fin g) ℝ * x + J (Fin g) ℝ * y)
        = (xᵀ * J (Fin g) ℝ + J (Fin g) ℝ * x) + (yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * y) := by abel
      _ = 0 := by rw [hx, hy, add_zero]
  | smul c x _ hx =>
    unfold subring_second_projection_condition at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

theorem commutator_in_cartan_subalgebra {𝔩 : Lie g} {τ : valuation_ring_structure g} (h : compatible_tau_lie 𝔩 τ) {Y : real_matrix g ℝ} (hY : Y ∈ real_span_lie 𝔩) :
    cast_to_complex τ * Y - Y * cast_to_complex τ ∈ real_span_lie 𝔩 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    have : cast_to_complex τ * (x + y) - (x + y) * cast_to_complex τ = (cast_to_complex τ * x - x * cast_to_complex τ) + (cast_to_complex τ * y - y * cast_to_complex τ) := by
      rw [mul_add, add_mul]; abel
    rw [this]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ c hx

theorem toC_smul (c : ℝ) (A : real_matrix g ℝ) : toC (c • A) = (c : ℂ) • toC A := by
  ext i j; simp [toC]

theorem toC_mul_star_commute (A : real_matrix g ℝ) (M : real_matrix g ℂ) :
    (toC A * M).map (starRingEnd ℂ) = toC A * M.map (starRingEnd ℂ) := by
  rw [Matrix.map_mul, toC_map_star_eq_self]

theorem star_toC_mul_commute (A : real_matrix g ℝ) (M : real_matrix g ℂ) :
    (M * toC A).map (starRingEnd ℂ) = M.map (starRingEnd ℂ) * toC A := by
  rw [Matrix.map_mul, toC_map_star_eq_self]

theorem star_smul_complex (c : ℂ) (M : real_matrix g ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j; simp

theorem in_tangent_space {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) (s : valuation_ring_structure g) : real_part_scaled_conjugate τ s ∈ P_monotone_decreasing τ := by
  have e1 := toC_mul_eq_negI_smul h s
  have e2 := mul_toC_eq_I_smul h s
  have phi_preserves_sum_condition := congrArg (fun M : real_matrix g ℂ => M.map (starRingEnd ℂ)) e1
  have bounded_rational_projection_from_linear_map := congrArg (fun M : real_matrix g ℂ => M.map (starRingEnd ℂ)) e2
  simp only [toC_mul_star_commute, star_toC_mul_commute, star_smul_complex, map_neg, conj_I, neg_neg] at phi_preserves_sum_condition bounded_rational_projection_from_linear_map
  simp only [P_monotone_decreasing, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  apply toC_injective
  rw [toC_add, toC_mul_real_matrices, toC_mul_real_matrices, toC_eq_add_star, mul_add, add_mul, e1, phi_preserves_sum_condition, e2, bounded_rational_projection_from_linear_map]
  have : (toC (0 : real_matrix g ℝ)) = 0 := by ext i j; simp [toC]
  rw [this]
  module

theorem coordinate_recovery {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) (s : valuation_ring_structure g) :
    exists_measurable τ s = toC ((1 / 2 : ℝ) • real_part_scaled_conjugate τ s) + I • toC ((1 / 2 : ℝ) • (cast_to_complex τ * real_part_scaled_conjugate τ s)) := by
  have e1 := toC_mul_eq_negI_smul h s
  have phi_preserves_sum_condition := congrArg (fun M : real_matrix g ℂ => M.map (starRingEnd ℂ)) e1
  simp only [toC_mul_star_commute, star_smul_complex, map_neg, conj_I, neg_neg] at phi_preserves_sum_condition
  rw [toC_smul, toC_smul, toC_mul_real_matrices, toC_eq_add_star, mul_add, e1, phi_preserves_sum_condition]
  push_cast
  match_scalars <;> ring_nf <;> simp only [I_sq] <;> ring


theorem ad_tau_preserves_cartan {𝔩 : Lie g} {τ : valuation_ring_structure g} (h : compatible_tau_lie 𝔩 τ) {Y : real_matrix g ℝ} (hY : Y ∈ real_span_lie 𝔩)
    (hA : Y ∈ P_monotone_decreasing τ) : cast_to_complex τ * Y ∈ real_span_lie 𝔩 := by
  have hz : cast_to_complex τ * Y + Y * cast_to_complex τ = 0 := by
    simpa [P_monotone_decreasing, LinearMap.mem_ker] using hA
  have e : cast_to_complex τ * Y = (1 / 2 : ℝ) • (cast_to_complex τ * Y - Y * cast_to_complex τ) := by
    rw [eq_neg_of_add_eq_zero_right hz]; module
  rw [e]; exact Submodule.smul_mem _ _ (commutator_in_cartan_subalgebra h hY)

theorem symm_map_equiv_condition {𝔩 : Lie g} {τ : valuation_ring_structure g} (h : compatible_tau_lie 𝔩 τ) (s : valuation_ring_structure g) :
    exists_measurable τ s ∈ cons_bit 𝔩 ↔ real_part_scaled_conjugate τ s ∈ real_span_lie 𝔩 := by
  rw [coordinate_recovery h.1 s, ((real_lie_algebra_axiom_main g).2.2 𝔩).1]
  constructor
  · rintro ⟨h1, -⟩
    have h2 := Submodule.smul_mem (real_span_lie 𝔩) (2 : ℝ) h1
    rwa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h2
  · intro hY
    exact ⟨Submodule.smul_mem _ _ hY,
      Submodule.smul_mem _ _ (ad_tau_preserves_cartan h hY (in_tangent_space h.1 s))⟩

def slice_submodule_cartan_decomposition (𝔩 : Lie g) (τ : valuation_ring_structure g) : Submodule ℂ (valuation_ring_structure g) where
  carrier := {s | s.IsSymm ∧ exists_measurable τ s ∈ cons_bit 𝔩}
  add_mem' := by
    rintro s t ⟨hs, hs'⟩ ⟨ht, ht'⟩
    exact ⟨hs.add ht, by rw [additive_map_additivity]; exact add_mem hs' ht'⟩
  zero_mem' := ⟨isSymm_zero, by simp [exists_measurable]⟩
  smul_mem' := by
    rintro c s ⟨hs, hs'⟩
    exact ⟨hs.smul c, by rw [additive_map_smul_homogeneity]; exact Submodule.smul_mem _ c hs'⟩

theorem slice_eq_slice_submodule (𝔩 : Lie g) (τ : valuation_ring_structure g) : slice 𝔩 τ = slice_submodule_cartan_decomposition 𝔩 τ :=
  Submodule.span_eq (slice_submodule_cartan_decomposition 𝔩 τ)

theorem map_smul_real (τ s : valuation_ring_structure g) (c : ℝ) : real_part_scaled_conjugate τ ((c : ℂ) • s) = c • real_part_scaled_conjugate τ s := by
  unfold real_part_scaled_conjugate
  rw [additive_map_smul_homogeneity]
  ext i j
  simp
  ring

theorem map_additive_cartan_decomposition (τ s t : valuation_ring_structure g) : real_part_scaled_conjugate τ (s + t) = real_part_scaled_conjugate τ s + real_part_scaled_conjugate τ t := by
  ext i j
  simp [real_part_scaled_conjugate, additive_map_additivity]
  ring

theorem map_injective_on_domain {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) {s t : valuation_ring_structure g} (hst : real_part_scaled_conjugate τ s = real_part_scaled_conjugate τ t) :
    s = t := by
  have e := sandwich_eq_four_smul τ s
  rw [hst, sandwich_eq_four_smul τ t] at e
  have hy : IsUnit ((τ.map im).map ofReal) := by
    exact h.2.isUnit.map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin g) (Fin g) ℝ →+* Matrix (Fin g) (Fin g) ℂ)
  have e2 := smul_right_injective (valuation_ring_structure g) (by norm_num : (4 : ℂ) ≠ 0) e
  exact (hy.mul_left_cancel (hy.mul_right_cancel e2)).symm

theorem finrank_dim_relation {𝔩 : Lie g} {τ : valuation_ring_structure g} (h : compatible_tau_lie 𝔩 τ)
    (hex : ∀ Y ∈ P_monotone_decreasing τ, subring_second_projection_condition Y → ∃ s : valuation_ring_structure g, s.IsSymm ∧ real_part_scaled_conjugate τ s = Y) :
    Module.finrank ℝ ↥(real_span_lie 𝔩 ⊓ P_monotone_decreasing τ) = 2 * Module.finrank ℂ ↥(slice_submodule_cartan_decomposition 𝔩 τ) := by
  rw [← finrank_real_of_complex]
  let f : ↥(slice_submodule_cartan_decomposition 𝔩 τ) →ₗ[ℝ] ↥(real_span_lie 𝔩 ⊓ P_monotone_decreasing τ) :=
    { toFun := fun s => ⟨real_part_scaled_conjugate τ s.1, (symm_map_equiv_condition h s.1).1 s.2.2, in_tangent_space h.1 s.1⟩
      map_add' := fun s t => Subtype.ext (map_additive_cartan_decomposition τ s.1 t.1)
      map_smul' := fun c s => Subtype.ext (map_smul_real τ s.1 c) }
  have hf : Function.Bijective f := by
    refine ⟨fun s t hst => Subtype.ext (map_injective_on_domain h.1 (congrArg Subtype.val hst)), ?_⟩
    rintro ⟨Y, h_r_bound_le_qy, h_bound_plus_kappa⟩
    obtain ⟨s, hs, rfl⟩ := hex Y h_bound_plus_kappa (lie_elements_are_pos_def h.2.1 h_r_bound_le_qy)
    exact ⟨⟨s, hs, (symm_map_equiv_condition h s).2 h_r_bound_le_qy⟩, rfl⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq.symm

theorem slice_characterization {τ₀ : valuation_ring_structure g} (𝔩 : Lie g) (h : compatible_tau_lie 𝔩 τ₀)
    (hex : ∀ Y ∈ P_monotone_decreasing τ₀, subring_second_projection_condition Y → ∃ s : valuation_ring_structure g, s.IsSymm ∧ real_part_scaled_conjugate τ₀ s = Y) :
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ real_part_scaled_conjugate τ₀ s ∈ real_span_lie 𝔩) ∧
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ exists_measurable τ₀ s ∈ cons_bit 𝔩) ∧
    Module.finrank ℂ (slice 𝔩 τ₀) = ex_mem_degree_sum 𝔩 τ₀ ∧
      Module.finrank ℝ ↥(real_span_lie 𝔩 ⊓ P_monotone_decreasing τ₀) = 2 * ex_mem_degree_sum 𝔩 τ₀ := by
  have hr := finrank_dim_relation h hex
  refine ⟨fun s => ?_, fun s => ?_, ?_, ?_⟩
  · rw [slice_eq_slice_submodule]; exact and_congr_right fun _ => symm_map_equiv_condition h s
  · rw [slice_eq_slice_submodule]; exact Iff.rfl
  · rw [slice_eq_slice_submodule]; unfold ex_mem_degree_sum; omega
  · unfold ex_mem_degree_sum; omega

end matrix_quadratic_form_bounds.cartan_decomposition
