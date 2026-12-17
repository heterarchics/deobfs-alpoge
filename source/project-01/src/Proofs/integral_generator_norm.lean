module
public import Proofs.dual_valuation_props

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open NumberField Module smooth_frame_approximation_height_bounds MeasureTheory
open scoped NNReal ENNReal

namespace integral_generator_norm

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

theorem norm_squared_of_algebraic_integer (hs : Function.Surjective (algebraMap K F)) (m : transcendence_basis_data_gaussian_theta_transformations K F 0) {b : K}
    (hb : (m.coeff : F) = algebraMap K F b) (s : K →+* ℂ) : m.embedding_weight_integral s = (‖s b‖₊ : ℝ≥0∞) ^ 2 := by
  have hbij : Function.Bijective (algebraMap K m.ring) := by
    refine ⟨(algebraMap K m.ring).injective, fun r => ?_⟩
    obtain ⟨c, hc⟩ := hs r
    exact ⟨c, Subtype.ext hc⟩
  let e := RingEquiv.ofBijective (algebraMap K m.ring) hbij
  have he : e.symm m.coeff = b := by
    rw [RingEquiv.symm_apply_eq]
    apply Subtype.ext
    simp [e, hb]
  let φ₀ : m.ring →+* ℂ := s.comp e.symm.toRingHom
  have hφ₀ : φ₀.comp (algebraMap K m.ring) = s := by
    ext c
    have : e.symm (algebraMap K m.ring c) = c := e.symm_apply_apply c
    simp [φ₀, this]
  have huniq : ∀ φ : m.ring →+* ℂ, φ.comp (algebraMap K m.ring) = s → φ = φ₀ := by
    intro φ hφ
    ext r
    obtain ⟨c, rfl⟩ := hbij.2 r
    rw [← RingHom.comp_apply, hφ, ← RingHom.comp_apply, hφ₀]
  have complex_sign_to_zmod2 : ∀ z : Fin 0 → ℂ, (∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap K m.ring) = s ∧
      ∀ j, φ (m.coord j) = z j}, (‖φ.1 m.coeff‖₊ : ℝ≥0∞) ^ 2) = (‖s b‖₊ : ℝ≥0∞) ^ 2 := by
    intro z
    rw [tsum_eq_single ⟨φ₀, hφ₀, fun j => j.elim0⟩]
    · simp [φ₀, he]
    · intro φ hφ
      exact absurd (Subtype.ext (huniq φ.1 φ.2.1)) hφ
  unfold transcendence_basis_data_gaussian_theta_transformations.embedding_weight_integral
  simp only [complex_sign_to_zmod2]
  rw [lintegral_const, volume_pi, Measure.pi_univ]
  simp

theorem existence_of_integral_generator (hL : germ_adjoin_finite_dim) (hs : Function.Surjective (algebraMap K F)) :
    ∃ m : transcendence_basis_data_gaussian_theta_transformations K F 0, m.analytic_extension_into_cone ∧ ∀ m' : transcendence_basis_data_gaussian_theta_transformations K F 0,
      m'.analytic_extension_into_cone ↔ ∃ a : K, m'.canonical_kahler_generator K F = algebraMap K F a • m.canonical_kahler_generator K F := by
  have hbasis : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 K (Fin.elim0 : Fin 0 → F) := by
    refine ⟨algebraicIndependent_empty_type, ⟨⟨{1}, eq_top_iff.2 fun y _ => ?_⟩⟩⟩
    obtain ⟨c, rfl⟩ := hs y
    have hy : algebraMap K F c ∈ IntermediateField.adjoin K (Set.range (Fin.elim0 : Fin 0 → F)) :=
      IntermediateField.algebraMap_mem _ c
    have : algebraMap K F c =
        (⟨_, hy⟩ : IntermediateField.adjoin K (Set.range (Fin.elim0 : Fin 0 → F))) • (1 : F) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  obtain ⟨⟨m, unitary_inverse_product, -⟩, -⟩ := (hL K F 0).2 1 Fin.elim0 hbasis one_ne_zero
  have hm1 : (m.coeff : F) = algebraMap K F 1 := by rw [unitary_inverse_product, map_one]
  have group_convolution_form : ∀ n : transcendence_basis_data_gaussian_theta_transformations K F 0,
      n.canonical_kahler_generator K F = (n.coeff : F) • exteriorPower.ιMulti F 0 (Fin.elim0 : Fin 0 → Ω[F⁄K]) := by
    intro n
    simp only [transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, Algebra.algebraMap_self, RingHom.id_apply]
    congr 2 <;> funext j <;> exact j.elim0
  have hreg : ∀ n : transcendence_basis_data_gaussian_theta_transformations K F 0, n.analytic_extension_into_cone := by
    intro n s
    obtain ⟨b, hb⟩ := hs n.coeff
    have corollary_Q : b ≠ 0 := by
      rintro rfl
      exact n.coeff_ne_zero (by simpa using hb.symm)
    rw [norm_squared_of_algebraic_integer hs n hb.symm]
    exact ⟨ENNReal.pow_pos (ENNReal.coe_pos.2 (nnnorm_pos.2 ((map_ne_zero s).2 corollary_Q))) 2,
      ENNReal.pow_lt_top ENNReal.coe_lt_top⟩
  refine ⟨m, hreg m, fun m' => ⟨fun _ => ?_, fun _ => hreg m'⟩⟩
  obtain ⟨b, hb⟩ := hs m'.coeff
  refine ⟨b, ?_⟩
  rw [group_convolution_form, group_convolution_form, hm1, ← hb, map_one, one_smul]

end integral_generator_norm

public theorem main_dual_theorem_instance : dual_prop_i_dual_space_heights_4 := by
  intro a_jl_decomposition h_finite_dim_4 hN local_smoothness R C morphism_evaluation_at_points K _ A
  refine ⟨(local_smoothness K A).2, ?_⟩
  rcases Nat.eq_zero_or_pos A.dim with h0 | hg
  · have hs := ((local_smoothness K A).1 h0).2
    rw [h0]
    exact integral_generator_norm.existence_of_integral_generator a_jl_decomposition hs
  · obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, -⟩ := morphism_evaluation_at_points 0 K A
    obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, h_existence_witness, h_obtain_3, h_frobenius_prop, _c, hψ, homogeneous_submodule_as_span, -⟩ :=
      hN A.dim μ 2 two_pos K A (algebraMap K dual_algebraic_closure_Q) τ u W T hg hμ even_two hτ hW hu hzar
    exact h_finite_dim_4 K A.function_field_adjoin F (algebraMap K dual_algebraic_closure_Q) ψ hψ A.dim φ₀ x₀ homogeneous_submodule_as_span

end bounded_height_framework_2.gaussian_theta_transformations.Dual
