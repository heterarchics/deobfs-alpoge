import Proofs.kaehler_derivation_smoothness
import Proofs.homogeneous_euler_identity

noncomputable section

open MvPolynomial TensorProduct bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.main_multivariable_approximation.formally_smooth_jacobian

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K]

theorem smooth_cone_polynomial_existence {n : ℕ} (Y : presentation_data_descent_data_frobenius_lifting k K) (hK : has_transcendence_basis k K n)
    (hsmooth : ∀ b, Algebra.Smooth k (Y.invert_coordinate b)) :
    ∃ (C : Cone (Y.M + 1) n) (G : Fin C.count → MvPolynomial (Fin (Y.M + 1)) k),
      (∀ j, C.eqn j = map (algebraMap k ℂ) (G j)) ∧
      (∀ j, ∃ e, (G j).IsHomogeneous e ∧ aeval Y.x (G j) = 0) ∧ cone_membership_condition_main_multivariable_approximation (k := k) Y.x C.cone_set := by
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨r, G, h_prime_data, h_finite_generation⟩ := finite_generation_homogeneous_vanishing (k := k) Y.x
  choose e he using fun j => (h_prime_data j).1
  let π : ∀ b, MvPolynomial (Fin (Y.M + 1)) k →ₐ[k] Y.invert_coordinate b := fun b =>
    aeval fun i => ⟨Y.x i / Y.x b, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have h_pi_aeval : ∀ b p, ((π b p : Y.invert_coordinate b) : K) = aeval (fun i => Y.x i / Y.x b) p := by
    intro b p
    change (Y.invert_coordinate b).val (π b p) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hπ : ∀ b, Function.Surjective (π b) := by
    rintro b ⟨a, ha⟩
    have ha' : a ∈ (aeval (R := k) fun i => Y.x i / Y.x b).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact ha
    obtain ⟨p, hp⟩ := ha'
    exact ⟨p, Subtype.ext ((h_pi_aeval b p).trans hp)⟩
  let g : ∀ b, Option (Fin r) → MvPolynomial (Fin (Y.M + 1)) k := fun b o => o.elim (X b - 1) G
  have existence_of_differentiable_determinant_function : ∀ b, Ideal.span (Set.range (g b)) = RingHom.ker (π b) := by
    intro b
    have h1 : RingHom.ker (π b) = RingHom.ker (aeval (R := k) fun i => Y.x i / Y.x b) := by
      ext p
      simp only [RingHom.mem_ker, ← h_pi_aeval]
      exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
    rw [h1, kernel_normalized_eval_ideal _ _ (Y.x_ne b), Option.range_eq, Ideal.span_insert, Ideal.span_insert,
      ← h_finite_generation]
    rfl
  have hN : n + 1 ≤ Y.M + 1 := by
    have h_deformation := surj_alg_hom_finrank_tensor_omega_eq_dim (F := K) (π 0) (hπ 0) (g 0) (existence_of_differentiable_determinant_function 0)
    rw [tensor_finrank_eq_n Y hK 0] at h_deformation
    have kernel_nonzero : Submodule.span K (Set.range fun j =>
        jacobian_via_partial_derivatives ((IsScalarTower.toAlgHom k (Y.invert_coordinate 0) K).comp (π 0)) (g 0 j)) ≠ ⊥ := by
      intro h0
      have := (Submodule.span_eq_bot.mp h0) _ ⟨none, rfl⟩
      simp [g, aeval_X_sub_one_eq_single] at this
    have hpos := Nat.pos_of_ne_zero fun h0 => kernel_nonzero (Submodule.finrank_eq_zero.mp h0)
    omega
  refine ⟨{ count := r
            cone_dim := Y.M + 1 - (n + 1)
            eqn := fun j => map (algebraMap k ℂ) (G j)
            dim := by omega
            homogeneous := fun j => ⟨e j, (he j).map _⟩
            smooth := ?_ }, G, fun _ => rfl, fun j => ⟨e j, he j, (h_prime_data j).2⟩, ?_⟩
  · intro y hy0 hy
    have h_y_property : ∀ j, aeval y (G j) = 0 := fun j => by
      simpa [MvPolynomial.eval_map, aeval_def] using hy j
    obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := Function.ne_iff.mp hy0
    set z : Fin (Y.M + 1) → ℂ := (y b)⁻¹ • y with hz
    have hzb : z b = 1 := by simp [z, hb]
    have witness_exists_5 : ∀ j, aeval z (G j) = 0 := fun j => by
      rw [hz, homogeneous_eval_scaling_formally_smooth_jacobian (he j), h_y_property j, mul_zero]
    have hle : RingHom.ker (π b) ≤ RingHom.ker (aeval (R := k) z) := by
      rw [← existence_of_differentiable_determinant_function b, Ideal.span_le]
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => simp [g, hzb]
      | some j => exact witness_exists_5 j
    let χ : Y.invert_coordinate b →ₐ[k] ℂ := (Ideal.Quotient.liftₐ _ (aeval z) hle).comp
      (Ideal.quotientKerAlgEquivOfSurjective (hπ b)).symm.toAlgHom
    have hχ : ∀ p, χ (π b p) = aeval z p := by
      intro p
      have : (Ideal.quotientKerAlgEquivOfSurjective (hπ b)).symm (π b p) =
          Ideal.Quotient.mk _ p := by
        rw [AlgEquiv.symm_apply_eq]
        rfl
      change Ideal.Quotient.liftₐ _ (aeval z) hle
        ((Ideal.quotientKerAlgEquivOfSurjective (hπ b)).symm (π b p)) = _
      rw [this]
      rfl
    let : Algebra (Y.invert_coordinate b) ℂ := χ.toRingHom.toAlgebra
    have : IsScalarTower k (Y.invert_coordinate b) ℂ :=
      IsScalarTower.of_algebraMap_eq fun a => (χ.commutes a).symm
    have hφ : (IsScalarTower.toAlgHom k (Y.invert_coordinate b) ℂ).comp (π b) = aeval z := by
      ext i
      exact hχ (X i)
    have h_deformation := surj_alg_hom_finrank_tensor_omega_eq_dim (F := ℂ) (π b) (hπ b) (g b) (existence_of_differentiable_determinant_function b)
    rw [finrank_kahler_constant_across_fields (L := K) (tensor_finrank_eq_n Y hK b), hφ] at h_deformation
    set w : Fin r → Fin (Y.M + 1) → ℂ := fun j => jacobian_via_partial_derivatives (aeval z) (G j) with hw
    have place_log_norm_eq : (Set.range fun o => jacobian_via_partial_derivatives (aeval z) (g b o)) =
        insert (Pi.single b 1) (Set.range w) := by
      rw [Option.range_eq]
      simp only [g, Option.elim, aeval_X_sub_one_eq_single]
      rfl
    have hW : Module.finrank ℂ (Submodule.span ℂ (Set.range w)) = Y.M + 1 - (n + 1) := by
      have := span_dim_increment_by_one z (Pi.single b 1) w
        (by simp [Pi.single_apply, hzb])
        (fun j => homogeneous_aeval_euler_identity (he j) (witness_exists_5 j))
      rw [← place_log_norm_eq] at this
      omega
    obtain ⟨μ, indep_subset_wit, h_indep_subset_3⟩ := exists_independent_subset_of_same_span w hW
    obtain ⟨h, height_bound_with_discriminant_height_and_lattice_definitions, hh⟩ := formally_smooth_nonvanishing_element (F := ℂ) (π b) (hπ b) (g b) (existence_of_differentiable_determinant_function b)
      (Option.map μ) (by
        rw [hφ]
        intro o
        cases o with
        | none => exact Submodule.subset_span ⟨none, rfl⟩
        | some j =>
          have hj : w j ∈ Submodule.span ℂ (Set.range (w ∘ μ)) :=
            h_indep_subset_3 ▸ Submodule.subset_span ⟨j, rfl⟩
          refine Submodule.span_mono ?_ hj
          rintro _ ⟨a, rfl⟩
          exact ⟨some a, rfl⟩)
    have q_power_ne_zero : aeval z h ≠ 0 := by
      rw [← hφ, AlgHom.comp_apply]
      exact height_bound_with_discriminant_height_and_lattice_definitions
    have hmem : ∀ j, h * G j ∈ Ideal.span (insert (X b - 1) (Set.range (G ∘ μ))) := by
      intro j
      have hj := hh (some j)
      rw [Option.range_eq] at hj
      exact hj
    have hH : ∀ j, ∃ H, aeval y H ≠ 0 ∧ H * G j ∈ Ideal.span (Set.range (G ∘ μ)) := fun j =>
      ideal_membership_lift_nonvanishing (f := G ∘ μ) (fun a => ⟨e (μ a), he (μ a)⟩) ⟨e j, he j⟩ hb q_power_ne_zero
        (hmem j)
    choose H h_elimination_bound h_bound_65 using hH
    refine ⟨μ, ?_, map (algebraMap k ℂ) (∏ j, H j), ?_, ?_⟩
    · have hgr : ∀ j, braid_vector (map (algebraMap k ℂ) (G j)) y = (y b) ^ (e j - 1) • w j := by
        intro j
        rw [hw, ← pderiv_homogeneous_scaling (he j) hb]
        funext i
        simp [braid_vector, pderiv_map, MvPolynomial.eval_map, aeval_def]
      convert indep_subset_wit.units_smul fun a => Units.mk0 ((y b) ^ (e (μ a) - 1)) (pow_ne_zero _ hb) using 1
      funext a
      simp [hgr, Units.smul_def]
    · rw [MvPolynomial.eval_map, ← aeval_def, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => h_elimination_bound j
    · intro j
      have h1 : (∏ i, H i) * G j ∈ Ideal.span (Set.range (G ∘ μ)) := by
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem H (Finset.mem_univ j)
        rw [hc, mul_comm (H j) c, mul_assoc]
        exact Ideal.mul_mem_left _ _ (h_bound_65 j)
      have h2 := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap k ℂ)) h1
      rw [Ideal.map_span, ← Set.range_comp, map_mul] at h2
      exact h2
  · intro y
    constructor
    · rintro ⟨hy0, hy⟩
      refine ⟨hy0, fun G' d hG' hx => ?_⟩
      have h_y_property : ∀ j, aeval y (G j) = 0 := fun j => by
        simpa [MvPolynomial.eval_map, aeval_def] using hy j
      have hmem : G' ∈ Ideal.span (Set.range G) := h_finite_generation ▸ Ideal.subset_span ⟨⟨d, hG'⟩, hx⟩
      have hle : Ideal.span (Set.range G) ≤ RingHom.ker (aeval (R := k) y) := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact h_y_property j
      exact hle hmem
    · rintro ⟨hy0, hy⟩
      refine ⟨hy0, fun j => ?_⟩
      have := hy (G j) (e j) (he j) (h_prime_data j).2
      simpa [MvPolynomial.eval_map, aeval_def] using this

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule
