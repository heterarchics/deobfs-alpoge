import Proofs.kaehler_differential_exactness
import Proofs.formally_smooth_jacobian
import Proofs.tensor_finrank_kahler
import Proofs.homogeneous_vanishing_ideal

namespace bounded_height_framework.main_multivariable_approximation.formally_smooth_jacobian

open MvPolynomial TensorProduct bounded_height_framework.V.extended_scheme_height_properties

variable {k : Type} [Field k] {N : ℕ}

theorem aeval_X_sub_one_eq_single {F : Type} [CommRing F] [Algebra k F]
    (φ : MvPolynomial (Fin N) k →ₐ[k] F) (b : Fin N) :
    jacobian_via_partial_derivatives φ (X b - 1) = Pi.single b 1 := by
  funext i
  by_cases h : i = b
  · subst h; simp [jacobian_via_partial_derivatives, pderiv_X]
  · simp [jacobian_via_partial_derivatives, pderiv_X, h, Ne.symm h]

theorem homogeneous_aeval_euler_identity {F : Type} [CommRing F] [Algebra k F] {G : MvPolynomial (Fin N) k}
    {e : ℕ} (hG : G.IsHomogeneous e) {z : Fin N → F} (hz : aeval z G = 0) :
    ∑ i, z i * jacobian_via_partial_derivatives (aeval z) G i = 0 := by
  have := congrArg (aeval z) hG.sum_X_mul_pderiv
  simpa [jacobian_via_partial_derivatives, map_sum, hz] using this

theorem pderiv_homogeneous_scaling {F : Type} [Field F] [Algebra k F] {G : MvPolynomial (Fin N) k}
    {e : ℕ} (hG : G.IsHomogeneous e) {y : Fin N → F} {b : Fin N} (hb : y b ≠ 0) :
    (fun i => aeval y (pderiv i G)) = (y b) ^ (e - 1) • jacobian_via_partial_derivatives (aeval ((y b)⁻¹ • y)) G := by
  funext i
  simp only [jacobian_via_partial_derivatives, Pi.smul_apply, smul_eq_mul]
  rw [aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (hG.pderiv (i := i)), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb,
    one_pow, one_mul]

theorem span_dim_increment_by_one {F : Type} [Field F] {ι : Type} (z v : Fin N → F)
    (w : ι → Fin N → F) (frame_derivative_formula : ∑ i, z i * v i ≠ 0) (hw : ∀ j, ∑ i, z i * w j i = 0) :
    Module.finrank F (Submodule.span F (insert v (Set.range w))) =
      Module.finrank F (Submodule.span F (Set.range w)) + 1 := by
  classical
  let f : (Fin N → F) →ₗ[F] F := ∑ i, z i • LinearMap.proj i
  have hf : ∀ u, f u = ∑ i, z i * u i := fun u => by simp [f]
  have cons_le_sum_pairs : v ≠ 0 := by rintro rfl; simp at frame_derivative_formula
  have h_t_sub : v ∉ Submodule.span F (Set.range w) := by
    intro hmem
    have hle : Submodule.span F (Set.range w) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simp [hf, hw j]
    exact frame_derivative_formula (by simpa [hf] using hle hmem)
  have hdis : Submodule.span F {v} ⊓ Submodule.span F (Set.range w) = ⊥ := by
    rw [← disjoint_iff]
    exact ((Submodule.disjoint_span_singleton' cons_le_sum_pairs).mpr h_t_sub).symm
  rw [Submodule.span_insert]
  have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F {v})
    (Submodule.span F (Set.range w))
  rw [hdis, finrank_bot, add_zero, finrank_span_singleton cons_le_sum_pairs] at this
  omega

theorem exists_independent_subset_of_same_span {F V ι : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (v : ι → V) {c : ℕ}
    (hc : Module.finrank F (Submodule.span F (Set.range v)) = c) :
    ∃ μ : Fin c → ι, LinearIndependent F (v ∘ μ) ∧
      Submodule.span F (Set.range (v ∘ μ)) = Submodule.span F (Set.range v) := by
  classical
  obtain ⟨s, hs, h_deformation, hli⟩ := exists_linearIndependent F (Set.range v)
  have : Fintype s := hli.setFinite.fintype
  have hcard : Fintype.card s = c := by
    rw [← hc, ← h_deformation, finrank_span_set_eq_card hli, Set.toFinset_card]
  let e : Fin c ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hpre : ∀ a : Fin c, ∃ j, v j = (e a : V) := fun a => hs (e a).2
  choose μ hμ using hpre
  have v_comp_mu_eq : v ∘ μ = Subtype.val ∘ e := funext hμ
  refine ⟨μ, ?_, ?_⟩
  · rw [v_comp_mu_eq]
    exact hli.comp e e.injective
  · have hr : Set.range (v ∘ μ) = s := by
      rw [v_comp_mu_eq, Set.range_comp, e.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hr, h_deformation]

end bounded_height_framework.main_multivariable_approximation.formally_smooth_jacobian

namespace bounded_height_framework.main_multivariable_approximation

open MvPolynomial TensorProduct bounded_height_framework.V.extended_scheme_height_properties formally_smooth_jacobian

theorem cone_existence_for_smooth_main_multivariable_approximation_2 : cone_existence_for_smooth_main_multivariable_approximation_3 := by
  intro k K _ _ _ _ n Y hK hsmooth
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨r, G, h_prime_data, h_finite_generation⟩ := finite_generation_homogeneous_vanishing (k := k) Y.x
  choose e he using fun j => (h_prime_data j).1
  let π : ∀ b, MvPolynomial (Fin (Y.M + 1)) k →ₐ[k] Y.local_deriv_bound b := fun b =>
    aeval fun i => ⟨Y.x i / Y.x b, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have h_pi_aeval : ∀ b p, ((π b p : Y.local_deriv_bound b) : K) = aeval (fun i => Y.x i / Y.x b) p := by
    intro b p
    change (Y.local_deriv_bound b).val (π b p) = _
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
        jacobian_via_partial_derivatives ((IsScalarTower.toAlgHom k (Y.local_deriv_bound 0) K).comp (π 0)) (g 0 j)) ≠ ⊥ := by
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
            smooth := ?_ }, ?_⟩
  · intro y hy0 hy
    have h_y_property_3 : ∀ j, aeval y (G j) = 0 := fun j => by
      simpa [MvPolynomial.eval_map, aeval_def] using hy j
    obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := Function.ne_iff.mp hy0
    set z : Fin (Y.M + 1) → ℂ := (y b)⁻¹ • y with hz
    have hzb : z b = 1 := by simp [z, hb]
    have witness_exists_4 : ∀ j, aeval z (G j) = 0 := fun j => by
      rw [hz, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (he j), h_y_property_3 j, mul_zero]
    have hle : RingHom.ker (π b) ≤ RingHom.ker (aeval (R := k) z) := by
      rw [← existence_of_differentiable_determinant_function b, Ideal.span_le]
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => simp [g, hzb]
      | some j => exact witness_exists_4 j
    let χ : Y.local_deriv_bound b →ₐ[k] ℂ := (Ideal.Quotient.liftₐ _ (aeval z) hle).comp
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
    let : Algebra (Y.local_deriv_bound b) ℂ := χ.toRingHom.toAlgebra
    have : IsScalarTower k (Y.local_deriv_bound b) ℂ :=
      IsScalarTower.of_algebraMap_eq fun a => (χ.commutes a).symm
    have hφ : (IsScalarTower.toAlgHom k (Y.local_deriv_bound b) ℂ).comp (π b) = aeval z := by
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
        (fun j => homogeneous_aeval_euler_identity (he j) (witness_exists_4 j))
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
    choose H h_elimination_bound h_bound_86 using hH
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
        exact Ideal.mul_mem_left _ _ (h_bound_86 j)
      have h2 := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap k ℂ)) h1
      rw [Ideal.map_span, ← Set.range_comp, map_mul] at h2
      exact h2
  · intro y
    constructor
    · rintro ⟨hy0, hy⟩
      refine ⟨hy0, fun G' d hG' hx => ?_⟩
      have h_y_property_3 : ∀ j, aeval y (G j) = 0 := fun j => by
        simpa [MvPolynomial.eval_map, aeval_def] using hy j
      have hmem : G' ∈ Ideal.span (Set.range G) := h_finite_generation ▸ Ideal.subset_span ⟨⟨d, hG'⟩, hx⟩
      have hle : Ideal.span (Set.range G) ≤ RingHom.ker (aeval (R := k) y) := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact h_y_property_3 j
      exact hle hmem
    · rintro ⟨hy0, hy⟩
      refine ⟨hy0, fun j => ?_⟩
      have := hy (G j) (e j) (he j) (h_prime_data j).2
      simpa [MvPolynomial.eval_map, aeval_def] using this

end bounded_height_framework.main_multivariable_approximation
