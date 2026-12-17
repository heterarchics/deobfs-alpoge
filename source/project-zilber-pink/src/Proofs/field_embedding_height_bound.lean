import Mathlib
import Proofs.elliptic_curve_torsion_height
import Proofs.valuation_height_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.F.height_one_spectrum_construction

open NumberField IsDedekindDomain

noncomputable section

theorem field_embedding_preserves_rank {E L : Type} [Field E] [Field L] [CharZero E] [CharZero L]
    (f : E →+* L) : Module.finrank ℚ f.toRatAlgHom.fieldRange = Module.finrank ℚ E :=
  ((AlgEquiv.ofInjectiveField f.toRatAlgHom).toLinearEquiv.finrank_eq).symm

theorem difference_field_rank_bound {E L : Type} [Field E] [Field L] [NumberField E] [CharZero L]
    (ι τ : E →+* L) : Module.finrank ℚ (lie_algebra_basis_structure ι τ) ≤ Module.finrank ℚ E ^ 2 := by
  have h := IntermediateField.finrank_sup_le ι.toRatAlgHom.fieldRange τ.toRatAlgHom.fieldRange
  rw [field_embedding_preserves_rank, field_embedding_preserves_rank] at h
  unfold lie_algebra_basis_structure
  rw [sq]
  exact h

theorem g_map_commutes_with_embedding {E F : Type} [Field E] [Field F] (φ : E →+* F) (y : Fin 5 → E) :
    (fun i => φ (G.prepend_one_vector y i)) = G.prepend_one_vector (fun i => φ (y i)) := by
  funext i
  fin_cases i <;> simp [G.prepend_one_vector]

theorem g_map_nonzero {E : Type} [Field E] (y : Fin 5 → E) : G.prepend_one_vector y ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [G.prepend_one_vector] at this

theorem height_spectrum_log_sum_bound (ideal_containment_hyp : Core.Core) (cross_product_bound : G.cross_product_height_bound) (h_e_le_m : G.predicate_preservation_under_ring_hom)
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] (ι τ : E →+* L)
    (y0_in_domain_X : Fin 5 → E) (cone_satisfaction : good_function_structure_probabilistic_independence_bounds y0_in_domain_X) (ht : τ (y0_in_domain_X 0) ≠ ι (y0_in_domain_X 0)) (kappa_abs_sum : ℕ) (h_field_le : 1024 ≤ kappa_abs_sum)
    (hh : ¬ weighted_sum_sieve_parameters_and_approximation (y0_in_domain_X 0) ≤ (Core.bounded_by_rho kappa_abs_sum : ℝ)) (h_extra_37 : ¬ Core.torus_chart_compatibility y0_in_domain_X (Core.bounded_by_rho kappa_abs_sum)) (germ_at_zero_2 : ℝ)
    (hB : Height.logHeight (G.prepend_one_vector y0_in_domain_X) / (Module.finrank ℚ E : ℝ) ≤ germ_at_zero_2)
    (P : Finset ℕ) (w_is_grade_zero : ℕ → HeightOneSpectrum (𝓞 (lie_algebra_basis_structure ι τ))) (hinj : Set.InjOn w_is_grade_zero P)
    (nonvanishing_log_representation : ∀ p ∈ P, Real.log p ≤
      Real.log (Core.adic_abv_on_spectrum (w_is_grade_zero p) (lie_algebra_basis_structure.right ι τ (y0_in_domain_X 0) - lie_algebra_basis_structure.left ι τ (y0_in_domain_X 0)))⁻¹)
    (hT : ∀ p ∈ P, ∀ k ≤ Core.bounded_by_rho kappa_abs_sum,
      Core.graded_valuation_witt_vectors (w_is_grade_zero p) (fun i => lie_algebra_basis_structure.left ι τ (y0_in_domain_X i)) (fun i => lie_algebra_basis_structure.right ι τ (y0_in_domain_X i)) k) :
    ∑ p ∈ P, Real.log p ≤
      (Module.finrank ℚ (lie_algebra_basis_structure ι τ) : ℝ) * (2 * germ_at_zero_2 / kappa_abs_sum + (Core.bounded_by_rho kappa_abs_sum : ℝ)) := by
  classical
  set construct_M_F : Fin 5 → lie_algebra_basis_structure ι τ := fun i => lie_algebra_basis_structure.left ι τ (y0_in_domain_X i) with primitive_recursive_primitive_recursive_approximation_3
  set h_lie_basis : Fin 5 → lie_algebra_basis_structure ι τ := fun i => lie_algebra_basis_structure.right ι τ (y0_in_domain_X i) with lie_basis_def
  have gy : good_function_structure_probabilistic_independence_bounds construct_M_F := (h_e_le_m E (lie_algebra_basis_structure ι τ) (lie_algebra_basis_structure.left ι τ) y0_in_domain_X 0).1.mpr cone_satisfaction
  have int_vec_to_rat : good_function_structure_probabilistic_independence_bounds h_lie_basis := (h_e_le_m E (lie_algebra_basis_structure ι τ) (lie_algebra_basis_structure.right ι τ) y0_in_domain_X 0).1.mpr cone_satisfaction
  have ht' : h_lie_basis 0 - construct_M_F 0 ≠ 0 := by
    intro h0
    apply ht
    have := congrArg Subtype.val (sub_eq_zero.mp h0)
    exact this
  have h_g_bound_2 : (0 : ℝ) < Module.finrank ℚ (lie_algebra_basis_structure ι τ) := by exact_mod_cast Module.finrank_pos
  have d_le_e : (0 : ℝ) < Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have hK : (0 : ℝ) < kappa_abs_sum := by exact_mod_cast (show (0 : ℕ) < kappa_abs_sum by omega)
  rcases ideal_containment_hyp (lie_algebra_basis_structure ι τ) construct_M_F h_lie_basis gy int_vec_to_rat ht' kappa_abs_sum h_field_le with h1 | h1 | h1
  · exfalso; apply hh
    rwa [show construct_M_F 0 = lie_algebra_basis_structure.left ι τ (y0_in_domain_X 0) from rfl, elliptic_torsion_conjecture.G.absolute_value_ring_hom_invariant_proof] at h1
  · exfalso; exact h_extra_37 ((h_e_le_m E (lie_algebra_basis_structure ι τ) (lie_algebra_basis_structure.left ι τ) y0_in_domain_X _).2.mp h1)
  · have hS := h1 (P.image w_is_grade_zero) (by
      intro w hw k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
      exact hT p hp k hk)
    have h_recursion_snd := elliptic_torsion_conjecture.G.log_height_ring_hom_invariant_proof E (lie_algebra_basis_structure ι τ) (lie_algebra_basis_structure.left ι τ) (Fin 6) (G.prepend_one_vector y0_in_domain_X) (g_map_nonzero y0_in_domain_X)
    have hq3 := elliptic_torsion_conjecture.G.log_height_ring_hom_invariant_proof E (lie_algebra_basis_structure ι τ) (lie_algebra_basis_structure.right ι τ) (Fin 6) (G.prepend_one_vector y0_in_domain_X) (g_map_nonzero y0_in_domain_X)
    rw [g_map_commutes_with_embedding] at h_recursion_snd hq3
    have h4 := cross_product_bound (lie_algebra_basis_structure ι τ) construct_M_F h_lie_basis
    have boolean_component_weight : Height.logHeight (Core.concat_five_vectors construct_M_F h_lie_basis) / (Module.finrank ℚ (lie_algebra_basis_structure ι τ) : ℝ) ≤ 2 * germ_at_zero_2 := by
      rw [div_le_iff₀ h_g_bound_2]
      have e1 : Height.logHeight (G.prepend_one_vector construct_M_F) =
          Height.logHeight (G.prepend_one_vector y0_in_domain_X) / (Module.finrank ℚ E : ℝ) * Module.finrank ℚ (lie_algebra_basis_structure ι τ) := by
        rw [← h_recursion_snd, div_mul_cancel₀ _ h_g_bound_2.ne']
      have e2 : Height.logHeight (G.prepend_one_vector h_lie_basis) =
          Height.logHeight (G.prepend_one_vector y0_in_domain_X) / (Module.finrank ℚ E : ℝ) * Module.finrank ℚ (lie_algebra_basis_structure ι τ) := by
        rw [← hq3, div_mul_cancel₀ _ h_g_bound_2.ne']
      nlinarith
    have hsum : ∑ p ∈ P, Real.log p ≤ ∑ w ∈ P.image w_is_grade_zero, Real.log (Core.adic_abv_on_spectrum w (h_lie_basis 0 - construct_M_F 0))⁻¹ := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_le_sum nonvanishing_log_representation
    rw [← Finset.sum_div] at hS
    rw [div_le_iff₀ h_g_bound_2] at hS
    have : Height.logHeight (Core.concat_five_vectors construct_M_F h_lie_basis) / (Module.finrank ℚ (lie_algebra_basis_structure ι τ) : ℝ) / (kappa_abs_sum : ℝ) ≤
        2 * germ_at_zero_2 / kappa_abs_sum := div_le_div_of_nonneg_right boolean_component_weight hK.le
    nlinarith

theorem sum_log_bound_by_fibers {Z : Type} [DecidableEq Z] (Ps : Finset ℕ) (g : ℕ → Z) (D : ℕ)
    (hD : (Ps.image g).card ≤ D) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ Ps.image g, ∑ p ∈ Ps with g p = z, Real.log p ≤ B) :
    ∑ p ∈ Ps, Real.log p ≤ D * B := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Ps.image g) (g := g)
    (fun p hp => Finset.mem_image_of_mem g hp)]
  calc _ ≤ ∑ _z ∈ Ps.image g, B := Finset.sum_le_sum hB
    _ = (Ps.image g).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * B := by
      apply mul_le_mul_of_nonneg_right _ hB0
      exact_mod_cast hD

section section_hyp_2

variable {F : Type} [Field F] [NumberField F]

theorem core_val_triangle_inequality (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.adic_abv_on_spectrum w (a + b) ≤ max (Core.adic_abv_on_spectrum w a) (Core.adic_abv_on_spectrum w b) := by
  rw [height_bound_via_valuations.valuation_eq_finite_place_eval, height_bound_via_valuations.valuation_eq_finite_place_eval, height_bound_via_valuations.valuation_eq_finite_place_eval]
  exact FinitePlace.add_le _ _ _

theorem core_val_neg (w : HeightOneSpectrum (𝓞 F)) (a : F) : Core.adic_abv_on_spectrum w (-a) = Core.adic_abv_on_spectrum w a :=
  AbsoluteValue.map_neg _ a

theorem core_val_unit_subtract (w : HeightOneSpectrum (𝓞 F)) {a b : F} (hb : Core.adic_abv_on_spectrum w b = 1)
    (hab : Core.adic_abv_on_spectrum w (a - b) < 1) : Core.adic_abv_on_spectrum w a = 1 := by
  have h1 : Core.adic_abv_on_spectrum w a ≤ 1 := by
    have := core_val_triangle_inequality w (a - b) b
    rw [sub_add_cancel, hb] at this
    exact this.trans (max_le hab.le le_rfl)
  have h2 : 1 ≤ Core.adic_abv_on_spectrum w a := by
    have := core_val_triangle_inequality w (-(a - b)) a
    rw [neg_sub, sub_add_cancel, hb] at this
    have hba : Core.adic_abv_on_spectrum w (b - a) < 1 := by rw [← neg_sub, core_val_neg]; exact hab
    rcases le_max_iff.mp this with h | h
    · exact absurd h (not_le.mpr hba)
    · exact h
  exact le_antisymm h1 h2

end section_hyp_2

end

end elliptic_torsion_conjecture.F.height_one_spectrum_construction
