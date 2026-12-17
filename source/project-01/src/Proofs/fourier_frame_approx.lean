module
public import Proofs.fourier_vanishing_ideal
public import Proofs.imaginary_quadratic_form

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial Filter Topology

namespace gauss_sum_quadratic_form_theta

variable {g : ℕ}

theorem frame_approx_exists {M : ℕ} (hM : 0 < M) (f : Frame g M) :
    ∃ e, mv_power_series_has_sum_on_set (2 * M ^ 2) e (fun τ => extended_frame_determinant M τ f) := by
  have hentry : ∀ s t : Option (upper_triangle_indices g), ∃ e, mv_power_series_has_sum_on_set (2 * M ^ 2) e
      (fun τ => (Matrix.of fun s t : Option (upper_triangle_indices g) =>
        t.elim (theta_series_zero_linear_term M τ (f s)) fun p => theta_derivative_in_modular_direction M τ (f s) p) s t) := by
    intro s t
    cases t with
    | none => simpa using exists_approximation_for_tau_map hM (f s)
    | some p => simpa using exists_approximation_for_pair_sum hM (f s) p
  have h := bounded_finset_sum_gauss_sum_quadratic_form_theta (L := 2 * M ^ 2)
    (Finset.univ : Finset (Equiv.Perm (Option (upper_triangle_indices g))))
    (F := fun σ τ => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i, (Matrix.of fun s t : Option (upper_triangle_indices g) =>
        t.elim (theta_series_zero_linear_term M τ (f s)) fun p => theta_derivative_in_modular_direction M τ (f s) p) (σ i) i)
    (fun σ _ => bounded_scalar_algebraic (isAlgebraic_intCast _)
      (bounded_finset_prod_gauss_sum_quadratic_form_theta Finset.univ (fun i _ => hentry (σ i) i)))
  simpa only [extended_frame_determinant, Matrix.det_apply'] using h

theorem frame_monomial_approx_exists {M : ℕ} (hM : 0 < M) (m : derivation_rank_kernel_structure g M ⊕ Frame g M →₀ ℕ) :
    ∃ e, mv_power_series_has_sum_on_set (2 * M ^ 2) e
      (fun τ => aeval (combined_theta_on_sum_type M τ) (monomial m (1 : ℂ))) := by
  have hgen : ∀ s : derivation_rank_kernel_structure g M ⊕ Frame g M,
      ∃ e, mv_power_series_has_sum_on_set (2 * M ^ 2) e (fun τ => combined_theta_on_sum_type M τ s) := by
    intro s
    cases s with
    | inl c => exact exists_approximation_for_tau_map hM c
    | inr f => exact frame_approx_exists hM f
  have h := bounded_finset_prod_gauss_sum_quadratic_form_theta (L := 2 * M ^ 2) m.support
    (F := fun s τ => ∏ _k ∈ Finset.range (m s), combined_theta_on_sum_type M τ s)
    (fun s _ => bounded_finset_prod_gauss_sum_quadratic_form_theta _ (fun _ _ => hgen s))
  simpa [aeval_monomial, Finsupp.prod, Finset.prod_const, Finset.card_range] using h

end gauss_sum_quadratic_form_theta

open gauss_sum_quadratic_form_theta

theorem fourier_approximation_existence_gaussian_theta_transformations_2 : fourier_approximation_existence_gaussian_theta_transformations_3 := by
  intro g M hM
  refine ⟨2 * M ^ 2, by positivity, ?_⟩
  choose ψ hψ using fun m => frame_monomial_approx_exists (g := g) hM m
  let Φ := (basisMonomials (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ).constr ℂ ψ
  have monomial_map_eq : ∀ u a, Φ (monomial u a) = a • ψ u := by
    intro u a
    have : monomial u a = a • (basisMonomials (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ) u := by
      rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
    rw [this, map_smul, Module.Basis.constr_basis]
  have key : ∀ G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ,
      (∀ T, Φ G T ≠ 0 → psd_quadratic_form T) ∧ ∀ τ, symmetric_positive_definite_complex_matrix τ →
        Summable (fun T => ‖Φ G T * twisted_lattice_sum (2 * M ^ 2) T τ‖) ∧
        HasSum (fun T => Φ G T * twisted_lattice_sum (2 * M ^ 2) T τ)
          (aeval (combined_theta_on_sum_type M τ) G) := by
    intro G
    induction G using MvPolynomial.induction_on' with
    | monomial u a =>
      obtain ⟨h1, -, h3⟩ := hψ u
      refine ⟨fun T hT => h1 T ?_, fun τ hτ => ?_⟩
      · intro h0
        apply hT
        rw [monomial_map_eq, Pi.smul_apply, h0, smul_zero]
      · obtain ⟨hs, hh⟩ := h3 τ hτ
        have e1 : aeval (combined_theta_on_sum_type M τ) (monomial u a) =
            a * aeval (combined_theta_on_sum_type M τ) (monomial u (1 : ℂ)) := by
          simp only [aeval_monomial, map_one, one_mul, Algebra.algebraMap_self, RingHom.id_apply]
        rw [monomial_map_eq, e1]
        refine ⟨?_, ?_⟩
        · simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, norm_mul] using hs.mul_left ‖a‖
        · simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hh.mul_left a
    | add p q hp hq =>
      refine ⟨fun T hT => ?_, fun τ hτ => ?_⟩
      · rw [map_add, Pi.add_apply] at hT
        by_cases h : Φ p T = 0
        · rw [h, zero_add] at hT
          exact hq.1 T hT
        · exact hp.1 T h
      · obtain ⟨hs1, norm_le_one_2⟩ := hp.2 τ hτ
        obtain ⟨pfaffian_as_determinant_of_submatrix, h_infimum⟩ := hq.2 τ hτ
        rw [map_add, map_add]
        refine ⟨?_, ?_⟩
        · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun T => ?_) (hs1.add pfaffian_as_determinant_of_submatrix)
          simp only [Pi.add_apply, add_mul]
          exact norm_add_le _ _
        · simpa only [Pi.add_apply, add_mul] using norm_le_one_2.add h_infimum
  refine ⟨Φ, fun G T hT => (key G).1 T hT, fun G τ hτ => ((key G).2 τ hτ).2, fun m T => ?_,
    fun G hG => ?_⟩
  · rw [monomial_map_eq, one_smul]
    exact (hψ m).2.1 T
  · refine fourier_coefficients_vanishing (L := 2 * M ^ 2) (by positivity) _
      (fun τ hτ => ((key G).2 τ hτ).1) (fun τ hτ => ?_)
    simpa only [hG τ hτ] using ((key G).2 τ hτ).2

end bounded_height_framework_2.gaussian_theta_transformations
