import Proofs.valuation_deriv_axioms

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical

namespace derivation_leibniz_residue_linearity

variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}

theorem derivation_scalar_smul_levi (X : Frame k F) (n : ℤ) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (h : good_element_condition_growth_sequence_moments d a)
    (c : k) (f : F) : twisted_derivation_apply_lattice_reduction_core X n a (c • f) = c • twisted_derivation_apply_lattice_reduction_core X n a f + d c • f := by
  rw [twisted_derivation_apply_lattice_reduction_core, twisted_derivation_apply_lattice_reduction_core, Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h, Algebra.smul_def,
    Algebra.smul_def]
  ring

theorem derivation_sum_levi (X : Frame k F) (n : ℤ) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (h : good_element_condition_growth_sequence_moments d a)
    (c : Fin r → k) (q : Fin r → F) : twisted_derivation_apply_lattice_reduction_core X n a (∑ j, c j • q j) = ∑ j, (c j • twisted_derivation_apply_lattice_reduction_core X n a (q j) + d (c j) • q j) := by
  have bound_add_diophantine_approximation_bounds_7 : ∀ f g, twisted_derivation_apply_lattice_reduction_core X n a (f + g) = twisted_derivation_apply_lattice_reduction_core X n a f + twisted_derivation_apply_lattice_reduction_core X n a g := fun f g => by
    simp only [twisted_derivation_apply_lattice_reduction_core, map_add]; ring
  have hs := map_sum (AddMonoidHom.mk' (twisted_derivation_apply_lattice_reduction_core X n a) bound_add_diophantine_approximation_bounds_7) (fun j => c j • q j) Finset.univ
  simp only [AddMonoidHom.mk'_apply] at hs
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => derivation_scalar_smul_levi X n h (c j) (q j)

theorem sum_smul_swap (M M' : Matrix (Fin r) (Fin r) k) (q : Fin r → F) (i : Fin r) :
    ∑ j, M i j • ∑ l, M' j l • q l = ∑ l, (M * M') i l • q l := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

variable [alg_closed_char_zero_with_transcendental_ext k F]

theorem residue_map_is_linear (hC : has_valuation_axioms) (X : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1) (n l : ℤ) :
    ∃ L : F →ₗ[k] k, ∀ f, dual_coefficient_map X n z P l f = L f := by
  obtain ⟨bound_add_diophantine_approximation_bounds_7, aeval_scaling_homogeneous_norm_and_integral_dependence, -⟩ := hC k F X P z hz
  refine ⟨{ toFun := dual_coefficient_map X n z P l, map_add' := fun f g => ?_, map_smul' := fun c f => ?_ }, fun _ => rfl⟩
  · simp only [dual_coefficient_map, add_div]
    exact bound_add_diophantine_approximation_bounds_7 _ _ _
  · simp only [dual_coefficient_map, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
    exact aeval_scaling_homogeneous_norm_and_integral_dependence _ _ _

theorem residue_vanishes_on_R_n_0 (hC : has_valuation_axioms) (X : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1) (n : ℤ) (j : ℕ)
    {f : F} (hf : f ∈ X.R n 0) : dual_coefficient_map X n z P (neg_index_shift j) f = 0 := by
  obtain ⟨L, hL⟩ := residue_map_is_linear hC X P hz n (neg_index_shift j)
  obtain ⟨-, -, -, -, independent_on_Z, -, -, -, hK, -⟩ := hC k F X P z hz
  rw [hL, ← LinearMap.mem_ker]
  refine (Submodule.span_le.mpr fun g hg => ?_) hf
  have h0 : P.upper_tail_sup 0 (g / X.D z ^ n) := (hK n 0 g).mp (by simpa using hg P)
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← hL]
  exact (independent_on_Z 0 _).mp h0 _ (by simp [neg_index_shift]; omega)

end derivation_leibniz_residue_linearity

open derivation_leibniz_residue_linearity

theorem degree_transfer_for_shifted_sequence_alias : bounded_dependence_growth := by
  intro _ hC left_kernel_of_one_minus_eps k F _ _ _ _ X d a D z N n r q g τ hl hz hq hg hH
  obtain ⟨e, he, m, height_bound_bilinear, hτ⟩ := hH
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  refine ⟨e, he, (g * m + g.map d) * g⁻¹, fun i => ?_, ?_⟩
  · beta_reduce at height_bound_bilinear ⊢
    have hc : ∀ x ∈ D, ∀ j : ℕ, dual_coefficient_map X n (z x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (∑ l, g i l • q l)) =
        ∑ l, g i l * dual_coefficient_map X n (z x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (q l)) := by
      intro x hx j
      obtain ⟨L, hL⟩ := residue_map_is_linear hC X x (hz x hx) n (neg_index_shift j)
      have h0 : ∀ l, L (q l) = 0 := fun l => (hL _).symm.trans (residue_vanishes_on_R_n_0 hC X x (hz x hx) n j (hq l))
      simp only [hL, derivation_sum_levi X n hl, map_sum, map_add, map_smul, h0, smul_eq_mul, mul_zero, add_zero]
    have hp : ∑ x ∈ D, ∑ j ∈ Finset.range N, dual_coefficient_map X n (z x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (∑ l, g i l • q l)) • e x j =
        ∑ l, g i l • ∑ x ∈ D, ∑ j ∈ Finset.range N, dual_coefficient_map X n (z x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (q l)) • e x j := by
      rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j _ => by rw [hc x hx j, Finset.sum_smul]]
      simp only [Finset.smul_sum, smul_smul]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    have hr : ∑ l, g i l • twisted_derivation_apply_lattice_reduction_core X n a (q l) = ∑ l, g i l • (∑ j, m l j • q j +
        ∑ x ∈ D, ∑ j ∈ Finset.range N, dual_coefficient_map X n (z x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (q l)) • e x j) :=
      Finset.sum_congr rfl fun l _ => congrArg _ (height_bound_bilinear l)
    rw [hp, sum_smul_swap, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, derivation_sum_levi X n hl]
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, Matrix.map_apply]
    rw [← sum_smul_swap g m, hr]
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  · rw [hτ, Matrix.add_mul, Matrix.trace_add, left_kernel_of_one_minus_eps k d r g hg, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    ring

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
