import Mathlib
import Proofs.poisson_summation_zeta
import Proofs.mixed_fourier_transform
import Proofs.poisson_summation
import Proofs.gaussian_decay_summable
import Proofs.fourier_inversion_lattice
import Proofs.fractional_ideal_dual_basis
import Proofs.mixed_embedding_trace

namespace invariant_function_structure.mellin_transform_zeta.mf_from_embedding_finsupp

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem gaussian_decay_integrable (g : mixedSpace K → ℂ) (hg : Continuous g) (C c : ℝ)
    (hc : 0 < c) (hgd : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) : Integrable g := by
  have h : Integrable (fun z : mixedSpace K ↦ Real.exp (-c * ‖z‖ ^ 2)) := by
    refine (integrable_fun_norm_addHaar (volume : Measure (mixedSpace K))
      (f := fun y : ℝ ↦ Real.exp (-c * y ^ 2))).2 ?_
    have := integrableOn_rpow_mul_exp_neg_mul_sq hc
      (s := ((Module.finrank ℝ (mixedSpace K) - 1 : ℕ) : ℝ))
      (by have := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ (mixedSpace K) - 1); linarith)
    refine this.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simp [Real.rpow_natCast]
  exact (h.const_mul C).mono' hg.aestronglyMeasurable (ae_of_all _ hgd)

private theorem bilinear_form_symmetric_gaussian_poisson_summation (x y : mixedSpace K) : involution_properties_combined K x y = involution_properties_combined K y x := by
  unfold involution_properties_combined
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm (x.2 _)]

private theorem bilinear_form_zero_left_gaussian_poisson_summation (y : mixedSpace K) : involution_properties_combined K 0 y = 0 := by
  simp [involution_properties_combined]

private theorem basis_integer_combination_injective {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K) :
    Function.Injective fun k : ι → ℤ ↦ ∑ j, (k j : ℚ) • v j := by
  intro k k' h
  have h' : v.equivFun.symm (fun j ↦ (k j : ℚ)) = v.equivFun.symm (fun j ↦ (k' j : ℚ)) := by
    simpa [Module.Basis.equivFun_symm_apply] using h
  funext j
  exact_mod_cast congrFun (v.equivFun.symm.injective h') j

private noncomputable def integer_span_equiv {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ ∃ k : ι → ℤ, x = ∑ j, (k j : ℚ) • v j) : (ι → ℤ) ≃ S :=
  Equiv.ofBijective (fun k ↦ ⟨∑ j, (k j : ℚ) • v j, (hS _).2 ⟨k, rfl⟩⟩)
    ⟨fun k k' h ↦ basis_integer_combination_injective v (congrArg Subtype.val h),
     fun x ↦ by obtain ⟨k, hk⟩ := (hS x).1 x.2; exact ⟨k, Subtype.ext hk.symm⟩⟩

private theorem integer_span_equiv_apply {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ ∃ k : ι → ℤ, x = ∑ j, (k j : ℚ) • v j) (k : ι → ℤ) :
    ((integer_span_equiv v S hS k : S) : K) = ∑ j, (k j : ℚ) • v j := rfl

private theorem fractional_ideal_basis_characterization (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) (x : K) :
    x ∈ (M : Set K) ↔ ∃ k : Module.Free.ChooseBasisIndex ℤ (Units.mk0 M hM) → ℤ,
      x = ∑ j, (k j : ℚ) • basisOfFractionalIdeal K (Units.mk0 M hM) j := by
  rw [← show x ∈ ((Units.mk0 M hM : FractionalIdeal (𝓞 K)⁰ K) : Set K) ↔ x ∈ (M : Set K) from
    Iff.rfl, ← mem_span_basisOfFractionalIdeal, Submodule.mem_span_range_iff_exists_fun]
  simp_rw [← Int.cast_smul_eq_zsmul ℚ]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

private theorem mixed_embedding_additive {ι : Type*} [Fintype ι] (v : ι → K) (k : ι → ℤ) :
    mixedEmbedding K (∑ j, (k j : ℚ) • v j) = ∑ j, (k j : ℝ) • mixedEmbedding K (v j) := by
  simp only [map_sum, Int.cast_smul_eq_zsmul, map_zsmul]

private theorem trace_dual_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι ℚ K) (i : ι) (k : ι → ℤ) :
    Algebra.trace ℚ K (v i * ∑ j, (k j : ℚ) • v.traceDual j) = k i := by
  simp [Finset.mul_sum, mul_smul_comm, map_sum, Module.Basis.trace_mul_traceDual]

private noncomputable def real_linear_map_from_family {ι : Type*} [Fintype ι] (w : ι → mixedSpace K) :
    (ι → ℝ) →ₗ[ℝ] mixedSpace K where
  toFun t := ∑ j, t j • w j
  map_add' s t := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a t := by simp [Finset.smul_sum, smul_smul]

private theorem real_linear_map_apply {ι : Type*} [Fintype ι] (w : ι → mixedSpace K) (t : ι → ℝ) :
    real_linear_map_from_family w t = ∑ j, t j • w j := rfl

theorem poisson_summation_formula_gaussian_poisson_summation (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0)
    (g : mixedSpace K → ℂ) (hg : Continuous g) (C c : ℝ) (hc : 0 < c)
    (hgd : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2))
    (fourier_transform_bound : ∀ z, ‖mixed_space_fourier_transform K g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) (r : K) :
    (Summable fun m : (M : Set K) ↦ g (mixedEmbedding K (r + m))) ∧
    (Summable fun b : invariant_function_structure.mellin_transform_zeta.dual_set_trace_integer (M : Set K) ↦ mixed_space_fourier_transform K g (mixedEmbedding K b)) ∧
    ∑' m : (M : Set K), g (mixedEmbedding K (r + m)) =
      ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)⁻¹ *
        ∑' b : invariant_function_structure.mellin_transform_zeta.dual_set_trace_integer (M : Set K), mixed_space_fourier_transform K g (mixedEmbedding K b) *
          exp (((2 * Real.pi * ((Algebra.trace ℚ K (r * b) : ℚ) : ℝ) : ℝ) : ℂ) * I) := by
  set J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 M hM with left_kernel_of_one_minus_eps
  set witt_frobenius_correction_poly := basisOfFractionalIdeal K J with h_derivative_bound_2
  set e := fractionalIdealLatticeBasis K J with he
  set cd := witt_frobenius_correction_poly.traceDual with hcd
  have coroot_commutes_with_other_e : ∀ i, e i = mixedEmbedding K (witt_frobenius_correction_poly i) := fun i ↦ fractionalIdealLatticeBasis_apply K J i
  set injectivity_of_equiv_on_fixed := integer_span_equiv witt_frobenius_correction_poly (M : Set K) (fractional_ideal_basis_characterization M hM) with injectivity_of_equiv
  set definable_index_eq := integer_span_equiv cd (invariant_function_structure.mellin_transform_zeta.dual_set_trace_integer (M : Set K)) (fractional_ideal_dual_basis_characterization M hM)
    with with_result
  set β : (Module.Free.ChooseBasisIndex ℤ J → ℤ) → mixedSpace K :=
    fun k ↦ mixedEmbedding K (∑ j, (k j : ℚ) • cd j) with h_degree_bound_31
  set ψ := real_linear_map_from_family (fun j ↦ mixedEmbedding K (cd j)) with h_cod_restrict
  have h_vanish_3 : ∀ k, ψ (fun i ↦ (k i : ℝ)) = β k := by
    intro k
    simp only [h_cod_restrict, real_linear_map_apply, h_degree_bound_31, mixed_embedding_additive]
  have h_psi_alg_map : ∀ t i, involution_properties_combined K (ψ t) (e i) = t i := by
    intro t i
    have h := mixed_space_eval_add_finite_sum (K := K) 0 (e i) t (fun j ↦ mixedEmbedding K (cd j))
    rw [zero_add, bilinear_form_zero_left_gaussian_poisson_summation, zero_add] at h
    rw [h_cod_restrict, real_linear_map_apply, h]
    simp only [coroot_commutes_with_other_e, mixed_embedding_inner_product, hcd, Module.Basis.trace_traceDual_mul]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp
  have h_injective_16 : Function.Injective ψ := by
    intro t t' h
    funext i
    rw [← h_psi_alg_map t i, ← h_psi_alg_map t' i, h]
  have h_final_3 : ∀ k i, involution_properties_combined K (e i) (β k) = k i := by
    intro k i
    rw [coroot_commutes_with_other_e, h_degree_bound_31, mixed_embedding_inner_product, hcd, trace_dual_pairing]
    simp
  have hgi : Integrable g := gaussian_decay_integrable g hg C c hc hgd
  set F : (Module.Free.ChooseBasisIndex ℤ J → ℝ) → ℂ :=
    fun t ↦ g (mixedEmbedding K r + ∑ i, t i • e i) with h_theta_zero_linear
  have hFc : Continuous F :=
    hg.comp (continuous_const.add (continuous_finsetSum _ fun i _ ↦
      (continuous_apply i).smul continuous_const))
  obtain ⟨C', hC'⟩ := gaussian_decay_along_linear_map e.equivFun.symm.toLinearMap
    e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
  have h_total_deg_zero : ∀ t, ‖F t‖ ≤ C' * ∏ i, ((1 + |t i|) ^ 2)⁻¹ := by
    intro t
    simpa [h_theta_zero_linear, Module.Basis.equivFun_symm_apply] using hC' t
  have hsF : Summable fun k : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦ ‖F (fun i ↦ (k i : ℝ))‖ := by
    have := gaussian_decay_summable_along_embedding e.equivFun.symm.toLinearMap
      e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
    simpa [h_theta_zero_linear, Module.Basis.equivFun_symm_apply] using this
  have support_subset_s : Summable fun k : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦ ‖mixed_space_fourier_transform K g (β k)‖ := by
    have := gaussian_decay_summable_along_embedding ψ h_injective_16 C c hc 0 (mixed_space_fourier_transform K g) fourier_transform_bound
    simp only [zero_add, h_vanish_3] at this
    exact this
  set atom_2 : ℝ := (volume (ZSpan.fundamentalDomain e)).toReal with h_lub_def
  have hint : ∀ n : Module.Free.ChooseBasisIndex ℤ J → ℤ,
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) =
        (atom_2 : ℂ)⁻¹ * exp (((2 * Real.pi * involution_properties_combined K (mixedEmbedding K r) (β n) : ℝ) : ℂ) * I) *
          mixed_space_fourier_transform K g (β n) := by
    intro n
    exact fourier_inversion_lattice e g hgi (mixedEmbedding K r) (β n) n (h_final_3 n)
  have hs : Summable fun n : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) := by
    simp_rw [hint]
    refine Summable.of_norm_bounded (support_subset_s.mul_left ‖(atom_2 : ℂ)⁻¹‖) fun n ↦ ?_
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hP := poisson_summation_multidim_gaussian_poisson_summation F hFc C' h_total_deg_zero hs 0
  simp only [zero_add, Pi.zero_apply, mul_zero, Finset.sum_const_zero, ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one] at hP
  have h_diophantine_result : ∀ k, g (mixedEmbedding K (r + (injectivity_of_equiv_on_fixed k : K))) = F (fun i ↦ (k i : ℝ)) := by
    intro k
    rw [injectivity_of_equiv, integer_span_equiv_apply, map_add, mixed_embedding_additive, h_theta_zero_linear]
    simp only [coroot_commutes_with_other_e]
  have hvol : atom_2 = ZLattice.covolume (mixedEmbedding.idealLattice K J) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K J),
      measureReal_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [← injectivity_of_equiv_on_fixed.summable_iff]
    refine Summable.of_norm ?_
    simpa only [Function.comp_apply, h_diophantine_result] using hsF
  · rw [← definable_index_eq.summable_iff]
    refine Summable.of_norm ?_
    simpa only [Function.comp_apply, with_result, integer_span_equiv_apply, h_degree_bound_31] using support_subset_s
  · rw [← injectivity_of_equiv_on_fixed.tsum_eq, ← definable_index_eq.tsum_eq]
    simp only [h_diophantine_result]
    rw [hP, ← hvol, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hint]
    simp only [h_degree_bound_31, mixed_embedding_inner_product]
    rw [mul_assoc, mul_comm (cexp _)]
    rfl

end invariant_function_structure.mellin_transform_zeta.mf_from_embedding_finsupp
