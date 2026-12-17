import Proofs.discriminant_fiber_algebra

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {ι A : Type} [CommRing A] [Algebra ℂ A] (e : Module.Basis ι ℂ A) (K : Subfield ℂ)

def coeffs_in_subfield_discriminant_fiber_algebra (y : A) : Prop := ∀ i, e.repr y i ∈ K

def ideal_generated_by_subfield_coeffs (I : Ideal A) : Prop := ∀ y ∈ I, y ∈ Submodule.span ℂ {w | w ∈ I ∧ coeffs_in_subfield_discriminant_fiber_algebra e K w}

variable {e K}

namespace coeffs_in_subfield_discriminant_fiber_algebra

private theorem zero_2 : coeffs_in_subfield_discriminant_fiber_algebra e K 0 := fun i => by simp

private theorem add {y z : A} (hy : coeffs_in_subfield_discriminant_fiber_algebra e K y) (hz : coeffs_in_subfield_discriminant_fiber_algebra e K z) : coeffs_in_subfield_discriminant_fiber_algebra e K (y + z) := fun i => by
  rw [map_add, Finsupp.add_apply]
  exact K.add_mem (hy i) (hz i)

private theorem sub_2 {y z : A} (hy : coeffs_in_subfield_discriminant_fiber_algebra e K y) (hz : coeffs_in_subfield_discriminant_fiber_algebra e K z) : coeffs_in_subfield_discriminant_fiber_algebra e K (y - z) := fun i => by
  rw [map_sub, Finsupp.sub_apply]
  exact K.sub_mem (hy i) (hz i)

private theorem smul {c : ℂ} {y : A} (hc : c ∈ K) (hy : coeffs_in_subfield_discriminant_fiber_algebra e K y) : coeffs_in_subfield_discriminant_fiber_algebra e K (c • y) := fun i => by
  rw [map_smul, Finsupp.smul_apply]
  exact K.mul_mem hc (hy i)

private theorem growth_bound_finset_sum {κ : Type} {s : Finset κ} {v : κ → A} (h : ∀ j ∈ s, coeffs_in_subfield_discriminant_fiber_algebra e K (v j)) :
    coeffs_in_subfield_discriminant_fiber_algebra e K (∑ j ∈ s, v j) :=
  Finset.sum_induction v (coeffs_in_subfield_discriminant_fiber_algebra e K) (fun _ _ => add) zero_2 h

private theorem basis_extension (j : ι) : coeffs_in_subfield_discriminant_fiber_algebra e K (e j) := fun i => by
  classical
  rw [e.repr_self, Finsupp.single_apply]
  split_ifs
  exacts [K.one_mem, K.zero_mem]

end coeffs_in_subfield_discriminant_fiber_algebra

private theorem repr_sum_scalar_compat (e : Module.Basis ι ℂ A) (y : A) : ∑ i ∈ (e.repr y).support, e.repr y i • e i = y :=
  e.linearCombination_repr y

private theorem coeffs_in_subfield_discriminant_fiber_algebra.mul (hm : ∀ i j, coeffs_in_subfield_discriminant_fiber_algebra e K (e i * e j)) {y z : A} (hy : coeffs_in_subfield_discriminant_fiber_algebra e K y)
    (hz : coeffs_in_subfield_discriminant_fiber_algebra e K z) : coeffs_in_subfield_discriminant_fiber_algebra e K (y * z) := by
  rw [← repr_sum_scalar_compat e y, ← repr_sum_scalar_compat e z, Finset.sum_mul_sum]
  refine coeffs_in_subfield_discriminant_fiber_algebra.growth_bound_finset_sum fun i _ => coeffs_in_subfield_discriminant_fiber_algebra.growth_bound_finset_sum fun j _ => ?_
  rw [smul_mul_smul_comm]
  exact coeffs_in_subfield_discriminant_fiber_algebra.smul (K.mul_mem (hy i) (hz j)) (hm i j)

private theorem top_is_K_closed : ideal_generated_by_subfield_coeffs e K ⊤ := fun y _ => by
  rw [← repr_sum_scalar_compat e y]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Submodule.mem_top, coeffs_in_subfield_discriminant_fiber_algebra.basis_extension i⟩)

private theorem integral_closure_ker_alg_hom (h₁ : coeffs_in_subfield_discriminant_fiber_algebra e K 1) (x : A →ₐ[ℂ] ℂ) (hx : ∀ i, x (e i) ∈ K) :
    ideal_generated_by_subfield_coeffs e K (RingHom.ker x) := fun y hy => by
  have h : y = ∑ i ∈ (e.repr y).support, e.repr y i • (e i - x (e i) • (1 : A)) := by
    have h0 : ∑ i ∈ (e.repr y).support, e.repr y i * x (e i) = 0 := by
      have := (RingHom.mem_ker).1 hy
      rw [← repr_sum_scalar_compat e y, map_sum] at this
      simpa only [map_smul, smul_eq_mul] using this
    simp only [smul_sub, smul_smul, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, h0, zero_smul, sub_zero, repr_sum_scalar_compat]
  rw [h]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_⟩)
  · simp [RingHom.mem_ker]
  · exact (coeffs_in_subfield_discriminant_fiber_algebra.basis_extension i).sub_2 (coeffs_in_subfield_discriminant_fiber_algebra.smul (hx i) h₁)

private theorem ideal_generated_by_subfield_coeffs.mul (hm : ∀ i j, coeffs_in_subfield_discriminant_fiber_algebra e K (e i * e j)) {I J : Ideal A}
    (hI : ideal_generated_by_subfield_coeffs e K I) (left_kernel_of_one_minus_eps : ideal_generated_by_subfield_coeffs e K J) : ideal_generated_by_subfield_coeffs e K (I * J) := fun y hy => by
  refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) fun _ _ => Submodule.add_mem _
  have h := Submodule.mul_mem_mul (hI a ha) (left_kernel_of_one_minus_eps b hb)
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨u, hu, v, frame_derivative_formula, rfl⟩
  exact ⟨Ideal.mul_mem_mul hu.1 frame_derivative_formula.1, hu.2.mul hm frame_derivative_formula.2⟩

private theorem ideal_generated_by_subfield_coeffs.pow (hm : ∀ i j, coeffs_in_subfield_discriminant_fiber_algebra e K (e i * e j)) {I : Ideal A}
    (hI : ideal_generated_by_subfield_coeffs e K I) (n : ℕ) : ideal_generated_by_subfield_coeffs e K (I ^ n) := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact top_is_K_closed
  | succ n ih => rw [pow_succ]; exact ih.mul hm hI

theorem integral_closure_ker_powers_mul (h₁ : coeffs_in_subfield_discriminant_fiber_algebra e K 1) (hm : ∀ i j, coeffs_in_subfield_discriminant_fiber_algebra e K (e i * e j))
    (x x' : A →ₐ[ℂ] ℂ) (hx : ∀ i, x (e i) ∈ K) (hx' : ∀ i, x' (e i) ∈ K) (m n : ℕ) :
    ideal_generated_by_subfield_coeffs e K (RingHom.ker x ^ m * RingHom.ker x' ^ n) :=
  ((integral_closure_ker_alg_hom h₁ x hx).pow hm m).mul hm ((integral_closure_ker_alg_hom h₁ x' hx').pow hm n)

def fiber_marginal_sum (I : Ideal A) : Subalgebra ℂ A := (⊥ : Subalgebra ℂ (A ⧸ I)).comap (Ideal.Quotient.mkₐ ℂ I)

theorem subalgebra_complement_mem_iff {I : Ideal A} {y : A} : y ∈ fiber_marginal_sum I ↔ ∃ β : ℂ, y - algebraMap ℂ A β ∈ I := by
  rw [fiber_marginal_sum, Subalgebra.mem_comap, Algebra.mem_bot]
  refine exists_congr fun β => ?_
  rw [← Ideal.Quotient.eq, eq_comm]
  rfl

theorem integral_closure_span_complement (h₁ : coeffs_in_subfield_discriminant_fiber_algebra e K 1) {I : Ideal A} (hI : ideal_generated_by_subfield_coeffs e K I) :
    Submodule.span ℂ {w | w ∈ fiber_marginal_sum I ∧ coeffs_in_subfield_discriminant_fiber_algebra e K w} = Subalgebra.toSubmodule (fiber_marginal_sum I) := by
  refine le_antisymm (Submodule.span_le.2 fun w hw => hw.1) fun y hy => ?_
  obtain ⟨β, hβ⟩ := subalgebra_complement_mem_iff.1 hy
  rw [← sub_add_cancel y (algebraMap ℂ A β)]
  refine Submodule.add_mem _ (Submodule.span_mono (fun w hw => ?_) (hI _ hβ)) ?_
  · exact ⟨subalgebra_complement_mem_iff.2 ⟨0, by simpa using hw.1⟩, hw.2⟩
  · rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(fiber_marginal_sum I).one_mem, h₁⟩)

theorem rank_quotient_complement_subalgebra {I : Ideal A} {δ : ℕ} (hI : Module.rank ℂ (A ⧸ I) = (δ + 1 : ℕ)) :
    Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (fiber_marginal_sum I)) = δ := by
  have : Nontrivial (A ⧸ I) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [rank_subsingleton'] at hI
    exact absurd hI.symm (by exact_mod_cast δ.succ_ne_zero)
  let N : Submodule ℂ (A ⧸ I) := Subalgebra.toSubmodule ⊥
  let f : A →ₗ[ℂ] (A ⧸ I) ⧸ N := N.mkQ ∘ₗ (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  have hf : Function.Surjective f := N.mkQ_surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ I)
  have existence_of_differentiable_determinant_function : Subalgebra.toSubmodule (fiber_marginal_sum I) = LinearMap.ker f := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rfl
  have hN := N.rank_quotient_add_rank
  rw [hI, Subalgebra.rank_toSubmodule, Subalgebra.rank_bot, Nat.cast_add_one] at hN
  rw [existence_of_differentiable_determinant_function, (f.quotKerEquivOfSurjective hf).rank_eq]
  exact Cardinal.add_one_inj.1 hN

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
