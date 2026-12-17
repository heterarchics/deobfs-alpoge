import Mathlib
import Proofs.mixed_fourier_transform

namespace invariant_function_structure.mellin_transform_zeta.mf_from_embedding_finsupp

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
private theorem embedding_re_matches_infinite_place (w : InfinitePlace K) (φ : K →+* ℂ) (h : InfinitePlace.mk φ = w)
    (x : K) : (φ x).re = (w.embedding x).re := by
  subst h
  rcases embedding_mk_eq φ with h | h
  · rw [h]
  · rw [h, ComplexEmbedding.conjugate_coe_eq, Complex.conj_re]

private theorem trace_as_sum_over_infinite_places (x : K) :
    ((Algebra.trace ℚ K x : ℚ) : ℝ) = ∑ w : InfinitePlace K, (w.mult : ℝ) * (w.embedding x).re := by
  have h1 : (((Algebra.trace ℚ K x : ℚ) : ℂ)) = ∑ σ : K →ₐ[ℚ] ℂ, σ x := by
    have := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := x)
    rw [← this]
    simp
  have h2 : ((Algebra.trace ℚ K x : ℚ) : ℝ) = (∑ σ : K →ₐ[ℚ] ℂ, σ x).re := by
    rw [← h1]
    simp
  rw [h2, Complex.re_sum]
  rw [← Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) (fun φ : K →+* ℂ => (φ x).re)
    (fun σ => (σ x).re) (fun _ => by simp [RingHom.equivRatAlgHom_apply])]
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ : K →+* ℂ => (φ x).re)]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Finset.sum_congr rfl (fun φ hφ => embedding_re_matches_infinite_place w φ (Finset.mem_filter.mp hφ).2 x),
    Finset.sum_const, card_filter_mk_eq, nsmul_eq_mul]

theorem mixed_embedding_inner_product (a b : K) :
    involution_properties_combined K (mixedEmbedding K a) (mixedEmbedding K b) = ((Algebra.trace ℚ K (a * b) : ℚ) : ℝ) := by
  rw [trace_as_sum_over_infinite_places, sum_eq_sum_add_sum]
  unfold involution_properties_combined
  congr 1
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [mixedEmbedding_apply_isReal, mixedEmbedding_apply_isReal, mult_isReal, Nat.cast_one,
      one_mul, ← map_mul, ← embedding_of_isReal_apply w.2, Complex.ofReal_re]
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [mixedEmbedding_apply_isComplex, mixedEmbedding_apply_isComplex, mult_isComplex, ← map_mul]
    norm_num

theorem mixed_embedding_product_formula (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) (a : K) :
    exists_valuation K A y (mixedEmbedding K a) = (∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ)) *
      exp (-((Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * y v * v a ^ 2 : ℝ) : ℂ)) := by
  have key : (∑ v : {v : InfinitePlace K // v.IsReal}, y v.1 * (embedding_of_isReal v.2 a) ^ 2 +
      ∑ w : {w : InfinitePlace K // w.IsComplex}, 2 * y w.1 * ‖w.1.embedding a‖ ^ 2) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) * y v * v a ^ 2 := by
    rw [sum_eq_sum_add_sum (fun v : InfinitePlace K => (v.mult : ℝ) * y v * v a ^ 2)]
    congr 1
    · refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [mult_isReal, Nat.cast_one, one_mul, ← norm_embedding_of_isReal v.2 a, Real.norm_eq_abs,
        sq_abs]
    · refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [mult_isComplex, norm_embedding_eq]
      norm_num
  unfold exists_valuation
  simp only [mixedEmbedding_apply_isReal, mixedEmbedding_apply_isComplex]
  rw [key]

theorem mixed_space_eval_add_finite_sum {ι : Type*} [Fintype ι] (x₀ β : mixedSpace K) (t : ι → ℝ)
    (e : ι → mixedSpace K) :
    involution_properties_combined K (x₀ + ∑ i, t i • e i) β = involution_properties_combined K x₀ β + ∑ i, t i * involution_properties_combined K (e i) β := by
  unfold involution_properties_combined
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, add_mul,
    Finset.sum_mul, Complex.add_re, Complex.re_sum, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
    mul_assoc, Complex.re_ofReal_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (v : {v : InfinitePlace K // v.IsReal}) (i : ι) => t i * ((e i).1 v * β.1 v))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (w : {w : InfinitePlace K // w.IsComplex}) (i : ι) =>
        2 * (t i * ((e i).2 w * β.2 w).re))]
  have : ∀ i w, 2 * (t i * ((e i).2 w * β.2 w).re) = t i * (2 * ((e i).2 w * β.2 w).re) :=
    fun _ _ => by ring
  simp only [this]
  ring

theorem mixed_space_eval_continuous (β : mixedSpace K) : Continuous fun z ↦ involution_properties_combined K z β := by
  unfold involution_properties_combined
  fun_prop

end invariant_function_structure.mellin_transform_zeta.mf_from_embedding_finsupp
