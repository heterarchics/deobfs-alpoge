import Mathlib
set_option autoImplicit false

noncomputable section
namespace ideal_saturation_main_theorems.coeff_map_ideal_image
open MvPolynomial
variable {σ K L : Type} [Field K] [Field L] [Algebra K L] (p : L →ₗ[K] K)
def polynomial_hom_rename_and_bind (g : MvPolynomial σ L) : MvPolynomial σ K := ∑ α ∈ g.support, monomial α (p (g.coeff α))
theorem co (g : MvPolynomial σ L) (α : σ →₀ ℕ) : (polynomial_hom_rename_and_bind p g).coeff α = p (g.coeff α) := by
  classical
  simp only [polynomial_hom_rename_and_bind, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]
theorem sigma_fst_U (M : MvPolynomial σ K) (g : MvPolynomial σ L) : polynomial_hom_rename_and_bind p (map (algebraMap K L) M * g) = M * polynomial_hom_rename_and_bind p g := by
  classical
  ext α
  simp only [co, coeff_mul, map_sum, coeff_map, ← Algebra.smul_def, map_smul, smul_eq_mul]
theorem coeff_map_sum {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ L) : polynomial_hom_rename_and_bind p (∑ i ∈ s, g i) = ∑ i ∈ s, polynomial_hom_rename_and_bind p (g i) := by
  ext α
  simp only [co, coeff_sum, map_sum]
variable {I : Ideal (MvPolynomial σ K)} {g : MvPolynomial σ L}
theorem mem_2 (h : g ∈ I.map (map (algebraMap K L))) : polynomial_hom_rename_and_bind p g ∈ I := by
  obtain ⟨n, c, x, rfl⟩ := Submodule.mem_span_set'.1 h
  rw [coeff_map_sum]
  refine I.sum_mem fun i _ => ?_
  obtain ⟨f, m, e⟩ := (x i).2
  rw [smul_eq_mul, mul_comm, ← e, sigma_fst_U]
  exact I.mul_mem_right _ m
theorem lift_2 (h : ∀ p : L →ₗ[K] K, polynomial_hom_rename_and_bind p g ∈ I) : g ∈ I.map (map (algebraMap K L)) := by
  classical
  let b := Module.Basis.ofVectorSpace K L
  have e : g = ∑ i ∈ g.support.biUnion fun α => (b.repr (g.coeff α)).support, C (b i) * map (algebraMap K L) (polynomial_hom_rename_and_bind (b.coord i) g) := by
    ext α
    simp only [coeff_sum, coeff_C_mul, coeff_map, co, mul_comm (b _), ← Algebra.smul_def, Module.Basis.coord_apply]
    refine (b.linearCombination_repr _).symm.trans ((Finsupp.linearCombination_apply K _).trans
      (Finsupp.sum_of_support_subset (b.repr (g.coeff α)) ?_ (fun i a => a • b i) fun _ _ => zero_smul _ _))
    refine fun i m => Finset.mem_biUnion.2 ⟨α, mem_support_iff.2 fun z => ?_, m⟩
    simp [z] at m
  rw [e]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h _))
theorem alg_indep_elim {f : MvPolynomial σ K} (h : map (algebraMap K L) f ∈ I.map (map (algebraMap K L))) : f ∈ I := by
  obtain ⟨p, e⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero' L)
  refine Set.mem_of_eq_of_mem (MvPolynomial.ext _ _ fun α => ?_) (mem_2 p h)
  rw [co, coeff_map, Algebra.algebraMap_eq_smul_one, map_smul, e, smul_eq_mul, mul_one]
theorem power_sum_product_bound (l : σ) (e : ℕ) : map (algebraMap K L) (X l ^ e) = X l ^ e := by rw [map_pow, map_X]
end ideal_saturation_main_theorems.coeff_map_ideal_image
