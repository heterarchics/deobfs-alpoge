import Proofs.bounded_height_growth_framework

section

noncomputable section
namespace bounded_height_framework.height_bound_monomial_system
open MvPolynomial NumberField
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex ex_bounds_prime_factorization_radical_bounds_2)

section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

def is_monomial_bounded_degree_height_bound_monomial_system_2 (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
def bounded_by_m (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

theorem one_is_monomial_degree_zero : is_monomial_bounded_degree_height_bound_monomial_system_2 (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
theorem is_monomial_bounded_degree_height_bound_monomial_system_2.mono (hf : is_monomial_bounded_degree_height_bound_monomial_system_2 f n) (h : n ≤ n') : is_monomial_bounded_degree_height_bound_monomial_system_2 f n' := ⟨hf.1, hf.2.trans h⟩
theorem is_monomial_bounded_degree_height_bound_monomial_system_2.mul (hf : is_monomial_bounded_degree_height_bound_monomial_system_2 f n) (hg : is_monomial_bounded_degree_height_bound_monomial_system_2 g n') : is_monomial_bounded_degree_height_bound_monomial_system_2 (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
theorem is_monomial_bounded_degree_height_bound_monomial_system_2.pow (hf : is_monomial_bounded_degree_height_bound_monomial_system_2 f n) (e : ℕ) : is_monomial_bounded_degree_height_bound_monomial_system_2 (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact one_is_monomial_degree_zero
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
theorem is_monomial_bounded_degree_height_bound_monomial_system_2.build_step_result (hf : is_monomial_bounded_degree_height_bound_monomial_system_2 f n) (h : n ≤ n') : bounded_by_m f n' 1 := by
  classical
  refine ⟨hf.2.trans h, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := hf.1
  rw [coeff_monomial]
  split_ifs <;> simp
theorem bounded_by_m.sub_2 (hf : bounded_by_m f n c) (hg : bounded_by_m g n c') : bounded_by_m (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
theorem bounded_by_m.mono (hf : bounded_by_m f n c) (h : c ≤ c') : bounded_by_m f n c' := ⟨hf.1, fun a => (hf.2 a).trans h⟩
end Poly

section Field
variable {F : Type} [Field F] [NumberField F]

theorem nonneg_height_bound_monomial_system_2 (x : 𝓞 F) : 0 ≤ log_house x := Real.log_nonneg (le_max_left _ _)
theorem valuation_nonneg_witt_vector_weight_filtration (x : ℤ) : 0 ≤ negation_vector x := Real.log_nonneg (le_max_left _ _)

theorem norm_le_house_pow_finrank_witt_vector_height_bounds_3 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤
    house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem valuation_norm_bound_height_bound_monomial_system (x : 𝓞 F) : negation_vector (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * log_house x := by
  unfold negation_vector log_house
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity)
      (max_le (one_le_pow₀ (le_max_left _ _)) ((norm_le_house_pow_finrank_witt_vector_height_bounds_3 x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

end Field

end bounded_height_framework.height_bound_monomial_system
