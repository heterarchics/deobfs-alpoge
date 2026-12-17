import Proofs.graded_support_derivations

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section map_add_hom_coeffs
variable {σ K L : Type} [CommRing K] [CommRing L] [Algebra K L]

private def map_add_hom_coeffs (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ a ∈ F.support, monomial a (ℓ (F.coeff a))

private theorem map_coeff_coeff (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) (b : σ →₀ ℕ) :
    (map_add_hom_coeffs ℓ F).coeff b = ℓ (F.coeff b) := by
  classical
  simp only [map_add_hom_coeffs, coeff_sum, coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

private theorem map_coeff_add (ℓ : L →ₗ[K] K) (F G : MvPolynomial σ L) :
    map_add_hom_coeffs ℓ (F + G) = map_add_hom_coeffs ℓ F + map_add_hom_coeffs ℓ G := by
  ext b
  simp [map_coeff_coeff]

private theorem map_coeff_monomial (ℓ : L →ₗ[K] K) (a : σ →₀ ℕ) (c : L) :
    map_add_hom_coeffs ℓ (monomial a c) = monomial a (ℓ c) := by
  classical
  ext b
  rw [map_coeff_coeff, coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero ℓ

private theorem linear_map_mul_commute (ℓ : L →ₗ[K] K) (F : MvPolynomial σ K) (G : MvPolynomial σ L) :
    map_add_hom_coeffs ℓ (map (algebraMap K L) F * G) = F * map_add_hom_coeffs ℓ G := by
  classical
  ext b
  rw [map_coeff_coeff, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, map_coeff_coeff, ← Algebra.smul_def, map_smul, smul_eq_mul]

end map_add_hom_coeffs

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K L : Type} [Field K] [Field L] [Algebra K L]

omit [Fact p.Prime] in
private theorem derivation_constant_zero (R : Type) [Field R] (c : R) : conjugate_tau p dep R (C c) = C c := by
  rw [conjugate_tau, aeval_C, algebraMap_eq]

omit [Fact p.Prime] in
private theorem derivation_coeff_zero_map_compat (l : ι) :
    map (algebraMap K L) ((teichm_ller_lift p dep K l).coeff 0) = (teichm_ller_lift p dep L l).coeff 0 := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

omit [Fact p.Prime] in
private theorem derivation_map_commute_weighted_degree_support (g : MvPolynomial ι K) :
    map (algebraMap K L) (conjugate_tau p dep K g) = conjugate_tau p dep L (map (algebraMap K L) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [conjugate_tau, algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X g l ih =>
    rw [map_mul, map_mul, ih, map_mul, map_X, map_mul]
    simp only [conjugate_tau, aeval_X, map_pow, derivation_coeff_zero_map_compat]

omit [Fact p.Prime] in
private theorem linear_map_derivation_commute (ℓ : L →ₗ[K] K) (h : MvPolynomial ι L) :
    map_add_hom_coeffs ℓ (conjugate_tau p dep L h) = conjugate_tau p dep K (map_add_hom_coeffs ℓ h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial a c =>
    have e : ∀ (R : Type) [CommRing R] (c : R), (monomial a c : MvPolynomial ι R) = C c * monomial a 1 :=
      fun R _ c => by rw [C_mul_monomial, mul_one]
    rw [map_coeff_monomial, e L c, e K (ℓ c), map_mul, map_mul, derivation_constant_zero, derivation_constant_zero]
    have h1 : (monomial a 1 : MvPolynomial ι L) = map (algebraMap K L) (monomial a 1) := by
      rw [map_monomial, (algebraMap K L).map_one]
    rw [h1, ← derivation_map_commute_weighted_degree_support, mul_comm, linear_map_mul_commute, ← monomial_zero', map_coeff_monomial, monomial_zero', mul_comm]
  | add f g hf hg => rw [map_add, map_coeff_add, hf, hg, map_coeff_add, map_add]

private theorem linear_map_preserves_level_set (ℓ : L →ₗ[K] K) {c : ℝ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} {x : main_hypotheses_bundle_automorphic_transfer_framework_2 L dep}
    (hx : x ∈ ideal_from_bounded_degree_elements p c (map (algebraMap K L) Q)) : map_add_hom_coeffs ℓ x ∈ ideal_from_bounded_degree_elements p c Q := by
  suffices h : ∀ G : main_hypotheses_bundle_automorphic_transfer_framework_2 L dep, map_add_hom_coeffs ℓ (G * x) ∈ ideal_from_bounded_degree_elements p c Q by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, hI, rfl⟩ := hy
    intro G
    rw [derivation_commutes_with_map, mul_comm, linear_map_mul_commute]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨I, hI, rfl⟩)
  | zero =>
    intro G
    rw [mul_zero, show map_add_hom_coeffs ℓ (0 : main_hypotheses_bundle_automorphic_transfer_framework_2 L dep) = 0 by ext b; simp [map_coeff_coeff]]
    exact zero_mem _
  | add y z _ _ hy hz => intro G; rw [mul_add, map_coeff_add]; exact add_mem (hy G) (hz G)
  | smul a y _ ih => intro G; rw [smul_eq_mul, ← mul_assoc]; exact ih _

theorem alg_closed_implies_el_main : alg_closed_implies_el_weighted_degree_support := by
  intro hc p _ K _ _ r m N Q γ hN hb hQ hγ h_log_deriv_mem
  let L := AlgebraicClosure K
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hQ' : map (algebraMap K L) Q ≠ 0 := by
    rw [Ne, ← map_zero (map (algebraMap K L) : MvPolynomial _ K →+* _)]
    exact (map_injective _ (algebraMap K L).injective).ne hQ
  have hγ' : map (algebraMap K L) Q ∈ weight_eq_submodule p _ L 1 γ := by
    rw [weight_eq_submodule, mem_restrictSupport_iff, support_map_of_injective _ (algebraMap K L).injective]
    exact (mem_restrictSupport_iff K).1 hγ
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hc p L r m N _ γ hN hb hQ' hγ' h_log_deriv_mem
  obtain ⟨a, ha⟩ := ne_zero_iff.1 h0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K L, ℓ (h.coeff a) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha ((Module.forall_dual_apply_eq_zero_iff K _).1 hn)
  refine ⟨map_add_hom_coeffs ℓ h, δ, fun e => hℓ ?_, fun d hd => hh fun e => hd ?_, hδ, ?_⟩
  · rw [← map_coeff_coeff, e]
    rfl
  · rw [map_coeff_coeff, e, map_zero]
  · rw [← linear_map_derivation_commute]
    exact linear_map_preserves_level_set ℓ hmem

end bounded_height_framework.weighted_degree_support
