import Proofs.pth_power_sum_form

section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace multivariate_polynomial_homogeneous.valuation_trace_derivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

section tangent_data

variable (p : ℕ) [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem unique_pth_power_representation_coefficient {L : Type} [Field L] [CharP L p] {y h : L}
    {c : Fin p → L} (hu : ∃! c : Fin p → L, h = ∑ i : Fin p, c i ^ p * y ^ (i : ℕ))
    (hc : h = ∑ i : Fin p, c i ^ p * y ^ (i : ℕ)) : artin_schreier_unique_roots p y h = c := by
  unfold artin_schreier_unique_roots
  split_ifs
  exact hu.unique hu.exists.choose_spec hc

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem trace_pth_power_frobenius {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] [CharP K p] (a : L) :
    Algebra.trace K L (a ^ p) = Algebra.trace K L a ^ p := by
  by_cases hfin : FiniteDimensional K L
  · have : CharP (AlgebraicClosure K) p :=
      charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [trace_eq_sum_embeddings (E := AlgebraicClosure K), (algebraMap K _).map_pow,
      trace_eq_sum_embeddings (E := AlgebraicClosure K), sum_pow_char]
    simp_rw [map_pow]
  · have hb : ¬∃ s : Finset L, Nonempty (Module.Basis s K L) :=
      fun ⟨_, ⟨b⟩⟩ => hfin (Module.Basis.finiteDimensional_of_finite b)
    simp only [Algebra.trace_eq_zero_of_not_exists_basis K hb, LinearMap.zero_apply,
      zero_pow (Fact.out : p.Prime).ne_zero]

theorem trace_commutes_with_conjugate {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) [transcendental_extension_class_valuation_derivation_degree k k⟮x⟯] (w : k⟮x⟯)
    (hwK : transcendental_separable_char_p_frobenius_coefficients k w) (h_aeval_eq_map : transcendental_separable_char_p_frobenius_coefficients k (w : F)) (h : F) :
    Algebra.trace k⟮x⟯ F (artin_schreier_root_char_p_frobenius_coefficients p (w : F) h) = artin_schreier_root_char_p_frobenius_coefficients p w (Algebra.trace k⟮x⟯ F h) := by
  have := hx.2
  have : CharP k⟮x⟯ p := (algebraMap k⟮x⟯ F).charP (algebraMap k⟮x⟯ F).injective p
  obtain ⟨c, hc, -⟩ := unique_pth_power_sum_representation p h_aeval_eq_map h
  have hcx : artin_schreier_unique_roots p (w : F) h = c :=
    unique_pth_power_representation_coefficient p (unique_pth_power_sum_representation p h_aeval_eq_map h) hc
  have pred_trace : Algebra.trace k⟮x⟯ F h = ∑ i : Fin p,
      Algebra.trace k⟮x⟯ F (c i) ^ p * w ^ (i : ℕ) := by
    conv_lhs => rw [hc]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxi : (w : F) ^ (i : ℕ) = algebraMap k⟮x⟯ F (w ^ (i : ℕ)) := by
      rw [map_pow]
      rfl
    rw [hxi, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, trace_pth_power_frobenius, mul_comm]
  have hu := unique_pth_power_sum_representation p hwK (Algebra.trace k⟮x⟯ F h)
  unfold artin_schreier_root_char_p_frobenius_coefficients
  rw [unique_pth_power_representation_coefficient p hu pred_trace, hcx]

end tangent_data

end multivariate_polynomial_homogeneous.valuation_trace_derivations
