import Proofs.filtration_approximation_properties
import Proofs.frobenius_transfer_monomial
import Proofs.operator_chart_transform
import Proofs.derivation_det_transfer
import Proofs.transcendence_basis_module_bounds_2

set_option autoImplicit false
namespace derivation_approximation_framework.transcendence_basis_module_bounds
open Submodule Set derivation_approximation_framework.derivation_determinant_coefficient_transfer
open scoped Pointwise

theorem val {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] {q : ℕ} {C C₁ : R →+ R} (lin : ∀ a b, C (a ^ (q + 1) * b) = a * C b) {u : κ → R} {φ : Ω → R}
    (matrix_patch : ∀ (c : Ω) (α : κ → Fin (q + 1)), C (c • ∏ i, u i ^ (α i).1) = if ∀ i, (α i).1 + 1 = q + 1 then φ c else 0) (h_additive_property : ∀ a b, C₁ (a ^ (q + 1) * b) = a * C₁ b) {ω : R}
    (inverse_twelve_k_sq : ∀ g, C₁ (g * ω) = C g * ω) (kronecker_delta_index : ω ≠ 0) {P : MvPolynomial κ Ω} (l : P.totalDegree < q + 1) {β : κ →₀ ℕ} (m : β ∈ P.support) (f : R) (c : Ω) :
    C₁ (c • (P.coeff β)⁻¹ • ((f / ω) ^ (q + 1) * (MvPolynomial.aeval u P * (∏ b, u b ^ (q - β b)) * ω))) = φ c * f := by
  rw [smul_smul, ← mul_smul_comm, h_additive_property, ← smul_mul_assoc, inverse_twelve_k_sq, aeval_mul_prod_expansion, map_sum, Finset.sum_eq_single_of_mem β m fun γ m' ne => ?_]
  · rw [Finset.prod_congr rfl fun b _ => congrArg (u b ^ ·) (Nat.add_sub_cancel' (det_bound_complex l m b)), top matrix_patch, inv_mul_cancel_right₀ (MvPolynomial.mem_support_iff.1 m),
      mul_left_comm, div_mul_cancel₀ _ kronecker_delta_index]
  · obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 ne
    exact sqrt_2 lin matrix_patch _ (fun b => γ b + (q - β b)) b (power_nonvanishing (det_bound_complex l m' b) (det_bound_complex l m b) hb)

theorem implies_auxiliary_diophantine_approximation : derivation_approximation_framework.auxiliary_diophantine_approximation_property := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C hp f₀ fr hC M n b l N x s X e h θ d m c a q j J approx_of_leq_R tr d0 m0 ha hq left_kernel_of_one_minus_eps hl H
  obtain ⟨C₀, h₀⟩ := transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.existence_of_constant_main p k Ω _ _ _ hp f₀
  have non_degeneracy_transfer_matrix_transcendence := transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.non_degeneracy_transfer_matrix_transcendence p k R _ _ _ hp fr C
  obtain ⟨Q, eq⟩ : ∃ Q, Q = m * (c * a + 1) * j := ⟨_, rfl⟩
  rw [← eq] at hq
  subst hq
  obtain ⟨-, ch, rational_theta_series⟩ := approx_of_leq_R
  have E : span Ω {θ ^ a} * card_product_bound_T Ω s * card_product_bound_T Ω x ^ a ≤ span Ω ({θ ^ a} * range s * range (X ^ (l + 2)) * ((card_product_bound_T Ω x ^ N :) : Set R)) := by
    rw [← span_mul_span, ← span_mul_span, ← span_mul_span, span_eq, mul_assoc (span Ω {θ ^ a} * span Ω (range s))]
    exact mul_le_mul' le_rfl (ha ▸ rational_theta_series)
  have witt_index_inl : ∀ {z}, z ∈ range x → z ∈ card_product_bound_T Ω x := fun z => subset_span z
  have r_component : span Ω {θ} * card_product_bound_T Ω x ≤ card_product_bound_T Ω s ^ c := by
    rw [card_product_bound_T, span_mul_span, span_le]
    rintro _ ⟨_, rfl, _, ⟨i, rfl⟩, rfl⟩
    exact tr i
  intro f hf
  refine lead hC.lin (fun f m₀ => ?_) f (E hf)
  obtain ⟨_, m₁, v, mv, rfl⟩ := Set.mem_mul.1 m₀
  obtain ⟨_, m₂, _, ⟨i, rfl⟩, rfl⟩ := Set.mem_mul.1 m₁
  obtain ⟨_, m₃, _, ⟨z, rfl⟩, rfl⟩ := Set.mem_mul.1 m₂
  rw [mem_singleton_iff.1 m₃]
  obtain ⟨-, zero_constant_coeff_in_span_vars, membership_predicate_from_set_family, o, s0, equiv_fin_to_finsupp, shift_odd_indexed_linear_map⟩ := ch i
  obtain ⟨P, γ, A, B, mγ, lt, hB, hA, action_end⟩ := H i
  have embed_torsion : transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.to_matrix D (Sum.elim (algebraMap Ω R ∘ t) (h i)) = (Matrix.of fun a c => D (.inr a) (h i c)).det :=
    det_of_aeval_nonzero (Matrix.of fun a b => D a (Sum.elim (algebraMap Ω R ∘ t) (h i) b)) fun a b => fr.dual a (.inl b)
  have kronecker_delta_index := (div_ne_zero_iff.1 ((pow_ne_zero_iff m0.ne').1 (right_ne_zero_of_mul (shift_odd_indexed_linear_map.symm.trans_ne s0)))).1
  obtain ⟨C', hC', inverse_twelve_k_sq⟩ := non_degeneracy_transfer_matrix_transcendence _ hC (embed_torsion.trans_ne kronecker_delta_index)
  rw [embed_torsion] at inverse_twelve_k_sq
  have E_in_algebra : X i ^ l * ∏ j, e i j ∈ card_product_bound_T Ω x ^ l := by
    simpa [Finset.prod_mul_distrib] using pm Finset.univ (fun j => X i * e i j) (fun _ => 1) fun j => witt_index_inl (membership_predicate_from_set_family j)
  have d_n_times_sum_squared_plus_one : (∏ b, h i b ^ (Q - γ b)) * ∏ b, h i b ^ γ b = (∏ b, h i b) ^ Q := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun b _ => by rw [← pow_add, Nat.sub_add_cancel (det_bound_complex lt mγ b)]
  exact ⟨_, smul_mem _ (P.coeff γ)⁻¹ (smul_ball_containment r_component d0 m0 ha eq left_kernel_of_one_minus_eps hl hB hA (subset_span ⟨z, rfl⟩) (witt_index_inl zero_constant_coeff_in_span_vars) E_in_algebra (witt_index_inl (equiv_fin_to_finsupp z)) mv s0 shift_odd_indexed_linear_map d_n_times_sum_squared_plus_one action_end), fun c =>
    (val hC'.lin (transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.matrix_patch h₀ hC') hC.lin inverse_twelve_k_sq kronecker_delta_index lt mγ _ c).trans (congrArg (· * _) (top (transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.matrix_patch h₀ hC) c).symm)⟩
end derivation_approximation_framework.transcendence_basis_module_bounds
