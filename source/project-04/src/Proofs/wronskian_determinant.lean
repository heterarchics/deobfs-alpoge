import Proofs.spanning_set_filtration
import Proofs.frobenius_transfer_monomial
import Proofs.operator_chart_transform
import Proofs.derivation_det_transfer

set_option autoImplicit false
namespace derivation_approximation_framework.derivation_determinant_coefficient_transfer
open Submodule Set
open scoped Pointwise

theorem derivation_determinant_formula_derivation_determinant_coefficient_transfer {k R τ κ : Type} [Field k] [Field R] [Algebra k R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → R) (D : τ ⊕ κ → Derivation k R R)
    (h : ∀ a b, D a (t b) = if a = .inl b then 1 else 0) (f : Option κ → R) (n0 : f none ≠ 0) :
    derivative_matrix_determinant (D <| .inr ·) f = f none ^ (Fintype.card κ + 1) * transcendence_bounded_freeness.dual_pair_separation.witness_determinant D (Sum.elim t fun b => f (some b) / f none) :=
  (derivation_matrix_det_factorization (fun a => D (.inr a)) f n0).trans (congrArg (_ * ·) (block_identity_det_reduction_derivation_determinant_coefficient_transfer (Matrix.of fun a b => D a (Sum.elim t (fun b => f (some b) / f none) b)) h).symm)

theorem def_reindex_slice : derivation_approximation_framework.derivation_spanning_property := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C hp f₀ fr hC M x θ e N a m l j J d half_dim_intersection ha hm hq left_kernel_of_one_minus_eps hN _ hl H
  obtain ⟨C₀, h₀⟩ := transcendence_bounded_freeness.dual_pair_separation.existence_of_constant_main p k Ω _ _ _ hp f₀
  have bound_jacobian_scaling := transcendence_bounded_freeness.dual_pair_separation.bound_jacobian_scaling p k R _ _ _ hp fr C
  obtain ⟨q, eq⟩ : ∃ q, q = m * j := ⟨_, rfl⟩
  rw [← eq] at hq
  subst hq
  have E : multiplicative_submultiplicative Ω (D <| .inr ·) x θ a 1 = span Ω {θ ^ a} * bounded_growth_witness Ω (D <| .inr ·) x * span_of_images Ω x := by
    rw [multiplicative_submultiplicative, pow_one, show a - 1 * (Fintype.card κ + 1) = 1 by omega, pow_one]
  have E' : span Ω {θ ^ a} * bounded_growth_witness Ω (D <| .inr ·) x * span_of_images Ω x = span Ω ({θ ^ a} * range (fun I : Option κ → Fin M => derivative_matrix_determinant (D <| .inr ·) (x ∘ I)) * range x) := by
    rw [← span_mul_span, ← span_mul_span]; rfl
  intro h hh
  rw [E, E'] at hh
  rw [E]
  refine lead hC.lin (fun h m => ?_) h hh
  obtain ⟨_, m', _, ⟨i, rfl⟩, rfl⟩ := Set.mem_mul.1 m
  obtain ⟨_, m'', _, ⟨I, rfl⟩, rfl⟩ := Set.mem_mul.1 m'
  rw [mem_singleton_iff.1 m'']
  by_cases kronecker_delta_index : derivative_matrix_determinant (D <| .inr ·) (x ∘ I) = 0
  · exact ⟨0, zero_mem _, fun c => by rw [smul_zero, map_zero]; exact (mul_eq_zero_of_right _ (mul_eq_zero_of_left (mul_eq_zero_of_right _ kronecker_delta_index) _)).symm⟩
  obtain ⟨l', lt, d', md', P, P0, hP, nonvanishing_product_lambda_action_and_filtration⟩ := H I kronecker_delta_index
  have n0 : (x ∘ I) none ≠ 0 := derivation_matrix_det_nonzero_implies_f_none_nonzero (fun a => D (.inr a)) (x ∘ I) kronecker_delta_index
  have embed_torsion := derivation_determinant_formula_derivation_determinant_coefficient_transfer (algebraMap Ω R ∘ t) D (fun a b => fr.dual a (.inl b)) (x ∘ I) n0
  obtain ⟨C', hC', inverse_twelve_k_sq⟩ := bound_jacobian_scaling _ hC (right_ne_zero_of_mul fun z => kronecker_delta_index (embed_torsion.trans z))
  have witt_index_inl : ∀ i, x i ∈ span_of_images Ω x := fun i => subset_span ⟨i, rfl⟩
  have norm_ratio_bound_special := half_dim_intersection.cert
  rw [add_assoc] at norm_ratio_bound_special
  exact combined_construction hC'.lin (transcendence_bounded_freeness.dual_pair_separation.matrix_patch h₀ hC') hC.lin (top (transcendence_bounded_freeness.dual_pair_separation.matrix_patch h₀ hC)) inverse_twelve_k_sq norm_ratio_bound_special ha hm eq left_kernel_of_one_minus_eps hN hl (fun b => (mul_div_cancel₀ _ n0).symm) (fun b => witt_index_inl _) (witt_index_inl i)
    (subset_span ⟨I, rfl⟩) embed_torsion lt md' P0 hP nonvanishing_product_lambda_action_and_filtration
end derivation_approximation_framework.derivation_determinant_coefficient_transfer
