import Proofs.valuation_dichotomy_height
import Proofs.poly_basis_decomposition
set_option autoImplicit false

namespace derivation_frame_existence
open bounded_height_framework_2.main_multivariable_approximation

theorem stalk_local_hom_splitting : linear_independence_from_norm_bound → number_field_p_adic_transfer := by
  intro dom k E _ _ _ _ p M m j r x ξ t Δ Z X S embed_real_vector hX ind hS
  obtain ⟨scaled_product_param, ⟨P, eisenstein_e2, -, ker⟩, -⟩ := id embed_real_vector
  choose T hT using fun i => polynomial_scalar_norm_bounds.decode_list_nat (Module.Basis.ofVectorSpace k ℂ) (S i)
  have equiv_fin_to_finsupp : (map_polynomial_to_complex P).Monic := eisenstein_e2 ▸ Z.monic
  have case_q_with_bool_or_opaque : ∀ g : MvPolynomial (Fin p) k, eval_mv_poly_at_transcendence_basis ξ t (Polynomial.C g) = MvPolynomial.aeval ξ g := fun g => Polynomial.eval₂_C _ _
  have norm_quotient_bound : MvPolynomial.aeval ξ Δ ≠ 0 := fun z => by
    have d : map_polynomial_to_complex P ∣ map_polynomial_to_complex (Polynomial.C Δ) := Polynomial.map_dvd _ ((ker _).1 ((case_q_with_bool_or_opaque Δ).trans z))
    rw [← eisenstein_e2, show map_polynomial_to_complex (Polynomial.C Δ) = Polynomial.C Z.field_sum_sq_bound from (Polynomial.map_C _).trans (congrArg _ scaled_product_param.symm)] at d
    have := Polynomial.natDegree_le_of_dvd d (Polynomial.C_ne_zero.2 Z.period_pair_discriminant_nonzero)
    rw [Polynomial.natDegree_C] at this
    exact Z.degree_pos.not_ge this
  obtain ⟨f, li⟩ := polynomial_scalar_norm_bounds.lifts_to_property (K := ℂ) equiv_fin_to_finsupp ξ t (fun U => (ker U).1) ind (fun i => (hS i).1.trans_eq (congrArg _ eisenstein_e2)) (fun a : Σ i, (T i).support => T a.1 a.2) fun i => by
    rw [hT i]
    exact sum_mem fun a m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, a, m⟩, rfl⟩)
  refine ⟨_, li, fun a b O hO => ?_⟩
  show ∃ l, O.valuation (eval_mv_poly_at_transcendence_basis ξ t (T (f a).1 (f a).2) * x b ^ m) ≤ O.valuation ((Fin.cons 1 ξ : Fin (p + 1) → E) l ^ j)
  generalize f a = u
  obtain ⟨i, a⟩ := u
  obtain ⟨B, hB⟩ := (hS i).2
  obtain ⟨l, h⟩ := dom k E (Fin (p + 1)) (T i).support p ξ t Δ Z (fun a => Module.Basis.ofVectorSpace k ℂ a) (fun a => T i a * X b ^ m)
    (fun l => Polynomial.C (Δ ^ m * (Fin.cons 1 MvPolynomial.X : Fin (p + 1) → MvPolynomial (Fin p) k) l ^ j)) (|B| * (p + 1 : ℕ) ^ j) embed_real_vector
    ((Module.Basis.ofVectorSpace k ℂ).linearIndependent.comp _ Subtype.val_injective) (fun q hq => by
      have e1 : ∑ a : (T i).support, Module.Basis.ofVectorSpace k ℂ a * ring_hom_from_pq (map_polynomial_to_complex (T i a * X b ^ m)) q = ring_hom_from_pq (S i) q * ring_hom_from_pq (map_polynomial_to_complex (X b)) q ^ m := by
        conv_rhs => rw [hT i, Finsupp.sum, ← Finset.sum_coe_sort, ring_hom_from_pq, Polynomial.eval₂_finsetSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [polynomial_scalar_norm_bounds.sum_is_type_fn]
        simp only [ring_hom_from_pq, map_polynomial_to_complex, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, MvPolynomial.eval_C, mul_assoc]
      have e2 : ∀ g : MvPolynomial (Fin p) k, ring_hom_from_pq (map_polynomial_to_complex (Polynomial.C g : Polynomial (MvPolynomial (Fin p) k))) q = MvPolynomial.aeval q.1 g := fun g => by
        rw [ring_hom_from_pq, map_polynomial_to_complex, Polynomial.map_C, Polynomial.eval₂_C, MvPolynomial.eval_map]; rfl
      have phi_preserves_sum_condition : MvPolynomial.aeval q.1 Δ = MvPolynomial.eval q.1 Z.field_sum_sq_bound := by rw [scaled_product_param, MvPolynomial.eval_map]; rfl
      beta_reduce
      rw [e1]
      refine (polynomial_scalar_norm_bounds.mollified_bound (x := fun b => ring_hom_from_pq (map_polynomial_to_complex (X b)) q) hq.2 (hB q hq) b).trans_eq (congrArg _ (Finset.sum_congr rfl fun l _ => ?_))
      beta_reduce
      rw [e2, map_mul, map_pow, map_pow, phi_preserves_sum_condition, polynomial_scalar_norm_bounds.aeval_cons_one_X]) a O hO
  refine ⟨l, le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 ((map_ne_zero O.valuation).2 norm_quotient_bound)) m)⟩
  have e : eval_mv_poly_at_transcendence_basis ξ t (T i a * X b ^ m) = MvPolynomial.aeval ξ Δ ^ m * (eval_mv_poly_at_transcendence_basis ξ t (T i a) * x b ^ m) := by
    rw [mul_left_comm, ← mul_pow, ← hX b]
    exact (Polynomial.eval₂_mul _ _).trans (congrArg _ (Polynomial.eval₂_pow _ _ _))
  have h2 : O.valuation (eval_mv_poly_at_transcendence_basis ξ t (T i a * X b ^ m)) ≤ O.valuation (eval_mv_poly_at_transcendence_basis ξ t (Polynomial.C (Δ ^ m * (Fin.cons 1 MvPolynomial.X : Fin (p + 1) → MvPolynomial (Fin p) k) l ^ j))) := h
  rw [e, case_q_with_bool_or_opaque, map_mul (MvPolynomial.aeval (R := k) ξ), map_pow (MvPolynomial.aeval (R := k) ξ), map_pow (MvPolynomial.aeval (R := k) ξ), polynomial_scalar_norm_bounds.aeval_cons_one_X, map_mul O.valuation (_ ^ m), map_mul O.valuation (_ ^ m), map_pow O.valuation _ m] at h2
  exact h2

end derivation_frame_existence
