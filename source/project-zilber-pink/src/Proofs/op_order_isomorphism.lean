import Proofs.op_scaling_relation
import Proofs.matrix_operator_bounds

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module

variable {A : matroid_structure_entropy_decomposition_determinant_3} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : structure_tate_data A F}
namespace graded_module_with_power_structure

private theorem identity_matrix_image_is_self (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] (X : (B.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    B.op ℓ (1 : Matrix ι ι (𝓞 F)) X = X := by
  have h := B.op_matrix_map_eq ℓ (1 : Matrix ι ι ℤ) X
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self] at h
  simpa [matrix_map_int_to_ring] using h

private theorem op_inverse_composition (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (h_norm_sq_nonneg : t' * t = 1) (X : (B.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : B.op ℓ t' (B.op ℓ t X) = X := by
  rw [← B.op_mul, h_norm_sq_nonneg, identity_matrix_image_is_self]

private theorem op_monotone_x (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    {X Y : (B.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : X ≤ Y) : B.op ℓ t X ≤ B.op ℓ t Y := by
  have := B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private def op_order_equiv (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (h_norm_sq_nonneg : t' * t = 1) : (B.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι ≃o (B.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι where
  toFun := B.op ℓ t
  invFun := B.op ℓ t'
  left_inv := op_inverse_composition ℓ h_norm_sq_nonneg
  right_inv := op_inverse_composition ℓ (mul_eq_one_comm.1 h_norm_sq_nonneg)
  map_rel_iff' := by
    intro X Y
    refine ⟨fun h => ?_, op_monotone_x ℓ t⟩
    simpa only [Equiv.coe_fn_mk, op_inverse_composition ℓ h_norm_sq_nonneg] using op_monotone_x ℓ t' h

private theorem op_commutes_with (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (h_norm_sq_nonneg : t' * t = 1) (S : B.M.Sub ι) : B.conjugate_tau ℓ (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t)) = B.op ℓ t (B.conjugate_tau ℓ S) := by
  refine le_antisymm ?_ (B.tate_data ℓ t S)
  have hS : (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t)).map (quotient_alg_hom_cyclotomic_quotient_ring_construction t') = S := by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, quotient_alg_hom_cyclotomic_quotient_ring_construction, quotient_alg_hom_cyclotomic_quotient_ring_construction, ← Matrix.map_mul, h_norm_sq_nonneg, Matrix.map_one _ (map_zero _) (map_one _),
      matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
  calc B.conjugate_tau ℓ (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t))
      = B.op ℓ t (B.op ℓ t' (B.conjugate_tau ℓ (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t)))) :=
        (op_inverse_composition ℓ (mul_eq_one_comm.1 h_norm_sq_nonneg) _).symm
    _ ≤ B.op ℓ t (B.conjugate_tau ℓ ((S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t)).map (quotient_alg_hom_cyclotomic_quotient_ring_construction t'))) := op_monotone_x ℓ t (B.tate_data ℓ t' _)
    _ = B.op ℓ t (B.conjugate_tau ℓ S) := by rw [hS]

private theorem op_preserves_relation_op_order_isomorphism_properties_2 (h : graded_module_with_power_structure (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)} (h_norm_sq_nonneg : t' * t = 1) (X Y : (B.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) = (B.pl ℓ).T.rel X Y := by
  refine le_antisymm (h.op_preserves_relation_leq ℓ t X Y) ?_
  have := h.op_preserves_relation_leq ℓ t' (B.op ℓ t X) (B.op ℓ t Y)
  rwa [op_inverse_composition ℓ h_norm_sq_nonneg, op_inverse_composition ℓ h_norm_sq_nonneg] at this

private theorem op_fixes_pow (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (h_norm_sq_nonneg : t' * t = 1) (n : B.X ℓ) (hn : B.scalar_operator_bounded ℓ n) : B.op ℓ t (n.pt.1.pow ι) = n.pt.1.pow ι := by
  refine le_antisymm (B.op_pow_bound_local_relation_admissible_filter_2 ℓ t n hn) ?_
  calc n.pt.1.pow ι = B.op ℓ t (B.op ℓ t' (n.pt.1.pow ι)) := (op_inverse_composition ℓ (mul_eq_one_comm.1 h_norm_sq_nonneg) _).symm
    _ ≤ B.op ℓ t (n.pt.1.pow ι) := op_monotone_x ℓ t (B.op_pow_bound_local_relation_admissible_filter_2 ℓ t' n hn)

theorem op_preserves (h : graded_module_with_power_structure (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ) (h_norm_sq_nonneg : t' * t = 1) (hn : B.scalar_operator_bounded ℓ n) :
    B.prime_eval_at_point ℓ (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t) : B.M.Sub ι) n = B.prime_eval_at_point ℓ S n := by
  have hX := (B.approx_dual_basis ℓ S).1.1
  unfold structure_tate_data.prime_eval_at_point ring_like_structure_on_relation.limit_under_at_top_def
  rw [op_commutes_with ℓ h_norm_sq_nonneg]
  congr 1
  funext φ
  unfold ring_like_structure_on_relation.property_R_monotone_with_params
  rw [← h.op_commutes_with_scaling ℓ t (-φ) hX]
  conv_lhs => rw [← op_fixes_pow ℓ h_norm_sq_nonneg n hn]
  have hinf := (op_order_equiv ℓ h_norm_sq_nonneg).map_inf (n.pt.1.pow ι) ((B.pl ℓ).T.nat_poly_bound_growth_bound_predicates (-φ) (B.conjugate_tau ℓ S))
  change B.op ℓ t _ = B.op ℓ t _ ⊓ B.op ℓ t _ at hinf
  rw [← hinf, op_preserves_relation_op_order_isomorphism_properties_2 h ℓ h_norm_sq_nonneg, op_preserves_relation_op_order_isomorphism_properties_2 h ℓ h_norm_sq_nonneg]

end graded_module_with_power_structure

end bounded_height_framework.algebraic_number_theory_minkowski
