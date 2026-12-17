import Proofs.irreducibility_framework
import Proofs.derivation_jacobian_tools

open MvPolynomial Matrix

namespace ideal_saturation_main_theorems

open derivation_jacobian_determinant_tools in
theorem implies_ideal_saturation_main_theorems_3 : auxiliary_data_spectral_sl2_analytic → derivation_duality_property := by
  intro o N n a b e d k A L J _ _ _ _ _ φ G γ l S x D hG can on x1 hD du
  obtain ⟨w, c, -, sp, c0, val⟩ := can.2 L φ x on.1 on.2
  obtain ⟨p, hp⟩ := trans (w := w) (w' := Fin.cons x fun i m => D i (x m))
    (Fin.cases (sp.symm.subset (homogeneous_gen_jacobian_membership o.gen hG on)) fun i => sp.symm.subset (derivation_kernel_membership on (D i) (hD i)))
  have e1 := (hp _).symm.trans (wronskian_det_scaling D (x1.trans_ne one_ne_zero) S)
  rw [show (of fun i j => D i (x (S j) / x l)) = 1 from Matrix.ext fun i j => by rw [of_apply, x1, div_one, du, one_apply],
    x1, one_pow, det_one, mul_one] at e1
  have d0 := right_ne_zero_of_mul_eq_one e1
  have v1 : eval₂ φ x (norm_tuple γ l S) = c * (of fun i j => w i ((Fin.cons l S : Fin (n + 1) → _) j)).det ^ a :=
    (val l _).trans (by rw [x1, one_pow, mul_one, Finset.prod_const, Finset.card_fin])
  refine ⟨v1.trans_ne (mul_ne_zero c0 (pow_ne_zero _ d0)), fun D' h z => congrFun (power_product_in d0 (sp.symm.subset (derivation_kernel_membership on D' h))
    (Fin.cases ((congrArg D' x1).trans D'.map_one_eq_zero) z)), fun l' S' h => ?_⟩
  have e2 := (hp _).symm.trans (wronskian_det_scaling D h S')
  have v2 := ((o.valuation_axiom_6 N n a e A L γ φ x w).2.2 b _ can).1 c (x l')⁻¹ val l' fun _ => Fin.cons l' S'
  have phi_preserves_sum_condition := det_smul (of fun i j => w i ((Fin.cons l' S' : Fin (n + 1) → _) j)) (x l')⁻¹
  rw [Fintype.card_fin] at phi_preserves_sum_condition
  rw [Finset.prod_const, Finset.card_fin, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h, one_pow, mul_one] at v2
  replace v2 : eval₂ φ ((x l')⁻¹ • x) (norm_tuple γ l' S') = _ := v2.trans (congrArg (fun z => (x l')⁻¹ ^ b * c * z ^ a) phi_preserves_sum_condition)
  rw [v2, v1, mul_assoc c, ← mul_pow]
  generalize (of fun i j => w i ((Fin.cons l' S' : Fin (n + 1) → _) j)).det = u at e2 ⊢
  generalize (of fun i j => w i ((Fin.cons l S : Fin (n + 1) → _) j)).det = u' at e1 ⊢
  generalize (of fun i j => D i (x (S' j) / x l')).det = v at e2 ⊢
  have bounded_rational_projection_from_linear_map : (x l')⁻¹ ^ (n + 1) * u = u' * v := by
    rw [inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h)]
    linear_combination u' * e2 - u * e1
  have bounded_height_and_index_main_implication : (x l')⁻¹ ^ b * x l' ^ b = 1 := by rw [← mul_pow, inv_mul_cancel₀ h, one_pow]
  rw [bounded_rational_projection_from_linear_map]
  linear_combination c * (u' * v) ^ a * bounded_height_and_index_main_implication

end ideal_saturation_main_theorems
