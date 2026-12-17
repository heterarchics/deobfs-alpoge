import Proofs.diophantine_axiom_framework
import Proofs.matrix_independence_factorization
set_option autoImplicit false

noncomputable section
open MvPolynomial IsLocalRing

namespace ideal_saturation_main_theorems
open basis_existence_decomposition

theorem valuation_axiom_system_implies_witness_basis : valuation_axiom_system → valuation_witness_basis_over_subring := by
  intro vb N n a b e A F _ _ O f I γ x can ⟨l, ul⟩ sup_valuation_of_finite_family
  have on : ∀ {K : Type} [Field K] (j : O →+* K), is_pull_family I (j.comp f) fun i => j (x i) := fun j =>
    ⟨fun w => (ul.map j).ne_zero (congrFun w l), fun q m => by rw [← hom_eval₂, sup_valuation_of_finite_family q m, map_zero]⟩
  have sum_is_type_fn : ∀ {K : Type} [Field K] (j : O →+* K) (q : exponential_map_posdef N A) (v : Fin N → O),
      ∑ i, eval₂ (j.comp f) (fun i => j (x i)) (pderiv i q) * j (v i) = j (∑ i, eval₂ f x (pderiv i q) * v i) := fun j q v => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hom_eval₂]
  obtain ⟨u, _, lie_subalgebra_from_embedding, coeff_map_sum, -⟩ := can.2 F _ _ (on O.subtype).1 (on O.subtype).2
  obtain ⟨w, S, hS, complement_wrt_subalgebra_sup⟩ := exists_submatrix_one_basis O lie_subalgebra_from_embedding
  have iterated_power_tower_bounded_height_finiteness : ∀ i, ∀ q ∈ I, ∑ s, eval₂ f x (pderiv s q) * w i s = 0 := fun i q m =>
    O.subtype_injective ((sum_is_type_fn O.subtype q (w i)).symm.trans ((coeff_map_sum.subset (complement_wrt_subalgebra_sup i) q m).trans (map_zero O.subtype).symm))
  have fr : ∀ {K : Type} [Field K] (j : O →+* K), matrix_submodule_retraction I (j.comp f) (fun i => j (x i)) fun i s => j (w i s) := fun j => by
    obtain ⟨u', _, -, h_witness_117, -⟩ := can.2 _ _ _ (on j).1 (on j).2
    refine ⟨(ring_hom_preserves_identity_and_independence j hS).2, ?_⟩
    rw [bound_span (ring_hom_preserves_identity_and_independence j hS).2 fun i => h_witness_117.superset fun q m => (sum_is_type_fn j q (w i)).trans (by rw [iterated_power_tower_bounded_height_finiteness i q m, map_zero]), h_witness_117]
  have family_restrict_to_inl : ∀ {K : Type} [Field K] (j : O →+* K), ∃ c, c ≠ 0 ∧ j (eval₂ f x (γ l fun _ => S)) = c * j (x l) ^ e ∧ ∀ l' S',
      j (eval₂ f x (γ l' S')) = c * j (x l' ^ e * ∏ t, (Matrix.of fun i s => w i (S' t s)).det) := fun {K} _ j => by
    obtain ⟨c, c0, h⟩ := ((vb N n a e A K γ (j.comp f) _ _).2.2 b I can).2 (on j) (fr j)
    refine ⟨c, c0, ?_, fun l' S' => ?_⟩
    · rw [hom_eval₂, h l fun _ => S, (ring_hom_preserves_identity_and_independence j hS).1, Matrix.det_one, Finset.prod_const_one, mul_one]
    · rw [hom_eval₂, h l' S', map_mul, map_pow, map_prod, mul_assoc]
      exact congrArg (fun z => c * (j (x l') ^ e * z)) (Finset.prod_congr rfl fun t _ => (j.map_det _).symm)
  obtain ⟨c, -, h1, h2⟩ := family_restrict_to_inl O.subtype
  obtain ⟨c', c0, h3, -⟩ := family_restrict_to_inl (residue O)
  obtain ⟨y, hy⟩ := ul.pow e
  obtain ⟨z, hz⟩ : IsUnit (eval₂ f x (γ l fun _ => S)) :=
    (residue_ne_zero_iff_isUnit _).1 (h3.trans_ne (mul_ne_zero c0 (pow_ne_zero _ (ul.map _).ne_zero)))
  have aeval_tower_composition_algebra_tower_analytic_eval : O.subtype (z * y⁻¹).val = c := mul_right_cancel₀ ((ul.pow e).map O.subtype).ne_zero (by
    rw [← map_mul, ← hy, Units.val_mul, Units.inv_mul_cancel_right, hz, h1, hy, map_pow])
  refine ⟨w, z * y⁻¹, fun l' S' => O.subtype_injective (by rw [h2, mul_assoc, map_mul O.subtype (z * y⁻¹).val, aeval_tower_composition_algebra_tower_analytic_eval]), fr O.subtype, fr (residue O), fun v m => ?_⟩
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 ((fr O.subtype).2.superset m)
  refine ⟨fun i => v (S i), funext fun s => O.subtype_injective ((congrFun hr s).symm.trans ?_)⟩
  rw [Finset.sum_apply, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← main_result_3_2 (w := fun i s => O.subtype (w i s)) (ring_hom_preserves_identity_and_independence O.subtype hS).1 r i, hr]
    exact (map_mul O.subtype _ _).symm

end ideal_saturation_main_theorems
