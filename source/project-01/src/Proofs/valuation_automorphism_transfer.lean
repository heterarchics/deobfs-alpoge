import Proofs.good_valuation_transfer
import Proofs.valuation_approx_galois
import Proofs.alg_iso_from_kernel_agreement
import Proofs.frame_existence_from_aux
import Proofs.spectral_irreducibility_chain_2
set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.B
open MvPolynomial derivation_frame_existence polynomial_nor_bound
theorem polynomial_nor_bound.gauss_norm {N : ℕ} {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra L F] {O : ValuationSubring Ω} {π : O.comap (algebraMap L Ω)}
    [IsDiscreteValuationRing (O.comap (algebraMap L Ω))] (ir : Irreducible π) {J : Ideal (exponential_map_posdef N (O.comap (algebraMap L Ω)))} {y : Fin N → F} {V : ValuationSubring F} (g : kahler_metric_condition π J y V)
    {l : Fin N} (one : y l = 1) {σ : Ω → Ω} (i : galois_ramification_condition O σ) {A : F ≃+* F} (hy : ∀ i, A (y i) = y i)
    (h : ∀ c, ∃ c', σ (algebraMap L Ω c) = algebraMap L Ω c' ∧ A (algebraMap L F c) = algebraMap L F c') : (∀ c ∈ O.comap (algebraMap L Ω), algebraMap L F c ∈ V) ∧ galois_ramification_condition V A := by
  have m : ∀ c ∈ O.comap (algebraMap L Ω), algebraMap L F c ∈ V := fun c hc => by simpa using (g.2.2.1 (C ⟨c, hc⟩) 0 l (isHomogeneous_C _ _)).1
  refine ⟨m, valuation_trivial_on_small_subgroup hy (fun c hc => ?_) (fun f r hf => by simpa only [one, one_pow, div_one] using g.2.2.1 f r l hf) g.2.2.2⟩
  obtain ⟨c', a, b⟩ := h c
  rw [b, ← map_sub]
  exact valuation_agreement_on_integral_closure ir g.2.1.2.1 m (by rw [map_sub, ← a]; exact i _ hc)
theorem implication_chain_to_ambient_hypotheses_valuation_transfer : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → good_point_uniqueness_and_base_change → existence_good_point_prime_generates → gauss_norm_2 → uniqueness_of_good_valuation → automorphism_triviality_ambient_hypotheses_valuation_transfer → ring_hom_equality_on_ratios := by
  intro o gl_integral_lift _ ge unit_determinant_in_group tt N n d K Ω R _ _ _ _ _ _ _ _ S I I' x x' O σ α β gt_implies_trivial_gt derivation_valuation_product_estimate f f' u i h k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  rw [Nat.cast_mul, map_mul] at u
  have n1 := fun a : ℕ => (O.valuation_le_one_iff _).2 (natCast_mem O a)
  replace u := And.intro ((mem_and_inv_mem_implies_reduction_nonzero O).1 ((n1 _).antisymm (u.ge.trans (mul_le_of_le_one_right' (n1 _))))) ((mem_and_inv_mem_implies_reduction_nonzero O).1 ((n1 _).antisymm (u.ge.trans (mul_le_of_le_one_left' (n1 _)))))
  rcases (o.valuation_facts.2 K).1 (O.comap (algebraMap K Ω)) with e | ⟨v, e⟩
  · have s : ∀ c, σ c = c := fun c => (O.mem_or_inv_mem c).elim (fun a => sub_eq_zero.1 (triv e (i c a))) fun a => inv_injective ((map_inv₀ σ c).symm.trans (sub_eq_zero.1 (triv e (i _ a))))
    exact (polynomial_nor_bound.ext (β := .refl R) f.2 (fun c => (h c).1.trans (congrArg _ (s c))) (by rintro _ ⟨a, b, rfl⟩; exact (k a b).1)).trans
      (polynomial_nor_bound.ext (β := .refl R) f'.2 (fun c => (h c).2.trans (congrArg _ (s c))) (by rintro _ ⟨a, b, rfl⟩; exact (k a b).2)).symm
  have ratio_le_sum_cross : v ∉ S := fun m => (o.valuation_facts.2 K).2 S v m ((mem_and_inv_mem_implies_reduction_nonzero _).2 ⟨Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 u.2.1), natCast_mem _ _, by
    rw [← e, ValuationSubring.mem_comap, map_inv₀, map_natCast]; exact u.2.2.2⟩)
  obtain ⟨J, z, l, m, sum_is_type_fn, h_coeff, one, fx, t, hz⟩ := eigenvalue_cardinality_bound o.move o.gl_action_preserves_val o.f_is_additive (fun _ _ a => factorization_of_derivative.gl_one_section_exists a) gt_implies_trivial_gt ratio_le_sum_cross f (α := α) (fun c => (h _).1.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).1
  obtain ⟨J', z', l', m', subspace_rank_closure, -, one', fx', t', hz'⟩ := eigenvalue_cardinality_bound o.move o.gl_action_preserves_val o.f_is_additive (fun _ _ a => factorization_of_derivative.gl_one_section_exists a) derivation_valuation_product_estimate ratio_le_sum_cross f' (α := β) (fun c => (h _).2.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).2
  rw [← e] at sum_is_type_fn subspace_rank_closure
  obtain ⟨L, F, _, _, _, _, _, _, _, j, y, y', A, B, hj, ⟨rfl, ty, hA⟩, ⟨rfl, ty', hB⟩, hc, power_sum_product_bound, fin⟩ := reduction_map_lift_addMonoidHom t t' h fx fx'
  have : NumberField L := NumberField.of_module_finite K L
  replace one : y l = 1 := j.injective (one.trans (map_one j).symm)
  replace one' : y' l' = 1 := j.injective (one'.trans (map_one j).symm)
  have adjugate_times_eval : IsDiscreteValuationRing (O.comap (algebraMap L Ω)) := by
    obtain ⟨w, q⟩ := ((o.valuation_facts.2 L).1 (O.comap (algebraMap L Ω))).resolve_left fun q => (is_discrete_valuation_ring_of_valuation_powers v).2 (by
      rw [← e, IsScalarTower.algebraMap_eq K L Ω, ← ValuationSubring.comap_comap, q]; rfl)
    rw [q]
    exact (is_discrete_valuation_ring_of_valuation_powers w).1
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible (O.comap (algebraMap L Ω))
  obtain ⟨a1, a2, a3⟩ := alg_indep_elim o.sat o.field o.closure o.f_is_additive hj O m sum_is_type_fn one ty hz
  obtain ⟨box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := alg_indep_elim o.sat o.field o.closure o.f_is_additive hj O m' subspace_rank_closure one' ty' hz'
  obtain ⟨specialized_dimension, h_matrix_from_cokernel⟩ := polynomial_nor_bound.gt_from_derivations o.gen o.field (implication_chain_aux_to_frame_existence o.toauxiliary_data_spectral_sl2_analytic o.toirreducibility_data o.local_ring_unit_property_2) (implication_chain_8 o.toauxiliary_data_spectral_sl2_analytic o.toirreducibility_data) gl_integral_lift m h_coeff (Function.ne_iff.2 ⟨l, one.trans_ne one_ne_zero⟩) a3
  obtain ⟨V, g⟩ := ge N n d L F _ π _ y adjugate_times_eval ir a1 a2 a3
  obtain ⟨V', g'⟩ := ge N n d L F _ π _ y' adjugate_times_eval ir box_power box_scalar_multiple card_le_two_pow_threshold
  obtain rfl := unit_determinant_in_group N n d L F _ π _ y adjugate_times_eval ir a1 a2 a3 d _ y' V V' box_power box_scalar_multiple card_le_two_pow_threshold specialized_dimension h_matrix_from_cokernel g g'
  obtain ⟨range_e_mulvec_iff_fixed, iA⟩ := polynomial_nor_bound.gauss_norm ir g one i hA fun c => (hc c).imp fun _ a => ⟨a.1, a.2.1⟩
  obtain ⟨-, identity_in_set⟩ := polynomial_nor_bound.gauss_norm ir g' one' i hB fun c => (hc c).imp fun _ a => ⟨a.1, a.2.2⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
  refine fin (tt F V _ _ _ g.1 g.2.1 ((hc π).elim fun c a => A.symm_apply_eq.2 (a.2.2.trans a.2.1.symm)) (isomorphic_extension_criterion iA identity_in_set) power_sum_product_bound
    ((mem_and_inv_mem_implies_reduction_nonzero V).2 ⟨Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 u.1.1), natCast_mem _ _, ?_⟩))
  rw [← map_natCast (algebraMap L F), ← map_inv₀]
  exact range_e_mulvec_iff_fixed _ (by rw [ValuationSubring.mem_comap, map_inv₀, map_natCast]; exact u.1.2.2)
end ideal_saturation_main_theorems.B
