import Proofs.coeff_subring_closure
import Proofs.norm_resultant_discriminant
import Proofs.divisor_valuation_approx

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V Polynomial Module IntermediateField IsLocalRing
open scoped Polynomial.Bivariate

namespace discriminant_resultant_valuation_subring
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L]

theorem monic_lift_of_minpoly_exists (h : has_property_valuation_ring_axioms_5) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {z : L} (hz : z ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) :
    ∃ G : W[X][Y], G.Monic ∧ G.map (eval_witt_poly W f) = (minpoly K⟮f⟯ z).map (algebraMap K⟮f⟯ L) := by
  obtain ⟨G, hm, h_dim_bound_4, is_unit_preserved_under_ring_map⟩ := bivariate_poly_factor_of_minpoly h W hW hf hz
  obtain ⟨G₀, h1, h2⟩ := local_ring_lift W f hm h_dim_bound_4
  exact ⟨G₀, h1, h2.trans is_unit_preserved_under_ring_map⟩

theorem approximation_by (h : has_property_valuation_ring_axioms_5) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {g : L} {m : ℕ}
    {Q : Fin m → place_type_measure_minkowski_constructions K L} (ν : counting_bound_axioms W g Q) (hν : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) (F : IntermediateField K L) (hF : K⟮g⟯ = F) :
    ∃ (B : PowerBasis F L) (D : K[X]), B.gen ∈ integral_closure_gen_valuation_ring_axioms W.toSubring g ∧ W.valuation (D.coeff 0) = 1 ∧
      aeval g D = ((Algebra.discr F B.basis : F) : L) := by
  subst hF
  have := transcendental_finite_dimensional_valuation_derivation_degree ν.tr
  obtain ⟨z, hz, S, hS, hSU⟩ := residue_field_separation h W hW ν hν
  obtain ⟨G, hm, is_unit_preserved_under_ring_map⟩ := monic_lift_of_minpoly_exists h W hW ν.tr hz
  have hd : G.natDegree = (minpoly K⟮g⟯ z).natDegree := by
    rw [← hm.natDegree_map (eval_witt_poly W g), is_unit_preserved_under_ring_map, natDegree_map]
  have bounded_integral_power_and_root : (G.map (eval_witt_poly W g)).eval z = 0 := by rw [is_unit_preserved_under_ring_map, eval_map_algebraMap, minpoly.aeval]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : W[X] →+* ResidueField W, ρ = (residue W).comp (evalRingHom 0) := ⟨_, rfl⟩
  obtain ⟨h1, h2⟩ := monic_poly_degree_bound_resultant_nonzero (hm.map ρ) S (fun s hs => by
    obtain ⟨U, a, hU, hg, hza, rfl⟩ := hSU s hs
    exact hρ ▸ residue_map_preserves_root W hU a hg hza bounded_integral_power_and_root) (by rw [hm.natDegree_map, hd, hS]; exact minpoly.natDegree_le z)
  rw [hm.natDegree_map] at h1 h2
  rw [Polynomial.derivative_map, resultant_map_map] at h2
  have htop : K⟮g⟯⟮z⟯ = ⊤ := (Field.primitive_element_iff_minpoly_natDegree_eq _ z).2 (by rw [← hd, h1, hS])
  obtain ⟨B, hB⟩ : ∃ B : PowerBasis K⟮g⟯ L, B.gen = z :=
    ⟨(adjoin.powerBasis (IsIntegral.of_finite K⟮g⟯ z)).map ((equivOfEq htop).trans topEquiv), rfl⟩
  subst hB
  obtain ⟨e, he⟩ := discriminant_via_resultant_valuation W g B hm is_unit_preserved_under_ring_map
  refine ⟨B, _, hz, ?_, (valuation_subring_eval_hom_unfold W g _).symm.trans he⟩
  generalize resultant G (derivative G) G.natDegree G.natDegree = r at h2
  have h3 : ρ ((-1) ^ e * r) ≠ 0 := by
    rw [map_mul, map_pow, map_neg, map_one]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h2
  generalize (-1) ^ e * r = s at h3
  rw [hρ, RingHom.comp_apply, coe_evalRingHom, ← coeff_zero_eq_eval_zero, Ne, residue_eq_zero_iff,
    W.valuation_lt_one_iff, not_lt] at h3
  rw [coeff_map]
  exact le_antisymm (W.valuation_le_one _) h3

theorem power_basis_discr_transcendental_exists (h : has_property_valuation_ring_axioms_5) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L} (ν : counting_bound_axioms W f⁻¹ Q) (hν : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) :
    ∃ (B : PowerBasis K⟮f⟯ L) (D : K[X]), B.gen ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f ∧ (∀ n, D.coeff n ∈ W) ∧
      W.valuation D.leadingCoeff = 1 ∧ aeval f D = ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L) := by
  have := transcendental_finite_dimensional_valuation_derivation_degree hf
  have pair_zero_eq_encode_decode_state : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  have hF : K⟮f⁻¹⟯ = K⟮f⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K f)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K f⁻¹)))
  obtain ⟨B', D', hz', hD', coroot_commutes_with_other_e⟩ := approximation_by h W hW ν hν _ hF
  obtain ⟨n, hn⟩ := integral_power_membership h W hW hf ν.tr hz'
  obtain ⟨c, hc⟩ : ∃ c : K⟮f⟯, algebraMap K⟮f⟯ L c = f ^ n := ⟨⟨_, pow_mem (mem_adjoin_simple_self K f) n⟩, rfl⟩
  have c0 : c ≠ 0 := fun e => pow_ne_zero n pair_zero_eq_encode_decode_state (by rw [← hc, e, map_zero])
  obtain ⟨B, M, hB, hM⟩ := unique_threshold_index B' c0
  have hz : B.gen ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f := by rwa [hB, hc]
  obtain ⟨G, hm, is_unit_preserved_under_ring_map⟩ := monic_lift_of_minpoly_exists h W hW hf hz
  obtain ⟨e, he⟩ := discriminant_via_resultant_valuation W f B hm is_unit_preserved_under_ring_map
  rw [valuation_subring_eval_hom_unfold] at he
  refine ⟨B, _, hz, fun i => by rw [coeff_map]; exact Subtype.prop _, ?_, he⟩
  rw [transcendental_poly_factorization_leading_coeff hf (D' := D') (M := n * M) (fun e => by simp [e] at hD') ?_, hD']
  rw [he, coroot_commutes_with_other_e, hM, ← IntermediateField.algebraMap_apply, map_mul, map_pow, hc, pow_mul,
    IntermediateField.algebraMap_apply]

end discriminant_resultant_valuation_subring

theorem main_theorem_wrapper_valuation_ring_axioms (h : has_property_valuation_ring_axioms_5) : support_function_maximizer_membership := by
  intro K L _ _ _ _ _ _ W hW f m Q ν hν d C hd hC k η hη
  obtain ⟨ν', -, -, hν'⟩ := (h.torsor_construction K L W hW f m Q ν hν d C hd hC).1
  obtain ⟨B, D, hz, h_bound_14, h_dual_deriv_3, hD⟩ := discriminant_resultant_valuation_subring.power_basis_discr_transcendental_exists h W hW ν.tr ν' hν'
  exact discriminant_resultant_valuation_subring.existence_of_integral_structure h W hW ν hν d C hd hC k η hη B D hz h_bound_14 h_dual_deriv_3 hD

end bounded_height_framework.filter_structure_shift_lift_convexity
