import Proofs.diophantine_implication_chains
import Proofs.valuation_approx_galois
import Proofs.alg_iso_from_kernel_agreement
import Proofs.frame_existence_from_aux
import Proofs.spectral_irreducibility_chain_2
set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.D
open MvPolynomial IntermediateField Set Matrix derivation_frame_existence ideal_saturation_main_theorems.B ideal_saturation_main_theorems.B.polynomial_nor_bound bounded_degree_ideal_equigenericity
namespace polynomial_pairing
variable {K Ω R : Type} [Field K] [Field Ω] [Field R] [Algebra K Ω] [Algebra Ω R] {N n d : ℕ}
theorem transcendence_basis_from_generic (h : Algebra.trdeg Ω R = n) : ∃ w : Fin n → R, IsTranscendenceBasis Ω w := by
  obtain ⟨s, b⟩ := exists_isTranscendenceBasis Ω R
  obtain ⟨e⟩ : Nonempty (Fin n ≃ s) := Cardinal.eq.1 ((Cardinal.mk_fin n).trans (b.cardinalMk_eq_trdeg.trans h).symm)
  exact ⟨_, (isTranscendenceBasis_equiv e).2 b⟩
theorem D_orthogonal_to_basis (lower_half_digit : gl_action_axioms) (relation_compose : gl_action_preserves_val_axioms) (lw : W.entropy_admissibility) {T : Finset K} {I : Ideal (exponential_map_posdef N K)} (gt_implies_trivial_gt : finite_bertini_kolmogorov_classification_2.bounded_degree_ideal n d T I) {O : ValuationSubring K} (hT : ∀ t ∈ T, t ∈ O)
    {x : Fin N → R} (f : good_point_bounded_degree_ideal_equigenericity (I.map (MvPolynomial.map (algebraMap K Ω))) x)
    {α : R ≃+* R} (h : ∀ c, α (algebraMap Ω R (algebraMap K Ω c)) = algebraMap Ω R (algebraMap K Ω c)) (k : ∀ i j, α (x i / x j) = x i / x j) :
    ∃ (J : Ideal (exponential_map_posdef N K)) (z : Fin N → R) (l : Fin N), entropy_axioms_full n d 0 0 J ∧ good_ideal_structure_2.good_ideal_structure n (J.comap (MvPolynomial.map O.subtype)) ∧
      (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), good_point_bounded_degree_ideal_equigenericity J x → GT.transcendence_basis_derivation_property K R) ∧ z l = 1 ∧ (∀ i, α (z i) = z i) ∧ adjoin Ω (range z) = ⊤ ∧
        ∀ f m, f.IsHomogeneous m → (f ∈ J.map (MvPolynomial.map (algebraMap K Ω)) ↔ aeval z f = 0) := by
  obtain ⟨g, sum_is_type_fn⟩ := gt_implies_trivial_gt.2.2.2 O hT
  have m := (relation_compose N n 0 0 K I g).2 d ⟨gt_implies_trivial_gt.2.1, gt_implies_trivial_gt.1.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (gt_implies_trivial_gt.1.smooth k φ x a b).imp fun w c => ⟨1, c.1, c.2, one_ne_zero, by simp⟩⟩
  rw [← (lower_half_digit N K I g).1, ← mul_inv_cancel g, ← (lower_half_digit N K I g).2.2.1, (lower_half_digit N K _ g⁻¹).2.2.2.2.2.1] at f
  replace f := sigma_fst_is_type_fn lower_half_digit f
  replace k := ratio_in_field (RingHom.eqLocusField (α : R →+* R) (RingHom.id R)) (M := (GeneralLinearGroup.map (algebraMap K Ω) g⁻¹).val.map (algebraMap Ω R)) (fun i j => h _) k
  generalize _ *ᵥ x = y at f k
  have l : Fin N := ⟨0, (Nat.succ_pos n).trans_le (((lw N n K I).2 gt_implies_trivial_gt.1).2.2 inferInstance)⟩
  have residual_vector : y l ≠ 0 := fun z => by
    obtain ⟨P, -, a, b⟩ := m.integral Ω (algebraMap K Ω)
    exact X_ne_zero l (b _ ((a _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ ((f.1 _ 1 (isHomogeneous_X _ l)).2 ((aeval_X _ _).trans z))⟩) (isHomogeneous_X _ l))
  have e : ∀ i, ((y l)⁻¹ • y) i = y i / y l := fun i => (div_eq_inv_mul _ _).symm
  refine ⟨_, (y l)⁻¹ • y, l, m, sum_is_type_fn, fun R _ _ x f => gt_implies_trivial_gt.2.2.1 R _ (sigma_fst_is_type_fn lower_half_digit f), inv_mul_cancel₀ residual_vector, fun i => e i ▸ k i l, top_unique (f.2.ge.trans (adjoin_le_iff.2 ?_)),
    fun p r hp => (f.1 p r hp).trans (by rw [factorization_of_derivative.gl_one_section_exists hp, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero residual_vector))])⟩
  rintro _ ⟨i, j, rfl⟩
  rw [← div_div_div_cancel_right₀ residual_vector]
  exact div_mem (subset_adjoin Ω _ ⟨i, e i⟩) (subset_adjoin Ω _ ⟨j, e j⟩)
theorem gauss_norm {O : ValuationSubring Ω} {J : Ideal (exponential_map_posdef N O)} {y : Fin N → R} {V : ValuationSubring R} (g : valuation_subring_compatibility_condition J y V) {l : Fin N} (one : y l = 1)
    {σ : Ω → Ω} (i : galois_ramification_condition O σ) {α : R ≃+* R} (hy : ∀ i, α (y i) = y i) (h : ∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c)) :
    (∀ w, ∃ c, V.valuation w = V.valuation (algebraMap Ω R c)) ∧ ∀ w ∈ V, V.valuation (α w - w) < 1 := by
  obtain ⟨e, a, b⟩ := g
  have m : ∀ c, algebraMap Ω R c ∈ V ↔ c ∈ O := fun c => by rw [← e]; rfl
  replace a := fun f r hf => a f r l hf
  simp only [one, one_pow, div_one] at a
  have u : ∀ (f : exponential_map_posdef N O) r, f.IsHomogeneous r → f ∉ witt_vector_algebra_map J → V.valuation (aeval y (MvPolynomial.map O.subtype f)) = 1 := fun f r p q =>
    ((V.valuation_le_one_iff _).2 (a f r p).1).eq_of_not_lt fun s => q ((a f r p).2.1 s)
  refine ⟨fun w => ?_, valuation_trivial_on_small_subgroup hy (fun c hc => ?_) a fun w hw => ?_⟩
  · obtain ⟨c, f, g, r, p, q, p', q', rfl⟩ := b w
    exact ⟨c, by rw [map_mul, map_div₀, u f r p p', u g r q q', div_one, mul_one]⟩
  · have s := i c hc
    rw [h, ← map_sub]
    refine ((V.valuation_le_one_iff _).2 ((m _).2 ((O.valuation_le_one_iff _).1 s.le))).lt_of_ne fun z => s.ne ?_
    obtain ⟨z0, term_one_x, total_scale⟩ := (mem_and_inv_mem_implies_reduction_nonzero V).1 z
    rw [← map_inv₀] at total_scale
    exact (mem_and_inv_mem_implies_reduction_nonzero O).2 ⟨fun t => z0 (by rw [t, map_zero]), (m _).1 term_one_x, (m _).1 total_scale⟩
  obtain ⟨c, f, g, r, p, q, p', q', rfl⟩ := b w
  rw [← V.valuation_le_one_iff, map_mul, map_div₀, u f r p p', u g r q q', div_one, mul_one, V.valuation_le_one_iff, m] at hw
  refine ⟨C ⟨c, hw⟩ * f, g, r, p.C_mul _, q, q', ?_⟩
  rw [map_mul, map_mul, map_C, aeval_C, mul_div_assoc]
  rfl
end polynomial_pairing
open polynomial_pairing in
theorem main_implication_chain_main_implication_chain_4_2 : extended_hypotheses_bundle → valuation_extension_existence_condition → derivation_valuation_bound_condition_main_implication_chain_4 → valuation_subring_uniqueness_under_derivations → galois_aut_of_finite_order_trivial → ring_automorphism_equality_from_ratios := by
  intro o ga mv_poly_add_coeff twisted_action_on_triple tt N n d K Ω R _ _ _ _ _ _ _ _ T I I' x x' O σ α β gt_implies_trivial_gt derivation_valuation_product_estimate f f' hT u i h k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨J, z, l, m, sum_is_type_fn, h_coeff, one, fx, t, hz⟩ := D_orthogonal_to_basis o.move o.gl_action_preserves_val o.f_is_additive gt_implies_trivial_gt (O := O.comap (algebraMap K Ω)) hT f (α := α)
    (fun c => (h _).1.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).1
  obtain ⟨J', z', l', m', subspace_rank_closure, -, one', fx', t', hz'⟩ := D_orthogonal_to_basis o.move o.gl_action_preserves_val o.f_is_additive derivation_valuation_product_estimate (O := O.comap (algebraMap K Ω)) hT f' (α := β)
    (fun c => (h _).2.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).2
  obtain ⟨a1, a2, a3⟩ := alg_indep_elim (L := Ω) (Ω := Ω) (j := RingHom.id R) o.sat o.field o.closure o.f_is_additive (fun _ => rfl) O m sum_is_type_fn one t hz
  obtain ⟨box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := alg_indep_elim (L := Ω) (Ω := Ω) (j := RingHom.id R) o.sat o.field o.closure o.f_is_additive (fun _ => rfl) O m' subspace_rank_closure one' t' hz'
  rw [show O.comap (algebraMap Ω Ω) = O from ValuationSubring.ext _ _ fun _ => Iff.rfl] at a2 box_scalar_multiple
  obtain ⟨specialized_dimension, h_matrix_from_cokernel⟩ := polynomial_nor_bound.gt_from_derivations o.gen o.field (implication_chain_aux_to_frame_existence o.toauxiliary_data_spectral_sl2_analytic o.toirreducibility_data o.local_ring_unit_property_2) (implication_chain_8 o.toauxiliary_data_spectral_sl2_analytic o.toirreducibility_data) o.valuation_divisibility_axioms m h_coeff
    (Function.ne_iff.2 ⟨l, one.trans_ne one_ne_zero⟩) a3
  obtain ⟨w, hw⟩ := transcendence_basis_from_generic specialized_dimension
  obtain ⟨D, hD⟩ := (o.main_result_6_2 Ω R (factorization_of_derivative.FG_preserved_under_equiv a3.2) (Fin n) w hw).1.exists
  obtain ⟨V, g⟩ := ga N n d 0 0 Ω O _ a1 a2 R z a3
  obtain ⟨V', g'⟩ := ga N n d 0 0 Ω O _ box_power box_scalar_multiple R z' card_le_two_pow_threshold
  obtain ⟨v, iA⟩ := gauss_norm g one i fx fun c => (h c).1
  obtain ⟨v', identity_in_set⟩ := gauss_norm g' one' i fx' fun c => (h c).2
  obtain rfl : V = V' := twisted_action_on_triple n Ω R O (fun b => cond b V V') w D hD h_matrix_from_cokernel fun b => by
    cases b
    exacts [⟨g'.1, mv_poly_add_coeff N n d 0 0 Ω O _ box_power box_scalar_multiple R z' V' w D card_le_two_pow_threshold g' hD, v'⟩, ⟨g.1, mv_poly_add_coeff N n d 0 0 Ω O _ a1 a2 R z V w D a3 g hD, v⟩]
  obtain ⟨u0, -, primrec_snd_unpair⟩ := (mem_and_inv_mem_implies_reduction_nonzero O).1 u
  have e := tt Ω R V (AlgEquiv.ofRingEquiv (f := β.trans α.symm) fun c => α.symm_apply_eq.2 ((h c).2.trans (h c).1.symm)) _ v (isomorphic_extension_criterion iA identity_in_set) pow_card_eq_one' (by
    rw [← map_natCast (algebraMap Ω R)]
    refine (mem_and_inv_mem_implies_reduction_nonzero V).2 ⟨(map_ne_zero _).2 u0, by rw [map_natCast]; exact natCast_mem _ _, ?_⟩
    rw [← map_inv₀]
    exact g.1.ge primrec_snd_unpair)
  exact RingEquiv.ext fun a => (α.symm_apply_eq.1 (AlgEquiv.congr_fun e a)).symm
end ideal_saturation_main_theorems.D
