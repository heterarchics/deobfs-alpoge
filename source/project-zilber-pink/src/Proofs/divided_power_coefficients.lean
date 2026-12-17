module
public import Proofs.weighted_degree_components

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.sl2_representation_data
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {A : Type} [CommRing A]

variable (p) in
def scaled_matrix (I J L : spanning_communicator_condition dep) : ℤ := (D p ℤ J (monomial L 1)).coeff I

theorem d_coefficient_monomial_identity (I J L : spanning_communicator_condition dep) :
    (D p A J (monomial L 1)).coeff I = (scaled_matrix p I J L : A) := by
  rw [← map_one (Int.castRingHom A), ← map_monomial, derivation_commutes_with_map, coeff_map, scaled_matrix, eq_intCast]

theorem weight_additive_on_decomposition [DecidableEq ι] {I J L : spanning_communicator_condition dep} (h : scaled_matrix p I J L ≠ 0) :
    iterated_power_tower_bounded_height_finiteness p L = iterated_power_tower_bounded_height_finiteness p I + iterated_power_tower_bounded_height_finiteness p J := by
  have hI : I ∈ (D p ℤ J (monomial L (1 : ℤ))).support := mem_support_iff.mpr h
  obtain ⟨b, hb, e⟩ := derivation_support_bound (p := p) hI
  rwa [Finset.mem_singleton.1 (support_monomial_subset hb)] at e

theorem commuting_operator_commutation (I J L : spanning_communicator_condition dep) : scaled_matrix p I J L = scaled_matrix p J I L := by
  have e := congrArg (fun E => constantCoeff (E (monomial L (1 : ℤ))))
    (derivations_commute_graded_ideal_witt_constructions (p := p) (K := ℤ) I J).eq
  simp only [Module.End.mul_apply, constantCoeff_D_eq_coeff] at e
  exact e

private theorem poly_sum_monomial_decomposition (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) {s : Finset (spanning_communicator_condition dep)} (hs : Q.support ⊆ s) :
    ∑ L ∈ s, Q.coeff L • monomial L (1 : A) = Q := calc
  _ = ∑ L ∈ s, monomial L (Q.coeff L) :=
    Finset.sum_congr rfl fun L _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  _ = ∑ L ∈ Q.support, monomial L (Q.coeff L) :=
    (Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, monomial_zero]).symm
  _ = Q := Q.as_sum.symm

theorem divergence_coeff_formula (I J : spanning_communicator_condition dep) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) {s : Finset (spanning_communicator_condition dep)} (hs : Q.support ⊆ s) :
    (D p A J Q).coeff I = ∑ L ∈ s, scaled_matrix p I J L • Q.coeff L := by
  conv_lhs => rw [← poly_sum_monomial_decomposition Q hs]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, coeff_smul, d_coefficient_monomial_identity, zsmul_eq_mul, smul_eq_mul, mul_comm]

section points
variable {S : Type} [CommRing S] [Algebra A S]

omit [Fact p.Prime] in
theorem eval_as_monomial_sum (z : triplet_structure p ι S) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) {s : Finset (spanning_communicator_condition dep)} (hs : Q.support ⊆ s) :
    ev A dep z Q = ∑ I ∈ s, Q.coeff I • ev A dep z (monomial I 1) := by
  conv_lhs => rw [← poly_sum_monomial_decomposition Q hs]
  exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun I _ => map_smul _ _ _)

theorem eval_commutes_with_algebra_map_dual_module_derivation_divided_power_3 {B : Type} [CommRing B] [Algebra B S] (y : triplet_structure p ι A) (I : spanning_communicator_condition dep) :
    ev B dep (triplet_structure.map (algebraMap A S) y) (monomial I 1) =
      algebraMap A S (ev A dep y (monomial I 1)) := by
  simp only [ev, aeval_monomial, map_one, one_mul, map_finsuppProd, map_pow, triplet_structure.map,
    WittVector.map_coeff]

theorem eval_zero_eq_constant_coeff (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) :
    ev A dep (0 : triplet_structure p ι S) Q = algebraMap A S (constantCoeff Q) := by
  have e : ev A dep (0 : triplet_structure p ι S) = (Algebra.ofId A S).comp (ev A dep (0 : triplet_structure p ι A)) :=
    algHom_ext fun v => by simp [ev_coeff]
  rw [e, AlgHom.comp_apply, cong_app_zero, Algebra.ofId_apply]

theorem divergence_factorization_from_multiplicative_eval {T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep}
    (h : ∀ x y : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) dep), ev A dep (x + y) T = ev A dep x T * ev A dep y T)
    (I : spanning_communicator_condition dep) : D p A I T = C (T.coeff I) * T := by
  have h1 : ev A dep (triplet_structure.map (C : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) dep) (teichm_ller_lift p dep A)) T = C T := by
    let φ := IsScalarTower.toAlgHom A (main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) (main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) dep)
    exact (ev_commutes_with_alg_hom_graded_ideal_witt_constructions φ (teichm_ller_lift p dep A) T).symm.trans (congrArg φ (ev_of_teichmuller T))
  have h2 : ev A dep (teichm_ller_lift p dep (main_hypotheses_bundle_automorphic_transfer_framework_2 A dep)) T = MvPolynomial.map C T := by
    have e := ev_of_teichmuller (p := p) (MvPolynomial.map (algebraMap A (main_hypotheses_bundle_automorphic_transfer_framework_2 A dep)) T)
    rw [ev, aeval_map_algebraMap] at e
    exact e
  rw [d_eq_coeff_of, distance_bound_for_approximants_probabilistic_independence_bounds, h, h1, h2, coeff_C_mul, coeff_map, mul_comm]

theorem multiplicative_eval_from_divergence_factorization {T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep} (h : ∀ I, D p A I T = C (T.coeff I) * T) (x y : triplet_structure p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  classical
  have h₁ : (distance_bound_for_approximants_probabilistic_independence_bounds p dep A T).support ⊆ (distance_bound_for_approximants_probabilistic_independence_bounds p dep A T).support ∪ T.support :=
    Finset.subset_union_left
  have h₂ : T.support ⊆ (distance_bound_for_approximants_probabilistic_independence_bounds p dep A T).support ∪ T.support := Finset.subset_union_right
  rw [ev_add_eq_sum_D x y T h₁, eval_as_monomial_sum y T h₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h I, map_mul, algHom_C, Algebra.smul_def]
  ring

end points

theorem span_product_in_submodule {K E : Type} [CommRing K] [Ring E] [Algebra K E] {s s' : Set E}
    {M : Submodule K E} (h : ∀ a ∈ s, ∀ b ∈ s', a * b ∈ M) {x y : E}
    (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K s') : x * y ∈ M := by
  have hM : Submodule.span K s * Submodule.span K s' ≤ M := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact h a ha b hb
  exact hM (Submodule.mul_mem_mul hx hy)

theorem weighted_sum_in_submodule [DecidableEq ι] {K E : Type} [CommRing K] [AddCommGroup E] [Module K E]
    {M : Submodule K E} (I J : spanning_communicator_condition dep) (s : Finset (spanning_communicator_condition dep)) {t : spanning_communicator_condition dep → E}
    (h : ∀ L, iterated_power_tower_bounded_height_finiteness p L = iterated_power_tower_bounded_height_finiteness p I + iterated_power_tower_bounded_height_finiteness p J → t L ∈ M) : ∑ L ∈ s, scaled_matrix p I J L • t L ∈ M := by
  refine M.sum_mem fun L _ => ?_
  rcases eq_or_ne (scaled_matrix p I J L) 0 with h0 | h0
  · simp [h0]
  · exact zsmul_mem (h L (weight_additive_on_decomposition h0)) _

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.sl2_representation_data
