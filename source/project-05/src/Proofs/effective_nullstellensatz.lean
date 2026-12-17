module
public import Proofs.ramification_galois_descent
public import Proofs.specialization_transcendence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial gluing_data_structure_derivation_height_main

namespace prop_scaling_extension
variable (S : number_field_setup) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

abbrev commutes_with_binary_op (S : number_field_setup) : Type :=
  (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k) × MvPolynomial (Fin (S.r + 1)) S.k

def effective_nullstellensatz_degree_bound (n : ℤ) (Φ : Set (commutes_with_binary_op S)) : Prop :=
  ∀ (M : Type) [Field M] [Algebra S.k M] (p : S.G.pointed_stalk_hom M) (x : Fin (S.r + 1) → M), p.compatibility_condition_extension_data_boundedness x →
    (∃ φ ∈ Φ, aeval x φ.2 ≠ 0) ∧ ∀ φ ∈ Φ, aeval x φ.2 ≠ 0 → (n • p).compatibility_condition_extension_data_boundedness fun l => aeval x (φ.1 l)

def nullstellensatz_product_construction (Φ Ψ : Set (commutes_with_binary_op S)) : Set (commutes_with_binary_op S) :=
  {χ | ∃ φ ∈ Φ, ∃ ψ ∈ Ψ, ∃ j l, χ = (fun l' => bind₁ (Sum.elim φ.1 ψ.1) (S.G.law j l'),
    φ.2 * ψ.2 * bind₁ (Sum.elim φ.1 ψ.1) (S.G.law j l))}

private theorem aeval_bind1_commute {M : Type} [Field M] [Algebra S.k M] (x : Fin (S.r + 1) → M)
    (f g : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k) (q : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    aeval x (bind₁ (Sum.elim f g) q) = aeval (Sum.elim (fun l => aeval x (f l)) fun l => aeval x (g l)) q := by
  have h : (fun i => aeval x (Sum.elim f g i)) = Sum.elim (fun l => aeval x (f l)) fun l => aeval x (g l) := by
    funext i
    cases i <;> rfl
  rw [aeval_bind₁, h]

theorem nullstellensatz_degree_subtraction {n m : ℤ} {Φ Ψ : Set (commutes_with_binary_op S)} (hΦ : effective_nullstellensatz_degree_bound S n Φ) (hΨ : effective_nullstellensatz_degree_bound S m Ψ) :
    effective_nullstellensatz_degree_bound S (n - m) (nullstellensatz_product_construction S Φ Ψ) := by
  intro M _ _ p x hx
  obtain ⟨⟨φ, hφ, phi_bound⟩, field_element_property⟩ := hΦ M p x hx
  obtain ⟨⟨ψ, hψ, psi_zero_eq⟩, h_trunc_agree⟩ := hΨ M p x hx
  refine ⟨?_, ?_⟩
  · obtain ⟨j, l, hjl⟩ := S.G.complete M _ _ _ _ (field_element_property φ hφ phi_bound) (h_trunc_agree ψ hψ psi_zero_eq)
    refine ⟨_, ⟨φ, hφ, ψ, hψ, j, l, rfl⟩, ?_⟩
    simp only [map_mul, aeval_bind1_commute]
    exact mul_ne_zero (mul_ne_zero phi_bound psi_zero_eq) hjl
  · rintro _ ⟨φ', hφ', ψ', hψ', j, l, rfl⟩ h0
    simp only [map_mul, aeval_bind1_commute] at h0
    have h1 := S.G.sound M _ _ _ _ (field_element_property φ' hφ' (left_ne_zero_of_mul (left_ne_zero_of_mul h0)))
      (h_trunc_agree ψ' hψ' (right_ne_zero_of_mul (left_ne_zero_of_mul h0))) j l (right_ne_zero_of_mul h0)
    simp only [sub_zsmul, ← sub_eq_add_neg, aeval_bind1_commute]
    exact h1

theorem nullstellensatz_degree_one_base_case : effective_nullstellensatz_degree_bound S 1 {((fun l => X l), 1)} := by
  intro M _ _ p x hx
  refine ⟨⟨_, rfl, by simp⟩, ?_⟩
  rintro _ rfl -
  simpa using hx

theorem nullstellensatz_degree_exists (n : ℤ) : ∃ Φ, effective_nullstellensatz_degree_bound S n Φ := by
  have h1 := nullstellensatz_degree_one_base_case S
  have h0 := nullstellensatz_degree_subtraction S h1 h1
  rw [sub_self] at h0
  have hm := nullstellensatz_degree_subtraction S h0 h1
  rw [zero_sub] at hm
  induction n using Int.induction_on with
  | zero => exact ⟨_, h0⟩
  | succ i ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    have h := nullstellensatz_degree_subtraction S hΦ hm
    rw [sub_neg_eq_add] at h
    exact ⟨_, h⟩
  | pred i ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    exact ⟨_, nullstellensatz_degree_subtraction S hΦ h1⟩

private theorem homogeneous_aeval_vanishing_equivalence {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.pointed_stalk_hom M}
    {x y : Fin (S.r + 1) → M} (hx : P.compatibility_condition_extension_data_boundedness x) (hy : P.compatibility_condition_extension_data_boundedness y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.kernel_eq_image_pi_smul hy
  rw [tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem nullstellensatz_specialization {A : Set (S.G.pointed_stalk_hom S.E)} {P : S.G.pointed_stalk_hom K} (hA : S.vanishing_condition_transcendence_setup A P)
    {ξ : Fin (S.r + 1) → K} {b : Fin (S.r + 1)} (hξ : P.compatibility_condition_extension_data_boundedness ξ) (hb : ξ b = 1) (Q : MvPolynomial (Fin (S.r + 1)) S.E)
    (hQ : ∀ p ∈ A, ∀ x, p.compatibility_condition_extension_data_boundedness x → x b = 1 → aeval x Q = 0) : aeval ξ Q = 0 := by
  obtain ⟨q, hq, homogeneous_form_eval_diophantine_approximation_main_2⟩ := exists_homogeneous_component_matching_at_coordinate Q b Q.totalDegree le_rfl
  have bounded_height_bound := (isHomogeneous_X S.E b).mul hq
  have h := hA _ _ bounded_height_bound fun p hp => by
    by_cases h0 : p.1.rep b = 0
    · simp [h0]
    · have hx := (pointed_stalk_hom.representative_satisfies_representative_relation p).smul (inv_ne_zero h0)
      have hxb : ((p.1.rep b)⁻¹ • p.1.rep) b = 1 := by simp [h0]
      rw [homogeneous_aeval_vanishing_equivalence S (pointed_stalk_hom.representative_satisfies_representative_relation p) hx bounded_height_bound, map_mul, homogeneous_form_eval_diophantine_approximation_main_2 S.E _ hxb, hQ p hp _ hx hxb, mul_zero]
  rw [homogeneous_aeval_vanishing_equivalence S (pointed_stalk_hom.representative_satisfies_representative_relation P) hξ bounded_height_bound, map_mul, homogeneous_form_eval_diophantine_approximation_main_2 K ξ hb, aeval_X, hb, one_mul] at h
  exact h

theorem smul_set_preserves_membership {A : Set (S.G.pointed_stalk_hom S.E)} {P : S.G.pointed_stalk_hom K} (hA : S.vanishing_condition_transcendence_setup A P) (n : ℤ) :
    S.vanishing_condition_transcendence_setup ((n • ·) '' A) (n • P) := by
  intro q e hq h_homogeneous_in_set
  obtain ⟨Φ, hΦ⟩ := nullstellensatz_degree_exists S n
  obtain ⟨o, ξ, ho, hξ⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous P
  obtain ⟨⟨φ, hφ, phi_bound⟩, h_phi_exists_2⟩ := hΦ K P ξ hξ
  set Q : MvPolynomial (Fin (S.r + 1)) S.E :=
    map (algebraMap S.k S.E) φ.2 * bind₁ (fun l => map (algebraMap S.k S.E) (φ.1 l)) q with hQ
  have h_forall_x : ∀ {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (x : Fin (S.r + 1) → M), aeval x Q = aeval x φ.2 * aeval (fun l => aeval x (φ.1 l)) q := by
    intro M _ _ _ _ x
    simp only [hQ, map_mul, aeval_map_algebraMap, aeval_bind₁]
  have h0 : aeval ξ Q = 0 := nullstellensatz_specialization S hA hξ ho.2.1 Q fun p hp x hx _ => by
    rw [h_forall_x]
    by_cases hg : aeval x φ.2 = 0
    · rw [hg, zero_mul]
    · have hnp := (hΦ S.E p x hx).2 φ hφ hg
      rw [(homogeneous_aeval_vanishing_equivalence S (pointed_stalk_hom.representative_satisfies_representative_relation _) hnp hq).1 (h_homogeneous_in_set _ ⟨p, hp, rfl⟩), mul_zero]
  rw [h_forall_x, mul_eq_zero, or_iff_right phi_bound] at h0
  exact (homogeneous_aeval_vanishing_equivalence S (pointed_stalk_hom.representative_satisfies_representative_relation _) (h_phi_exists_2 φ hφ phi_bound) hq).2 h0

private theorem existence_of_congruence_subgroup {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] {P : S.G.pointed_stalk_hom K} {p : S.G.pointed_stalk_hom L} (h : P.structure_equivalence_under_substitution S.E p) :
    ∃ J : AddSubgroup (S.G.pointed_stalk_hom K × S.G.pointed_stalk_hom L), (P, p) ∈ J ∧ (∀ c, (S.const K c, S.const L c) ∈ J) ∧
      ∀ Q q, (Q, q) ∈ J → Q.structure_equivalence_under_substitution S.E q := by
  obtain ⟨b, ξ, x, h_boundedness_2, hpx, -, -, hs⟩ := h.elim_2 S.homogeneous
  obtain ⟨φ, hφ⟩ := tensor_product_transcendence_degree.algebraic_dependence_implies_homomorphism (E := S.E) ξ x hs
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨J, left_kernel_of_one_minus_eps, hc⟩ := S.nonvanishing_extension_lemma A.val Subtype.val_injective φ
  refine ⟨J, (left_kernel_of_one_minus_eps P p).2 ⟨fun l => ⟨ξ l, X l, aeval_X ξ l⟩, h_boundedness_2, ?_⟩, hc, fun Q q hQ => ?_⟩
  · convert hpx using 1
    funext l
    exact hφ l
  · obtain ⟨z, h1, h2⟩ := (left_kernel_of_one_minus_eps Q q).1 hQ
    exact pointed_stalk_hom.eq_of_alg_hom_image A.val Subtype.val_injective φ z h1 h2

theorem congruence_add_const {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    {P : S.G.pointed_stalk_hom K} {p : S.G.pointed_stalk_hom L} (h : P.structure_equivalence_under_substitution S.E p) (c : S.G.pointed_stalk_hom S.E) :
    (P + S.const K c).structure_equivalence_under_substitution S.E (p + S.const L c) := by
  obtain ⟨J, hP, hc, left_kernel_of_one_minus_eps⟩ := existence_of_congruence_subgroup S h
  exact left_kernel_of_one_minus_eps _ _ (J.add_mem hP (hc c))

theorem const_is_identity (c : S.G.pointed_stalk_hom S.E) : S.const S.E c = c :=
  (S.G.base_change_map_ideal_hom_spec S.homogeneous _ (pointed_stalk_hom.representative_satisfies_representative_relation c)).ext (by simpa using pointed_stalk_hom.representative_satisfies_representative_relation c)

theorem subgroup_le_smul {P : S.G.pointed_stalk_hom K} (hP : S.is_denominator P) {S₀ : AddSubgroup (S.G.pointed_stalk_hom S.E)}
    (h_regulator_bound : S₀ ≤ S.stabilizer_subgroup_transcendence_setup P) (log_height_division_bound : divisible_subgroup S₀) {R : ℕ} (hR : R ≠ 0) : S₀ ≤ S.stabilizer_subgroup_transcendence_setup (R • P) := by
  intro s hs
  obtain ⟨s', hs', rfl⟩ := log_height_division_bound R hR s hs
  obtain ⟨τ, hτ⟩ := number_field_setup.is_denominator.exists_aut_translating S hP
  rw [S.mem_iff_shift]
  intro p hp
  set b : S.stabilizer_subgroup_transcendence_setup P := ⟨s', h_regulator_bound hs'⟩
  have hb : (b : S.G.pointed_stalk_hom S.E) = s' := rfl
  have is_unit_preserved_under_ring_map : S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) (R • P) =
      R • P + S.const K (R • s') := by
    rw [map_nsmul, hτ, hb, nsmul_add, ← map_nsmul]
  rw [← S.degree_invariant_under_map (τ (.ofAdd b) : K →ₐ[S.E] K) (R • P), is_unit_preserved_under_ring_map]
  have h := congruence_add_const S (P := R • P) (p := p) hp (R • s')
  rwa [const_is_identity] at h

theorem derivation_smul_nat_effective_nullstellensatz_2 (D : Derivation S.E K K) (P : S.G.pointed_stalk_hom K) (n : ℕ) :
    S.derivation_component D (n • P) = n • S.derivation_component D P := by
  funext a
  simp only [number_field_setup.derivation_component, map_nsmul, Pi.smul_apply]

end prop_scaling_extension

open prop_scaling_extension in
theorem module_statement : prop_scaling_extension := by
  intro h1 R hR S K _ _ _ _ P hP S₀ h_regulator_bound log_height_division_bound F hF T A hA hx
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  obtain ⟨K₀, P₀, hP₀, is_unit_preserved_under_ring_map⟩ := S.exists_base_change_polynomial (R • P)
  have hloc : S.frobenius_twisted_vector P₀ = S.frobenius_twisted_vector (R • P) := by rw [← is_unit_preserved_under_ring_map, S.degree_invariant_under_map]
  have hstab : S.stabilizer_subgroup_transcendence_setup P₀ = S.stabilizer_subgroup_transcendence_setup (R • P) := by
    unfold number_field_setup.stabilizer_subgroup_transcendence_setup
    rw [hloc]
  have hspec : (R • P).structure_equivalence_under_substitution S.E P₀ := by
    rw [← is_unit_preserved_under_ring_map]
    exact pointed_stalk_hom.eq_of_alg_hom_image K₀.val K₀.val.toRingHom.injective (AlgHom.id S.E K₀) P₀.1.rep
      (S.G.base_change_map_ideal_hom_spec S.homogeneous _ (pointed_stalk_hom.representative_satisfies_representative_relation P₀)) (pointed_stalk_hom.representative_satisfies_representative_relation P₀)
  have h_second_component_13 : S.good_set_condition_transcendence_setup P₀ ((R • ·) '' A) := by
    refine ⟨?_, fun q e hq h_homogeneous_in_set => hspec q e hq ?_⟩
    · rintro _ ⟨x, hxA, rfl⟩
      show R • x ∈ S.frobenius_twisted_vector P₀
      rw [hloc]
      have h := S.specialization_scalar_compatible (P := P) (p := x) (hA.1 hxA) R
      have h' : (R • P).structure_equivalence_under_substitution S.E (R • x) := by simpa only [natCast_zsmul] using h
      exact h'
    · have h := smul_set_preserves_membership S hA.2 R
      simp only [natCast_zsmul] at h
      exact h q e hq h_homogeneous_in_set
  have last_witness := h1 S K₀ P₀ hP₀ S₀ (by rw [hstab]; exact subgroup_le_smul S hP h_regulator_bound log_height_division_bound hR) log_height_division_bound F hF T _ h_second_component_13
    (by
      rintro _ ⟨x, hxA, rfl⟩
      refine ⟨fun τ hτ => ?_, fun O hO => ?_⟩
      · rw [one_smul]
        exact (hx x hxA).1 τ hτ
      · rw [one_smul]
        exact (hx x hxA).2 O hO)
  intro lam is_homogeneous_2 D
  have r_nonneg : (R : K) ≠ 0 := Nat.cast_ne_zero.2 hR
  have h_forall_vertex : ∀ v : Fin S.ω.g → S.E,
      (∃ D₀ : Derivation S.E K₀ K₀, S.derivation_component D₀ P₀ = fun a => algebraMap S.E K₀ (v a)) → ∑ a, lam a * v a = 0 := by
    rintro v boolean_component_weight
    obtain ⟨D₁, obtain_extra⟩ := (S.derivation_existence_equiv K₀.val P₀ v).2 boolean_component_weight
    rw [is_unit_preserved_under_ring_map, derivation_smul_nat_effective_nullstellensatz_2] at obtain_extra
    have hv' := is_homogeneous_2 (fun a => v a / R) ⟨D₁, funext fun a => by
      have h := congrFun obtain_extra a
      simp only [Pi.smul_apply, nsmul_eq_mul] at h
      show S.derivation_component D₁ P a = algebraMap S.E K (v a / R)
      rw [map_div₀, map_natCast, eq_div_iff r_nonneg, ← h, mul_comm]⟩
    have expansion_zero_level : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 hR
    simp only [mul_div_assoc', ← Finset.sum_div, div_eq_zero_iff, expansion_zero_level, or_false] at hv'
    exact hv'
  have hD := last_witness lam h_forall_vertex
  have key : ∀ v ∈ Submodule.span K
      (Set.range fun (D₀ : Derivation S.E K₀ K₀) (_ : Unit) a => K₀.val (S.derivation_component D₀ P₀ a)),
      ∑ a, lam a • v () a = 0 := by
    intro v boolean_component_weight
    induction boolean_component_weight using Submodule.span_induction with
    | mem v boolean_component_weight =>
      obtain ⟨D₀, rfl⟩ := boolean_component_weight
      have h := congrArg K₀.val (hD D₀)
      simp only [Algebra.smul_def, map_sum, map_mul, AlgHom.commutes, map_zero] at h ⊢
      exact h
    | zero => simp
    | add v w _ _ boolean_component_weight hw => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, boolean_component_weight, hw, add_zero]
    | smul c v _ boolean_component_weight =>
      have h : ∑ a, lam a • (c • v) () a = c * ∑ a, lam a • v () a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
        ring
      rw [h, boolean_component_weight, mul_zero]
  have hmem := (S.derivation_span_characterization K₀.val (fun _ : Unit => P₀) fun _ => S.derivation_component D (R • P)).1
    ⟨D, fun _ => by rw [is_unit_preserved_under_ring_map]⟩
  have h : ∑ a, lam a • S.derivation_component D (R • P) a = 0 := key _ hmem
  have hsplit : ∑ a, lam a • S.derivation_component D (R • P) a = (R : K) * ∑ a, lam a • S.derivation_component D P a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : S.derivation_component D (R • P) a = (R : K) * S.derivation_component D P a := by
      rw [derivation_smul_nat_effective_nullstellensatz_2, Pi.smul_apply, nsmul_eq_mul]
    rw [h2, Algebra.smul_def, Algebra.smul_def]
    ring
  rw [hsplit] at h
  exact (mul_eq_zero.1 h).resolve_left r_nonneg

end valuation_height_bounds_4.derivation_height_main
