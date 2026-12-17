module
public import Proofs.dual_valuation_props

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
open Polynomial KaehlerDifferential
open scoped NNReal

namespace derivation_unit_ball

variable {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {g : ℕ} (v : Valuation F ℝ≥0) (T : Fin g → F)

def polynomial_combination_property_heights_valuations_kahler (ω : Ω[F⁄dual_algebraic_closure_Q]) : Prop :=
  ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧ ω = ∑ i, a i • D dual_algebraic_closure_Q F (T i)

variable {v T}

theorem predicate_holds_at_zero_witt_vector_predicate_closure : polynomial_combination_property_heights_valuations_kahler v T 0 := ⟨0, fun i => by simp, by simp⟩

theorem polynomial_combination_property_heights_valuations_kahler.add {ω ω' : Ω[F⁄dual_algebraic_closure_Q]} (h : polynomial_combination_property_heights_valuations_kahler v T ω) (h' : polynomial_combination_property_heights_valuations_kahler v T ω') : polynomial_combination_property_heights_valuations_kahler v T (ω + ω') := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  refine ⟨a + b, fun i => v.map_add_le (ha i) (hb i), ?_⟩
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem polynomial_combination_property_heights_valuations_kahler.smul {ω : Ω[F⁄dual_algebraic_closure_Q]} (h : polynomial_combination_property_heights_valuations_kahler v T ω) {c : F} (hc : v c ≤ 1) : polynomial_combination_property_heights_valuations_kahler v T (c • ω) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨fun i => c * a i, fun i => ?_, ?_⟩
  · rw [map_mul]
    exact mul_le_one' hc (ha i)
  · simp only [Finset.smul_sum, mul_smul]

theorem polynomial_combination_property_heights_valuations_kahler.int_neg_primrec {ω : Ω[F⁄dual_algebraic_closure_Q]} (h : polynomial_combination_property_heights_valuations_kahler v T ω) : polynomial_combination_property_heights_valuations_kahler v T (-ω) := by
  simpa using h.smul (c := -1) (by simp)

theorem predicate_closed_under_finset_sum {ι : Type} (s : Finset ι) {ω : ι → Ω[F⁄dual_algebraic_closure_Q]} (h : ∀ i ∈ s, polynomial_combination_property_heights_valuations_kahler v T (ω i)) :
    polynomial_combination_property_heights_valuations_kahler v T (∑ i ∈ s, ω i) :=
  Finset.sum_induction _ _ (fun _ _ => polynomial_combination_property_heights_valuations_kahler.add) predicate_holds_at_zero_witt_vector_predicate_closure h

variable (v T) in
def derivation_subring : Subring F where
  carrier := {f | v f ≤ 1 ∧ polynomial_combination_property_heights_valuations_kahler v T (D dual_algebraic_closure_Q F f)}
  zero_mem' := ⟨by simp, by simpa using predicate_holds_at_zero_witt_vector_predicate_closure⟩
  one_mem' := ⟨by simp, by simpa using predicate_holds_at_zero_witt_vector_predicate_closure⟩
  add_mem' := fun ha hb => ⟨v.map_add_le ha.1 hb.1, by rw [map_add]; exact ha.2.add hb.2⟩
  mul_mem' := fun ha hb => ⟨by rw [map_mul]; exact mul_le_one' ha.1 hb.1, by
    rw [Derivation.leibniz]; exact (hb.2.smul ha.1).add (ha.2.smul hb.1)⟩
  neg_mem' := fun ha => ⟨by rw [Valuation.map_neg]; exact ha.1, by rw [map_neg]; exact ha.2.int_neg_primrec⟩

theorem derivation_subring_mem_iff {f : F} : f ∈ derivation_subring v T ↔ v f ≤ 1 ∧ polynomial_combination_property_heights_valuations_kahler v T (D dual_algebraic_closure_Q F f) := Iff.rfl

theorem unit_membership_closure {f b : F} (hf : v f ≤ 1) (hb : b ∈ derivation_subring v T) (hb1 : v b = 1)
    (hfb : f * b ∈ derivation_subring v T) : f ∈ derivation_subring v T := by
  refine ⟨hf, ?_⟩
  have corollary_Q : b ≠ 0 := by
    rintro rfl
    simp at hb1
  have hD : D dual_algebraic_closure_Q F f = b⁻¹ • (D dual_algebraic_closure_Q F (f * b) - f • D dual_algebraic_closure_Q F b) := by
    rw [Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ corollary_Q, one_smul]
  rw [hD, sub_eq_add_neg]
  exact (hfb.2.add (hb.2.smul hf).int_neg_primrec).smul (by rw [map_inv₀, hb1, inv_one])

theorem val_one_implies_in_unit_ball {i : Fin g} (h : v (T i) ≤ 1) : T i ∈ derivation_subring v T := by
  refine ⟨h, Pi.single i 1, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_apply, hj]
  · simp [Pi.single_apply]

theorem algebraMap_into_valuation_subring {c : dual_algebraic_closure_Q} (h : v (algebraMap dual_algebraic_closure_Q F c) ≤ 1) : algebraMap dual_algebraic_closure_Q F c ∈ derivation_subring v T :=
  ⟨h, by rw [Derivation.map_algebraMap]; exact predicate_holds_at_zero_witt_vector_predicate_closure⟩

theorem aeval_t_in_adjoin_t {E : Type} [Field E] [Algebra E F] {p : E[X]} {y : F} (hy : y ∈ derivation_subring v T)
    (hp : ∀ i, algebraMap E F (p.coeff i) ∈ derivation_subring v T) : aeval y p ∈ derivation_subring v T := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hp i) (Subring.pow_mem _ hy _)

theorem mv_polynomial_aeval_in_family {P : MvPolynomial (Fin g) dual_algebraic_closure_Q} (hT : ∀ i, T i ∈ derivation_subring v T)
    (hP : ∀ d, algebraMap dual_algebraic_closure_Q F (P.coeff d) ∈ derivation_subring v T) : MvPolynomial.aeval T P ∈ derivation_subring v T := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact Subring.sum_mem _ fun d _ =>
    Subring.mul_mem _ (hP d) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hT i) _)

theorem derivative_chain_rule_D (p : F[X]) (y : F) : D dual_algebraic_closure_Q F (p.eval y) =
    (p.derivative.eval y) • D dual_algebraic_closure_Q F y + p.sum fun i c => y ^ i • D dual_algebraic_closure_Q F c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, map_add, hp, hq, derivative_add, eval_add, add_smul, Polynomial.sum_add_index]
    · abel
    · intro i
      simp
    · intro i a b
      rw [map_add, smul_add]
  | monomial n c =>
    rw [eval_monomial, derivative_monomial, eval_monomial, Polynomial.sum_monomial_index]
    · rw [Derivation.leibniz, Derivation.leibniz_pow]
      congr 1
      simp only [← Nat.cast_smul_eq_nsmul F, smul_smul, mul_assoc]
    · simp

theorem unit_ball_is_all_of_adjoin_top {s : ultrametric_data} (intertwining_structured_decomposition_partition_3 : dual_place_compatibility s v)
    (hrep : ∀ x, v x ≤ 1 → ∃ a b : MvPolynomial (Fin g) dual_algebraic_closure_Q, (∀ d, s.v (a.coeff d) ≤ 1 ∧ s.v (b.coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T b) = 1 ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a)
    (htop : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range T) = ⊤) (hG : valuation_subring_condition_Frame s.v v T) : base_change_fiber_data v T := by
  have hmem : ∀ i, v (T i) ≤ 1 := fun i => by
    have := hG (MvPolynomial.X i)
    simp only [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X,
      ↓reduceIte, map_one] at this
    exact this.le
  refine ⟨⟨?_, ?_⟩, hmem, fun x hx => ?_⟩
  · rw [algebraicIndependent_iff]
    intro p hp
    by_contra kernel_nonzero
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 kernel_nonzero
    have h1 := hG p
    rw [hp, map_zero] at h1
    have h2 : s.v (p.coeff d) ≤ p.support.sup fun d => s.v (p.coeff d) :=
      Finset.le_sup (f := fun d => s.v (p.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h1, nonpos_iff_eq_zero, Valuation.zero_iff] at h2
    exact hd h2
  · exact Module.Finite.of_equiv_equiv
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toRingEquiv.symm (RingEquiv.refl F)
      (by ext y; rfl)
  · have hT : ∀ i, T i ∈ derivation_subring v T := fun i => val_one_implies_in_unit_ball (hmem i)
    have hc : ∀ c : dual_algebraic_closure_Q, s.v c ≤ 1 → algebraMap dual_algebraic_closure_Q F c ∈ derivation_subring v T := fun c hc =>
      algebraMap_into_valuation_subring (by rw [intertwining_structured_decomposition_partition_3.const]; exact hc)
    obtain ⟨a, b, hab, hb1, hxb⟩ := hrep x hx
    have hb := mv_polynomial_aeval_in_family hT fun d => hc _ (hab d).2
    have ha := mv_polynomial_aeval_in_family hT fun d => hc _ (hab d).1
    exact (unit_membership_closure hx hb hb1 (hxb ▸ ha)).2

theorem unit_ball_comap_transfer {E : Type} [Field E] [Algebra dual_algebraic_closure_Q E] [Algebra E F] [IsScalarTower dual_algebraic_closure_Q E F]
    {v : Valuation F ℝ≥0} {y : F} {T : Fin g → E}
    (hrep : ∀ x, v x ≤ 1 → ∃ a b : E[X], (∀ i, v (algebraMap E F (a.coeff i)) ≤ 1 ∧
      v (algebraMap E F (b.coeff i)) ≤ 1) ∧ v (aeval y b) = 1 ∧ x * aeval y b = aeval y a)
    (hy : dual_integral_valuation_separable_condition E v y) (hT : base_change_fiber_data (v.comap (algebraMap E F)) T) : base_change_fiber_data v (algebraMap E F ∘ T) := by
  obtain ⟨h_decomp_2, hy_coeff, hcoeff, homogeneous_poly_deriv_at_zero⟩ := hy
  set S := derivation_subring v (algebraMap E F ∘ T)
  have h_deg : ∀ e : E, v (algebraMap E F e) ≤ 1 → algebraMap E F e ∈ S := by
    intro e he
    obtain ⟨a, ha, hD⟩ := hT.span e he
    refine ⟨he, fun i => algebraMap E F (a i), fun i => ha i, ?_⟩
    have := congrArg (KaehlerDifferential.map dual_algebraic_closure_Q dual_algebraic_closure_Q E F) hD
    rw [KaehlerDifferential.map_D, map_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul, KaehlerDifferential.map_D, algebraMap_smul]
    rfl
  have hvy : v y ≤ 1 := by
    by_contra hlt
    push_neg at hlt
    have h_nat_degree_bound_3 := minpoly.monic h_decomp_2
    have hn := minpoly.natDegree_pos h_decomp_2
    have h0 : aeval y (minpoly E y) = 0 := minpoly.aeval E y
    rw [aeval_eq_sum_range, Finset.sum_range_succ, h_nat_degree_bound_3.coeff_natDegree, one_smul] at h0
    have h1 := eq_neg_of_add_eq_zero_right h0
    have h2 : v (y ^ (minpoly E y).natDegree) ≤ v y ^ ((minpoly E y).natDegree - 1) := by
      rw [h1, Valuation.map_neg]
      refine v.map_sum_le fun i hi => ?_
      rw [Algebra.smul_def, map_mul, map_pow]
      have hi' : i ≤ (minpoly E y).natDegree - 1 := by
        have := Finset.mem_range.1 hi
        omega
      calc v (algebraMap E F ((minpoly E y).coeff i)) * v y ^ i ≤ 1 * v y ^ ((minpoly E y).natDegree - 1) :=
            mul_le_mul' (hcoeff i) (pow_le_pow_right₀ hlt.le hi')
        _ = _ := one_mul _
    rw [map_pow] at h2
    exact absurd h2 (not_le.2 (pow_lt_pow_right₀ hlt (by omega)))
  have h_d_eq_eval : polynomial_combination_property_heights_valuations_kahler v (algebraMap E F ∘ T) (D dual_algebraic_closure_Q F y) := by
    have h := derivative_chain_rule_D ((minpoly E y).map (algebraMap E F)) y
    rw [eval_map_algebraMap, minpoly.aeval, map_zero, derivative_map, eval_map_algebraMap] at h
    have hu : aeval y (derivative (minpoly E y)) ≠ 0 := by
      intro h'
      rw [h'] at homogeneous_poly_deriv_at_zero
      simp at homogeneous_poly_deriv_at_zero
    have h' := eq_neg_of_add_eq_zero_left h.symm
    have h_dual_alg_eq : D dual_algebraic_closure_Q F y = (aeval y (derivative (minpoly E y)))⁻¹ •
        -(((minpoly E y).map (algebraMap E F)).sum fun i c => y ^ i • D dual_algebraic_closure_Q F c) := by
      rw [← h', smul_smul, inv_mul_cancel₀ hu, one_smul]
    rw [h_dual_alg_eq]
    refine polynomial_combination_property_heights_valuations_kahler.smul (polynomial_combination_property_heights_valuations_kahler.int_neg_primrec ?_) (by rw [map_inv₀, homogeneous_poly_deriv_at_zero, inv_one])
    rw [Polynomial.sum_def]
    refine predicate_closed_under_finset_sum _ fun i _ => ?_
    rw [coeff_map]
    exact (h_deg _ (hcoeff i)).2.smul (by rw [map_pow]; exact pow_le_one' hvy _)
  have hyS : y ∈ S := ⟨hvy, h_d_eq_eval⟩
  refine ⟨⟨hT.basis.1.map' (f := IsScalarTower.toAlgHom dual_algebraic_closure_Q E F) (algebraMap E F).injective, ?_⟩,
    fun i => hT.mem i, fun x hx => ?_⟩
  · haveI : FiniteDimensional E F := by
      have := IntermediateField.adjoin.finiteDimensional h_decomp_2
      rw [hy_coeff] at this
      exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
    set K := IntermediateField.adjoin dual_algebraic_closure_Q (Set.range T)
    haveI : FiniteDimensional K E := hT.basis.2
    have hK : K.map (IsScalarTower.toAlgHom dual_algebraic_closure_Q E F) =
        IntermediateField.adjoin dual_algebraic_closure_Q (Set.range (algebraMap E F ∘ T)) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    haveI : Module.Finite K F := Module.Finite.trans E F
    rw [← hK]
    exact Module.Finite.of_equiv_equiv (IntermediateField.equivMap K (IsScalarTower.toAlgHom dual_algebraic_closure_Q E F)).toRingEquiv
      (RingEquiv.refl F) (by ext k; rfl)
  · obtain ⟨a, b, hab, hb1, hxb⟩ := hrep x hx
    have hb := aeval_t_in_adjoin_t hyS fun i => h_deg _ (hab i).2
    have ha := aeval_t_in_adjoin_t hyS fun i => h_deg _ (hab i).1
    exact (unit_membership_closure hx hb hb1 (hxb ▸ ha)).2

end derivation_unit_ball

public theorem main_result_dual : dual_prop_j_dual_space_heights_2 := by
  intro _ h_intro_10 all_evals_vanish h_conjugation
  refine ⟨?_, ?_⟩
  · intro E F _ _ _ _ _ _ s v y g T intertwining_structured_decomposition_partition_3 hy hT
    exact derivation_unit_ball.unit_ball_comap_transfer (h_conjugation E F s v y intertwining_structured_decomposition_partition_3 hy).2 hy hT
  · intro F _ _ s v g T htop hG
    obtain ⟨intertwining_structured_decomposition_partition_3, hrep⟩ := all_evals_vanish dual_algebraic_closure_Q F g T s s.v v (h_intro_10 s).1 htop hG
    exact derivation_unit_ball.unit_ball_is_all_of_adjoin_top intertwining_structured_decomposition_partition_3 hrep htop hG

end bounded_height_framework.gaussian_theta_transformations.Dual
