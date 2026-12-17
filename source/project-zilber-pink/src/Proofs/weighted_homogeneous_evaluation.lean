import Proofs.integrally_closed_subalgebra

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.W.weighted_homogeneous_constructions
open MvPolynomial Matrix

section
variable {A σ : Type} (Y : Set A) (w : σ → ℕ) (z : A → σ → ℂ)
def span_membership_set : MvPolynomial σ ℂ →ₐ[ℂ] (Y → Polynomial ℂ) := aeval fun o y => Polynomial.X ^ w o * Polynomial.C (z y o)
theorem aeval_homogeneous_X_substitution {P : MvPolynomial σ ℂ} {j : ℕ} (h : IsWeightedHomogeneous w P j) (y : Y) :
    span_membership_set Y w z P y = Polynomial.X ^ j * Polynomial.C (eval (z y) P) := by
  refine (comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ : Y => Polynomial ℂ) y) P).trans ?_
  refine (scaled_power_adjoin_integral.scaling (algebraMap ℂ (Polynomial ℂ)) h Polynomial.X fun o => Polynomial.C (z y o)).trans (congrArg _ ?_)
  exact (comp_aeval_apply (z y) (Algebra.ofId ℂ (Polynomial ℂ)) P).symm
theorem co_set_is_cone (P : MvPolynomial σ ℂ) (y : Y) (j : ℕ) :
    (span_membership_set Y w z P y).coeff j = eval (z y) (weightedHomogeneousComponent w j P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial μ c =>
    have h := isWeightedHomogeneous_monomial w μ c rfl
    rw [aeval_homogeneous_X_substitution Y w z h, weightedHomogeneousComponent_of_mem (n := Finsupp.weight w μ) h, Polynomial.coeff_mul_C,
      Polynomial.coeff_X_pow]
    split_ifs <;> simp
  | add p q hp hq => simp only [map_add, Pi.add_apply, Polynomial.coeff_add, hp, hq]
theorem eval_weighted_homogeneous_substitution {τ : Type} {w' : τ → ℕ} {g : τ → MvPolynomial σ ℂ} (hg : ∀ o, IsWeightedHomogeneous w (g o) (w' o))
    (H : MvPolynomial τ ℂ) : span_membership_set Y w z (aeval g H) = span_membership_set Y w' (fun y o => eval (z y) (g o)) H := by
  have e : (fun o => span_membership_set Y w z (g o)) = fun o (y : Y) => Polynomial.X ^ w' o * Polynomial.C (eval (z y) (g o)) := by
    funext o y
    exact aeval_homogeneous_X_substitution Y w z (hg o) y
  rw [comp_aeval_apply, e]
  rfl
theorem exists_bounded_degree_nonzero_coeff (P : MvPolynomial σ ℂ) (h : span_membership_set Y w z P ≠ 0) :
    ∃ j, (∀ y, (span_membership_set Y w z P y).natDegree ≤ j) ∧ ∃ y, (span_membership_set Y w z P y).coeff j ≠ 0 := by
  have hb : BddAbove {j | ∃ y, (span_membership_set Y w z P y).coeff j ≠ 0} := ⟨weightedTotalDegree w P, by
    rintro j ⟨y, hy⟩
    by_contra hn
    rw [co_set_is_cone, weightedHomogeneousComponent_eq_zero _ _ (not_le.1 hn)] at hy
    exact hy (map_zero _)⟩
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h
  have kernel_nonzero : Set.Nonempty {j | ∃ y, (span_membership_set Y w z P y).coeff j ≠ 0} := ⟨_, y, Polynomial.leadingCoeff_ne_zero.2 hy⟩
  have hm := Nat.sSup_mem kernel_nonzero hb
  exact ⟨_, fun y' => Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m hm => by_contra fun hn =>
    absurd (le_csSup hb ⟨y', hn⟩) (not_le.2 hm), hm⟩
def irreducible_set_property : Prop := ∀ j j' P P', IsWeightedHomogeneous w P j → IsWeightedHomogeneous w P' j' → (∀ y ∈ Y, eval (z y) (P * P') = 0) →
    (∀ y ∈ Y, eval (z y) P = 0) ∨ ∀ y ∈ Y, eval (z y) P' = 0
def filtered_ring_structure_witt_verschiebung_filtration (e Δ : ℕ) : Prop := ∀ j n (P : Fin n → MvPolynomial σ ℂ), (∀ i, IsWeightedHomogeneous w (P i) j) →
    LinearIndependent ℂ (fun i (y : Y) => eval (z y) (P i)) → n ≤ Δ * (j + 1) ^ e
variable {Y w z} {e Δ : ℕ}
theorem affine_set (h : irreducible_set_property Y w z) (hY : Y.Nonempty) : IsDomain (span_membership_set Y w z).range := by
  have := hY.to_subtype
  have : NoZeroDivisors (span_membership_set Y w z).range := ⟨by
    rintro ⟨_, P, rfl⟩ ⟨_, P', rfl⟩ h0
    by_contra hn
    push Not at hn
    obtain ⟨j, a1, y, a2⟩ := exists_bounded_degree_nonzero_coeff Y w z P fun e => hn.1 (Subtype.ext e)
    obtain ⟨j', bound_iterated, y', k_leq_R_bound⟩ := exists_bounded_degree_nonzero_coeff Y w z P' fun e => hn.2 (Subtype.ext e)
    rw [co_set_is_cone] at a2 k_leq_R_bound
    refine (h j j' _ _ (weightedHomogeneousComponent_isWeightedHomogeneous j P)
      (weightedHomogeneousComponent_isWeightedHomogeneous j' P') fun x hx => ?_).elim (fun e => a2 (e _ y.2)) fun e => k_leq_R_bound (e _ y'.2)
    have h1 : span_membership_set Y w z P ⟨x, hx⟩ * span_membership_set Y w z P' ⟨x, hx⟩ = 0 := congrFun (congrArg Subtype.val h0) ⟨x, hx⟩
    have h2 := Polynomial.coeff_mul_add_eq_of_natDegree_le (a1 ⟨x, hx⟩) (bound_iterated ⟨x, hx⟩)
    rw [h1, co_set_is_cone, co_set_is_cone] at h2
    rw [map_mul]
    exact h2.symm⟩
  exact NoZeroDivisors.to_isDomain _

theorem floor_log_theta_inverse_over_f (h : filtered_ring_structure_witt_verschiebung_filtration Y w z e Δ) (k : ℕ) (g : Option (Fin (e + 1)) → MvPolynomial σ ℂ)
    (hg : ∀ o, IsWeightedHomogeneous w (g o) (o.elim k fun _ => 1)) : ∃ F : MvPolynomial (Option (Fin (e + 1))) ℂ, F ≠ 0 ∧
      IsWeightedHomogeneous (fun o : Option (Fin (e + 1)) => o.elim k fun _ => 1) F ((e + 1) * (Δ * (e + 1) ^ e * k)) ∧
      F.degreeOf none ≤ Δ * (e + 1) ^ e ∧ span_membership_set Y w z (aeval g F) = 0 := by
  classical
  generalize hn : Δ * (e + 1) ^ e = n
  let μ : Fin (n + 1) × (Fin e → Fin (n * k + 1)) → Option (Fin (e + 1)) →₀ ℕ := fun p => Finsupp.equivFunOnFinite.symm
    fun o => o.elim p.1 (Fin.cons ((e + 1) * (n * k) - (p.1 * k + ∑ i, (p.2 i : ℕ))) fun i => p.2 i)
  have inverse_right_mul_eq_one : Function.Injective μ := fun p q hpq => Prod.ext (Fin.ext (DFunLike.congr_fun hpq none))
    (funext fun i => Fin.ext (DFunLike.congr_fun hpq (some i.succ)))
  have complement_wrt_subalgebra_sup : ∀ p, Finsupp.weight (fun o : Option (Fin (e + 1)) => o.elim k fun _ => 1) (μ p) = (e + 1) * (n * k) := fun p => by
    have h1 : ∑ i, (p.2 i : ℕ) ≤ e * (n * k) :=
      (Finset.sum_le_card_nsmul _ _ (n * k) fun i _ => Nat.lt_succ_iff.1 (p.2 i).2).trans (by simp)
    have h2 : p.1 * k ≤ n * k := Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 p.1.2)
    rw [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_succ]
    simp only [μ, Finsupp.coe_equivFunOnFinite_symm, Option.elim, Fin.cons_zero, Fin.cons_succ, smul_eq_mul, mul_one]
    rw [add_mul e, one_mul]
    omega
  have coordinate_cell : ¬LinearIndependent ℂ fun p (y : Y) => eval (z y) (aeval g (monomial (μ p) (1 : ℂ))) := fun hl => by
    have h1 := h _ _ (fun i => aeval g (monomial (μ ((Fintype.equivFin _).symm i)) (1 : ℂ)))
      (fun i => scaled_power_adjoin_integral.aeval_preserves_weighted_homogeneity_homogeneous_scaling_and_integral_coefficients hg (isWeightedHomogeneous_monomial _ _ _ (complement_wrt_subalgebra_sup _))) (hl.comp _ (Fintype.equivFin _).symm.injective)
    have h2 : Δ * ((e + 1) * (n * k) + 1) ^ e ≤ n * (n * k + 1) ^ e :=
      calc _ ≤ Δ * ((e + 1) * (n * k + 1)) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [mul_add]; omega) _)
        _ = _ := by rw [mul_pow, ← mul_assoc, hn]
    have h3 : 0 < (n * k + 1) ^ e := by positivity
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at h1
    rw [add_mul n] at h1
    omega
  obtain ⟨x, x1, p, c0_prime_bound⟩ := Fintype.not_linearIndependent_iff.1 coordinate_cell
  have hF : IsWeightedHomogeneous (fun o : Option (Fin (e + 1)) => o.elim k fun _ => 1) (∑ p, monomial (μ p) (x p))
      ((e + 1) * (n * k)) := IsWeightedHomogeneous.sum _ _ _ fun p _ => isWeightedHomogeneous_monomial _ _ _ (complement_wrt_subalgebra_sup _)
  refine ⟨∑ p, monomial (μ p) (x p), fun h0 => c0_prime_bound ?_, hF, degreeOf_le_iff.2 fun m hm => ?_, funext fun y => ?_⟩
  · simpa [coeff_sum, coeff_monomial, inverse_right_mul_eq_one.eq_iff] using congrArg (fun P : MvPolynomial _ ℂ => P.coeff (μ p)) h0
  · rw [mem_support_iff, coeff_sum] at hm
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [coeff_monomial] at hq
    rw [← (ite_ne_right_iff.1 hq).1]
    exact Nat.lt_succ_iff.1 q.1.2
  · rw [aeval_homogeneous_X_substitution Y w z (scaled_power_adjoin_integral.aeval_preserves_weighted_homogeneity_homogeneous_scaling_and_integral_coefficients hg hF)]
    have := congrFun x1 y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aeval_monomial, map_one, one_mul, Pi.zero_apply] at this
    simp only [map_sum, aeval_monomial, map_mul, algebraMap_eq, eval_C, this, map_zero, mul_zero, Pi.zero_apply]
end

variable {A κ : Type} [Fintype κ] {Y : Set A} {a : A → ℂ} {b : A → κ → ℂ} {k e Δ Q : ℕ} {B : ℝ}
theorem determinant_weighted_homogeneous {τ σ : Type} (w : σ → ℕ) (M : τ → κ → ℤ) (β : κ → MvPolynomial σ ℂ) (h : ∀ i, IsWeightedHomogeneous w (β i) 1)
    (j : τ) : IsWeightedHomogeneous w (p_lifts_to_ring M β j) 1 := by
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  rw [← map_intCast (C : ℂ →+* MvPolynomial σ ℂ)]
  exact (h i).C_mul _
theorem map_ex_commutes_with {τ R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (φ : F) (M : τ → κ → ℤ)
    (β : κ → R) (j : τ) : φ (p_lifts_to_ring M β j) = p_lifts_to_ring M (fun i => φ (β i)) j := by
  simp [p_lifts_to_ring]

omit [Fintype κ] in
theorem monic_polynomial_root_existence_weighted_homogeneous_constructions (h : Int Y Set.univ k a b) : ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧
    P.eval₂ (span_membership_set Y 1 b).toRingHom (fun y => Polynomial.X ^ k * Polynomial.C (a y)) = 0 := by
  obtain ⟨P, h1, h2, h3⟩ := h
  refine ⟨P, h1, funext fun y => ?_⟩
  have h4 := congrArg (fun c => Polynomial.X ^ (P.natDegree * k) * Polynomial.C c) (h3 y y.2)
  rw [Polynomial.eval₂_eq_sum_range] at h4 ⊢
  simp only [map_sum, Finset.mul_sum, map_zero, mul_zero] at h4
  rw [Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun m hm => ?_) h4
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
  show span_membership_set Y 1 b (P.coeff m) y * (Polynomial.X ^ k * Polynomial.C (a y)) ^ m = _
  rw [aeval_homogeneous_X_substitution Y 1 b (h2 m).1, hd, Nat.add_sub_cancel_left, map_mul, map_pow]
  ring

theorem tower_one_lower_bound (h : theta_function_properties_trace_identities_and_valuation_bounds Y (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ Q B)
    (I : Fin (e + 1) → κ) (hI : is_good_basis Y fun y => b y ∘ I) (hi : Int Y Set.univ k a b) :
    ∃ (M : Fin (e + 1) → κ → ℤ) (n : ℕ) (H : MvPolynomial (Option (Fin (e + 1))) ℂ),
      (∀ j, ∑ i, |M j i| ≤ (2 * (((e + 1) * (Δ * (e + 1) ^ e) : ℕ) + 1)) ^ Fintype.card κ) ∧ n ≤ Δ * (e + 1) ^ e ∧ 0 < n ∧
      IsWeightedHomogeneous (fun o : Option (Fin (e + 1)) => o.elim k fun _ => 1) H (n * k) ∧ (∀ μ ∈ H.support, μ none ≤ n) ∧
      H.coeff (Finsupp.single none n) = 1 ∧ ∀ y ∈ Y, eval (fun o : Option _ => o.elim (a y) (p_lifts_to_ring M (b y))) H = 0 := by
  classical
  have hY : Y.Nonempty := by
    by_contra hn
    exact one_ne_zero (hI 0 1 (isHomogeneous_one _ _) fun y hy => absurd ⟨y, hy⟩ hn)
  have := affine_set h.divisor_x_is_variable hY
  set w : Option κ → ℕ := fun o => o.elim k fun _ => 1
  set z : A → Option κ → ℂ := fun y o => o.elim (a y) (b y)
  let Φ := (span_membership_set Y w z).rangeRestrict
  have hx : ∀ i, IsWeightedHomogeneous w (X (some i) : MvPolynomial _ ℂ) 1 := fun i => isWeightedHomogeneous_X ℂ w (some i)
  have tr : ∀ (M : Fin (e + 1) → κ → ℤ) f F, aeval (fun o : Option _ => o.elim (Φ f) (p_lifts_to_ring M fun i => Φ (X (some i)))) F =
      Φ (aeval (fun o : Option (Fin (e + 1)) => o.elim f (p_lifts_to_ring M fun i => X (some i))) F) := fun M f F => by
    rw [comp_aeval_apply]
    congr 2
    funext o
    cases o
    exacts [rfl, (map_ex_commutes_with Φ _ _ _).symm]
  have transformed_cubic : ∀ (M : Fin (e + 1) → κ → ℤ) f k', IsWeightedHomogeneous w f k' → ∀ o : Option (Fin (e + 1)),
      IsWeightedHomogeneous w (o.elim f (p_lifts_to_ring M fun i => (X (some i) : MvPolynomial _ ℂ))) (o.elim k' fun _ => 1) :=
    fun M f k' hf o => by
      cases o
      exacts [hf, determinant_weighted_homogeneous w M _ hx _]
  obtain ⟨M, m1, double_poly_map⟩ := proj (τ := Fin (e + 1)) (fun i => Φ (X (some i))) ((e + 1) * (Δ * (e + 1) ^ e)) (fun M i => by
    obtain ⟨F, f_i_nonzero, f1, -, f2⟩ := floor_log_theta_inverse_over_f h.deg 1 _ (transformed_cubic M _ 1 (hx i))
    rw [mul_one, show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 from funext fun o => by cases o <;> rfl] at f1
    exact ⟨F, f_i_nonzero, f1, (tr M _ F).trans (Subtype.ext f2)⟩) Finset.univ
  have ind : AlgebraicIndependent ℂ fun j => Φ (X (some (I j))) := algebraicIndependent_iff.2 fun p hp => by
    rw [← comp_aeval_apply] at hp
    have h1 : span_membership_set Y w z (aeval (fun j => X (some (I j))) p) = 0 := congrArg Subtype.val hp
    rw [eval_weighted_homogeneous_substitution Y w z (w' := 1) fun j => hx (I j)] at h1
    ext μ
    have h2 := hI _ _ (weightedHomogeneousComponent_isWeightedHomogeneous (w := 1) (Finsupp.weight 1 μ) p) fun y hy => by
      have := co_set_is_cone Y 1 (fun y j => eval (z y) (X (some (I j)))) p ⟨y, hy⟩ (Finsupp.weight 1 μ)
      rw [h1] at this
      simp only [eval_X] at this
      exact this.symm
    simpa [coeff_weightedHomogeneousComponent] using congrArg (fun P : MvPolynomial _ ℂ => P.coeff μ) h2
  have all : ∀ T : Subalgebra ℂ (span_membership_set Y w z).range, compatible_subring_structure T → (∀ j, p_lifts_to_ring M (fun i => Φ (X (some i))) j ∈ T) → ∀ x, x ∈ T := by
    intro T hT hs x
    have hb := fun i => double_poly_map T hT hs i (Finset.mem_univ i)
    have ha : Φ (X none) ∈ T := by
      obtain ⟨P, p1, p2⟩ := monic_polynomial_root_existence_weighted_homogeneous_constructions hi
      refine hT _ ⟨P.map (aeval fun i => (⟨_, hb i⟩ : T) : MvPolynomial κ ℂ →ₐ[ℂ] T).toRingHom, p1.map _, Subtype.ext ?_⟩
      rw [Polynomial.eval₂_map]
      refine (Polynomial.hom_eval₂ _ _ (span_membership_set Y w z).range.val.toRingHom _).trans (Eq.trans ?_ p2)
      congr 1
      · refine RingHom.ext fun p => DFunLike.congr_fun (algHom_ext (g := span_membership_set Y 1 b)
          (f := (span_membership_set Y w z).range.val.comp (T.val.comp (aeval fun i => (⟨_, hb i⟩ : T)))) fun i => ?_) p
        rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X]
        exact (aeval_X _ (some i)).trans (aeval_X (fun o (y : Y) => Polynomial.X ^ 1 * Polynomial.C (b y o)) i).symm
      · exact aeval_X _ none
    obtain ⟨P, rfl⟩ := (span_membership_set Y w z).rangeRestrict_surjective x
    induction P using MvPolynomial.induction_on with
    | C r => exact (Φ.commutes r).symm ▸ T.algebraMap_mem r
    | add p q hp hq => rw [map_add]; exact T.add_mem hp hq
    | mul_X p o hp => rw [map_mul]; exact T.mul_mem hp (by cases o; exacts [ha, hb _])
  have hg := transformed_cubic M _ k (isWeightedHomogeneous_X ℂ w none)
  obtain ⟨F, f_i_nonzero, -, f1, f2⟩ := floor_log_theta_inverse_over_f h.deg k _ hg
  obtain ⟨n, n1, shift_two, H, h1, h2, h3⟩ := minimal_degree_none_coefficient _ _ ind all _ F f_i_nonzero ((tr M _ F).trans (Subtype.ext f2))
  have h4 := (eval_weighted_homogeneous_substitution Y w z hg H).symm.trans (congrArg Subtype.val ((tr M _ H).symm.trans h3))
  refine ⟨M, n, _, m1, n1.trans f1, shift_two, weightedHomogeneousComponent_isWeightedHomogeneous (n * k) H, fun μ hμ => ?_, ?_,
    fun y hy => ?_⟩
  · rw [support_weightedHomogeneousComponent] at hμ
    exact degreeOf_le_iff.1 h1.le μ (Finset.mem_filter.1 hμ).1
  · rw [coeff_weightedHomogeneousComponent, h2, if_pos (by simp [Finsupp.weight_single])]
  · have h5 := congrArg (fun f => (f ⟨y, hy⟩).coeff (n * k)) h4
    simp only [co_set_is_cone] at h5
    refine Eq.trans ?_ h5
    congr 2
    funext o
    cases o <;> simp [map_ex_commutes_with, z]

theorem small (h : theta_function_properties_trace_identities_and_valuation_bounds Y (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ Q B) (hB : 0 ≤ B)
    (M : Fin (e + 1) → κ → ℤ) (n : ℕ) (H : MvPolynomial (Option (Fin (e + 1))) ℂ) (B₁ : ℝ) (bound_iterated : 0 ≤ B₁)
    (hM : ∀ j, ∑ i, |(M j i : ℝ)| ≤ Real.exp B₁) (hQ : n * k ≤ Q) (n0 : 0 < n)
    (h1 : IsWeightedHomogeneous (fun o : Option (Fin (e + 1)) => o.elim k fun _ => 1) H (n * k))
    (h2 : ∀ μ ∈ H.support, μ none ≤ n) (h3 : H.coeff (Finsupp.single none n) = 1)
    (h4 : ∀ y ∈ Y, eval (fun o : Option _ => o.elim (a y) (p_lifts_to_ring M (b y))) H = 0) (ρ : ℕ) (hρ : (n * k + n + 1) ^ (e + 2) ≤ ρ) :
    ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions (ρ * ((n * k + n : ℕ) * (B₁ + B) + ρ)) d ∧
      structure_ambient_group_axioms Y (ρ + (n * (ρ * ((n * k + n : ℕ) * (B₁ + B) + ρ)) + k * B₁)) k (fun y => d * a y) b ∧
      ∃ G : MvPolynomial (Option (Fin (e + 1))) ℂ, G.support ⊆ H.support ∧ G.coeff (Finsupp.single none n) = d ∧
        (∀ μ, bounded_integral_element_conjecture_hypothesis_coercions (ρ * ((n * k + n : ℕ) * (B₁ + B) + ρ)) (G.coeff μ)) ∧
        ∀ y ∈ Y, eval (fun o : Option _ => o.elim (a y) (p_lifts_to_ring M (b y))) G = 0 := by
  classical
  obtain ⟨S, sY, s1, s2⟩ := h.special_mu_set
  choose! l p_adic_prime_nonzero l1 using s1
  set w' : Option (Fin (e + 1)) → ℕ := fun o => o.elim k fun _ => 1
  let u : A → Option (Fin (e + 1)) → ℂ := fun y o => o.elim (a y) (p_lifts_to_ring M (b y))
  have wt : ∀ μ ∈ H.support, μ none * k + ∑ j, μ (some j) = n * k := fun μ hμ => by
    have := h1 (mem_support_iff.1 hμ)
    simpa [Finsupp.weight_eq_sum, Fintype.sum_option, w'] using this
  have sz : ∀ μ ∈ H.support, ∑ o, μ o ≤ n * k + n := fun μ hμ => by
    have := wt μ hμ
    have := h2 μ hμ
    rw [Fintype.sum_option]; omega
  have cd : H.support.card ≤ ρ := by
    refine le_trans (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (n * k + n + 1))
      (fun μ => (μ : _ → ℕ)) (fun μ hμ => ?_) fun μ _ ν _ h => DFunLike.coe_injective h) (by simpa using hρ)
    exact Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => Finset.mem_range.2 (Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := μ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans (sz μ hμ))))
  let m : S → H.support → ℂ := fun y μ => ∏ o, (l y ^ w' o * u y o) ^ μ.1 o
  let G : (H.support → ℂ) → MvPolynomial (Option (Fin (e + 1))) ℂ := fun v => ∑ μ, monomial μ.1 (v μ)
  have transformed_cubic : ∀ v, IsWeightedHomogeneous w' (G v) (n * k) := fun v => IsWeightedHomogeneous.sum _ _ _ fun μ _ =>
    isWeightedHomogeneous_monomial _ _ _ (h1 (mem_support_iff.1 μ.2))
  have ge : ∀ v x, eval x (G v) = ∑ μ, v μ * ∏ o, x o ^ μ.1 o := fun v x => by
    simp only [G, map_sum, eval_monomial, Finsupp.prod_pow]
  have gl_int_to_matrix_R : ∀ v (y : S), m y ⬝ᵥ v = l y ^ (n * k) * eval (u y) (G v) := fun v y => by
    rw [dotProduct_comm]
    exact (ge v _).symm.trans (scaled_power_adjoin_integral.scaling (RingHom.id ℂ) (transformed_cubic v) _ _)
  have hz : ∀ y μ, bounded_integral_element_conjecture_hypothesis_coercions ((n * k + n : ℕ) * (B₁ + B)) (m y μ) := fun y μ => by
    refine matrix_determinant_and_nullspace.mono (matrix_determinant_and_nullspace.height_prod_le _ _ (fun o => μ.1 o * (B₁ + B)) fun o _ => matrix_determinant_and_nullspace.pow ?_ _) ?_
    · cases o with
      | none => exact matrix_determinant_and_nullspace.mono (l1 y y.2 none) (by linarith)
      | some j =>
        have := matrix_determinant_and_nullspace.linear_combination_of_evaluations Finset.univ (M j) _ (fun i _ => l1 y y.2 (some i)) (hM j)
        simpa [u, w', p_lifts_to_ring, Finset.mul_sum, mul_left_comm] using this
    · rw [← Finset.sum_mul, ← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (sz _ μ.2)) (by linarith)
  let μ₀ : H.support := ⟨Finsupp.single none n, mem_support_iff.2 (h3 ▸ one_ne_zero)⟩
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := matrix_determinant_and_nullspace.one_point_case_split_teichmuller_lift_aggregation (matrix_determinant_and_nullspace.null_space_span_bound_bounded_integral_element _ _ m _ ρ (by positivity) hz ((Submodule.finrank_le _).trans (by simpa using cd))
    (fun μ => H.coeff μ.1) fun y => by
      rw [gl_int_to_matrix_R, show G _ = H from (Finset.sum_coe_sort H.support fun μ => monomial μ (H.coeff μ)).trans H.as_sum.symm,
        h4 y (sY y.2), mul_zero]) (j := μ₀) (h3 ▸ one_ne_zero)
  have ev : ∀ y, eval (fun o : Option κ => o.elim (a y) (b y)) (aeval (fun o : Option (Fin (e + 1)) =>
      o.elim (X none) (p_lifts_to_ring M fun i => (X (some i) : MvPolynomial (Option κ) ℂ))) (G v)) = eval (u y) (G v) := fun y => by
    refine (comp_aeval_apply _ (aeval _) _).trans ?_
    rw [← aeval_eq_eval (u y)]
    congr 2
    funext o
    cases o <;> simp [map_ex_commutes_with, u]
  have indicator_index : ∀ y ∈ Y, eval (u y) (G v) = 0 := fun y hy => by
    rw [← ev]
    refine s2 _ hQ _ (scaled_power_adjoin_integral.aeval_preserves_weighted_homogeneity_homogeneous_scaling_and_integral_coefficients (fun o => ?_) (transformed_cubic v)) (fun x hx => ?_) y hy
    · cases o
      exacts [isWeightedHomogeneous_X ℂ _ none, determinant_weighted_homogeneous _ M _ (fun i => isWeightedHomogeneous_X ℂ _ (some i)) _]
    · rw [ev]
      exact (mul_eq_zero.1 ((gl_int_to_matrix_R v ⟨x, hx⟩).symm.trans (v1 _))).resolve_left (pow_ne_zero _ (p_adic_prime_nonzero x hx))
  have lt : ∀ μ ∈ Finset.univ.erase μ₀, μ.1 none < n := fun μ hμ => lt_of_le_of_ne (h2 _ μ.2) fun e => by
    have := wt _ μ.2
    rw [e, Nat.add_eq_left, Finset.sum_eq_zero_iff] at this
    refine (Finset.mem_erase.1 hμ).1 (Subtype.ext (Finsupp.ext fun o => ?_))
    cases o
    · simp [μ₀, e]
    · simp [μ₀, this]
  have submatrix_2 : ∀ μ : H.support, ∑ j, μ.1 (some j) = (n - μ.1 none) * k := fun μ => by
    have := wt _ μ.2
    rw [Nat.sub_mul]; omega
  have g_at_base : ∀ μ ∉ H.support, (G v).coeff μ = 0 := fun μ hμ => by
    rw [coeff_sum]
    exact Finset.sum_eq_zero fun ν _ => by rw [coeff_monomial, if_neg fun e : ν.1 = μ => hμ (e ▸ ν.2)]
  have g1 : ∀ μ : H.support, (G v).coeff μ.1 = v μ := fun μ => by
    simp only [G, coeff_sum, coeff_monomial, Subtype.val_inj, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  generalize p_adic_instances : (ρ : ℝ) * ((n * k + n : ℕ) * (B₁ + B) + ρ) = B₃ at v2
  have card_le_two_pow_T : 0 ≤ B₃ := by rw [← p_adic_instances]; positivity
  have cast_vec_int_to_rat : ∀ μ : H.support, bounded_integral_element_conjecture_hypothesis_coercions (n * B₃) (v μ * v μ₀ ^ (n - 1 - μ.1 none)) := fun μ => by
    refine matrix_determinant_and_nullspace.mono (matrix_determinant_and_nullspace.mul (v2 μ) (matrix_determinant_and_nullspace.pow (v2 μ₀) _)) ?_
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) card_le_two_pow_T
  refine ⟨v μ₀, v0, v2 _, scaled_power_adjoin_integral.bounded_root_growth_condition Y _ (Real.exp (n * B₃ + k * B₁)) k n _ _ (Finset.univ.erase μ₀) (fun μ => μ.1 none)
    (fun μ => C (v μ * v μ₀ ^ (n - 1 - μ.1 none)) * ∏ j, p_lifts_to_ring M X j ^ μ.1 (some j)) lt (fun μ _ => ⟨?_, ?_⟩) (fun y hy => ?_)
    (Real.exp_pos _).le (fun σ x μ hμ => ?_) ?_, G v, fun μ hμ => by_contra fun hn => mem_support_iff.1 hμ (g_at_base μ hn), g1 μ₀,
    fun μ => by
      by_cases hμ : μ ∈ H.support
      · exact (g1 ⟨μ, hμ⟩).symm ▸ v2 _
      · exact (g_at_base μ hμ).symm ▸ matrix_determinant_and_nullspace.integrable_zero_2, indicator_index⟩
  · rw [← submatrix_2]
    refine IsHomogeneous.C_mul (IsHomogeneous.prod _ _ _ fun j _ => ?_) _
    simpa using IsHomogeneous.pow (determinant_weighted_homogeneous 1 M X (fun i => isHomogeneous_X ℂ i) j) (μ.1 (some j))
  · exact mul_mem (scaled_power_adjoin_integral.constant_integral_coeff (cast_vec_int_to_rat μ).1) (prod_mem fun j _ => pow_mem (sum_mem fun i _ =>
      mul_mem (intCast_mem _ _) (scaled_power_adjoin_integral.approx_mul_X i)) _)
  · have h5 := congrArg (v μ₀ ^ (n - 1) * ·) (indicator_index y hy)
    simp only [ge, mul_zero] at h5
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ₀), mul_add, Finset.mul_sum] at h5
    refine Eq.trans (congrArg₂ _ ?_ (Finset.sum_congr rfl fun μ hμ => ?_)) h5
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
      have : ∏ o, u y o ^ μ₀.1 o = a y ^ (n' + 1) := by simp [μ₀, u, Fintype.prod_option]
      rw [this, Nat.succ_sub_one, Nat.succ_eq_add_one]
      ring
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_sub_one_of_lt (lt μ hμ))
      simp only [map_mul, eval_C, map_prod, map_pow, map_ex_commutes_with, eval_X, Fintype.prod_option, u, Option.elim, hd,
        Nat.add_sub_cancel_left]
      ring
  · have h5 : ∀ j, ‖eval₂Hom σ.toRingHom x (p_lifts_to_ring M X j)‖ ≤ Real.exp B₁ * ‖x‖ := fun j => by
      rw [map_ex_commutes_with, p_lifts_to_ring]
      refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hM j) (norm_nonneg _)))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Complex.norm_intCast, eval₂Hom_X']
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (abs_nonneg _)
    rw [map_mul, eval₂Hom_C, map_prod, norm_mul, norm_prod, Real.exp_add, mul_assoc, mul_pow, Real.exp_nat_mul B₁,
      ← mul_pow (Real.exp B₁), ← pow_mul, mul_comm k, ← submatrix_2, ← Finset.prod_pow_eq_pow_sum]
    refine mul_le_mul (((cast_vec_int_to_rat μ).2 σ).trans (le_self_pow₀ (Real.one_le_exp (by positivity)) (by have := lt μ hμ; omega)))
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_) (by positivity) (by positivity)
    rw [map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h5 j) _
  · rw [Real.exp_add ρ]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (Real.add_one_le_exp _)) (Real.exp_pos _).le
    have : (Finset.univ.erase μ₀).card ≤ ρ := Finset.card_erase_le.trans (by simpa using cd)
    exact_mod_cast Nat.succ_le_succ this

omit [Fintype κ] in
theorem dim_monotone_in_subspace {κ : Type} [Fintype κ] {b : A → κ → ℂ} {B' : ℝ} (h : structure_ambient_group_axioms Y B k a b) (hB : B ≤ B') : structure_ambient_group_axioms Y B' k a b := by
  obtain ⟨P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := h
  exact ⟨P, p1, p2, two_pow_le_ack_three, fun σ x t ht => (pow_four_le_two_pow σ x t ht).trans (by gcongr)⟩

theorem rational_num_bound (W ρ N n k B B₁ : ℝ) (e : ℕ) (w : 2 ≤ W) (height_zero_real : 0 ≤ ρ) (index_three : 0 ≤ B) (bound_iterated : 0 ≤ B₁) (triangular_action_conditions : 0 ≤ N) (n1 : 1 ≤ n) (kappa_injective : 0 ≤ k)
    (hρ : ρ ≤ W ^ (e + 2)) (hN : N ≤ W) (hn : n ≤ W) (hk : k ≤ W) (hB : B ≤ W) (hB₁ : B₁ ≤ W ^ 2) :
    ρ * (N * (B₁ + B) + ρ) ≤ W ^ (2 * e + 10) ∧ ρ + (n * (ρ * (N * (B₁ + B) + ρ)) + k * B₁) ≤ W ^ (2 * e + 10) := by
  have up : ∀ i j : ℕ, i ≤ j → W ^ i ≤ W ^ j := fun i j h => pow_le_pow_right₀ (by linarith) h
  have ad : ∀ (x y : ℝ) (i j m : ℕ), x ≤ W ^ i → y ≤ W ^ j → i ≤ m → j ≤ m → x + y ≤ W ^ (m + 1) := fun x y i j m hx hy hi hj => by
    have := up i m hi
    have := up j m hj
    have : 0 ≤ W ^ m := by positivity
    rw [pow_succ]; nlinarith
  have weight_div_mul_left : ∀ (x y : ℝ) (i j : ℕ), x ≤ W ^ i → y ≤ W ^ j → 0 ≤ y → x * y ≤ W ^ (i + j) := fun x y i j hx hy h0 => by
    rw [pow_add]; exact mul_le_mul hx hy h0 (by positivity)
  rw [← pow_one W] at hN hn hk hB
  have h1 := weight_div_mul_left _ _ _ _ hρ (ad _ _ _ _ (e + 4) (weight_div_mul_left _ _ _ _ hN (ad _ _ _ _ 2 hB₁ hB le_rfl (by omega)) (by positivity)) hρ
    (by omega) (by omega)) (by positivity)
  exact ⟨h1.trans (up _ _ (by omega)), ad _ _ _ _ (2 * e + 9) hρ (ad _ _ _ _ (2 * e + 8) (weight_div_mul_left _ _ _ _ hn h1 (by positivity))
    (weight_div_mul_left _ _ _ _ hk hB₁ bound_iterated) (by omega) (by omega)) (by omega) le_rfl⟩

theorem rel : definable_lattice_transfer := by
  refine fun e => ⟨((e + 1) ^ (e + 1) + 3) * (2 * e + 10), fun A κ _ Y a b k Δ B hB h ⟨I, hI⟩ hi => ?_⟩
  obtain ⟨M, n, H, m1, n1, n0, h1, h2, h3, h4⟩ := tower_one_lower_bound h I hI hi
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  generalize hδ : (e + 1) * (Δ * (e + 1) ^ e) = δ at m1
  have d0 : n ≤ δ := n1.trans (hδ ▸ Nat.le_mul_of_pos_left _ (by omega))
  have d1 : δ + 1 ≤ (Δ + k + 2) ^ (E + 1) := by
    have : E < (Δ + k + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : (δ + 1) * (k + 2) ≤ (Δ + k + 2) ^ (E + 3) :=
    (Nat.mul_le_mul d1 (by omega : k + 2 ≤ Δ + k + 2)).trans (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have d3 : n * k + n + 1 ≤ (δ + 1) * (k + 2) := by nlinarith [Nat.mul_le_mul_right k d0]
  obtain ⟨d, D4_vec_mul_injective, complex_sum_bounded_by, derivation_six_is_zero, -⟩ := small h hB M n H (Fintype.card κ * (2 * (δ + 1))) (by positivity) (fun j => by
    rw [Real.exp_nat_mul]
    refine le_trans (by exact_mod_cast m1 j) (pow_le_pow_left₀ (a := 2 * ((δ : ℝ) + 1)) (by positivity) ?_ _)
    linarith [Real.add_one_le_exp (2 * ((δ : ℝ) + 1))])
    (le_trans (by omega) (d2.trans (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))))) n0 h1 h2 h3 h4 _ le_rfl
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have kappa_injective : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have zero_pos_def : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  rw [pow_mul]
  have w_of_EE_identity : (Δ + k + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) :=
    le_self_pow₀ (by linarith) (by omega)
  have w_of_WEx_identity : ∀ x : ℕ, x ≤ (δ + 1) * (k + 2) → (x : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) := fun x hx =>
    le_trans (by exact_mod_cast hx.trans d2) (pow_le_pow_left₀ (a := (Δ + k + 2 : ℝ)) (by positivity) (by linarith) _)
  generalize (Δ + k + Fintype.card κ + B + 2 : ℝ) ^ (E + 3) = W at w_of_EE_identity w_of_WEx_identity ⊢
  obtain ⟨r1, r2⟩ := rational_num_bound W ((n * k + n + 1) ^ (e + 2) : ℕ) (n * k + n : ℕ) n k B (Fintype.card κ * (2 * (δ + 1))) e (by linarith)
    (by positivity) hB (by positivity) (by positivity) (by exact_mod_cast n0) kappa_injective
    (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) (w_of_WEx_identity _ d3) _) (w_of_WEx_identity _ (by omega)) (w_of_WEx_identity _ (by omega))
    (by linarith) (by linarith) (by
      rw [sq]
      exact mul_le_mul (by linarith) (by exact_mod_cast w_of_WEx_identity (2 * (δ + 1)) (by nlinarith)) (by positivity) (by linarith))
  exact ⟨d, D4_vec_mul_injective, matrix_determinant_and_nullspace.mono complex_sum_bounded_by r1, dim_monotone_in_subspace derivation_six_is_zero r2⟩

end almost_complex_lattice_automorphic.W.weighted_homogeneous_constructions
