import Proofs.place_height_cone_fundamentals

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone.option_equiv_degree_valuation
open MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

variable {n : ℕ}

private theorem option_map_eval_identity {R : Type} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) (y : R) :
    ((optionEquivLeft ℤ (Fin n) H).map (aeval u).toRingHom).eval y = aeval (fun o => o.elim y u) H := by
  simp only [AlgHom.toRingHom_eq_coe]
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem aeval_ring_hom_comp_option_equiv_degree_valuation {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (u : Fin n → R) :
    ρ.comp (aeval (R := ℤ) u).toRingHom = (aeval (R := ℤ) (ρ ∘ u)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; simp

private theorem optionEquiv_coeff {s : ℕ} {H : MvPolynomial (Option (Fin n)) ℤ} (hH : bounded_height_number_field_structure s H) (k : ℕ) :
    bounded_height_number_field_structure s ((optionEquivLeft ℤ (Fin n) H).coeff k) := by
  classical
  set P := (optionEquivLeft ℤ (Fin n) H).coeff k with hP
  have hmem : ∀ m ∈ P.support, Finsupp.optionElim k m ∈ H.support := fun m hm =>
    (MvPolynomial.mem_support_coeff_optionEquivLeft ℤ).1 hm
  have hcoeff : ∀ m, P.coeff m = H.coeff (Finsupp.optionElim k m) := fun m =>
    MvPolynomial.optionEquivLeft_coeff_coeff ℤ H k m
  have hinj : Function.Injective (Finsupp.optionElim (α := Fin n) (M := ℕ) k) := by
    intro m m' h
    ext i
    have := congrArg (fun f => f (some i)) h
    simpa using this
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ hH.1
    apply Finset.sup_le
    intro m hm
    refine le_trans ?_ (MvPolynomial.le_totalDegree (hmem m hm))
    rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.some_optionElim]
    exact Nat.le_add_left _ _
  · refine le_trans ?_ hH.2
    calc ∑ m ∈ P.support, (P.coeff m).natAbs
        = ∑ a ∈ P.support.image (Finsupp.optionElim k), (H.coeff a).natAbs := by
          rw [Finset.sum_image (fun x _ y _ h => hinj h)]
          simp [hcoeff]
      _ ≤ ∑ a ∈ H.support, (H.coeff a).natAbs := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro a ha
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ha
            exact hmem m hm
          · intros
            exact Nat.zero_le _

private theorem option_equiv_leading_coeff_nonzero {M : Type} [CommRing M] {s : ℕ} {t : Fin n → M}
    (ht : ¬ bounded_algebraic_dependence s t) {H : MvPolynomial (Option (Fin n)) ℤ} (hH : bounded_height_number_field_structure s H)
    (hp : optionEquivLeft ℤ (Fin n) H ≠ 0) : aeval t (optionEquivLeft ℤ (Fin n) H).leadingCoeff ≠ 0 :=
  fun h => ht ⟨_, Polynomial.leadingCoeff_ne_zero.2 hp, optionEquiv_coeff hH _, h⟩

private theorem option_equiv_nat_degree_le {s : ℕ} {H : MvPolynomial (Option (Fin n)) ℤ} (hH : bounded_height_number_field_structure s H) :
    (optionEquivLeft ℤ (Fin n) H).natDegree ≤ s := by
  rw [MvPolynomial.natDegree_optionEquivLeft]
  exact (MvPolynomial.degreeOf_le_totalDegree H none).trans hH.1

private theorem val_agrees_with_phi_height_bound_roth_theorem_2 {K M : Type} [Field K] [Field M] (z : ring_hom_data K M) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  unfold ring_hom_data.val
  simp [h]

private theorem valuation_zero_at_zero_valuation_residue_field_approximation {K M : Type} [Field K] [Field M] (z : ring_hom_data K M) : z.val 0 = 0 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z z.A.zero_mem]
  exact z.φ.map_zero

theorem minimal_polynomial_existence_option_equiv_degree_valuation {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {n s : ℕ} (t : Fin n → F)
    (ht : ¬ bounded_algebraic_dependence s t) (v : Ω) (frame_derivative_formula : bounded_dependence_with_constant s (algebraMap F Ω ∘ t) v) :
    ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ s ∧ Polynomial.aeval v q = 0 ∧
      ∀ y : Ω, Polynomial.aeval y q = 0 → bounded_dependence_with_constant s (algebraMap F Ω ∘ t) y := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, aeval_vanishes_4⟩ := frame_derivative_formula
  have hp0 : optionEquivLeft ℤ (Fin n) H ≠ 0 := by
    simpa using (optionEquivLeft ℤ (Fin n)).injective.ne h_alg_indep_apply
  have hlead := option_equiv_leading_coeff_nonzero ht h_second_component_24 hp0
  have key : ∀ y : Ω, Polynomial.aeval y ((optionEquivLeft ℤ (Fin n) H).map (aeval t).toRingHom) =
      aeval (fun o => o.elim y (algebraMap F Ω ∘ t)) H := by
    intro y
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map, aeval_ring_hom_comp_option_equiv_degree_valuation,
      option_map_eval_identity]
  refine ⟨(optionEquivLeft ℤ (Fin n) H).map (aeval t).toRingHom, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hlead
    have := congrArg (fun q : Polynomial F => q.coeff (optionEquivLeft ℤ (Fin n) H).natDegree) h
    simpa [Polynomial.coeff_map, Polynomial.leadingCoeff] using this
  · exact Polynomial.natDegree_map_le.trans (option_equiv_nat_degree_le h_second_component_24)
  · rw [key]
    exact aeval_vanishes_4
  · intro y hy
    exact ⟨H, h_alg_indep_apply, h_second_component_24, by rw [← key y]; exact hy⟩

theorem lift_through {K M : Type} [Field K] [Field M] {n : ℕ} (τ : Fin n → K) (z : ring_hom_data K M) (s : ℕ)
    (t : Fin n → M)
    (hlift : ∀ (L : Type) [Field L] (ρ : K →+* L) (x : L), bounded_dependence_with_constant s (ρ ∘ τ) x → ∃ a, bounded_dependence_with_constant s τ a ∧ ρ a = x)
    (hA : ∀ f, bounded_dependence_with_constant s τ f → f ∈ z.A) (complex_sign_to_zmod2 : ∀ P : MvPolynomial (Fin n) ℤ, z.val (aeval τ P) = aeval t P)
    (ht : ¬ bounded_algebraic_dependence s t) (x : M) (hx : bounded_dependence_with_constant s t x) : ∃ a, bounded_dependence_with_constant s τ a ∧ z.val a = x := by
  classical
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_remaining_21⟩ := hx
  have hp0 : optionEquivLeft ℤ (Fin n) H ≠ 0 := by
    simpa using (optionEquivLeft ℤ (Fin n)).injective.ne h_alg_indep_apply
  have hlead := option_equiv_leading_coeff_nonzero ht h_second_component_24 hp0
  set Hp := optionEquivLeft ℤ (Fin n) H with hHp
  set p : Polynomial K := Hp.map (aeval τ).toRingHom with hp
  have bounded_integral_power_and_root : ∀ a, p.eval a = 0 → bounded_dependence_with_constant s τ a := fun a ha =>
    ⟨H, h_alg_indep_apply, h_second_component_24, by rw [← option_map_eval_identity]; exact ha⟩
  have hc : (aeval τ).toRingHom Hp.leadingCoeff ≠ 0 := by
    intro h
    apply hlead
    rw [← complex_sign_to_zmod2]
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    rw [h, valuation_zero_at_zero_valuation_residue_field_approximation]
  have leading_coeff_eq : p.leadingCoeff = (aeval τ).toRingHom Hp.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hc
  have h_pos_log_nonneg_2 : p ≠ 0 := by
    intro h
    apply hc
    rw [← leading_coeff_eq, h, Polynomial.leadingCoeff_zero]
  have hcard : Multiset.card p.roots = p.natDegree := by
    let ρ := algebraMap K (AlgebraicClosure K)
    have cubic_diophantine_bound_for_helper_fn : ∀ y ∈ (p.map ρ).roots, y ∈ ρ.range := by
      intro y hy
      have hy' : (p.map ρ).eval y = 0 := (Polynomial.mem_roots (Polynomial.map_ne_zero h_pos_log_nonneg_2)).1 hy
      rw [hp, Polynomial.map_map, aeval_ring_hom_comp_option_equiv_degree_valuation, option_map_eval_identity] at hy'
      obtain ⟨a, -, ha⟩ := hlift (AlgebraicClosure K) ρ y ⟨H, h_alg_indep_apply, h_second_component_24, hy'⟩
      exact ⟨a, ha⟩
    have h1 := Polynomial.filter_roots_map_range_eq_map_roots (f := ρ) ρ.injective p
    rw [Multiset.filter_eq_self.2 cubic_diophantine_bound_for_helper_fn] at h1
    rw [← IsAlgClosed.card_roots_map_eq_natDegree_of_injective p ρ.injective, h1, Multiset.card_map]
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have r_le_a_prime : ∀ a ∈ p.roots, a ∈ z.A := fun a ha => hA a (bounded_integral_power_and_root a ((Polynomial.mem_roots h_pos_log_nonneg_2).1 ha))
  have inverse_in_a_prime : p.leadingCoeff ∈ z.A := by
    by_contra h
    apply hlead
    rw [← complex_sign_to_zmod2]
    have : z.val p.leadingCoeff = 0 := by unfold ring_hom_data.val; simp [h]
    rw [leading_coeff_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    exact this
  let valuation_module : Multiset z.A := p.roots.attach.map (fun a => ⟨a.1, r_le_a_prime a.1 a.2⟩)
  let m : Polynomial z.A := (valuation_module.map (fun a => Polynomial.X - Polynomial.C a)).prod
  have hm : m.map z.A.subtype = (p.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod := by
    simp only [m, valuation_module, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    congr 1
    conv_rhs => rw [← Multiset.attach_map_val p.roots, Multiset.map_map]
    rfl
  have h_deg : ∀ k, p.coeff k = p.leadingCoeff * (m.coeff k : K) := by
    intro k
    conv_lhs => rw [← hfac, ← hm]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    rfl
  have hq : Hp.map (aeval t).toRingHom = Polynomial.C (z.φ ⟨_, inverse_in_a_prime⟩) * m.map z.φ := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map, ← map_mul]
    have h2 : (aeval t).toRingHom (Hp.coeff k) = z.val (p.coeff k) := by
      rw [hp, Polynomial.coeff_map]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [complex_sign_to_zmod2]
    rw [h2, h_deg k]
    have hmem : p.leadingCoeff * (m.coeff k : K) ∈ z.A := z.A.mul_mem inverse_in_a_prime (m.coeff k).2
    rw [val_agrees_with_phi_height_bound_roth_theorem_2 z hmem]
    rfl
  have hxq : (Hp.map (aeval t).toRingHom).eval x = 0 := by
    rw [option_map_eval_identity]
    exact h_remaining_21
  have h_phi_eq_5 : z.φ ⟨_, inverse_in_a_prime⟩ ≠ 0 := by
    rw [← val_agrees_with_phi_height_bound_roth_theorem_2 z inverse_in_a_prime, leading_coeff_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, complex_sign_to_zmod2]
    exact hlead
  rw [hq, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero, or_iff_right h_phi_eq_5] at hxq
  simp only [m, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Polynomial.eval_multiset_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hxq
  obtain ⟨a, ha, hxa⟩ := hxq
  simp only [valuation_module, Multiset.mem_map, Multiset.mem_attach, true_and] at ha
  obtain ⟨⟨b, hb⟩, rfl⟩ := ha
  refine ⟨b, bounded_integral_power_and_root b ((Polynomial.mem_roots h_pos_log_nonneg_2).1 hb), ?_⟩
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (r_le_a_prime b hb)]
  exact (sub_eq_zero.1 hxa).symm

end bounded_height_framework.height_bound_conjectures_2.Cone.option_equiv_degree_valuation
