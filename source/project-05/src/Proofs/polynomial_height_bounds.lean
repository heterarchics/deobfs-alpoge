module
public import Proofs.g_bounded_iterate_growth
public import Proofs.rational_polynomial_clearing
public import Proofs.algebraic_equivalence_transfer
public import Proofs.jacobian_directional_derivative
public import Proofs.poly_coefficient_norms
public import Proofs.algebraic_independence_iterate
public import Proofs.fast_growing_iterate_bounds
public import Proofs.polynomial_size_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace special_inverse_set
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem monotone_property_in_degree_growth_height_algebraic_independence {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P := (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

private theorem rename_preserves_height {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ) (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g (rename f P) := (bounded_poly_closure_properties_holds σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem pderiv_doubles_height {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (i : σ) (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure (2 * g) (pderiv i P) := (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

private theorem sub_height_bound {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g Q) :
    bounded_height_number_field_structure (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact (bounded_poly_closure_properties_holds σ σ g g P (-Q)).2.2.2.2.2.1 hP ((bounded_poly_closure_properties_holds σ σ g g Q Q).2.2.2.2.1 hQ)

private theorem mul_height_bound_growth_height_algebraic_independence {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g' Q) :
    bounded_height_number_field_structure (g + g') (P * Q) := (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem variable_height_one {σ : Type} (i : σ) : bounded_height_number_field_structure 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 i

private theorem finset_sum_height_bound {σ τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, bounded_height_number_field_structure g (f i)) : bounded_height_number_field_structure (g + s.card) (∑ i ∈ s, f i) :=
  ((bounded_poly_closure_properties_holds σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem aeval_height_bound_growth_height_algebraic_independence {σ τ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, bounded_height_number_field_structure g' (f i)) : bounded_height_number_field_structure (g + g * g') (aeval f P) :=
  (bounded_poly_closure_properties_holds σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem iterated_growth_lower_bound_growth_height_algebraic_independence {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (m a : ℕ) (ha : a ≤ G (G m)) :
    2 + 2 * (2 * G (G m) + 1 + a) ≤ G^[50] m := by
  obtain ⟨-, -, -, hmono, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, h_sub_ne_zero, -⟩ := growth_hierarchy_axioms_holds G hG
  have hβ : G (G m) ≤ G^[3] m := hmono 2 3 m m (by norm_num) le_rfl
  have h7 : 7 ≤ G^[3] m := le_trans (by norm_num) (h_sub_ne_zero m)
  have hmul : 7 * G^[3] m ≤ G^[4] m := (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat 3 m 7 (G^[3] m) h7 le_rfl).2.1
  have h4 : G^[4] m ≤ G^[50] m := hmono 4 50 m m (by norm_num) le_rfl
  have eval_sum_result := h_sub_ne_zero m
  have h5 : 2 + 2 * (2 * G (G m) + 1 + a) ≤ 7 * G^[3] m := by omega
  exact h5.trans (hmul.trans h4)

private theorem ringHom_commutes_aeval {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (z : σ → A)
    (h : MvPolynomial σ ℤ) : aeval (fun i => f (z i)) h = f (aeval z h) := by
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aeval_map_int_compat {σ κ Ω : Type} [CommRing κ] [CommRing Ω] [Algebra κ Ω] (W : σ → Ω)
    (h : MvPolynomial σ ℤ) : aeval W (MvPolynomial.map (Int.castRingHom κ) h) = aeval W h := by
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, map_X, aeval_X, aeval_X]

private theorem nested_aeval_composition {γ k A σ : Type} [Field k] [CommRing A] [Algebra k A] (c : γ → k) (z : σ → A)
    (Q : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval z (aeval (Sum.elim (fun j => C (c j)) X) Q : MvPolynomial σ k) =
      aeval (Sum.elim (fun j => algebraMap k A (c j)) z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem pderiv_aeval_commute_bounded_complexity_framework {γ k σ : Type} [Field k] [DecidableEq σ] (c : γ → k) (Q : MvPolynomial (γ ⊕ σ) ℤ)
    (j : σ) : pderiv j (aeval (Sum.elim (fun j => C (c j)) X) Q : MvPolynomial σ k) =
      aeval (Sum.elim (fun j => C (c j)) X) (pderiv (Sum.inr j) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl i => simp [hp, Derivation.leibniz, pderiv_X]
    | inr i =>
      simp only [map_mul, aeval_X, Sum.elim_inr, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, Pi.single_apply]
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]

variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.good_basis_structure_derivation_height_main o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private theorem aeval_in_valuation_subring_mv_poly_coefficient_bounds {O : ValuationSubring K} (hk : ∀ a, algebraMap k K a ∈ O) {x : Fin (r + 1) → K}
    (hx : ∀ l, x l ∈ O) (p : MvPolynomial (Fin (r + 1)) k) : aeval x p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hx i)

private theorem valuation_of_nonzero_algebra_map_is_one_growth_height_algebraic_independence {O : ValuationSubring K} (hk : ∀ a, algebraMap k K a ∈ O) {a : k} (ha : a ≠ 0) :
    O.valuation (algebraMap k K a) = 1 := by
  have h1 := (O.valuation_le_one_iff _).mpr (hk a)
  have h2 := (O.valuation_le_one_iff _).mpr (hk a⁻¹)
  refine le_antisymm h1 ?_
  have : O.valuation (algebraMap k K a) * O.valuation (algebraMap k K a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  calc (1 : _) = O.valuation (algebraMap k K a) * O.valuation (algebraMap k K a⁻¹) := this.symm
    _ ≤ O.valuation (algebraMap k K a) := mul_le_of_le_one_right' h2

private theorem derivation_preserve_membership {G : ℕ → ℕ} (hT : derivation_height_bounds G) (hΦ : Φ.setup_satisfies_conditions g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (i : Fin Φ.n) (l : Fin (r + 1)) : bounded_dependence_with_constant (G (g + 2)) (vars_avoiding_subgroup c U ξ T) (Φ.D i (ξ l / ξ b)) := by
  have hg : 1 ≤ g := by have := hΦ.2.1; omega
  let v : Fin (r + 1) ⊕ Fin (r + 1) → K := Sum.elim ξ fun j => Φ.D i (ξ j)
  have boolean_component_weight : ∀ j, bounded_dependence_with_constant (g + 2) (vars_avoiding_subgroup c U ξ T) (v j) := by
    rintro (j | j)
    · exact evaluation_divisibility_monotone (by omega) (hΦ.2.2.2.2.2.2 j).1
    · exact evaluation_divisibility_monotone (by omega) ((hΦ.2.2.2.2.2.2 j).2 i)
  have hnum : bounded_height_number_field_structure (g + 2) (MvPolynomial.X (Sum.inr l) * MvPolynomial.X (Sum.inl b) -
      MvPolynomial.X (Sum.inl l) * MvPolynomial.X (Sum.inr b) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) ℤ) :=
    monotone_property_in_degree_growth_height_algebraic_independence (by omega) (sub_height_bound (mul_height_bound_growth_height_algebraic_independence (variable_height_one _) (variable_height_one _)) (mul_height_bound_growth_height_algebraic_independence (variable_height_one _) (variable_height_one _)))
  have hden : bounded_height_number_field_structure (g + 2) (MvPolynomial.X (Sum.inl b) * MvPolynomial.X (Sum.inl b) :
      MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) ℤ) := monotone_property_in_degree_growth_height_algebraic_independence (by omega) (mul_height_bound_growth_height_algebraic_independence (variable_height_one _) (variable_height_one _))
  have hq : bounded_rational_expression (g + 2) v (Φ.D i (ξ l / ξ b)) := by
    refine ⟨_, _, hnum, hden, ?_, ?_⟩
    · simpa [v] using mul_ne_zero hb hb
    · have h := Derivation.leibniz_div (Φ.D i) (ξ l) (ξ b)
      simp only [v, map_sub, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr]
      rw [h]
      simp only [smul_eq_mul]
      field_simp
  exact (hT.1.2.1 (phi_to_algebraic_indep_data hΦ) (g + 2) _).1 v _ boolean_component_weight hq

theorem grid_element_is_image (G G' G'' : ℕ → ℕ) (left_kernel_of_one_minus_eps : level_relation 1 G G') (hJ' : level_relation 1 G' G'') (hT : derivation_height_bounds G) (hC : algebraic_dependence_transfer_derivation_height_main G)
    (hL : algebraic_independence_and_fast_growing_iterates G G') {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (Φ : ω.good_basis_structure_derivation_height_main o ξ) {U : Finset γ} {T : Finset (Fin (r + 1))}
    (hΦ : Φ.setup_satisfies_conditions g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l))
    (O : ValuationSubring K) (hk : ∀ a, algebraMap k K a ∈ O) (hx : ∀ l, ξ l / ξ b ∈ O)
    {ι' : Type} [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k) (h_scaling_factor : Fintype.card ι' ≤ g)
    (h_tendsto_4 : ∀ i, bounded_dependence_with_constant (G' g) (vars_avoiding_subgroup c U ξ T) (aeval (fun l => ξ l / ξ b) (τ i)))
    (hτ : ∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (τ i)) < 1) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (X : Fin (r + 1) → L) (N : ℕ)
      (R : Fin N → MvPolynomial (Fin (r + 1)) k),
      (∀ p : MvPolynomial (Fin (r + 1)) k, aeval (fun l => ξ l / ξ b) p = 0 → aeval X p = 0) ∧
      (∀ p : MvPolynomial (Fin (r + 1)) k, aeval X p = 0 → O.valuation (aeval (fun l => ξ l / ξ b) p) < 1) ∧
      (∀ i, aeval X (τ i) = 0) ∧
      (∀ l, bounded_dependence_with_constant (G'^[9] g) (vars_avoiding_subgroup c U ξ T) (aeval (fun j => ξ j / ξ b) (R l)) ∧ aeval X (R l) = 0) ∧
      (∀ V : Fin (r + 1) → L, (∀ l, ∑ j, aeval X (pderiv j (R l)) * V j = 0) →
        ∀ p : MvPolynomial (Fin (r + 1)) k, aeval X p = 0 → ∑ j, aeval X (pderiv j p) * V j = 0) ∧
      ∀ F : MvPolynomial (Fin N × Fin Φ.n) ℤ, bounded_height_number_field_structure 2 F →
        O.valuation (aeval (fun q => Φ.D q.2 (aeval (fun j => ξ j / ξ b) (R q.1))) F) < 1 →
        aeval (fun q => ∑ j, aeval X (pderiv j (R q.1)) * aeval X (d q.2 j)) F = 0 := by
  classical
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b with h_x_def
  have h_log_height_bound_12 : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  let w : γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι')) → K :=
    Sum.elim (fun j => algebraMap k K (c j))
      (Sum.elim x (Sum.elim (fun q => Φ.D q.1 (x q.2)) fun j => aeval x (τ j)))
  have h_w_bound : ∀ i, w i ∈ O := by
    rintro (j | l | q | j)
    · exact hk _
    · exact hx l
    · show Φ.D q.1 (x q.2) ∈ O
      rw [show Φ.D q.1 (x q.2) = aeval x (d q.1 q.2) from hd q.1 q.2]
      exact aeval_in_valuation_subring_mv_poly_coefficient_bounds hk hx _
    · exact aeval_in_valuation_subring_mv_poly_coefficient_bounds hk hx (τ j)
  let h_world : _ → O := fun i => ⟨w i, h_w_bound i⟩
  let weighted_assignment_eval := fun i => IsLocalRing.residue O (h_world i)
  have hres : ∀ h : MvPolynomial (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ℤ, aeval weighted_assignment_eval h = 0 ↔ O.valuation (aeval w h) < 1 := by
    intro h
    rw [show aeval weighted_assignment_eval h = IsLocalRing.residue O (aeval h_world h) from ringHom_commutes_aeval _ _ h,
      IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    rw [show ((aeval h_world h : O) : K) = aeval w h from (ringHom_commutes_aeval O.subtype h_world h).symm]
  haveI : CharZero (IsLocalRing.ResidueField O) := by
    let f : k →+* IsLocalRing.ResidueField O :=
      (IsLocalRing.residue O).comp ((algebraMap k K).codRestrict O.toSubring hk)
    letI := f.toAlgebra
    exact charZero_of_injective_algebraMap f.injective
  have iterate_growth_bound_3 : g + 2 ≤ G' g := (Nat.le_self_pow (by omega) (g + 2)).trans (hJ'.1.2 g)
  have card_infinite_place_le_rank : Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ≤ G' g := by
    have hn : Φ.n ≤ ω.g := by simpa using Φ.independent.fintype_card_le_finrank
    have h1 := hΦ.2.1
    have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 := hJ'.1.2 g
    have h4 : Φ.n * (r + 1) ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    have h5 : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have h_thousand_le : G g ≤ G' g := le_trans (h_log_height_bound_12.1 ((growth_hierarchy_axioms_holds G h_log_height_bound_12).1 g).le) (double_iterate_bound left_kernel_of_one_minus_eps g)
  have term_rpkfem : G (g + 2) ≤ G' g :=
    (h_log_height_bound_12.1 ((Nat.le_self_pow (by omega) (g + 2)).trans (h_log_height_bound_12.2 g))).trans (double_iterate_bound left_kernel_of_one_minus_eps g)
  have h_witness_59 : ∀ i, bounded_dependence_with_constant (G' g + Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))))
      (vars_avoiding_subgroup c U ξ T) (w i) := by
    have hg1 : G' g ≤ G' g + Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) :=
      Nat.le_add_right _ _
    rintro (j | l | q | j)
    · exact evaluation_divisibility_monotone (by omega) (constants_algebraically_independent hΦ j)
    · exact evaluation_divisibility_monotone (h_thousand_le.trans hg1) (ratio_algebraically_independent hT hΦ hb l)
    · exact evaluation_divisibility_monotone (term_rpkfem.trans hg1) (derivation_preserve_membership hT hΦ hb q.1 q.2)
    · exact evaluation_divisibility_monotone hg1 (h_tendsto_4 j)
  set g' := G' g + Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) with hg'
  obtain ⟨m, Ω, _, _, _, W, algebraically_closed_height_comparison, hgm, subgroup_index_finite, hWx, h_equivariant_perm, hWs, h_subsolution⟩ := hL g' _ _ weighted_assignment_eval (by omega)
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap (IsLocalRing.ResidueField O) Ω).injective
  have aeval_zero_implies : ∀ h : MvPolynomial _ ℤ, aeval W h = 0 → aeval weighted_assignment_eval h = 0 := fun h hh => by
    have := hWx (MvPolynomial.map (Int.castRingHom (IsLocalRing.ResidueField O)) h) (by rwa [aeval_map_int_compat])
    rwa [aeval_map_int_compat] at this
  have aeval_vanishes_2 : ∀ h : MvPolynomial _ ℤ, bounded_height_number_field_structure (G^[50] m) h → aeval weighted_assignment_eval h = 0 → aeval W h = 0 :=
    fun h hb h0 => by_contra fun kernel_nonzero => h_subsolution h hb kernel_nonzero h0
  have h_valuation_vanish : ∀ h : MvPolynomial _ ℤ, bounded_height_number_field_structure (G^[50] m) h → O.valuation (aeval w h) < 1 → aeval W h = 0 :=
    fun h hb boolean_component_weight => aeval_vanishes_2 h hb ((hres h).2 boolean_component_weight)
  have hz_2 : structure_equivalence_under_substitution w W := by
    have measurable_g : G g' ≤ G^[50] m := by
      have := (growth_hierarchy_axioms_holds G h_log_height_bound_12).2.2.2.1 1 50 g' m (by norm_num) hgm
      simpa using this
    refine hC (phi_to_algebraic_indep_data hΦ) g' _ w ⟨?_, by omega, ?_⟩ Ω W fun h hh hw0 =>
      h_valuation_vanish h (step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding measurable_g hh)
        (by have h_weighted_hom : aeval w h = 0 := hw0; rw [h_weighted_hom, map_zero]; exact zero_lt_one)
    · show Fintype.card (U ⊕ T) ≤ g'
      have h1 := hΦ.2.1
      have h2 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
      have h3 : T.card ≤ r + 1 := (Finset.card_le_univ T).trans (by simp)
      simp only [Fintype.card_sum, Fintype.card_coe]
      omega
    · exact h_witness_59
  have hc₁ : structure_equivalence_under_substitution c fun j => W (Sum.inl j) := fun h hh => by
    have h1 : aeval w (rename Sum.inl h) = 0 := by
      rw [aeval_rename]
      exact (ringHom_commutes_aeval (algebraMap k K) c h).trans (by rw [hh, map_zero])
    have := hz_2 _ h1
    rwa [aeval_rename] at this
  have hc₂ : structure_equivalence_under_substitution (fun j => W (Sum.inl j)) c := fun h hh => by
    have h1 : aeval W (rename Sum.inl h) = 0 := by rw [aeval_rename]; exact hh
    have h2 := (hres _).1 (aeval_zero_implies _ h1)
    rw [aeval_rename, show w ∘ Sum.inl = fun j => algebraMap k K (c j) from rfl,
      ringHom_commutes_aeval (algebraMap k K) c h] at h2
    by_contra kernel_nonzero
    rw [valuation_of_nonzero_algebra_map_is_one_growth_height_algebraic_independence hk kernel_nonzero] at h2
    exact lt_irrefl _ h2
  obtain ⟨ψ, hψ⟩ := algebraic_equiv_extends_to_ring_hom hΦ.1 hc₁ hc₂
  letI : Algebra k Ω := ψ.toAlgebra
  have analytic_at_zero : ∀ a, algebraMap k Ω a = ψ a := fun _ => rfl
  set X : Fin (r + 1) → Ω := fun l => W (Sum.inr (Sum.inl l)) with h_ratio_quantity_eq
  let equiv_inl_sum : γ ⊕ Fin (r + 1) → γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι')) :=
    Sum.elim Sum.inl fun l => Sum.inr (Sum.inl l)
  have aeval_rename_eq : ∀ Q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, aeval w (rename equiv_inl_sum Q) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) Q := fun Q => by
    rw [aeval_rename]
    exact congrArg (fun f => aeval f Q) (funext fun v => by cases v <;> rfl)
  have aeval_rename_eq_2 : ∀ Q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, aeval W (rename equiv_inl_sum Q) = aeval (Sum.elim (fun j => algebraMap k Ω (c j)) X) Q := fun Q => by
    rw [aeval_rename]
    refine congrArg (fun f => aeval f Q) (funext fun v => ?_)
    cases v with
    | inl j => exact (hψ j).symm
    | inr l => rfl
  have h_eval_lift_zero : ∀ p : MvPolynomial (Fin (r + 1)) k, ∃ (e : MvPolynomial γ ℤ) (Q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ),
      aeval c e ≠ 0 ∧ algebraMap k K (aeval c e) * aeval x p = aeval w (rename equiv_inl_sum Q) ∧
        algebraMap k Ω (aeval c e) * aeval X p = aeval W (rename equiv_inl_sum Q) := by
    intro p
    obtain ⟨e, Q, he, hQ⟩ := schmidt_subspace_theorem_existence hΦ.1 p
    refine ⟨e, Q, he, ?_, ?_⟩
    · have := congrArg (aeval x) hQ
      rwa [map_mul, aeval_C, nested_aeval_composition, ← aeval_rename_eq] at this
    · have := congrArg (aeval X) hQ
      rwa [map_mul, aeval_C, nested_aeval_composition, ← aeval_rename_eq_2] at this
  have h_aeval_rename_2 : ∀ e : MvPolynomial γ ℤ, aeval W (rename Sum.inl e) = algebraMap k Ω (aeval c e) := fun e => by
    rw [aeval_rename, analytic_at_zero, ← ringHom_commutes_aeval ψ c e]
    exact congrArg (fun f => aeval f e) (funext fun j => (hψ j).symm)
  have h_aeval_rename : ∀ e : MvPolynomial γ ℤ, aeval w (rename Sum.inl e) = algebraMap k K (aeval c e) := fun e => by
    rw [aeval_rename]
    exact ringHom_commutes_aeval (algebraMap k K) c e
  have v_le_bound_expr : ∀ (p : MvPolynomial (Fin (r + 1)) k) i, w i = aeval x p → W i = aeval X p := by
    intro p i hi
    obtain ⟨e, Q, he, hxQ, h_x_le_qx⟩ := h_eval_lift_zero p
    have h0 : aeval w (rename Sum.inl e * MvPolynomial.X i - rename equiv_inl_sum Q) = 0 := by
      rw [map_sub, map_mul, h_aeval_rename, aeval_X, hi, hxQ, sub_self]
    have h1 := hz_2 _ h0
    rw [map_sub, map_mul, h_aeval_rename_2, aeval_X, ← h_x_le_qx, sub_eq_zero] at h1
    exact mul_left_cancel₀ ((map_ne_zero _).mpr he) h1
  have ha : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval x p = 0 → aeval X p = 0 := by
    intro p hp
    obtain ⟨e, Q, he, hxQ, h_x_le_qx⟩ := h_eval_lift_zero p
    rw [hp, mul_zero] at hxQ
    have := hz_2 _ hxQ.symm
    rw [← h_x_le_qx] at this
    exact (mul_eq_zero.mp this).resolve_left ((map_ne_zero _).mpr he)
  have main_result_assembled_ultrametric_germ_davenport : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval X p = 0 → O.valuation (aeval x p) < 1 := by
    intro p hp
    obtain ⟨e, Q, he, hxQ, h_x_le_qx⟩ := h_eval_lift_zero p
    rw [hp, mul_zero] at h_x_le_qx
    have := (hres _).1 (aeval_zero_implies _ h_x_le_qx.symm)
    rwa [← hxQ, map_mul, valuation_of_nonzero_algebra_map_is_one_growth_height_algebraic_independence hk he, one_mul] at this
  have h_mem_pair : ∀ j, aeval X (τ j) = 0 := by
    intro j
    rw [← v_le_bound_expr (τ j) (Sum.inr (Sum.inr (Sum.inr j))) rfl]
    have h_witness_33 : 1 ≤ G^[50] m := by
      obtain ⟨-, -, -, hmono, -, h_sub_ne_zero, -⟩ := growth_hierarchy_axioms_holds G h_log_height_bound_12
      have := hmono 3 50 m m (by norm_num) le_rfl
      have := h_sub_ne_zero m
      omega
    have := h_valuation_vanish (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr j))))
      (monotone_property_in_degree_growth_height_algebraic_independence h_witness_33 (variable_height_one _)) (by simpa [w] using hτ j)
    simpa using this
  have h_diff_at_zero : ∀ i l, W (Sum.inr (Sum.inr (Sum.inl (i, l)))) = aeval X (d i l) :=
    fun i l => v_le_bound_expr (d i l) _ (hd i l)
  have hcU : AlgebraicIndependent ℚ fun j : U => c j := by
    have h := hΦ.2.2.2.2.1.comp Sum.inl Sum.inl_injective
    exact AlgebraicIndependent.of_comp (algebraMap k K).toRatAlgHom h
  set Z : U → Ω := fun j => W (Sum.inl (j : γ)) with z_def_3
  have alg_independent : AlgebraicIndependent ℚ Z := by
    have h := hcU.map' (f := ψ.toRatAlgHom) ψ.injective
    convert h using 1
    funext j
    exact (hψ j).symm
  have hZc : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range Z)) (algebraMap k Ω (c j)) := by
    intro j
    obtain ⟨H, h_alg_indep_apply, h_second_component_16, hH⟩ := hΦ.2.2.2.2.2.1 j
    have h1 : bounded_dependence_with_constant g Z (algebraMap k Ω (c j)) := by
      refine ⟨H, h_alg_indep_apply, h_second_component_16, ?_⟩
      have h_sum_elim_eq_2 : (fun o : Option U => o.elim (algebraMap k Ω (c j)) Z) =
          fun o => ψ (o.elim (c j) fun j' : U => c j') := funext fun v => by
        cases v with
        | none => rfl
        | some j' => exact (hψ j').symm
      rw [h_sum_elim_eq_2, ringHom_commutes_aeval, hH, map_zero]
    exact IsAlgebraic.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _)
      (algebraic_independence_and_fast_growing_iterates.approximant_is_algebraic alg_independent h1)
  obtain ⟨B, hB, hBmax⟩ : ∃ B : Finset (Fin (r + 1)), AlgebraicIndependent ℚ (Sum.elim Z fun t : B => X (t : Fin (r + 1))) ∧
      ∀ l : Fin (r + 1), l ∉ B → ¬ AlgebraicIndependent ℚ fun o : Option (U ⊕ B) => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1))) := by
    classical
    let S := (Finset.univ : Finset (Finset (Fin (r + 1)))).filter
      fun B : Finset (Fin (r + 1)) => AlgebraicIndependent ℚ (Sum.elim Z fun t : B => X (t : Fin (r + 1)))
    have h0 : (∅ : Finset (Fin (r + 1))) ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hinj : Function.Injective
          (Sum.elim id fun t : (∅ : Finset (Fin (r + 1))) => absurd t.2 (Finset.notMem_empty _) : U ⊕ _ → U) := by
        rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) h
        · exact congrArg _ h
        · exact absurd hb (Finset.notMem_empty _)
        · exact absurd ha (Finset.notMem_empty _)
        · exact absurd ha (Finset.notMem_empty _)
      convert alg_independent.comp _ hinj using 1
      funext v
      rcases v with j | ⟨t, ht⟩
      · rfl
      · exact absurd ht (Finset.notMem_empty _)
    obtain ⟨B, hBS, hBmax⟩ := Finset.exists_max_image S Finset.card ⟨_, h0⟩
    refine ⟨B, (Finset.mem_filter.mp hBS).2, fun l hl hind => ?_⟩
    have h_algebraic_indep : insert l B ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      let φ : U ⊕ (insert l B : Finset (Fin (r + 1))) → Option (U ⊕ B) := Sum.elim (fun j => some (Sum.inl j))
        fun t => if h : (t : Fin (r + 1)) = l then none
          else some (Sum.inr ⟨t, (Finset.mem_insert.mp t.2).resolve_left h⟩)
      have hφ : Function.Injective φ := by
        rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) h
        · simpa [φ] using h
        · by_cases hb' : b = l <;> simp [φ, hb'] at h
        · by_cases ha' : a = l <;> simp [φ, ha'] at h
        · by_cases ha' : a = l <;> by_cases hb' : b = l
          · subst ha'; subst hb'; rfl
          · simp [φ, ha', hb'] at h
          · simp [φ, ha', hb'] at h
          · simp only [φ, Sum.elim_inr, ha', hb', dite_false, Option.some.injEq, Sum.inr.injEq, Subtype.mk.injEq] at h
            subst h
            rfl
      convert hind.comp φ hφ using 1
      funext v
      rcases v with j | ⟨t, ht⟩
      · rfl
      · by_cases h : t = l
        · subst h
          simp [φ]
        · simp [φ, h]
    have := hBmax _ h_algebraic_indep
    rw [Finset.card_insert_of_notMem hl] at this
    omega
  haveI : IsScalarTower ℚ (IsLocalRing.ResidueField O) Ω := IsScalarTower.of_algebraMap_eq fun q => by simp
  have alg_indep_w : AlgebraicIndependent ℚ fun t : algebraically_closed_height_comparison => W t := h_equivariant_perm.1.restrictScalars (algebraMap ℚ _).injective
  let E₁ : alg_indep_data_algebraic_independence_bounding := { K := Ω, τ := algebraically_closed_height_comparison, y := fun t : algebraically_closed_height_comparison => W t, indep := alg_indep_w }
  have card_fin_m : Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ≤ m := by omega
  have hrel : ∀ l, ∃ P : MvPolynomial (Option (U ⊕ B)) ℤ, bounded_height_number_field_structure (G (G m)) P ∧
      aeval (fun o : Option (U ⊕ B) => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1)))) P = 0 ∧ (l ∉ B →
      aeval (fun o : Option (U ⊕ B) => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1)))) (pderiv none P) ≠ 0) := by
    intro l
    by_cases hl : l ∈ B
    · exact ⟨0, (bounded_poly_closure_properties_holds (Option (U ⊕ B)) (Option (U ⊕ B)) (G (G m)) 0 0 0).2.1, map_zero _, fun h => absurd hl h⟩
    · have witness_2 : Fintype.card E₁.τ ≤ m := by
        show Fintype.card algebraically_closed_height_comparison ≤ m
        rw [Fintype.card_coe]
        exact (Finset.card_le_univ algebraically_closed_height_comparison).trans card_fin_m
      have card_option_le_m : Fintype.card (Option (U ⊕ B)) ≤ m := by
        have h1 := hΦ.2.1
        have h2 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
        have h3 : B.card ≤ r + 1 := (Finset.card_le_univ B).trans (by simp)
        simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]
        omega
      have not_indep_x := hT.1.2.2.1 E₁ m (Option (U ⊕ B)) (fun o => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1))))
        ⟨witness_2, card_option_le_m, fun o => by
          rcases o with _ | (j | t)
          · exact hWs _
          · exact hWs _
          · exact hWs _⟩ (hBmax l hl)
      let E₂ : alg_indep_data_algebraic_independence_bounding := { K := Ω, τ := U ⊕ B, y := Sum.elim Z fun t : B => X (t : Fin (r + 1)), indep := hB }
      obtain ⟨P, hPb, hP0, hP1⟩ := hT.1.2.2.2.2.2.2.1 E₂ (G m) (X l) not_indep_x
      exact ⟨P, hPb, hP0, fun _ => hP1⟩
  choose R' h_continuous_ball h_r_ne_zero_2 choose_r_prime using hrel
  let f : Fin (r + 1) → Option (U ⊕ B) → γ ⊕ Fin (r + 1) := fun l o =>
    o.elim (Sum.inr l) (Sum.elim (fun j => Sum.inl (j : γ)) fun t => Sum.inr (t : Fin (r + 1)))
  let renamed_poly_map : Fin (r + 1) → MvPolynomial (γ ⊕ Fin (r + 1)) ℤ := fun l => rename (f l) (R' l)
  let R : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k :=
    fun l => aeval (Sum.elim (fun j => C (c j)) MvPolynomial.X) (renamed_poly_map l)
  have h_weight_eq_2 : ∀ l (Q : MvPolynomial (Option (U ⊕ B)) ℤ),
      aeval (Sum.elim (fun j => algebraMap k Ω (c j)) X) (rename (f l) Q) =
        aeval (fun o : Option (U ⊕ B) => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1)))) Q := by
    intro l Q
    rw [aeval_rename]
    refine congrArg (fun F => aeval F Q) (funext fun o => ?_)
    rcases o with _ | (j | t)
    · rfl
    · exact hψ j
    · rfl
  have galois_root_ge_one : ∀ l, aeval X (R l) = 0 := fun l => by
    rw [nested_aeval_composition, h_weight_eq_2]
    exact h_r_ne_zero_2 l
  have h_choose_r : ∀ l, aeval x (R l) = aeval w (rename equiv_inl_sum (renamed_poly_map l)) := fun l => by
    rw [nested_aeval_composition, aeval_rename_eq]
  have hpd : ∀ l j, pderiv j (R l) = aeval (Sum.elim (fun j => C (c j)) MvPolynomial.X) (pderiv (Sum.inr j) (renamed_poly_map l)) :=
    fun l j => pderiv_aeval_commute_bounded_complexity_framework c (renamed_poly_map l) j
  have hf_inj : ∀ l, l ∉ B → Function.Injective (f l) := by
    intro l hl
    rintro (_ | (u₁ | ⟨u₁, hu₁⟩)) (_ | (sum_problem_instance_parameters | ⟨sum_problem_instance_parameters, hu₂⟩)) h
    · rfl
    · simp [f] at h
    · simp only [f, Option.elim_none, Option.elim_some, Sum.elim_inr, Sum.inr.injEq] at h
      exact absurd (h ▸ hu₂) hl
    · simp [f] at h
    · simp only [f, Option.elim_some, Sum.elim_inl, Sum.inl.injEq] at h
      rw [Subtype.ext h]
    · simp [f] at h
    · simp only [f, Option.elim_none, Option.elim_some, Sum.elim_inr, Sum.inr.injEq] at h
      exact absurd (h ▸ hu₁) hl
    · simp [f] at h
    · simp only [f, Option.elim_some, Sum.elim_inr, Sum.inr.injEq] at h
      obtain rfl := h
      rfl
  have h_has_fderiv : ∀ l, l ∉ B → ∀ j, j ∉ insert l B → pderiv j (R l) = 0 := by
    intro l hl j hj
    rw [hpd, pderiv_eq_zero_of_notMem_vars, map_zero]
    intro boolean_component_weight
    obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename (f l) (R' l) boolean_component_weight)
    rcases o with _ | (j' | ⟨t, ht⟩)
    · simp only [f, Option.elim_none, Sum.inr.injEq] at ho
      exact hj (ho ▸ Finset.mem_insert_self _ _)
    · simp [f] at ho
    · simp only [f, Option.elim_some, Sum.elim_inr, Sum.inr.injEq] at ho
      exact hj (ho ▸ Finset.mem_insert_of_mem ht)
  have hR₁ : ∀ l, l ∉ B → aeval X (pderiv l (R l)) ≠ 0 := by
    intro l hl
    rw [hpd, nested_aeval_composition, show (Sum.inr l : γ ⊕ Fin (r + 1)) = f l none from rfl,
      pderiv_rename (hf_inj l hl), h_weight_eq_2]
    exact choose_r_prime l hl
  have h_g_le_g_3 : g' ≤ G (G m) := by
    have h1 := (growth_hierarchy_axioms_holds G h_log_height_bound_12).1 m
    have h2 := (growth_hierarchy_axioms_holds G h_log_height_bound_12).1 (G m)
    omega
  have field_descent_to_valuation : G (G (G m)) ≤ G'^[9] g := by
    obtain ⟨-, -, -, hmono, -, -, -⟩ := growth_hierarchy_axioms_holds G h_log_height_bound_12
    obtain ⟨-, -, -, h_finrank_mono, h_psi_prop_2, -, -⟩ := growth_hierarchy_axioms_holds G' hJ'.1
    have h1 : G (G (G m)) ≤ G' g' := le_trans (hmono 3 50 m m (by norm_num) le_rfl) subgroup_index_finite
    have h2 : g' ≤ G'^[2] g := by
      rw [hg']
      exact (h_psi_prop_2 1 g (G' g) _ le_rfl card_infinite_place_le_rank).1
    have h3 : G' g' ≤ G'^[3] g := hJ'.1.1 h2
    have h4 : G'^[3] g ≤ G'^[9] g := h_finrank_mono 3 9 g g (by norm_num) le_rfl
    omega
  have h_bounded_dependence_28 : ∀ l, bounded_dependence_with_constant (G'^[9] g) (vars_avoiding_subgroup c U ξ T) (aeval x (R l)) := by
    intro l
    have hRb : bounded_height_number_field_structure (G (G m)) (rename equiv_inl_sum (renamed_poly_map l)) := rename_preserves_height equiv_inl_sum (rename_preserves_height (f l) (h_continuous_ball l))
    have h1 : bounded_height_number_field_structure (G (G m)) (1 : MvPolynomial (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ℤ) := by
      simpa using (bounded_poly_closure_properties_holds (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) Unit (G (G m)) 0 0 0).2.2.2.1 1
        (Nat.one_le_two_pow)
    have hq := ((hT.1.2.1 (phi_to_algebraic_indep_data hΦ) (G (G m)) _).1 w (aeval x (R l))
      (fun i => evaluation_divisibility_monotone h_g_le_g_3 (h_witness_59 i)) ⟨rename equiv_inl_sum (renamed_poly_map l), 1, hRb, h1, by simp, by rw [map_one]; exact (one_mul (aeval x (R l))).trans (h_choose_r l)⟩)
    exact evaluation_divisibility_monotone field_descent_to_valuation hq
  refine ⟨Ω, inferInstance, inferInstance, X, r + 1, R, ha, main_result_assembled_ultrametric_germ_davenport, h_mem_pair, fun l => ⟨h_bounded_dependence_28 l, galois_root_ge_one l⟩, ?_, ?_⟩
  · intro V hV p hp
    exact ax_preliminary_lemma hΦ.1 Z hZc hB R h_has_fderiv (fun l _ => galois_root_ge_one l) hR₁ V (fun l _ => hV l) p hp
  · intro F hF boolean_component_weight
    let s : Fin (r + 1) × Fin Φ.n → MvPolynomial (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ℤ :=
      fun q => ∑ j, rename equiv_inl_sum (pderiv (Sum.inr j) (renamed_poly_map q.1)) * MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (q.2, j))))
    have theta_series_eq : ∀ q : Fin (r + 1) × Fin Φ.n, aeval w (s q) = Φ.D q.2 (aeval x (R q.1)) := by
      intro q
      have hD := derivation_extension_and_kernel_structure.module_end_int_poly_commute ((Φ.D q.2).restrictScalars ℤ)
        (Sum.elim (fun j => algebraMap k K (c j)) x) (renamed_poly_map q.1)
      rw [Fintype.sum_sum_type] at hD
      simp only [Sum.elim_inl, Sum.elim_inr, Derivation.coe_restrictScalars, Derivation.map_algebraMap, smul_zero,
        Finset.sum_const_zero, zero_add, smul_eq_mul] at hD
      rw [show aeval x (R q.1) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) (renamed_poly_map q.1) from
        nested_aeval_composition c x (renamed_poly_map q.1)]
      refine Eq.trans ?_ hD.symm
      simp only [s, map_sum, map_mul, aeval_X, aeval_rename_eq, mul_zero, Finset.sum_const_zero, zero_add]
      rfl
    have h_log_sum_bound_2 : ∀ q : Fin (r + 1) × Fin Φ.n,
        aeval W (s q) = ∑ j, aeval X (pderiv j (R q.1)) * aeval X (d q.2 j) := by
      intro q
      simp only [s, map_sum, map_mul, aeval_X, aeval_rename_eq_2, hpd, nested_aeval_composition]
      exact Finset.sum_congr rfl fun j _ => by rw [h_diff_at_zero]
    have h_norm_bound_5 : bounded_height_number_field_structure (G^[50] m) (aeval s F) := by
      have hβ : ∀ q : Fin (r + 1) × Fin Φ.n, bounded_height_number_field_structure (2 * G (G m) + 1 + (r + 1)) (s q) := fun q => by
        have h := finset_sum_height_bound Finset.univ (fun j : Fin (r + 1) => rename equiv_inl_sum (pderiv (Sum.inr j) (renamed_poly_map q.1)) *
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (q.2, j))))) fun j _ =>
          mul_height_bound_growth_height_algebraic_independence (rename_preserves_height equiv_inl_sum (pderiv_doubles_height _ (rename_preserves_height (f q.1) (h_continuous_ball q.1)))) (variable_height_one _)
        simpa using h
      refine monotone_property_in_degree_growth_height_algebraic_independence ?_ (aeval_height_bound_growth_height_algebraic_independence hF s hβ)
      have hr : r + 1 ≤ G (G m) := by
        have h1 := hΦ.2.1
        have h2 := (growth_hierarchy_axioms_holds G h_log_height_bound_12).1 m
        have h3 := (growth_hierarchy_axioms_holds G h_log_height_bound_12).1 (G m)
        omega
      exact iterated_growth_lower_bound_growth_height_algebraic_independence h_log_height_bound_12 m (r + 1) hr
    have hcomp : ∀ (A : Type) [CommRing A] (z : γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι')) → A),
        aeval z (aeval s F) = aeval (fun q => aeval z (s q)) F := fun A _ z => by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have h1 : O.valuation (aeval w (aeval s F)) < 1 := by
      rw [hcomp, show (fun q => aeval w (s q)) = fun q => Φ.D q.2 (aeval x (R q.1)) from funext theta_series_eq]
      exact boolean_component_weight
    have h2 := h_valuation_vanish (aeval s F) h_norm_bound_5 h1
    rwa [hcomp, show (fun q => aeval W (s q)) = fun q => ∑ j, aeval X (pderiv j (R q.1)) * aeval X (d q.2 j)
      from funext h_log_sum_bound_2] at h2


end special_inverse_set
end valuation_height_bounds_4.derivation_height_main
