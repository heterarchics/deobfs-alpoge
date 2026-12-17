import Proofs.integrality_valuation_tower

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data Polynomial Module
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext

variable {T : structure_equiv_lift} {m m' : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p j N : ℕ} {κ κ' : Type} [Field κ] [Field κ'] {r : m.A V ⊤ →+* κ}
  {r' : m'.A V ⊤ →+* κ'} {χ : κ' →+* κ}
theorem field_elem_in_subring (R : divisibility_structure r) {L : Type} [Field L] (f : κ →+* L) {O : Subfield L} (c : ∀ a, a.1 ∈ T.ring_hom_agreement_on_vanishing_elements V ⊤ → f (r a) ∈ O)
    (z : ∀ i, f (r (one_point_measure_def m V i)) ∈ O) (y : κ) : f y ∈ O := by
  have k := val_eval_in_subring (O := O.toSubring) f 1 c fun i => mul_mem (z i) (one_mem _)
  simp only [eval₂_at_one, coeff_lift_eval_one] at k
  obtain ⟨a, b, rfl⟩ := R.2 y
  exact map_div₀ f _ _ ▸ div_mem (k a) (k b)
theorem rational_function_eval_identity (g : isomorphism_data_affine_map_intertwining r r' χ N) {Λ : κ →+* RatFunc κ} (k : ∀ j y, hat_map_def r j y ↔ Λ y = RatFunc.C y * RatFunc.X ^ j) {e : ℕ} {t : κ}
    (h : hat_map_def r e t) (a : m'.A V ⊤) : Λ ((coeff_lift_derivations_and_valuations r' a).eval₂ χ t) = algebraMap _ _ (((coeff_lift_derivations_and_valuations r' a).map χ).comp (monomial (1 + e) t)) :=
  ring_hom_ext_from_generators_derivations_and_valuations (f := Λ.comp ((eval₂RingHom χ t).comp (coeff_lift_derivations_and_valuations r'))) (g := ((algebraMap _ _).comp ((compRingHom (monomial (1 + e) t)).comp
    (mapRingHom χ))).comp (coeff_lift_derivations_and_valuations r')) (fun a c => by
      obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩
      simpa [coeff_lift_monomial (degree_zero_membership c), k_leq_R_bound] using (k _ _).1 (valuation_transfer_derivations_and_valuations (degree_zero_membership bound_iterated)))
    (fun i => by simpa [val_monomial_one, mul_assoc] using (k _ _).1 (val_mul_derivations_and_valuations (g.1 i) h)) a
theorem degree_transfer_along_hom (R : divisibility_structure r) (R' : divisibility_structure r') (g : isomorphism_data_affine_map_intertwining r r' χ N) {y : κ'} (h : hat_map_def r j (χ y)) : hat_map_def r' j y := by
  obtain ⟨Λ, -, k⟩ := lam R
  have e := rational_function_eval_identity g k (val_zero_derivations_and_valuations 1)
  simp only [Int.cast_one, eval₂_at_one, coeff_lift_eval_one, add_zero, monomial_one_one_eq_X, comp_X] at e
  obtain ⟨a, a', z, q⟩ := uniform_ratio_holds R' y
  exact divisibility_coeff_lift_converse R' z q (map_injective χ χ.injective (IsFractionRing.injective _ (RatFunc κ) (by
    rw [Polynomial.map_mul, map_mul, ← e, ← e, ← q, map_mul, map_mul, (k _ _).1 h, map_monomial, RatFunc.algebraMap_monomial])))
theorem bounded_power_scalar_mul (R : divisibility_structure r) (R' : divisibility_structure r') (g : isomorphism_data_affine_map_intertwining r r' χ N) {e : ℕ} {t : κ} (h : hat_map_def r e t) (t0 : t ≠ 0) :
    ∃ χ' : κ' →+* κ, ∀ j y, hat_map_def r' j y → χ' y = χ y * t ^ j := by
  obtain ⟨Λ, -, k⟩ := lam R
  obtain ⟨χ', q⟩ := pair_action_identity R' ((eval₂RingHom χ t).comp (coeff_lift_derivations_and_valuations r')) fun a => Iff.trans ⟨fun z => by
    obtain z | ⟨-, z⟩ := comp_eq_zero_iff.1 ((map_eq_zero_iff _ (IsFractionRing.injective _ (RatFunc κ))).1
      ((rational_function_eval_identity g k h a).symm.trans ((congrArg Λ z).trans (map_zero _))))
    · rw [← coeff_lift_eval_one, (Polynomial.map_eq_zero χ).1 z, eval_zero]
    · simpa [natDegree_monomial_eq _ t0] using congrArg natDegree z,
    fun z => by simp [coeff_lift_injective_on_kernel R' (z.trans (map_zero r').symm)]⟩ (R'.1 a)
  refine ⟨χ', fun j y ⟨d, a, b, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ => mul_right_cancel₀ ((_root_.map_ne_zero χ').2 a3) ?_⟩
  rw [← map_mul, a_le_t_minus_invR_times_J_with_Q, q, q]
  simp [coeff_lift_monomial a1, coeff_lift_monomial a2, ← a_le_t_minus_invR_times_J_with_Q]
  ring
theorem action_identity_compat (G' : hypothesis_structure_nonzero_weights m' V p) (R : divisibility_structure r) (R' : divisibility_structure r') (a : ∀ j, hat_map_def r 1 (χ (r' (one_point_measure_def m' V j)))) (c : ∀ b, hat_map_def r 0 b → b ∈ χ.fieldRange) :
    filtered_ring_structure_witt_verschiebung_filtration χ.fieldRange ⊤ 1 := field_range_top_iff_surjective.2 (field_elem_in_subring R (.id κ) (O := χ.fieldRange) (fun _ k => c _ (valuation_transfer_derivations_and_valuations (degree_zero_membership k))) fun i =>
  (zeta_nonzero_iff_z_ne_zero R' G').elim fun l z => by
    have := mul_mem (c _ (val_div_derivations_and_valuations (valuation_transfer_derivations_and_valuations (a := one_point_measure_def m V i) (m.integer_matrix_one i)) (a l))) (χ.mem_fieldRange_self (r' (one_point_measure_def m' V l)))
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero χ).2 z)] at this)

theorem const (G : hypothesis_structure_nonzero_weights m V p) (R : divisibility_structure r) {η : κ} (d : hat_map_def r 0 η) (h : ∀ i, r.IsIntegralElem (η * r (one_point_measure_def m V i))) (O : ValuationSubring κ)
    (o : ∀ a, a.1 ∈ T.ring_hom_agreement_on_vanishing_elements V ⊤ → r a ∈ O) : η⁻¹ ∈ O := by
  obtain ⟨Λ, e, k⟩ := lam R
  let k₀ : Subfield κ := { ((T.ring_hom_agreement_on_vanishing_elements V ⊤).comap (m.A V ⊤).subtype).map r with
    inv_mem' := by
      rintro _ ⟨⟨_, q⟩, ⟨c, c1, rfl⟩, rfl⟩
      by_cases z : V.valuation c.1 < 1
      · exact ⟨0, (T.ring_hom_agreement_on_vanishing_elements V ⊤).zero_mem, by rw [(R.1 _).2 (main_structure_graded_algebra_evaluation_complex.valuation_lt_one_membership_valuation_integral_closure_galois z ⟨_, q⟩ rfl), inv_zero]; exact map_zero r⟩
      obtain ⟨c0, -, c2⟩ := unit_mul_mem_iff.1 ((r_le_f_r c1.1).eq_of_not_lt z)
      exact ⟨⟨_, m.coeq_mem_span (c := c⁻¹) c2⟩, ⟨c⁻¹, ⟨c2, trivial⟩, rfl⟩, eq_inv_of_mul_eq_one_left ((map_mul r _ _).symm.trans
        ((congrArg r (Subtype.ext ((map_mul _ _ _).symm.trans (by
          rw [inv_mul_cancel₀ (show c ≠ 0 from fun z => c0 (congrArg _ z))]; exact map_one _)))).trans (map_one r)))⟩ }
  refine cell_lifting_data.T.integral_element_in_valuation_subring_valuation_galois_descent (IsIntegral.inv (R := k₀) (cell_lifting_data.T.integral_criterion_via_valuation_subrings_valuation_galois_descent fun O o => ?_)) O (by rintro ⟨_, a, b, rfl⟩; exact o a b)
  obtain ⟨l, p_adic_prime_nonzero, -, choice_q_H_pi_bound⟩ := max_bound_bounded_arithmetic_instances_3_2 O (fun i => r (one_point_measure_def m V i)) (zeta_nonzero_iff_z_ne_zero R G) (map_one _)
  have := (h l).map Λ
  rw [(k _ _).1 (val_mul_derivations_and_valuations d (valuation_transfer_derivations_and_valuations (a := one_point_measure_def m V l) (m.integer_matrix_one l))), ← RatFunc.algebraMap_monomial,
    show Λ.comp r = (algebraMap _ _).comp (coeff_lift_derivations_and_valuations r) from RingHom.ext e] at this
  simpa [mul_assoc, p_adic_prime_nonzero] using (cauchy_seq_rat_is_int _).1 ((this.of_map (IsFractionRing.injective _ _)).map (eval₂RingHom (.id κ) (1 / r (one_point_measure_def m V l)))) O
    (val_eval_in_subring (O := O.toSubring) (.id κ) _ (fun a b => o ⟨_, a, b, rfl⟩) choice_q_H_pi_bound)

theorem frobenius_power_p_in_subfield [Fact p.Prime] [CharP κ p] {n : ℕ} {E : Subfield κ} (d : filtered_ring_structure_witt_verschiebung_filtration E ⊤ (p ^ n)) {u : κ}
    (l : E ≤ (IntermediateField.adjoin (frobenius κ p).fieldRange {u}).toSubfield) {v : (Fin (n + 1) → Fin p) → κ}
    (li : LinearIndependent (frobenius κ p).fieldRange v) (y : κ) : y ^ p ∈ E := by
  have p0 := (Fact.out : p.Prime).pos
  obtain ⟨-, b, hb⟩ := d
  have s : ⊤ ≤ Submodule.span E (Set.range b) := fun y _ => hb y trivial
  have : Module.Finite E κ := ⟨top_le_iff.1 s ▸ Submodule.fg_span (Set.finite_range b)⟩
  have c1 := finrank_le_of_span_eq_top (top_le_iff.1 s)
  have c2 := Subfield.relfinrank_mul_finrank_top l
  have abs_le_one_cases := finrank_pos (R := E) (M := κ)
  have monomial_to_poly := monic_X_pow_sub_C (⟨_, u, rfl⟩ : (frobenius κ p).fieldRange) p0.ne'
  have first_coord_increases : aeval u (X ^ p - C (⟨_, u, rfl⟩ : (frobenius κ p).fieldRange)) = 0 := by rw [map_sub, aeval_X_pow, aeval_C]; exact sub_self _
  have := IntermediateField.adjoin.finiteDimensional ⟨_, monomial_to_poly, first_coord_increases⟩
  have main_result_step_three := natDegree_le_natDegree (minpoly.min _ u monomial_to_poly first_coord_increases)
  rw [← IntermediateField.adjoin.finrank ⟨_, monomial_to_poly, first_coord_increases⟩, natDegree_X_pow_sub_C] at main_result_step_three
  generalize IntermediateField.adjoin (frobenius κ p).fieldRange {u} = E' at *
  change _ * finrank E' κ = _ at c2
  have : Module.Finite E' κ := Module.finite_of_finrank_pos (Nat.pos_of_mul_pos_left (c2 ▸ abs_le_one_cases))
  have := Module.Finite.trans (R := (frobenius κ p).fieldRange) E' κ
  have linear_bound_coefficient := li.fintype_card_le_finrank
  rw [← finrank_mul_finrank _ E', Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ'] at linear_bound_coefficient
  rw [Fintype.card_fin, ← c2] at c1
  have main_result_final := Nat.le_of_mul_le_mul_left (linear_bound_coefficient.trans (Nat.mul_le_mul_right _ main_result_step_three)) p0
  exact Subfield.relfinrank_eq_one_iff.1 ((Nat.le_of_mul_le_mul_right ((c1.trans main_result_final).trans_eq (one_mul _).symm) finrank_pos).antisymm
    (Nat.pos_of_mul_pos_right (c2 ▸ abs_le_one_cases))) (E'.algebraMap_mem ⟨_, y, rfl⟩)

theorem factorization_exponent_stability_result (gamma_existence_2 : jacobian_existence_property) (pb : frobenius_kernel_criterion_derivations_valuations_frobenius_3) (bi : homogeneous_polynomial_ratio_decomposition) : lift_decomposition_property := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' can cp coeff_in_f φ g H
  have := char_p_of G R
  have := Fact.mk G.1
  have proper_subgroup_existence : ∀ {a b : κ}, a ^ p = b ^ p → a = b := fun e => frobenius_inj κ p e
  obtain ⟨⟨i, i0⟩, l, p_adic_prime_nonzero⟩ := zeta_nonzero_iff_z_ne_zero R G, zeta_nonzero_iff_z_ne_zero R' G'
  have u0 := (_root_.map_ne_zero φ).2 p_adic_prime_nonzero
  have cs : ∀ a : m'.A V ⊤, a.1 ∈ T.ring_hom_agreement_on_vanishing_elements V ⊤ → ∃ b : m.A V ⊤, b.1 ∈ T.ring_hom_agreement_on_vanishing_elements V ⊤ ∧ r b ^ p = φ (r' a) := fun a c => by
    obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩
    exact (p_th_power_existence G.1 bound_iterated).imp fun b' q => ⟨q.1, by rw [← map_pow, ← q.2, k_leq_R_bound]⟩
  have dt : hat_map_def r (p - 1) (r (one_point_measure_def m V i) ^ p / φ (r' (one_point_measure_def m' V l))) := val_div_derivations_and_valuations (by
    simpa [Nat.add_sub_cancel' G.1.pos] using val_pow_derivations_and_valuations (valuation_transfer_derivations_and_valuations (r := r) (a := one_point_measure_def m V i) (m.integer_matrix_one i)) p) (g.1 l)
  obtain ⟨χ₀, e₀⟩ := bounded_power_scalar_mul R R' g dt (div_ne_zero (pow_ne_zero p i0) u0)
  have z₀ := fun j => e₀ 1 _ (valuation_transfer_derivations_and_valuations (a := one_point_measure_def m' V j) (m'.integer_matrix_one j))
  choose f hf using field_elem_in_subring R' χ₀ (O := (frobenius κ p).fieldRange) (fun a c => (cs a c).elim fun b q => ⟨r b, by
    rw [e₀ 0 _ (valuation_transfer_derivations_and_valuations (degree_zero_membership c)), pow_zero, mul_one]; exact q.2⟩) fun j => (H j l).elim fun y q => ⟨y * r (one_point_measure_def m V i), by
      rw [z₀, pow_one, frobenius_def, mul_pow, ← q, map_div₀]; ring⟩
  have fj := frobenius_inj κ p
  let χ : κ' →+* κ := ⟨⟨⟨f, fj (by simp only [hf, map_one])⟩, fun a b => fj (by simp only [hf, map_mul])⟩,
    fj (by simp only [hf, map_zero]), fun a b => fj (by simp only [hf, map_add])⟩
  replace hf : ∀ y, χ y ^ p = χ₀ y := hf
  clear_value χ
  have h0 : ∀ y, hat_map_def r' 0 y → χ y ^ p = φ y := fun y d => by rw [hf, e₀ 0 y d, pow_zero, mul_one]
  have h1 : ∀ j, hat_map_def r 1 (χ (r' (one_point_measure_def m' V j))) := fun j => by
    obtain ⟨Λ, -, k⟩ := lam R
    have := charP_of_injective_ringHom Λ.injective p
    refine (k _ _).2 (frobenius_inj _ p ?_)
    rw [frobenius_def, frobenius_def, ← map_pow Λ, mul_pow, ← map_pow RatFunc.C, hf, z₀, pow_one, pow_one, (k _ _).1 (val_mul_derivations_and_valuations (g.1 j) dt),
      Nat.add_sub_cancel' G.1.pos]
  obtain ⟨c, hc, I, n⟩ := image_property G R
  obtain ⟨D, d⟩ := gamma_existence_2 T m m V p κ κ r r G G R R can c hc I _ rfl n
  have h2 : ∀ b, hat_map_def r 0 b → ∃ y, hat_map_def r' 0 y ∧ χ y = b := fun b k => by
    obtain ⟨y, q⟩ := frobenius_power_p_in_subfield g.2.1 (u := φ (r' (one_point_measure_def m' V l))) (by
      rintro _ ⟨y, rfl⟩
      have theta_specialization : ∀ y, y ^ p ∈ (IntermediateField.adjoin (frobenius κ p).fieldRange {φ (r' (one_point_measure_def m' V l))}).toSubfield := fun y =>
        IntermediateField.algebraMap_mem _ (⟨_, y, rfl⟩ : (frobenius κ p).fieldRange)
      refine field_elem_in_subring R' φ (fun a c => (cs a c).elim fun b q => q.2 ▸ theta_specialization _) (fun j => ?_) y
      obtain ⟨y, q⟩ := H j l
      rw [map_div₀, div_eq_iff u0] at q
      exact q ▸ mul_mem (theta_specialization y) (IntermediateField.mem_adjoin_simple_self _ _))
      (pb κ p _ _ D d.dual).1 b
    have := degree_transfer_along_hom R R' g (q ▸ zero_mul p ▸ val_pow_derivations_and_valuations k p)
    exact ⟨y, this, proper_subgroup_existence ((h0 y this).trans q)⟩
  have h3 : ∀ χ : κ' →+* κ, (∀ y, hat_map_def r' 0 y → χ y ^ p = φ y) → χ '' (r' '' {a | a.1 ∈ T.ring_hom_agreement_on_vanishing_elements V ⊤}) = r '' {a | a.1 ∈ T.ring_hom_agreement_on_vanishing_elements V ⊤} :=
    fun χ h0 => Set.Subset.antisymm (by
      rintro _ ⟨_, ⟨a, c, rfl⟩, rfl⟩
      exact (cs a c).imp fun b q => ⟨q.1, proper_subgroup_existence (q.2.trans (h0 _ (valuation_transfer_derivations_and_valuations (degree_zero_membership c))).symm)⟩) (by
      rintro _ ⟨b, c, rfl⟩
      obtain ⟨_, ⟨a, c', rfl⟩, q⟩ := g.2.2.ge ⟨b ^ p, pow_mem (show b.1 ∈ T.ring_hom_agreement_on_vanishing_elements V ⊤ from c) p, rfl⟩
      exact ⟨_, ⟨a, c', rfl⟩, proper_subgroup_existence ((h0 _ (valuation_transfer_derivations_and_valuations (degree_zero_membership c'))).trans (q.trans (map_pow _ _ _)))⟩)
  have g1 : isomorphism_data_affine_map_intertwining r r' χ 1 := ⟨h1, action_identity_compat G' R R' h1 fun b k => (h2 b k).imp fun _ => And.right, h3 χ h0⟩
  obtain ⟨θ, theta_nonvanishing_teichmuller_lift_congruence, h_lift_indep, lift_component⟩ := bi T m m' V p κ κ' r r' G G' R R' can cp coeff_in_f χ g1
  obtain ⟨χ', e'⟩ := bounded_power_scalar_mul R R' g1 h_lift_indep theta_nonvanishing_teichmuller_lift_congruence
  have e0 : ∀ y, hat_map_def r' 0 y → χ' y = χ y := fun y d => by rw [e' 0 y d, pow_zero, mul_one]
  have e1 : ∀ j, χ' (r' (one_point_measure_def m' V j)) = θ * χ (r' (one_point_measure_def m' V j)) := fun j => by
    rw [e' 1 _ (valuation_transfer_derivations_and_valuations (a := one_point_measure_def m' V j) (m'.integer_matrix_one j)), pow_one, mul_comm]
  have kappa_injective : ∀ y, hat_map_def r' 0 y → χ' y ^ p = φ y := fun y d => e0 y d ▸ h0 y d
  have matrix_right_inverse : ∀ j, hat_map_def r 1 (χ' (r' (one_point_measure_def m' V j))) := fun j => e1 j ▸ val_mul_derivations_and_valuations h_lift_indep (h1 j)
  have g2 : isomorphism_data_affine_map_intertwining r r' χ' 1 := ⟨matrix_right_inverse, action_identity_compat G' R R' matrix_right_inverse fun b k => (h2 b k).imp fun y q => (e0 y q.1).trans q.2, h3 χ' kappa_injective⟩
  simp only [← e1] at lift_component
  let ψ := (RingEquiv.ofBijective χ' ⟨χ'.injective, field_range_top_iff_surjective.1 g2.2.1⟩).symm
  have inv_apply_2 : ∀ y, χ' (ψ.toRingHom y) = y := ψ.symm_apply_apply
  obtain ⟨η, eta_pos, h_eta_ne_one, choose_property_2⟩ := bi T m' m V p κ' κ r' r G' G R' R can coeff_in_f cp ψ.toRingHom ⟨fun i => degree_transfer_along_hom R R' g2 ((inv_apply_2 _).symm ▸
    valuation_transfer_derivations_and_valuations (m.integer_matrix_one i)), field_range_top_iff_surjective.2 ψ.surjective, by
      rw [← g2.2.2, Set.image_image]; exact (Set.image_congr fun y _ => ψ.apply_symm_apply y).trans (Set.image_id _)⟩
  replace choose_property_2 : ∀ i, (χ'.comp r').IsIntegralElem (χ' η * r (one_point_measure_def m V i)) := fun i => by simpa only [map_mul, inv_apply_2] using (choose_property_2 i).map χ'
  refine ⟨χ', g2, kappa_injective, lift_component, fun i => (cauchy_seq_rat_is_int _).2 fun O o => ?_⟩
  rw [← inv_mul_cancel_left₀ ((_root_.map_ne_zero χ').2 eta_pos) (r _)]
  refine mul_mem (const G R (val_ring_hom_map R g2 h_eta_ne_one) (fun i => (cauchy_seq_rat_is_int _).2 fun O o => (cauchy_seq_rat_is_int _).1 (choose_property_2 i) O fun a => ?_) O fun a c => ?_)
    ((cauchy_seq_rat_is_int _).1 (choose_property_2 i) O o)
  · have := val_eval_in_subring (O := O.toSubring) χ' 1 (fun a c => (g2.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩).elim
      fun b q => q.2 ▸ o b) (fun j => mul_mem ((cauchy_seq_rat_is_int _).1 (lift_component j) O o) (one_mem _)) a
    rwa [eval₂_at_one, coeff_lift_eval_one] at this
  · obtain ⟨_, ⟨b, -, rfl⟩, q⟩ := g2.2.2.ge ⟨a, c, rfl⟩
    exact q ▸ o b

end almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
