import Proofs.witt_vector_word_properties

open Filter
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds bounded_height_framework.algebraic_number_theory_minkowski

namespace witt_ideal_teichmuller_lift

section Witt
variable {A : Type} [CommRing A]

private def monoid_algebra_lift_id (A : Type) [CommRing A] : integer_monoid_algebra A →ₐ[ℤ] A :=
  MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem alg_hom_lift_of (t : A) : monoid_algebra_lift_id A (single_element t) = t := by simp [monoid_algebra_lift_id, single_element]

private theorem monoid_algebra_add_hom_ext {B : Type} [AddCommGroup B] (f g : integer_monoid_algebra A →+ B)
    (h : ∀ t, f (single_element t) = g (single_element t))
    (χ : integer_monoid_algebra A) : f χ = g χ := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul z _ hx => rw [map_zsmul, map_zsmul, hx]

private def ideal_quotient_comp (A : Type) [CommRing A] : A →+ integer_monoid_algebra A ⧸ witt_ideal A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (single_element t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact witt_bracket_in_ideal s t

private theorem lift_eq_zero_mem_ideal {χ : integer_monoid_algebra A} (h : monoid_algebra_lift_id A χ = 0) : χ ∈ witt_ideal A := by
  have key : Ideal.Quotient.mk (witt_ideal A) χ = ideal_quotient_comp A (monoid_algebra_lift_id A χ) :=
    monoid_algebra_add_hom_ext (Ideal.Quotient.mk (witt_ideal A) : integer_monoid_algebra A →+ integer_monoid_algebra A ⧸ witt_ideal A)
      ((ideal_quotient_comp A).comp (monoid_algebra_lift_id A : integer_monoid_algebra A →+ A)) (fun t => by
        change Ideal.Quotient.mk (witt_ideal A) (single_element t) = ideal_quotient_comp A (monoid_algebra_lift_id A (single_element t))
        rw [alg_hom_lift_of]
        rfl) χ
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

omit [Fact p.Prime] [PerfectRing A p] in
private theorem p_mem_ideal : (p : integer_monoid_algebra A) ∈ witt_ideal A :=
  lift_eq_zero_mem_ideal (by rw [map_natCast, CharP.cast_eq_zero])

private theorem ideal_sq_le_self_mul_sq_sup_span : witt_ideal A ≤ witt_ideal A * witt_ideal A ⊔ Ideal.span {(p : integer_monoid_algebra A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (single_element a) (single_element b)
  obtain ⟨v, boolean_component_weight⟩ := exists_add_pow_prime_eq hp (additivity_defect a b) (single_element (a + b))
  have hsum : additivity_defect a b + single_element (a + b) = single_element a + single_element b := by rw [additivity_defect, sub_add_cancel]
  have key : additivity_defect (frobenius A p a) (frobenius A p b) =
      additivity_defect a b ^ p + p * (additivity_defect a b * single_element (a + b) * v - single_element a * single_element b * u) := by
    rw [additivity_defect, ← map_add]
    simp only [frobenius_def, teichmuller_map_pow]
    rw [hsum] at boolean_component_weight
    linear_combination boolean_component_weight - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (witt_bracket_in_ideal a b) p)

private theorem ideal_le_self_pow_sup_span (n : ℕ) : witt_ideal A ≤ witt_ideal A ^ n ⊔ Ideal.span {(p : integer_monoid_algebra A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ideal_sq_le_self_mul_sq_sup_span p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _

omit [CharP A p] [PerfectRing A p] in
private theorem vershkin_coeff_zero (χ : integer_monoid_algebra A) : (scaled_width_nnreal p A χ).coeff 0 = monoid_algebra_lift_id A χ :=
  monoid_algebra_add_hom_ext ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp
    (scaled_width_nnreal p A : integer_monoid_algebra A →+ WittVector p A)) (monoid_algebra_lift_id A : integer_monoid_algebra A →+ A) (fun t => by
      change (scaled_width_nnreal p A (single_element t)).coeff 0 = monoid_algebra_lift_id A (single_element t)
      rw [teichmuller_verschiebung_compose, alg_hom_lift_of, WittVector.teichmuller_coeff_zero]) χ

private theorem ideal_power_implies_divisibility {n : ℕ} {χ : integer_monoid_algebra A} (h : χ ∈ witt_ideal A ^ n) :
    (p : WittVector p A) ^ n ∣ scaled_width_nnreal p A χ := by
  have h₁ : (witt_ideal A).map (scaled_width_nnreal p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        vershkin_coeff_zero]
    simp [additivity_defect, alg_hom_lift_of]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

theorem divisibility_implies_ideal_power {n : ℕ} {χ : integer_monoid_algebra A} (h : (p : WittVector p A) ^ n ∣ scaled_width_nnreal p A χ) :
    χ ∈ witt_ideal A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ witt_ideal A := by
      refine lift_eq_zero_mem_ideal ?_
      rw [← vershkin_coeff_zero p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero,
          Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (ideal_le_self_pow_sup_span p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (ideal_power_implies_divisibility p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : scaled_width_nnreal p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (p_mem_ideal p)

end Witt

section Swap
variable {p m : ℕ}

def swap_finsupp_equiv (a b : ℕ) : transfer_structure_congruence p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun l hl => by
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]⟩

theorem swap_equiv_component (a b : ℕ) (v : finsupp_zmod_p_pow p m) (l : ℕ) : (swap_finsupp_equiv a b : transfer_structure_congruence p m).1 v l =
    v (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ v l = _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap]

theorem swap_finsupp_equiv_single_apply (a b l : ℕ) : (swap_finsupp_equiv a b : transfer_structure_congruence p m).1 (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ _ = _
  rw [Finsupp.equivMapDomain_single]

variable {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem swap_eq_zero_iff (l : ℕ) : Equiv.swap a b l = 0 ↔ l = 0 := by
  constructor
  · intro h
    by_contra hl
    rcases eq_or_ne l a with rfl | h₁
    · rw [Equiv.swap_apply_left] at h; exact hb h
    rcases eq_or_ne l b with rfl | h₂
    · rw [Equiv.swap_apply_right] at h; exact ha h
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at h; exact hl h
  · rintro rfl
    exact Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm

theorem swap_finsupp_equiv_zero (v : finsupp_zmod_p_pow p m) : (swap_finsupp_equiv a b : transfer_structure_congruence p m).1 v 0 = v 0 := by
  rw [swap_equiv_component, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem swap_finsupp_equiv_single_zero : (swap_finsupp_equiv a b : transfer_structure_congruence p m).1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 := by
  rw [swap_finsupp_equiv_single_apply, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem swap_commutes_with_zero_lev (u : finsupp_zmod_p_pow p m) :
    swap_finsupp_equiv a b * elementary_row_equiv 0 u = elementary_row_equiv 0 ((swap_finsupp_equiv a b : transfer_structure_congruence p m).1 u) * swap_finsupp_equiv a b := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
  have e : (swap_finsupp_equiv a b : transfer_structure_congruence p m).1 (u.erase 0) = ((swap_finsupp_equiv a b : transfer_structure_congruence p m).1 u).erase 0 := by
    ext l
    rw [swap_equiv_component, Finsupp.erase_apply, Finsupp.erase_apply, swap_equiv_component]
    by_cases hl : l = 0
    · rw [ite_eq_left hl, ite_eq_left ((swap_eq_zero_iff ha hb l).2 hl)]
    · rw [ite_eq_right hl, ite_eq_right (mt (swap_eq_zero_iff ha hb l).1 hl)]
  rw [elementary_row_equiv_apply, elementary_row_equiv_apply, map_add, map_smul, e, swap_finsupp_equiv_zero ha hb]

theorem single_zero_one_identity : level_set_preservation_module_map_teichmuller (swap_finsupp_equiv a b : transfer_structure_congruence p m) (Finsupp.single 0 1)
    (Finsupp.single 0 1) := fun c => by
  have e : (swap_finsupp_equiv a b : transfer_structure_congruence p m).1.toLinearMap =
      Finsupp.lmapDomain (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) (Equiv.swap a b) := by
    refine Finsupp.lhom_ext fun l r => ?_
    change Finsupp.equivMapDomain _ _ = _
    rw [Finsupp.equivMapDomain_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [map_scalar_mult, level_set_submodule, e, Finsupp.lmapDomain_supported]
  congr 1
  ext l
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [← hk]
    by_cases h : k = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (mt (swap_eq_zero_iff ha hb k).1 h)]
  · intro hl
    refine ⟨Equiv.swap a b l, ?_, Equiv.swap_apply_self _ _ _⟩
    rw [← hl]
    by_cases h : l = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne (mt (swap_eq_zero_iff ha hb l).1 h), Finsupp.single_eq_of_ne h]
end Swap

section sum_elimination_family_construction
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}
  {a b : ℕ}
  (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem ghost_component_mul_commute (u : finsupp_zmod_p_pow p m) (D : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    X.a (swap_finsupp_equiv a b) * X.indicator_nnreal_module_map_teichmuller 0 u D t =
        X.indicator_nnreal_module_map_teichmuller 0 ((swap_finsupp_equiv a b : transfer_structure_congruence p m).1 u) D t * X.a (swap_finsupp_equiv a b) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [equivariant_zeta_structure.conjugation_element_zero_t, equivariant_zeta_structure.conjugation_element_zero_t, mul_one, one_mul]
  · have c := torus_zeta_congruence.a_commutes_with_tor X (single_zero_one_identity (p := p) (m := m) ha hb) D t
    have hS : X.a (swap_finsupp_equiv a b) * X.a (elementary_row_equiv 0 u) =
        X.a (elementary_row_equiv 0 ((swap_finsupp_equiv a b : transfer_structure_congruence p m).1 u)) * X.a (swap_finsupp_equiv a b) := by
      rw [← map_mul, ← map_mul, swap_commutes_with_zero_lev ha hb]
    rw [equivariant_zeta_structure.indicator_nnreal_module_map_teichmuller, equivariant_zeta_structure.indicator_nnreal_module_map_teichmuller, dite_eq_right t.ne_zero, dite_eq_right t.ne_zero, Units.mk0_val,
        map_inv]
    set A := X.a (swap_finsupp_equiv a b)
    set T := units_to_order_iso ((X.coordinate_cell 0).tor p D t)
    have c_k_in_T : A * T = T * A := c.eq
    have h_comm : A * T⁻¹ = T⁻¹ * A := c.inv_right.eq
    calc A * (T⁻¹ * X.a (elementary_row_equiv 0 u) * T) = (A * T⁻¹) * X.a (elementary_row_equiv 0 u) * T := by simp only [mul_assoc]
      _ = T⁻¹ * (A * X.a (elementary_row_equiv 0 u)) * T := by rw [h_comm]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (elementary_row_equiv 0 ((swap_finsupp_equiv a b : transfer_structure_congruence p m).1 u)) * (A * T) := by
        rw [hS]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (elementary_row_equiv 0 ((swap_finsupp_equiv a b : transfer_structure_congruence p m).1 u)) * T * A := by
        rw [c_k_in_T]; simp only [mul_assoc]

theorem swap_commutes_with_X_witt_ideal_teichmuller_lift_3 (D : ℕ) (w : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    X.a (swap_finsupp_equiv a b) * X.prod_X_over_list D w =
      X.prod_X_over_list D (w.map fun l => ((swap_finsupp_equiv a b : transfer_structure_congruence p m).1 l.1, l.2)) * X.a (swap_finsupp_equiv a b) := by
  induction w with
  | nil => simp [equivariant_zeta_structure.prod_X_over_list]
  | cons l w ih =>
    simp only [equivariant_zeta_structure.prod_X_over_list, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, ghost_component_mul_commute X ha hb, mul_assoc, ih, mul_assoc]

theorem swap_fixes_zeta : X.a (swap_finsupp_equiv a b) • X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) = X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) := by
  rw [X.action_on_zeta_equiv _ (dual_map_satisfies_property _), equiv_map_commute, swap_finsupp_equiv_single_zero ha hb]

theorem smul_map_compat (w : indexed_weighted_list_type p m ι) (D : ℕ) (i : ι) :
    X.a (swap_finsupp_equiv a b) • X.field_element_at_index_definition w D i = X.field_element_at_index_definition
        (w.map fun l => ((swap_finsupp_equiv a b : transfer_structure_congruence p m).1 l.1, l.2)) D i := by
  rw [equivariant_zeta_structure.field_element_at_index_definition, equivariant_zeta_structure.field_element_at_index_definition, equivariant_zeta_structure.power_2, equivariant_zeta_structure.power_2, ← mul_smul, swap_commutes_with_X_witt_ideal_teichmuller_lift_3 X ha hb, mul_smul,
      swap_fixes_zeta X ha hb]
  simp [indexed_weighted_list_type.at, List.map_map, Function.comp_def]

omit ha hb in
theorem map_range_compat (w : indexed_weighted_list_type p m ι) :
    state_predicate (w.map fun l => ((swap_finsupp_equiv a b : transfer_structure_congruence p m).1 l.1, l.2)) =
      Finsupp.mapRange.addMonoidHom (swap_finsupp_equiv a b : transfer_structure_congruence p m).1.toLinearMap.toAddMonoidHom
          (state_predicate w) := by
  induction w with
  | nil => simp [state_predicate]
  | cons l w ih =>
    rw [List.map_cons, to_finsupp_cons, to_finsupp_cons, ih, map_add, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    rfl

theorem smul_mapRange (x : adjoin_degree_subfield p m ι) :
    approx_convergence p (fun D i => X.a (swap_finsupp_equiv a b) • X.one_point_to_k x D i)
      (X.one_point_to_k (Finsupp.mapRange.addMonoidHom
          (swap_finsupp_equiv a b : transfer_structure_congruence p m).1.toLinearMap.toAddMonoidHom x)) :=
  (approx_convergence.approx_eq_gamma fun D i => by rw [equivariant_zeta_structure.one_point_to_k, smul_map_compat X ha hb]).trans
    ((X.coeff_equiv_coeff_map _).trans (approx_convergence.approx_eq_gamma fun D i => by rw [map_range_compat, coeff_char_roundtrip]))
end sum_elimination_family_construction

theorem vanishing_condition_witt_ideal_teichmuller_lift {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)
    {ι : Type} {a : ℕ}
    (ha : a ≠ 0) {δ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (hδ : δ ∈ witt_ideal (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ^ (m + 1)) :
    approx_convergence p (X.one_point_to_k (char_coeff_map_range δ (single_finsupp_probabilistic_independence_bounds a))) (X.one_point_to_k (0 : adjoin_degree_subfield p m ι)) := by
  have hm : Finsupp.mapRange.addMonoidHom (swap_finsupp_equiv 1 a : transfer_structure_congruence p m).1.toLinearMap.toAddMonoidHom
      (char_coeff_map_range δ (single_finsupp_probabilistic_independence_bounds 1)) =
      char_coeff_map_range δ (single_finsupp_probabilistic_independence_bounds a) := by
    ext1 t
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, eval_apply_x, eval_apply_x]
    change (swap_finsupp_equiv 1 a : transfer_structure_congruence p m).1 (δ.coeff t • single_finsupp_probabilistic_independence_bounds 1) = _
    rw [map_zsmul, swap_finsupp_equiv_single_apply, Equiv.swap_apply_left]
  have h₁ := (X.congruent_characters_equivalence (χ := δ) (χ' := 0) (by rwa [sub_zero])).smul fun _ _ =>
      X.a (swap_finsupp_equiv 1 a)
  rw [eval_zero_module_map_teichmuller] at h₁
  have h₂ := smul_mapRange X one_ne_zero ha (char_coeff_map_range δ (single_finsupp_probabilistic_independence_bounds 1))
  rw [hm] at h₂
  refine h₂.symm.trans (h₁.trans (approx_convergence.approx_eq_gamma fun D i => ?_))
  rw [equivariant_zeta_structure.coeff_map_zero, swap_fixes_zeta X one_ne_zero ha]

section evaluation_continuity_factorization
variable {p m : ℕ} [Fact p.Prime]

def lift_to_nat_witt (p : ℕ) [Fact p.Prime] : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* (ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
  RingHom.pi fun i => ((iterateFrobeniusEquiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p i).symm : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p ≃+* algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p).toRingHom

def map_witt_components (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : indexed_weighted_list_type p m ℕ := u.map fun l => (l.1, lift_to_nat_witt p l.2)

theorem identity_witt_ideal_teichmuller_lift {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) (D : ℕ)
    (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    X.power_2 D (map_second_component_frobenius D u) = X.field_element_at_index_definition (map_witt_components u) D D := by
  simp only [equivariant_zeta_structure.field_element_at_index_definition, indexed_weighted_list_type.at, map_witt_components, map_second_component_frobenius, List.map_map, Function.comp_def]
  rfl

def witt_teichmuller_sum_witt_ideal_teichmuller_lift (a : ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : integer_monoid_algebra (ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
  (u.map fun l => (((l.1 a).val : ℕ) : ℤ) • single_element (lift_to_nat_witt p l.2)).sum

theorem finset_sum_reconstruction (S : Finset ℕ) (w : finsupp_zmod_p_pow p m) (hS : ∀ a, w a ≠ 0 → a ∈ S) :
    ∑ a ∈ S, (((w a).val : ℕ) : ℤ) • (single_finsupp_probabilistic_independence_bounds a : finsupp_zmod_p_pow p m) = w := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single k (fun a _ hak => by
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hak),
      smul_zero]) (fun h => absurd hk h), Finsupp.smul_apply, Finsupp.single_eq_same]
    simp
  · rw [Finset.sum_eq_zero fun a ha => by
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun e => hk (by rw [e]; exact ha)),
          smul_zero]]
    by_contra h
    exact hk (hS k (Ne.symm h))

theorem sum_decomposition_witt_ideal_teichmuller_lift (S : Finset ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (hS : ∀ l ∈ u, ∀ a, l.1 a ≠ 0 → a ∈ S) :
    state_predicate (map_witt_components u) = ∑ a ∈ S, char_coeff_map_range (witt_teichmuller_sum_witt_ideal_teichmuller_lift a u) (single_finsupp_probabilistic_independence_bounds a) := by
  induction u with
  | nil => simp [map_witt_components, state_predicate, witt_teichmuller_sum_witt_ideal_teichmuller_lift, eval_zero_module_map_teichmuller]
  | cons l u ih =>
    have e : map_witt_components (l :: u) = (l.1, lift_to_nat_witt p l.2) :: map_witt_components u := rfl
    rw [e, to_finsupp_cons, ih fun l' hl' => hS l' (List.mem_cons_of_mem _ hl')]
    simp only [witt_teichmuller_sum_witt_ideal_teichmuller_lift, List.map_cons, List.sum_cons, eval_add_module_map_teichmuller, Finset.sum_add_distrib, eval_smul_single_module_map_teichmuller_2]
    rw [← Finsupp.single_finsetSum, finset_sum_reconstruction S l.1 (hS l List.mem_cons_self)]

theorem wittVector_map_identity (a : ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    scaled_width_nnreal p (ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_teichmuller_sum_witt_ideal_teichmuller_lift a u) = WittVector.map (lift_to_nat_witt p) (witt_vector_word_sum u a) := by
  induction u with
  | nil => simp [witt_teichmuller_sum_witt_ideal_teichmuller_lift, witt_vector_word_sum]
  | cons l u ih =>
    have e : witt_vector_word_sum (l :: u) = WittVector.teichmuller p l.2 • witt_vector_of_poly l.1 + witt_vector_word_sum u := by
      simp [witt_vector_word_sum]
    simp only [witt_teichmuller_sum_witt_ideal_teichmuller_lift, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih, e, Finsupp.add_apply, map_add, map_zsmul, teichmuller_verschiebung_compose, Finsupp.smul_apply, witt_vector_of_poly,
        Finsupp.mapRange_apply,
      smul_eq_mul, map_mul, WittVector.map_teichmuller, map_natCast, zsmul_eq_mul, Int.cast_natCast,
          mul_comm]
end evaluation_continuity_factorization

private theorem perfect_ring_instance (p : ℕ) [Fact p.Prime] : PerfectRing (ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (p := p)).comp_left⟩

theorem teichmuller_congruence {p m : ℕ} [Fact p.Prime] {u u' : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}
    (h : (witt_vector_word_sum u).sub_module_monotone_structure (m + 1) (witt_vector_word_sum u')) (a : ℕ) :
    witt_teichmuller_sum_witt_ideal_teichmuller_lift a u - witt_teichmuller_sum_witt_ideal_teichmuller_lift a u' ∈ witt_ideal (ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ^ (m + 1) := by
  have := perfect_ring_instance p
  refine divisibility_implies_ideal_power p ?_
  obtain ⟨c, hc⟩ := h a
  refine ⟨WittVector.map (lift_to_nat_witt p) c, ?_⟩
  rw [map_sub, wittVector_map_identity, wittVector_map_identity, ← map_sub, hc, map_mul, map_pow, map_natCast]

section dimension_bound_under_perturbation
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

theorem perturbation_preserves_rank (z : adjoin_degree_subfield p m ι) {a : ℕ} (ha : a ≠ 0) {δ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}
    (hδ : δ ∈ witt_ideal (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ^ (m + 1)) : approx_convergence p (X.one_point_to_k (z + char_coeff_map_range δ (single_finsupp_probabilistic_independence_bounds a))) (X.one_point_to_k z) :=
  (X.coeff_map_add_witt_ring_over_predicate z _).symm.trans (((vanishing_condition_witt_ideal_teichmuller_lift X ha hδ).smul fun D i => X.nested_aeval_evaluation_map z D i).trans
    ((X.coeff_map_add_witt_ring_over_predicate z 0).trans (approx_convergence.approx_eq_gamma fun D i => by rw [add_zero])))

theorem finite_perturbation_preserves_rank (z : adjoin_degree_subfield p m ι) (S : Finset ℕ) (δ : ℕ → integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (h : ∀ a ∈ S, a ≠ 0 ∧ δ a ∈ witt_ideal (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ^ (m + 1)) :
    approx_convergence p (X.one_point_to_k (z + ∑ a ∈ S, char_coeff_map_range (δ a) (single_finsupp_probabilistic_independence_bounds a))) (X.one_point_to_k z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using approx_convergence.Le_refl _
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, add_comm (char_coeff_map_range _ _), ← add_assoc]
    obtain ⟨h₀, h₁⟩ := h b (Finset.mem_insert_self _ _)
    exact (perturbation_preserves_rank X _ h₀ h₁).trans (ih fun a ha => h a (Finset.mem_insert_of_mem ha))
end dimension_bound_under_perturbation

end witt_ideal_teichmuller_lift

open witt_ideal_teichmuller_lift in
theorem main_result_witt_vector_fundamentals_3 : witt_ideal_teichmuller_lift := by
  classical
  intro p _ m Ω κ X _ u u' hu hu' hc
  set S := ((u ++ u').toFinset.biUnion fun l => l.1.support).erase 0
  have hS : ∀ v : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), (∀ l ∈ v, l.1 0 = 0) → (∀ l ∈ v, l ∈ u ++ u') →
      ∀ l ∈ v, ∀ a, l.1 a ≠ 0 → a ∈ S := fun v h0 boolean_component_weight l hl a ha =>
    Finset.mem_erase.2 ⟨fun e => ha (e ▸ h0 l hl),
      Finset.mem_biUnion.2 ⟨l, List.mem_toFinset.2 (boolean_component_weight l hl), Finsupp.mem_support_iff.2 ha⟩⟩
  have e : state_predicate (map_witt_components u) = state_predicate (map_witt_components u') + ∑ a ∈ S,
      char_coeff_map_range (witt_teichmuller_sum_witt_ideal_teichmuller_lift a u - witt_teichmuller_sum_witt_ideal_teichmuller_lift a u') (single_finsupp_probabilistic_independence_bounds a) := by
    rw [sum_decomposition_witt_ideal_teichmuller_lift S u (hS u hu fun l hl => List.mem_append_left _ hl),
      sum_decomposition_witt_ideal_teichmuller_lift S u' (hS u' hu' fun l hl => List.mem_append_right _ hl),
          ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sub_eq_add_neg, eval_add_module_map_teichmuller, eval_neg_module_map_teichmuller]
    abel
  have of_target := finite_perturbation_preserves_rank X (state_predicate (map_witt_components u')) S _ fun a ha =>
    ⟨Finset.ne_of_mem_erase ha, teichmuller_congruence hc a⟩
  rw [← e] at of_target
  obtain ⟨c, hc⟩ := ((X.coeff_equiv_coeff_map _).trans of_target).trans (X.coeff_equiv_coeff_map _).symm
  exact ⟨c, hc.mono fun D hD => by rw [identity_witt_ideal_teichmuller_lift, identity_witt_ideal_teichmuller_lift]; exact hD D⟩

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
