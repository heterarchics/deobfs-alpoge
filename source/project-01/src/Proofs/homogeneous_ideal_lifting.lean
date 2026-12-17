import Proofs.ideal_saturation_main_2

set_option autoImplicit false
namespace ideal_saturation_main_theorems
open MvPolynomial hiding funext
namespace homogeneous_ideal_lifting
variable {N d : ℕ} {A E J ι κ : Type} [CommRing A] [IsDomain A] {P Q : ∀ (L : Type) [Field L], (A →+* L) → Prop}

theorem both (h : local_holds_globally A P) (h' : local_holds_globally A Q) : local_holds_globally A fun L _ φ => P L φ ∧ Q L φ := by
  obtain ⟨u, u0, a⟩ := h
  obtain ⟨v, v0, b⟩ := h'
  exact ⟨u * v, mul_ne_zero u0 v0, fun L _ φ e => by
    rw [map_mul] at e
    exact ⟨a L φ (left_ne_zero_of_mul e), b L φ (right_ne_zero_of_mul e)⟩⟩
omit [IsDomain A] in
theorem mono (h : local_holds_globally A P) (i : ∀ (L : Type) [Field L] φ, P L φ → Q L φ) : local_holds_globally A Q := h.imp fun _ a => ⟨a.1, fun L _ φ e => i L φ (a.2 L φ e)⟩
theorem cases {p : Prop} (h : ¬ p → local_holds_globally A fun L _ φ => ¬ P L φ) : local_holds_globally A fun L _ φ => P L φ → p := by
  by_cases c : p
  exacts [⟨1, one_ne_zero, fun _ _ _ _ _ => c⟩, mono (h c) fun _ _ _ a b => (a b).elim]
omit [IsDomain A] in
theorem const {f : exponential_map_posdef N A} (h : f.IsHomogeneous 0) : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h.totalDegree_le)
omit [IsDomain A] in
theorem linear_map_preserves_reduction {f : exponential_map_posdef N A} (h : f.IsHomogeneous 1) : f = ∑ i, C (f.coeff (Finsupp.single i 1)) * X i := by
  ext α
  simp only [coeff_sum, coeff_C_mul, coeff_X]
  by_cases c : α.degree = 1
  · obtain ⟨i, rfl⟩ := Finsupp.range_single_one.ge c
    simp [Finsupp.single_left_inj]
  · rw [h.coeff_eq_zero c]
    exact (Finset.sum_eq_zero fun i _ => by rw [ite_eq_right fun e => c (by rw [← e, Finsupp.degree_single]), mul_zero]).symm

variable [Fintype J] [Fintype ι] [Fintype κ] [Field E] (gb : graded_system_axioms) (group_span_via_action : flatness_lift_property) {G : J → exponential_map_posdef N A} (hG : ∀ j, (G j).IsHomogeneous d)
  (M : κ → ι → exponential_map_posdef N A) (r : ι → ℕ) {ψ : A →+* E} (hψ : Function.Injective ψ)
include gb in
omit [IsDomain A] [Fintype κ] in
theorem push {z : ι → exponential_map_posdef N A} (h : ∀ j, ∑ i, M j i * z i ∈ gen G) (L : Type) [Field L] (φ : A →+* L) (j) :
    ∑ i, map φ (M j i) * map φ (z i) ∈ gen (span_2 φ G) := by
  rw [((gb N A J G).2.2.2 L φ).1]
  simpa only [map_sum, map_mul] using Ideal.mem_map_of_mem (map φ) (h j)
include gb group_span_via_action hG hψ
theorem alg_indep_elim (W : Submodule E (ι → exponential_map_posdef N E)) {g : ι → exponential_map_posdef N E} (h1 : ∀ i, (g i).IsHomogeneous (r i)) (h2 : ∀ j, ∑ i, map ψ (M j i) * g i ∈ gen (span_2 ψ G))
    (h3 : g ∉ W) : ∃ z : ι → exponential_map_posdef N A, (∀ i, (z i).IsHomogeneous (r i)) ∧ (fun i => map ψ (z i)) ∉ W ∧
      ∀ (L : Type) [Field L] (φ : A →+* L) j, ∑ i, map φ (M j i) * map φ (z i) ∈ gen (span_2 φ G) := by
  obtain ⟨q, z, hz, u, u0, h⟩ := group_span_via_action N A J ι κ G _ M r hG
  obtain ⟨c, hc⟩ := h E ψ ((map_ne_zero_iff ψ hψ).2 u0) g h1 h2
  by_contra a
  refine h3 (Eq.mpr (congrArg (· ∈ W) (funext fun i => ?_)) (W.sum_mem fun t (_ : t ∈ Finset.univ) => W.smul_mem (c t)
    (by_contra fun b => a ⟨z t, (hz t).1, b, push gb M (hz t).2⟩)))
  simp only [hc i, Finset.sum_apply, Pi.smul_apply, smul_eq_C_mul]

theorem up (o : ι) (poly_f : r o = 0) : local_holds_globally A fun L _ φ => ∀ g : ι → exponential_map_posdef N L, (∀ i, (g i).IsHomogeneous (r i)) → g o = 1 →
    (∀ j, ∑ i, map φ (M j i) * g i ∈ gen (span_2 φ G)) → ∃ g : ι → exponential_map_posdef N E, (∀ i, (g i).IsHomogeneous (r i)) ∧ g o = 1 ∧
      ∀ j, ∑ i, map ψ (M j i) * g i ∈ gen (span_2 ψ G) := by
  obtain ⟨q, z, hz, h⟩ := group_span_via_action N A J ι κ G _ M r hG
  refine mono h fun L _ φ h g h1 h2 h3 => ?_
  obtain ⟨c, hc⟩ := h g h1 h3
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (((hc o).symm.trans h2).trans_ne one_ne_zero)
  have e := const (poly_f ▸ (hz t).1 o)
  generalize (z t o).coeff 0 = a at e
  have a0 : ψ a ≠ 0 := (map_ne_zero_iff ψ hψ).2 fun b => ht (by rw [e, b, C_0, map_zero, mul_zero])
  refine ⟨fun i => C (ψ a)⁻¹ * map ψ (z t i), fun i => (((hz t).1 i).map ψ).C_mul _, by beta_reduce; rw [e, map_C, ← C_mul, inv_mul_cancel₀ a0, C_1], fun j => ?_⟩
  simpa only [Finset.mul_sum, mul_left_comm (C _)] using (gen (span_2 ψ G)).mul_mem_left (C (ψ a)⁻¹) (push gb M (hz t).2 E ψ j)

theorem one_2 (W : Submodule E (exponential_map_posdef N E)) {k : ℕ} {f : exponential_map_posdef N E} (h1 : f.IsHomogeneous k) (h2 : truncation_cone_approximation (gen (span_2 ψ G)) f) (h3 : f ∉ W) :
    ∃ z : exponential_map_posdef N A, z.IsHomogeneous k ∧ map ψ z ∉ W ∧ ∀ (L : Type) [Field L] (φ : A →+* L), truncation_cone_approximation (gen (span_2 φ G)) (map φ z) := by
  choose e he using h2
  obtain ⟨z, term_one_x, total_scale, power_p_minus_one_in_closure⟩ := alg_indep_elim gb group_span_via_action hG (fun l (_ : Unit) => X l ^ e l) (fun _ => k) hψ (W.comap (LinearMap.proj ())) (g := fun _ => f)
    (fun _ => h1) (fun l => by simpa using he l) h3
  exact ⟨z (), term_one_x (), total_scale, fun L _ φ l => ⟨e l, by simpa using power_p_minus_one_in_closure L φ l⟩⟩

theorem finite_rank_spanning_set (pointwise_subset_of_family_eq : saturation_axioms) (addition_is_invariant : finite_place_integrality) {c : ℕ} (s : strong_effective_nullstellensatz_c c (span_2 ψ G)) : local_holds_globally A fun _ _ φ => has_rational_expansion (gen (span_2 φ G)) → has_rational_expansion (gen (span_2 ψ G)) := by
  refine cases fun h => ?_
  simp only [has_rational_expansion, not_forall] at h
  obtain ⟨k, _, _, χ, l, hl, integral_operator_analytic⟩ := h
  have b := (gb N E J (span_2 ψ G)).2.2.2 k χ
  have e : span_2 χ (span_2 ψ G) = span_2 (χ.comp ψ) G := funext fun j => map_map _ _ _
  obtain ⟨z, term_one_x, total_scale, power_p_minus_one_in_closure⟩ := one_2 gb group_span_via_action hG (ψ := χ.comp ψ) (χ.injective.comp hψ) ⊥ (f := ∑ i, C (l i) * X i)
    (IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ i).C_mul _) (e ▸ addition_is_invariant N c k J _ ((b.2.2.1 c).2 s) _ k (RingHom.id k) fun x hx => by
      rw [b.1] at hx
      simpa [eval₂_sum] using hl x ((((pointwise_subset_of_family_eq N E _).2.2.2.2.2.2 k χ).2.1 k _ x).1.1 hx))
    fun a => integral_operator_analytic (funext fun i => by simpa [coeff_sum, coeff_X, Finsupp.single_left_inj] using congrArg (·.coeff (Finsupp.single i 1)) ((Submodule.mem_bot _).1 a))
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((linear_map_preserves_reduction term_one_x).symm.trans_ne fun a => total_scale (by rw [a, map_zero]; exact zero_mem _))
  refine ⟨z.coeff (Finsupp.single i 1), fun a => hi (by rw [a, C_0, zero_mul]), fun L _ φ u sp => u ((algebraMap L (AlgebraicClosure L)).injective ?_)⟩
  rw [map_zero]
  refine congrFun (sp (AlgebraicClosure L) (algebraMap L _) (fun i => algebraMap L _ (φ (z.coeff (Finsupp.single i 1)))) fun x hx => ?_) i
  have := (((pointwise_subset_of_family_eq N L _).2.2.2.1 _ _ x).1.2 hx).2 _ (power_p_minus_one_in_closure L φ)
  rw [linear_map_preserves_reduction term_one_x] at this
  simpa [eval₂_sum] using this

theorem normal_form [CharZero A] (m_theorem : is_regular_at_valuation_homogeneous_polynomials_3) : local_holds_globally A fun _ _ φ => linear_generation_condition (saturation_2 (gen (span_2 φ G))) → linear_generation_condition (saturation_2 (gen (span_2 ψ G))) := by
  refine cases fun h => ?_
  simp only [linear_generation_condition, not_forall] at h
  obtain ⟨e, g, g1, g2, eta2_over_eta3_cubed⟩ := h
  choose a ha using g2
  have q : ∀ (L : Type) [Field L] (φ : A →+* L) (g : Fin N → exponential_map_posdef N L) (p : Fin N × Fin N × Fin N),
      ∑ i, map φ (X p.2.2 ^ a p.1 p.2.1 p.2.2 * ((if i = p.1 then X p.2.1 ^ e else 0) - if i = p.2.1 then X p.1 ^ e else 0)) * g i =
        X p.2.2 ^ a p.1 p.2.1 p.2.2 * (X p.2.1 ^ e * g p.1 - X p.1 ^ e * g p.2.1) := fun L _ φ g p => by
    simp [apply_ite (map φ), mul_assoc, ← Finset.mul_sum, sub_mul]
  let W : Submodule E (Fin N → exponential_map_posdef N E) :=
    { carrier := {g | ∃ f : exponential_map_posdef N E, f.IsHomogeneous 1 ∧ ∀ l, g l - X l ^ e * f ∈ saturation_2 (gen (span_2 ψ G))}
      add_mem' := fun ⟨f, f1, f2⟩ ⟨f', pair_three_eq_not, pair_four_eq_and⟩ => ⟨f + f', f1.add pair_three_eq_not, fun l => by
        convert add_mem (f2 l) (pair_four_eq_and l) using 1; rw [Pi.add_apply]; ring⟩
      zero_mem' := ⟨0, isHomogeneous_zero _ _ _, fun l => by simp⟩
      smul_mem' := fun c _ ⟨f, f1, f2⟩ => ⟨C c * f, f1.C_mul c, fun l => by
        convert Ideal.mul_mem_left _ (C c) (f2 l) using 1; rw [Pi.smul_apply, smul_eq_C_mul]; ring⟩ }
  obtain ⟨z, term_one_x, total_scale, power_p_minus_one_in_closure⟩ := alg_indep_elim gb group_span_via_action hG _ (fun _ => e + 1) hψ W g1 (fun p => (q E ψ g p).symm ▸ ha p.1 p.2.1 p.2.2) eta2_over_eta3_cubed
  obtain ⟨e₀, he⟩ := m_theorem N A J G _ hG
  refine mono (both he (up gb group_span_via_action hG (fun (p : Fin N × Fin N) => ![X p.2 ^ e₀ * z p.1, -(X p.2 ^ e₀ * X p.1 ^ e)]) ![0, 1] hψ 0 rfl)) fun L _ φ h n => ?_
  obtain ⟨f, f1, f2⟩ := n e (fun l => map φ (z l)) (fun l => (term_one_x l).map φ) fun l l' m => ⟨_, q L φ _ (l, l', m) ▸ power_p_minus_one_in_closure L φ (l, l', m)⟩
  obtain ⟨g, g1, g2, eta2_over_eta3_cubed⟩ := h.2 ![1, f] (Fin.forall_fin_two.2 ⟨isHomogeneous_one _ _, f1⟩) rfl fun p => by
    have := (h.1 _ (Nat.le_add_right _ _)).1 _ ((isHomogeneous_X_pow p.2 e₀).mul (((term_one_x p.1).map φ).sub ((isHomogeneous_X_pow p.1 e).mul f1)))
      ((saturation_2 _).mul_mem_left _ (f2 p.1))
    simpa [mul_sub, mul_assoc, ← sub_eq_add_neg] using this
  exact total_scale ⟨g 1, g1 1, fun l m => ⟨e₀, by simpa [g2, mul_sub, mul_assoc, ← sub_eq_add_neg] using eta2_over_eta3_cubed (l, m)⟩⟩

theorem triple_from_pair : local_holds_globally A fun L _ φ => (∀ f ∈ saturation_2 (gen (span_2 φ G)), f.IsHomogeneous d → f ∈ Submodule.span L (Set.range (span_2 φ G))) →
    ∀ f ∈ saturation_2 (gen (span_2 ψ G)), f.IsHomogeneous d → f ∈ Submodule.span E (Set.range (span_2 ψ G)) := by
  refine cases fun h => ?_
  simp only [not_forall] at h
  obtain ⟨f, f1, f2, pair_three_eq_not⟩ := h
  obtain ⟨z, term_one_x, total_scale, power_p_minus_one_in_closure⟩ := one_2 gb group_span_via_action hG hψ _ f2 f1 pair_three_eq_not
  refine mono (up gb group_span_via_action hG (fun (_ _ : Unit) => z) (fun _ => 0) hψ () rfl) fun L _ φ h n => ?_
  obtain ⟨g, -, g2, eta2_over_eta3_cubed⟩ := h (fun _ => 1) (fun _ => isHomogeneous_one _ _) rfl fun _ => by
    simpa [gen] using Submodule.span_le_restrictScalars L (exponential_map_posdef N L) _ (n _ (power_p_minus_one_in_closure L φ) (term_one_x.map φ))
  obtain ⟨q, field_extension_valuation_closure, existence_of_t_and_pi⟩ := ((gb N E J (span_2 ψ G)).2.1 (fun _ => d) fun j => (hG j).map ψ).2.2 _ (by simpa [g2] using eta2_over_eta3_cubed ()) d (term_one_x.map ψ)
  refine total_scale (existence_of_t_and_pi ▸ Submodule.sum_mem _ fun j _ => ?_)
  rw [const (f := q j) (Nat.sub_self d ▸ (field_extension_valuation_closure j).1), ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end homogeneous_ideal_lifting
open homogeneous_ideal_lifting

theorem saturation_graded_system_main_theorem : saturation_axioms → graded_system_axioms → field_extension_ideal_axioms → finite_place_integrality → flatness_lift_property → is_regular_at_valuation_homogeneous_polynomials_3 → property_base_change_ideal_saturation_main_theorems_2 → property_base_change_ideal_saturation_main_theorems_4 := by
  intro pointwise_subset_of_family_eq gb _ addition_is_invariant group_span_via_action m_theorem product_at_index_definition N n d a b A E J _ _ _ _ _ _ _ G hG
  have i := IsFractionRing.injective A E
  by_cases f : homogeneous_effective_property n d a b (span_2 (algebraMap A E) G)
  · exact mono (both (finite_rank_spanning_set gb group_span_via_action hG i pointwise_subset_of_family_eq addition_is_invariant f.2.1) (both (normal_form gb group_span_via_action hG i m_theorem) (triple_from_pair gb group_span_via_action hG i))) fun L _ φ h p =>
      ⟨f, h.1 p.2.1, h.2.1 p.2.2.1, h.2.2 p.2.2.2⟩
  · exact mono (product_at_index_definition N n d a b A E J G hG) fun L _ φ h p => (f (h p.1)).elim

end ideal_saturation_main_theorems
