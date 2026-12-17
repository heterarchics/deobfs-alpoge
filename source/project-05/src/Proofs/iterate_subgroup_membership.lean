module
public import Proofs.specialization_transcendence
public import Proofs.valuation_ring_specialization

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.galois_iterate_subgroup
open MvPolynomial

section Endomorphism
variable {W : Type} [AddCommGroup W] (H : AddSubgroup W) {g : Module.End ℤ W}

theorem iterate_mem_subgroup (hg : ∀ h ∈ H, g h ∈ H) (n : ℕ) {h : W} (hh : h ∈ H) : (g ^ n) h ∈ H := by
  induction n with
  | zero => simpa using hh
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hg _ ih

theorem aeval_mem_subgroup (hg : ∀ h ∈ H, g h ∈ H) (p : Polynomial ℤ) {h : W} (hh : h ∈ H) :
    Polynomial.aeval g p h ∈ H := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact H.add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    exact H.zsmul_mem (iterate_mem_subgroup H hg n hh) a

theorem fixpoint_iterate_eq {x : W} (h : g x = x) (n : ℕ) : (g ^ n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Module.End.mul_apply, h, ih]

theorem iterate_difference_sum_in_subgroup (hg : ∀ h ∈ H, g h ∈ H) {x c : W} (hx : g x - x - c ∈ H) (N : ℕ) :
    (g ^ N) x - x - ∑ i ∈ Finset.range N, (g ^ i) c ∈ H := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (g ^ (N + 1)) x - x - ∑ i ∈ Finset.range (N + 1), (g ^ i) c =
        (g ^ N) (g x - x - c) + ((g ^ N) x - x - ∑ i ∈ Finset.range N, (g ^ i) c) := by
      rw [Finset.sum_range_succ, pow_succ, Module.End.mul_apply, map_sub, map_sub]
      abel
    rw [e]
    exact H.add_mem (iterate_mem_subgroup H hg N hx) ih

theorem iterate_diff_in_subgroup_fixed_point (hg : ∀ h ∈ H, g h ∈ H) {x x₀ c : W} (hx : g x - x - c ∈ H) (hx₀ : g x₀ - x₀ - c ∈ H)
    {N : ℕ} (hN : (g ^ N) x₀ = x₀) : (g ^ N) x - x ∈ H := by
  convert H.sub_mem (iterate_difference_sum_in_subgroup H hg hx N) (iterate_difference_sum_in_subgroup H hg hx₀ N) using 1
  rw [hN]
  abel

theorem iterate_mul_in_subgroup (hg : ∀ h ∈ H, g h ∈ H) {x : W} {M : ℕ} (hx : (g ^ M) x - x ∈ H) (k : ℕ) :
    (g ^ (M * k)) x - x ∈ H := by
  have h := iterate_difference_sum_in_subgroup H (fun h hh => iterate_mem_subgroup H hg M hh) (x := x) (c := 0) (by simpa using hx) k
  simpa [← pow_mul] using h

theorem bezout_scalar_in_subgroup (hg : ∀ h ∈ H, g h ∈ H) {Φ a b : Polynomial ℤ} {M : ℕ} {R : ℤ}
    (hab : a * Φ + b * (Polynomial.X ^ M - 1) = Polynomial.C R) {u : W} (h₁ : Polynomial.aeval g Φ u ∈ H)
    (h₂ : (g ^ M) u - u ∈ H) : R • u ∈ H := by
  have e := congrArg (fun p => Polynomial.aeval g p u) hab
  simp only [map_add, map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
    LinearMap.add_apply, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
    Module.algebraMap_end_apply] at e
  rw [← e]
  exact H.add_mem (aeval_mem_subgroup H hg a h₁) (by rw [← map_sub]; exact aeval_mem_subgroup H hg b h₂)

end Endomorphism

variable (S : number_field_setup)

theorem galois_stabilizer_nonempty {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    {P : S.G.pointed_stalk_hom K} {A : Set (S.G.pointed_stalk_hom S.E)} (h : S.good_set_condition_transcendence_setup P A) : A.Nonempty := by
  by_contra hA
  rw [Set.not_nonempty_iff_eq_empty] at hA
  obtain ⟨o, -, ho⟩ := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P).representative_satisfies_nonvanishing_condition
  apply ho
  have := h.2 (X o) 1 (isHomogeneous_X _ _) (by simp [hA])
  simpa using this

theorem galois_action_inverse_cancel (τ : S.E ≃ₐ[S.k] S.E) (p : S.G.pointed_stalk_hom S.E) : S.base_tag_true τ⁻¹ (S.base_tag_true τ p) = p := by
  rw [← Module.End.mul_apply, ← S.mulVec_mul_assoc, inv_mul_cancel, S.mulVec_one_x, Module.End.one_apply]

theorem integral_criterion_valuation_2 (O : ValuationSubring S.E) (a : S.G.pointed_stalk_hom S.E) :
    S.Integral O a ↔ ∃ x, a.compatibility_condition_extension_data_boundedness x ∧ ∃ o, S.ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O := by
  constructor
  · rintro ⟨x, hx, h_x_ne_zero, o, ho, boolean_component_weight⟩
    have hxo : x o ≠ 0 := fun h => by simp [h] at boolean_component_weight
    refine ⟨x, hx, o, ho, hxo, fun l => (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_div₀, boolean_component_weight, div_one]
    exact (O.valuation_le_one_iff _).2 (h_x_ne_zero l)
  · rintro ⟨x, hx, o, ho, hxo, hr⟩
    refine ⟨(x o)⁻¹ • x, hx.smul (inv_ne_zero hxo), fun l => ?_, o, ho, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]; exact hr l
    · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hxo, map_one]

theorem galois_stabilizer_galois_invariant {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (P : S.G.pointed_stalk_hom K) (Γ : Subgroup (S.E ≃ₐ[S.k] S.E)) (hΓ : ∀ τ ∈ Γ, ∀ p, p ∈ S.frobenius_twisted_vector P ↔ S.base_tag_true τ p ∈ S.frobenius_twisted_vector P)
    {τ : S.E ≃ₐ[S.k] S.E} (hτ : τ ∈ Γ) {b : S.G.pointed_stalk_hom S.E} (hb : b ∈ S.stabilizer_subgroup_transcendence_setup P) :
    S.base_tag_true τ b ∈ S.stabilizer_subgroup_transcendence_setup P := by
  rw [S.mem_iff_shift] at hb ⊢
  intro p hp
  have h1 : S.base_tag_true τ (S.base_tag_true τ⁻¹ p) = p := by
    rw [← Module.End.mul_apply, ← S.mulVec_mul_assoc, mul_inv_cancel, S.mulVec_one_x, Module.End.one_apply]
  have h2 := hb _ ((hΓ τ⁻¹ (inv_mem hτ) p).1 hp)
  rw [← h1, ← map_add]
  exact (hΓ τ hτ _).1 h2

end galois_iterate_subgroup

open galois_iterate_subgroup in
theorem main_theorem_25 : galois_iterate_subgroup := by
  intro hCE hSC closed_under_d hypothesis_param hGE h_smul_collinear cone_element_from_finset coproduct_pair_prop h_span_insert S K _ _ _ _ P h_hypothesis_5 hgen Γ₀ h_gamma_2 h_second_component_13 c hc c' hc'
  classical
  obtain ⟨hclosed, -⟩ := hSC S K P hgen
  obtain ⟨S₀, h_regulator_bound⟩ := hCE S (S.stabilizer_subgroup_transcendence_setup P) hclosed
  obtain ⟨n₀, hn₀, subgroup_finite⟩ := h_regulator_bound.subgroup_index_finite_torsion
  obtain ⟨term_fsgvzq, -, h_middle_component, -⟩ := h_regulator_bound
  obtain ⟨F₁, hF₁, h_f_exists_4, h_fourth⟩ := closed_under_d S K P
  obtain ⟨F₂, hF₂, h_f2_deriv⟩ := coproduct_pair_prop S K P hgen
  haveI := hF₁; haveI := hF₂
  obtain ⟨F, A, Φ, f_contains_f0, hF, hA, ideal_sheaf_exists, hΦ, σ, hσ, hτ⟩ :=
    cone_element_from_finset S K P h_hypothesis_5 hgen Γ₀ h_gamma_2 h_second_component_13 (F₁ ⊔ F₂) inferInstance
  have spec_map_compat : F.fixingSubgroup ≤ F₁.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_left.trans f_contains_f0)
  have h_spec_map_comp : F.fixingSubgroup ≤ F₂.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans f_contains_f0)
  have bilinear_form_action_on_f_i : ∀ h ∈ S.stabilizer_subgroup_transcendence_setup P, S.base_tag_true σ h ∈ S.stabilizer_subgroup_transcendence_setup P := fun h hh =>
    galois_stabilizer_galois_invariant S P F₁.fixingSubgroup h_f_exists_4 (spec_map_compat hσ) hh
  have phi_zero : Φ ≠ 0 := by
    rintro rfl
    obtain ⟨a, b, R, hR, h⟩ := hΦ 1 one_ne_zero
    have h1 := congrArg (Polynomial.eval 1) h
    have h2 : (0 : ℤ) = R := by simpa using h1
    exact hR h2.symm
  have hper : ∀ B ⊆ A, S.good_set_condition_transcendence_setup P B → ∃ M : ℕ, M ≠ 0 ∧ ∃ B' ⊆ B, S.good_set_condition_transcendence_setup P B' ∧
      ∀ t ∈ B', (S.base_tag_true σ ^ M) t - t ∈ S.stabilizer_subgroup_transcendence_setup P := by
    intro B hBA hB
    have hrel : ∀ t ∈ B, Polynomial.aeval (S.base_tag_true σ) (Φ * (Polynomial.X - Polynomial.C 1)) t ∈ S.stabilizer_subgroup_transcendence_setup P := by
      intro t ht
      have e : Polynomial.aeval (S.base_tag_true σ) (Polynomial.X - Polynomial.C 1 : Polynomial ℤ) t = S.base_tag_true σ t - t := by simp
      rw [map_mul, Module.End.mul_apply, e]
      exact ((hτ σ hσ).2 t (hBA ht)).2
    obtain ⟨j, c₀, hj, hB'⟩ := h_f2_deriv σ (h_spec_map_comp hσ) _ (mul_ne_zero phi_zero (Polynomial.X_sub_C_ne_zero 1)) B hB hrel
    obtain ⟨t₀, ht₀⟩ := galois_stabilizer_nonempty S hB'
    obtain ⟨N, hN, h_finite_order_2⟩ := S.has_finite_order_transcendence_setup σ t₀
    refine ⟨j * N, mul_ne_zero hj hN, _, fun t ht => ht.1, hB', fun t ht => ?_⟩
    have h_gj_eq_zero : ∀ h ∈ S.stabilizer_subgroup_transcendence_setup P, (S.base_tag_true σ ^ j) h ∈ S.stabilizer_subgroup_transcendence_setup P := fun h hh => iterate_mem_subgroup _ bilinear_form_action_on_f_i j hh
    have hfix : ((S.base_tag_true σ ^ j) ^ N) t₀ = t₀ := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact fixpoint_iterate_eq h_finite_order_2 j
    rw [pow_mul]
    exact iterate_diff_in_subgroup_fixed_point _ h_gj_eq_zero ht.2 ht₀.2 hfix
  have bound_helper : ∀ t ∈ A, ∃ n : ℕ, n ≠ 0 ∧ ∀ τ ∈ F.fixingSubgroup, n • (S.base_tag_true τ t - t) = 0 := by
    intro t ht
    obtain ⟨n, hn, hnt⟩ := ideal_sheaf_exists t ht
    refine ⟨n, hn, fun τ hτ' => ?_⟩
    rw [smul_sub, ← map_nsmul, (hτ τ hτ').1 _ hnt, sub_self]
  let ord : (S.E ≃ₐ[S.k] S.E) → S.G.pointed_stalk_hom S.E → ℕ := fun τ t =>
    addOrderOf (QuotientAddGroup.mk (s := S.stabilizer_subgroup_transcendence_setup P) (S.base_tag_true τ t - t))
  have h_bounded_order : ∀ t ∈ A, ∃ n : ℕ, ∀ τ ∈ F.fixingSubgroup, 0 < ord τ t ∧ ord τ t ≤ n := by
    intro t ht
    obtain ⟨n, hn, h⟩ := bound_helper t ht
    refine ⟨n, fun τ hτ' => ?_⟩
    have hz : n • (QuotientAddGroup.mk (s := S.stabilizer_subgroup_transcendence_setup P) (S.base_tag_true τ t - t)) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul, h τ hτ', QuotientAddGroup.mk_zero]
    exact ⟨IsOfFinAddOrder.addOrderOf_pos (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, hz⟩),
      addOrderOf_le_of_nsmul_eq_zero (Nat.pos_of_ne_zero hn) hz⟩
  have hmax : ∀ t ∈ A, ∃ τ ∈ F.fixingSubgroup, ∀ τ' ∈ F.fixingSubgroup, ord τ' t ≤ ord τ t := by
    intro t ht
    obtain ⟨n, hn⟩ := h_bounded_order t ht
    let V : Set ℕ := {m | ∃ τ ∈ F.fixingSubgroup, ord τ t = m}
    have kernel_nonzero : V.Nonempty := ⟨_, 1, one_mem _, rfl⟩
    have hbdd : BddAbove V := ⟨n, by rintro _ ⟨τ, hτ', rfl⟩; exact (hn τ hτ').2⟩
    obtain ⟨τ, hτ', heq⟩ := Nat.sSup_mem kernel_nonzero hbdd
    exact ⟨τ, hτ', fun τ' h_in_image => heq ▸ le_csSup hbdd ⟨τ', h_in_image, rfl⟩⟩
  choose! power_series_map h_max_witness_2 h_max_witness using hmax
  obtain ⟨M₁, hM₁, A₁, h_a1_le_a, hA₁, h_per_result⟩ := hper A subset_rfl hA
  let A' : Set (S.G.pointed_stalk_hom S.E) := (fun t => S.base_tag_true (power_series_map t) t) '' A₁
  have h_subset_3 : A' ⊆ A := by
    rintro _ ⟨t, ht, rfl⟩
    exact ((hτ _ (h_max_witness_2 t (h_a1_le_a ht))).2 t (h_a1_le_a ht)).1
  have hA' : S.good_set_condition_transcendence_setup P A' :=
    ⟨h_subset_3.trans hA.1, h_fourth A₁ A' hA₁.2 fun p hp => ⟨power_series_map p, spec_map_compat (h_max_witness_2 p (h_a1_le_a hp)), p, hp, rfl⟩⟩
  obtain ⟨M₂, hM₂, A₂, h_per_bound, hA₂, per_witness⟩ := hper A' h_subset_3 hA'
  let A₃ : Set (S.G.pointed_stalk_hom S.E) := {t ∈ A₁ | S.base_tag_true (power_series_map t) t ∈ A₂}
  have dense_in : S.good_set_condition_transcendence_setup P A₃ := by
    refine ⟨fun t ht => hA.1 (h_a1_le_a ht.1), h_fourth A₂ A₃ hA₂.2 fun p hp => ?_⟩
    obtain ⟨s, hs, rfl⟩ := h_per_bound hp
    refine ⟨(power_series_map s)⁻¹, spec_map_compat (inv_mem (h_max_witness_2 s (h_a1_le_a hs))), ?_⟩
    rw [galois_action_inverse_cancel]
    exact ⟨hs, hp⟩
  obtain ⟨a, b, R, hR, hab⟩ := hΦ (M₁ * M₂) (mul_ne_zero hM₁ hM₂)
  have h_galois_scaling : ∀ t ∈ A₃, R • (S.base_tag_true (power_series_map t) t - t) ∈ S.stabilizer_subgroup_transcendence_setup P := by
    intro t ht
    have htA := h_a1_le_a ht.1
    refine bezout_scalar_in_subgroup _ bilinear_form_action_on_f_i hab ((hτ _ (h_max_witness_2 t htA)).2 t htA).2 ?_
    have h1 := iterate_mul_in_subgroup _ bilinear_form_action_on_f_i (h_per_result t ht.1) M₂
    have h2 := iterate_mul_in_subgroup _ bilinear_form_action_on_f_i (per_witness _ ht.2) M₁
    rw [mul_comm M₂] at h2
    rw [map_sub]
    convert (S.stabilizer_subgroup_transcendence_setup P).sub_mem h2 h1 using 1
    abel
  have h_log_factorial_bound : ∀ t ∈ A₃, ∀ τ ∈ F.fixingSubgroup, R.natAbs.factorial • (S.base_tag_true τ t - t) ∈ S.stabilizer_subgroup_transcendence_setup P := by
    intro t ht τ hτ'
    have htA := h_a1_le_a ht.1
    have hdvd : ord (power_series_map t) t ∣ R.natAbs := by
      refine Int.natCast_dvd.1 (addOrderOf_dvd_iff_zsmul_eq_zero.2 ?_)
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
      exact h_galois_scaling t ht
    have hle := (h_max_witness t htA τ hτ').trans (Nat.le_of_dvd (Int.natAbs_pos.2 hR) hdvd)
    obtain ⟨n, hn⟩ := h_bounded_order t htA
    have h := addOrderOf_dvd_iff_nsmul_eq_zero.1 (Nat.dvd_factorial (hn τ hτ').1 hle)
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h
  obtain ⟨T₃, hT₃⟩ := hGE S
  obtain ⟨h_rho_bound_2, h_t_mem_invariant⟩ := h_hypothesis_5
  obtain ⟨g, hg⟩ := h_gamma_2
  choose tau_f_in_valuation_ring equiv_left_ne_zero using fun γ : S.G.pointed_stalk_hom S.E => (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation γ).representative_satisfies_nonvanishing_condition
  let T : Finset S.E := T₃ ∪ h_rho_bound_2.image (algebraMap S.k S.E) ∪
    g.biUnion fun γ => Finset.univ.image fun l => γ.1.rep l / γ.1.rep (tau_f_in_valuation_ring γ)
  have hint : ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → ∀ x : S.G.pointed_stalk_hom S.E,
      (∃ n : ℕ, n ≠ 0 ∧ n • x ∈ Γ₀) → ∀ m : ℕ, S.Integral O (m • x) := by
    intro O image_subset_x x hx m
    have t3_subset_o : ∀ t ∈ T₃, t ∈ O := fun t ht => image_subset_x t (Finset.mem_union_left _ (Finset.mem_union_left _ ht))
    have hT₄ : ∀ t ∈ h_rho_bound_2, algebraMap S.k S.E t ∈ O := fun t ht =>
      image_subset_x _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)))
    have h_nilpotent_approx : ∀ γ ∈ g, ∀ l, γ.1.rep l / γ.1.rep (tau_f_in_valuation_ring γ) ∈ O := fun γ hγ l =>
      image_subset_x _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨γ, hγ, Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩⟩))
    obtain ⟨H, -, hH, -, -⟩ := h_smul_collinear S O (hT₃ O t3_subset_o)
    have h_gamma_in_h : ∀ γ ∈ (g : Set (S.G.pointed_stalk_hom S.E)), γ ∈ H := fun γ hγ =>
      (hH γ).2 ((integral_criterion_valuation_2 S O γ).2 ⟨_, gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation γ, tau_f_in_valuation_ring γ, (equiv_left_ne_zero γ).1, (equiv_left_ne_zero γ).2, h_nilpotent_approx γ hγ⟩)
    have gamma_eq_2 : Γ₀ ≤ H := by rw [← hg]; exact (AddSubgroup.closure_le H).2 h_gamma_in_h
    obtain ⟨n, hn, hnx⟩ := hx
    obtain ⟨y, hy, o, ho, hyo, hyr⟩ := (integral_criterion_valuation_2 S O _).1 ((hH _).1 (gamma_eq_2 hnx))
    have h_is_integral_7 : S.Integral O x := (integral_criterion_valuation_2 S O x).2 ⟨_, gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation x,
      h_t_mem_invariant S.E O hT₄ n x _ y hn (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation x) hy ⟨o, ho, hyo, hyr⟩⟩
    exact (hH _).1 (H.nsmul_mem ((hH x).2 h_is_integral_7) m)
  have hR' : n₀ * R.natAbs.factorial ≠ 0 := mul_ne_zero hn₀ (Nat.factorial_ne_zero _)
  have h_edge : S.structure_equivalence_section_bundle_quotient P P := by
    refine h_span_insert _ hR' S K P hgen S₀ term_fsgvzq h_middle_component F hF T A₃ dense_in fun x hx => ⟨fun τ hτ' => ?_, fun O hO =>
      hint O hO x (ideal_sheaf_exists x (h_a1_le_a hx.1)) _⟩
    rw [map_nsmul, ← smul_sub, mul_smul]
    exact subgroup_finite _ (h_log_factorial_bound x hx τ hτ')
  exact hypothesis_param S K K P P hgen h_edge c hc c' hc'

end valuation_height_bounds_4.derivation_height_main
