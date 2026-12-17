module
public import Proofs.specialization_transcendence
public import Proofs.valuation_ring_specialization

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.galois_valuation_integrality_preservation
open MvPolynomial

theorem finite_index_coset_representatives_galois_valuation_integrality_preservation {A : Type} [AddCommGroup A] {H H₀ : AddSubgroup A} (h₀ : H₀ ≤ H)
    (hfi : (H₀.addSubgroupOf H).FiniteIndex) (gauss_valuation_on_polynomials : divisible_subgroup H₀) {N : ℕ} (hN : N ≠ 0)
    (hfin : {x : A | N • x = 0}.Finite) : ∃ U : Set A, U.Finite ∧ ∀ x, N • x ∈ H → ∃ u ∈ U, x - u ∈ H := by
  classical
  haveI : Finite (H ⧸ H₀.addSubgroupOf H) := AddSubgroup.finite_quotient_of_finiteIndex
  refine ⟨⋃ r ∈ Set.range fun q : H ⧸ H₀.addSubgroupOf H => ((q.out : H) : A), {x | N • x = r}, ?_, ?_⟩
  · refine (Set.finite_range _).biUnion fun r _ => ?_
    by_cases hr : ∃ x₀, N • x₀ = r
    · obtain ⟨x₀, rfl⟩ := hr
      refine (hfin.image (x₀ + ·)).subset fun x hx => ⟨x - x₀, ?_, by abel⟩
      simp only [Set.mem_setOf_eq] at hx ⊢
      rw [smul_sub, hx, sub_self]
    · exact Set.finite_empty.subset fun x hx => hr ⟨x, hx⟩
  · intro x hx
    have hq : -((QuotientAddGroup.mk (⟨N • x, hx⟩ : H) : H ⧸ H₀.addSubgroupOf H).out) + ⟨N • x, hx⟩ ∈
        H₀.addSubgroupOf H := (QuotientAddGroup.eq).1 (QuotientAddGroup.out_eq' _)
    rw [AddSubgroup.mem_addSubgroupOf] at hq
    obtain ⟨h', hh', hN'⟩ := gauss_valuation_on_polynomials N hN _ hq
    refine ⟨x - h', Set.mem_biUnion
      (Set.mem_range_self (QuotientAddGroup.mk (⟨N • x, hx⟩ : H) : H ⧸ H₀.addSubgroupOf H)) ?_, by simpa using h₀ hh'⟩
    simp only [Set.mem_setOf_eq]
    rw [smul_sub, hN']
    push_cast
    abel

theorem valuation_of_coprime_natural_number_is_one {E : Type} [Field E] (O : ValuationSubring E) {p m : ℕ} (hp : p.Prime)
    (w_pow_in_ring : O.valuation (p : E) < 1) (hm : ¬ p ∣ m) : O.valuation (m : E) = 1 := by
  have hle : ∀ n : ℤ, O.valuation (n : E) ≤ 1 := fun n => (O.valuation_le_one_iff _).2 (intCast_mem O n)
  refine le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O m)) (not_lt.1 fun hlt => ?_)
  have h1 : ((p : ℤ) * Nat.gcdA p m + m * Nat.gcdB p m : ℤ) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, (hp.coprime_iff_not_dvd.2 hm).gcd_eq_one, Nat.cast_one]
  have h2 : ((p : E) * (Nat.gcdA p m : E) + (m : E) * (Nat.gcdB p m : E)) = 1 := by
    have := congrArg (Int.cast : ℤ → E) h1
    push_cast at this
    exact this
  have : O.valuation (1 : E) < 1 := by
    rw [← h2]
    apply Valuation.map_add_lt
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) w_pow_in_ring
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hlt
  simp at this

theorem iterate_to_p_torsion_mod_subgroup {A : Type} [AddCommGroup A] (hB : iterate_fixed_point_torsion) (H : AddSubgroup A)
    (τ : Module.End ℤ A) (hτ : ∀ b ∈ H, τ b ∈ H) {p : ℕ} (hp : p.Prime) (h2 : ∀ x, p ^ 2 • x ∈ H → τ x - x ∈ H)
    {t : A} {e : ℕ} (he : p ^ e • (τ t - t) ∈ H) (ht : τ t - t ∉ H) :
    ∃ j : ℕ, (τ ^ j) t - t ∉ H ∧ p • ((τ ^ j) t - t) ∈ H := by
  let τ' : Module.End ℤ (A ⧸ H) := (QuotientAddGroup.map H H τ.toAddMonoidHom fun b hb => hτ b hb).toIntLinearMap
  have main_conjunction_third_group_holds : ∀ x, τ' (QuotientAddGroup.mk x) = QuotientAddGroup.mk (τ x) := fun x => rfl
  have house_pow_le_pow_house : ∀ j x, (τ' ^ j) (QuotientAddGroup.mk x) = QuotientAddGroup.mk ((τ ^ j) x) := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih => intro x; rw [pow_succ, Module.End.mul_apply, main_conjunction_third_group_holds, ih, pow_succ, Module.End.mul_apply]
  have hmem : ∀ x y : A, (QuotientAddGroup.mk x : A ⧸ H) = QuotientAddGroup.mk y ↔ x - y ∈ H :=
    fun x y => QuotientAddGroup.eq_iff_sub_mem
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ (n : ℕ) (x : A), n • ((QuotientAddGroup.mk x : A ⧸ H)) = 0 ↔ n • x ∈ H := fun n x => by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  have hfix : ∀ w : A ⧸ H, p ^ 2 • w = 0 → τ' w = w := by
    intro w hw
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective w
    rw [main_conjunction_third_group_holds, hmem]
    exact h2 x ((house_zero_eq_zero_house_function_and_theta_polynomials _ x).1 hw)
  have kernel_nonzero : τ' (QuotientAddGroup.mk t) ≠ QuotientAddGroup.mk t := by
    rw [main_conjunction_third_group_holds]; exact fun h => ht ((hmem _ _).1 h)
  have add_order_eq_n : p ^ e • (τ' (QuotientAddGroup.mk t) - QuotientAddGroup.mk t) = 0 := by
    rw [main_conjunction_third_group_holds, ← QuotientAddGroup.mk_sub, house_zero_eq_zero_house_function_and_theta_polynomials]; exact he
  obtain ⟨j, hj1, hj2⟩ := hB (A ⧸ H) τ' p hp hfix _ e kernel_nonzero add_order_eq_n
  rw [house_pow_le_pow_house, ← QuotientAddGroup.mk_sub, house_zero_eq_zero_house_function_and_theta_polynomials] at hj2
  exact ⟨j, fun h => hj1 (by rw [house_pow_le_pow_house]; exact (hmem _ _).2 h), hj2⟩

variable (S : number_field_setup)

theorem integral_criterion_valuation_2 (O : ValuationSubring S.E) (a : S.G.pointed_stalk_hom S.E) :
    S.Integral O a ↔ ∃ x, a.compatibility_condition_extension_data_boundedness x ∧ ∃ o, S.ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O := by
  constructor
  · rintro ⟨x, hx, h_x_ne_zero, o, ho, frame_derivative_formula⟩
    have hxo : x o ≠ 0 := fun h => by simp [h] at frame_derivative_formula
    refine ⟨x, hx, o, ho, hxo, fun l => (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_div₀, frame_derivative_formula, div_one]
    exact (O.valuation_le_one_iff _).2 (h_x_ne_zero l)
  · rintro ⟨x, hx, o, ho, hxo, hr⟩
    refine ⟨(x o)⁻¹ • x, hx.smul (inv_ne_zero hxo), fun l => ?_, o, ho, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]; exact hr l
    · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hxo, map_one]

theorem valuation_preserved_by_galois_equiv {O : ValuationSubring S.E} {q : ℕ} {τ : S.E ≃ₐ[S.k] S.E} (hτ : is_frobenius_approx O q τ)
    {a : S.E} (ha : a ∈ O) (frame_derivative_formula : O.valuation a = 1) : O.valuation (τ a) = 1 := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at frame_derivative_formula
  have hinv : a⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, frame_derivative_formula, inv_one])
  have h1 : τ a ∈ O := (hτ.1 a).1 ha
  have h2 : (τ a)⁻¹ ∈ O := by rw [← map_inv₀]; exact (hτ.1 _).1 hinv
  have kernel_nonzero : τ a ≠ 0 := (map_ne_zero τ).2 ha0
  exact (O.valuation_eq_one_iff ⟨τ a, h1⟩).1
    (isUnit_iff_exists_inv.2 ⟨⟨(τ a)⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ kernel_nonzero)⟩)

theorem integrality_preserved_by_galois_equiv {O : ValuationSubring S.E} {q : ℕ} {τ : S.E ≃ₐ[S.k] S.E} (hτ : is_frobenius_approx O q τ)
    {a : S.G.pointed_stalk_hom S.E} (h : S.Integral O a) : S.Integral O (S.base_tag_true τ a) := by
  obtain ⟨x, hx, h_x_ne_zero, o, ho, frame_derivative_formula⟩ := h
  exact ⟨fun l => τ (x l), S.G.base_change_map_ideal_hom_spec S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx, fun l => (hτ.1 _).1 (h_x_ne_zero l), o, ho,
    valuation_preserved_by_galois_equiv S hτ (h_x_ne_zero o) frame_derivative_formula⟩

theorem galois_equiv_integral_conjugate {O : ValuationSubring S.E} {τ : S.E ≃ₐ[S.k] S.E} (hτ : is_frobenius_approx O 1 τ)
    {a : S.G.pointed_stalk_hom S.E} (h : S.Integral O a) : S.congruent_mod_lattice_matrix_quadratic_forms_3 O (S.base_tag_true τ a) a := by
  obtain ⟨x, hx, h_x_ne_zero, o, ho, frame_derivative_formula⟩ := h
  exact ⟨fun l => τ (x l), x, S.G.base_change_map_ideal_hom_spec S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx, hx,
    ⟨fun l => (hτ.1 _).1 (h_x_ne_zero l), o, ho, valuation_preserved_by_galois_equiv S hτ (h_x_ne_zero o) frame_derivative_formula⟩,
    fun l => by simpa using hτ.2 _ (h_x_ne_zero l)⟩

theorem torsion_element_has_p_power_annihilator {O : ValuationSubring S.E} {p : ℕ} (hp : p.Prime) (w_pow_in_ring : O.valuation (p : S.E) < 1)
    (hL : ∀ (u : S.G.pointed_stalk_hom S.E) (m : ℕ), S.congruent_mod_lattice_matrix_quadratic_forms_3 O u 0 → O.valuation (m : S.E) = 1 → m • u = 0 → u = 0)
    {H₁ : AddSubgroup (S.G.pointed_stalk_hom S.E)} (hH₁ : ∀ u, u ∈ H₁ ↔ S.congruent_mod_lattice_matrix_quadratic_forms_3 O u 0) {u : S.G.pointed_stalk_hom S.E} (hu : u ∈ H₁)
    {n : ℕ} (hn : n ≠ 0) (norm_sq_eq_3 : n • u = 0) : ∃ e : ℕ, p ^ e • u = 0 := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  refine ⟨e, hL _ m ((hH₁ _).1 (H₁.nsmul_mem hu _)) (valuation_of_coprime_natural_number_is_one O hp w_pow_in_ring hm) ?_⟩
  rw [← mul_nsmul', mul_comm m]
  exact norm_sq_eq_3

theorem fixing_subgroup_fixes_character (F : IntermediateField S.k S.E) {γ : S.G.pointed_stalk_hom S.E}
    (hF : ∀ x b, γ.compatibility_condition_extension_data_boundedness x → x b = 1 → ∀ l, x l ∈ F) {τ : S.E ≃ₐ[S.k] S.E} (hτ : τ ∈ F.fixingSubgroup) :
    S.base_tag_true τ γ = γ := by
  obtain ⟨o, -, ho⟩ := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation γ).representative_satisfies_nonvanishing_condition
  have hx := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation γ).smul (inv_ne_zero ho)
  have hxo : ((γ.1.rep o)⁻¹ • γ.1.rep) o = 1 := by
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ ho]
  have h1 := S.G.base_change_map_ideal_hom_spec S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx
  have heq : (fun l => (τ : S.E →ₐ[S.k] S.E) (((γ.1.rep o)⁻¹ • γ.1.rep) l)) = (γ.1.rep o)⁻¹ • γ.1.rep := by
    ext l
    have := (mem_fixingSubgroup_iff _).1 hτ _ (hF _ o hx hxo l)
    rw [AlgEquiv.smul_def] at this
    simpa using this
  rw [heq] at h1
  exact gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext h1 hx

theorem galois_stabilizer_galois_invariant {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (P : S.G.pointed_stalk_hom K) (Γ : Subgroup (S.E ≃ₐ[S.k] S.E)) (hΓ : ∀ τ ∈ Γ, ∀ p, p ∈ S.lifted_data_construction P ↔ S.base_tag_true τ p ∈ S.lifted_data_construction P)
    {τ : S.E ≃ₐ[S.k] S.E} (hτ : τ ∈ Γ) {b : S.G.pointed_stalk_hom S.E} (hb : b ∈ S.stabilizer_subgroup_transcendence_setup P) :
    S.base_tag_true τ b ∈ S.stabilizer_subgroup_transcendence_setup P := by
  rw [S.mem_iff_shift] at hb ⊢
  intro p hp
  have h1 : S.base_tag_true τ (S.base_tag_true τ⁻¹ p) = p := by
    rw [← Module.End.mul_apply, ← S.mulVec_mul_assoc, mul_inv_cancel, S.mulVec_one_x, Module.End.one_apply]
  have h2 := hb _ ((hΓ τ⁻¹ (inv_mem hτ) p).1 hp)
  rw [← h1, ← map_add]
  exact (hΓ τ hτ _).1 h2

end galois_valuation_integrality_preservation

theorem full_implication_chain_derivation_height_main_2 : galois_valuation_integrality_preservation := by
  intro h_mem_t_4 hCE hSC closed_under_d hFG hGE h_smul_collinear h_reg_cond h_one_le_prod h_ring h_param_ineq mid_bound
  intro S K _ _ _ _ P h_hypothesis_6 hgen Γ₀ h_gamma h_second_component_17 F₀ hF₀
  classical
  obtain ⟨hclosed, h_closed⟩ := hSC S K P hgen
  obtain ⟨S₀, term_iiwaxo, h_s0_property, h_middle_component, -⟩ := hCE S (S.stabilizer_subgroup_transcendence_setup P) hclosed
  obtain ⟨F₁, hF₁, h_f_exists_7, -⟩ := closed_under_d S K P
  obtain ⟨F₂, T₂, hF₂, h_extension⟩ := h_param_ineq S K P hgen
  obtain ⟨T₃, hT₃⟩ := hGE S
  obtain ⟨h_rho_bound_2, h_t_mem_invariant⟩ := h_hypothesis_6
  obtain ⟨g, hg⟩ := h_gamma
  have hex : ∀ γ : S.G.pointed_stalk_hom S.E, ∃ o, S.ω.Λ o = ∅ ∧ γ.1.rep o ≠ 0 :=
    fun γ => (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation γ).representative_satisfies_nonvanishing_condition
  choose tau_f_in_valuation_ring equiv_left_ne_zero using hex
  obtain ⟨p, O, hp, w_pow_in_ring, image_subset_2, h_pos_5⟩ := h_one_le_prod S.k S.E (T₂ ∪ T₃ ∪ h_rho_bound_2.image (algebraMap S.k S.E) ∪
    g.biUnion fun γ => Finset.univ.image fun l => γ.1.rep l / γ.1.rep (tau_f_in_valuation_ring γ))
  have hT₂ : ∀ t ∈ T₂, t ∈ O := fun t ht =>
    image_subset_2 t (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))
  have t3_subset_o : ∀ t ∈ T₃, t ∈ O := fun t ht =>
    image_subset_2 t (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))
  have hT₄ : ∀ t ∈ h_rho_bound_2, algebraMap S.k S.E t ∈ O := fun t ht =>
    image_subset_2 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)))
  have h_nilpotent_approx : ∀ γ ∈ g, ∀ l, γ.1.rep l / γ.1.rep (tau_f_in_valuation_ring γ) ∈ O := fun γ hγ l =>
    image_subset_2 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨γ, hγ, Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩⟩))
  have cone_satisfaction : S.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds O := hT₃ O t3_subset_o
  obtain ⟨H, H₁, hH, hH₁, h_h_exists⟩ := h_smul_collinear S O cone_satisfaction
  have h_integral_3 : ∀ a : S.G.pointed_stalk_hom S.E, (∃ n : ℕ, n ≠ 0 ∧ n • a ∈ Γ₀) → S.Integral O a := by
    have h_gamma_in_h : ∀ γ ∈ (g : Set (S.G.pointed_stalk_hom S.E)), γ ∈ H := fun γ hγ =>
      (hH γ).2 ((galois_valuation_integrality_preservation.integral_criterion_valuation_2 S O γ).2
        ⟨_, gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation γ, tau_f_in_valuation_ring γ, (equiv_left_ne_zero γ).1, (equiv_left_ne_zero γ).2, h_nilpotent_approx γ hγ⟩)
    have gamma_eq_2 : Γ₀ ≤ H := by rw [← hg]; exact (AddSubgroup.closure_le H).2 h_gamma_in_h
    rintro a ⟨n, hn, hna⟩
    obtain ⟨y, hy, o, ho, hyo, hyr⟩ := (galois_valuation_integrality_preservation.integral_criterion_valuation_2 S O _).1 ((hH _).1 (gamma_eq_2 hna))
    exact (galois_valuation_integrality_preservation.integral_criterion_valuation_2 S O a).2 ⟨_, gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation a,
      h_t_mem_invariant S.E O hT₄ n a _ y hn (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation a) hy ⟨o, ho, hyo, hyr⟩⟩
  have bound_helper : ∀ u : S.G.pointed_stalk_hom S.E, IsOfFinAddOrder u → S.Integral O u := fun u hu =>
    h_integral_3 u ⟨addOrderOf u, hu.addOrderOf_pos.ne', by rw [addOrderOf_nsmul_eq_zero]; exact Γ₀.zero_mem⟩
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  obtain ⟨U₀, coset_rep_exists, hU₀⟩ := galois_valuation_integrality_preservation.finite_index_coset_representatives_galois_valuation_integrality_preservation term_iiwaxo h_s0_property h_middle_component hp2 (h_mem_t_4 S _ hp2)
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  obtain ⟨F₃, h_iterated_bounds, h_f3_exists⟩ := hFG S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.E
    (AddSubgroup.closure ((g : Set (S.G.pointed_stalk_hom S.E)) ∪ U₀))
    ⟨g ∪ coset_rep_exists.toFinset, by rw [Finset.coe_union, Set.Finite.coe_toFinset]⟩
  haveI := hF₀; haveI := hF₁; haveI := hF₂; haveI := h_iterated_bounds
  let F : IntermediateField S.k S.E := F₀ ⊔ F₁ ⊔ F₂ ⊔ F₃
  have h_extra_12 : FiniteDimensional S.k F := inferInstance
  have stabilizer_fixed_point : F₀ ≤ F := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have spec_map_compat : F.fixingSubgroup ≤ F₁.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans (le_sup_left.trans le_sup_left))
  have h_spec_map_comp : F.fixingSubgroup ≤ F₂.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans le_sup_left)
  have torsion_ext_bound : F.fixingSubgroup ≤ F₃.fixingSubgroup := IntermediateField.fixingSubgroup_le le_sup_right
  have h_fixing_subgroup_action_2 : ∀ τ ∈ F.fixingSubgroup, ∀ γ ∈ AddSubgroup.closure ((g : Set (S.G.pointed_stalk_hom S.E)) ∪ U₀),
      S.base_tag_true τ γ = γ := fun τ hτ γ hγ => galois_valuation_integrality_preservation.fixing_subgroup_fixes_character S F₃ (h_f3_exists γ hγ) (torsion_ext_bound hτ)
  have base_tag_true_all : ∀ τ ∈ F.fixingSubgroup, ∀ γ ∈ Γ₀, S.base_tag_true τ γ = γ := fun τ hτ γ hγ =>
    h_fixing_subgroup_action_2 τ hτ γ (by rw [← hg] at hγ; exact AddSubgroup.closure_mono Set.subset_union_left hγ)
  have h_fixing_subgroup_action : ∀ τ ∈ F.fixingSubgroup, ∀ u ∈ U₀, S.base_tag_true τ u = u := fun τ hτ u hu =>
    h_fixing_subgroup_action_2 τ hτ u (AddSubgroup.subset_closure (Set.subset_union_right hu))
  have hloc : ∀ τ ∈ F.fixingSubgroup, ∀ q, q ∈ S.lifted_data_construction P ↔ S.base_tag_true τ q ∈ S.lifted_data_construction P :=
    fun τ hτ => h_f_exists_7 τ (spec_map_compat hτ)
  have hstab : ∀ τ ∈ F.fixingSubgroup, ∀ b ∈ S.stabilizer_subgroup_transcendence_setup P, S.base_tag_true τ b ∈ S.stabilizer_subgroup_transcendence_setup P :=
    fun τ hτ b hb => galois_valuation_integrality_preservation.galois_stabilizer_galois_invariant S P F.fixingSubgroup hloc hτ hb
  have h2 : ∀ τ ∈ F.fixingSubgroup, ∀ x, p ^ 2 • x ∈ S.stabilizer_subgroup_transcendence_setup P → S.base_tag_true τ x - x ∈ S.stabilizer_subgroup_transcendence_setup P := by
    intro τ hτ x hx
    obtain ⟨u, hu, hxu⟩ := hU₀ x hx
    have e : S.base_tag_true τ x - x = S.base_tag_true τ (x - u) - (x - u) := by rw [map_sub, h_fixing_subgroup_action τ hτ u hu]; abel
    rw [e]
    exact sub_mem (hstab τ hτ _ hxu) hxu
  let U : Finset (S.G.pointed_stalk_hom S.E) := coset_rep_exists.toFinset.filter (· ∉ S.stabilizer_subgroup_transcendence_setup P)
  let A : Set (S.G.pointed_stalk_hom S.E) :=
    {t ∈ {q ∈ S.lifted_data_construction P | ∃ n : ℕ, n ≠ 0 ∧ n • q ∈ Γ₀} | ∀ u ∈ U, t + u ∉ S.lifted_data_construction P}
  have hA : S.is_dense_in P A := h_closed _ U ⟨fun q hq => hq.1, h_second_component_17⟩ fun u hu => (Finset.mem_filter.1 hu).2
  have hAst : ∀ τ ∈ F.fixingSubgroup, ∀ t ∈ A, S.base_tag_true τ t ∈ A := by
    rintro τ hτ t ⟨⟨main_result_with_hypotheses_padic_matrix_lie_algebra, n, hn, hnt⟩, htu⟩
    refine ⟨⟨(hloc τ hτ t).1 main_result_with_hypotheses_padic_matrix_lie_algebra, n, hn, ?_⟩, fun u hu h => htu u hu ?_⟩
    · rw [← map_nsmul, base_tag_true_all τ hτ _ hnt]; exact hnt
    · rw [hloc τ hτ, map_add, h_fixing_subgroup_action τ hτ u (coset_rep_exists.mem_toFinset.1 (Finset.mem_filter.1 hu).1)]; exact h
  have a_pow_n_minus_one_bound : ∀ τ ∈ F.fixingSubgroup, ∀ j : ℕ, ∀ t ∈ A, (S.base_tag_true τ ^ j) t ∈ A := by
    intro τ hτ j
    induction j with
    | zero => intro t ht; simpa using ht
    | succ j ih => intro t ht; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hAst τ hτ t ht)
  obtain ⟨-, hL⟩ := h_reg_cond S O cone_satisfaction
  have opaque_X_property_from_group_data : ∀ τ ∈ F.fixingSubgroup, is_frobenius_approx O 1 τ → ∀ t ∈ A, S.base_tag_true τ t - t ∈ S.stabilizer_subgroup_transcendence_setup P := by
    intro τ hτ h_k_bound_6 t ht
    have hti := h_integral_3 t ht.1.2
    have hd : S.base_tag_true τ t - t ∈ H₁ :=
      (h_h_exists _ ((hH _).2 (galois_valuation_integrality_preservation.integrality_preserved_by_galois_equiv S h_k_bound_6 hti)) t ((hH _).2 hti)).2
        (galois_valuation_integrality_preservation.galois_equiv_integral_conjugate S h_k_bound_6 hti)
    obtain ⟨n, hn, hnt⟩ := ht.1.2
    have hnd : n • (S.base_tag_true τ t - t) = 0 := by rw [smul_sub, ← map_nsmul, base_tag_true_all τ hτ _ hnt, sub_self]
    obtain ⟨e, he⟩ := galois_valuation_integrality_preservation.torsion_element_has_p_power_annihilator S hp w_pow_in_ring hL hH₁ hd hn hnd
    by_contra hns
    obtain ⟨j, hj1, hj2⟩ := galois_valuation_integrality_preservation.iterate_to_p_torsion_mod_subgroup mid_bound (S.stabilizer_subgroup_transcendence_setup P) (S.base_tag_true τ)
      (hstab τ hτ) hp (h2 τ hτ) (by rw [he]; exact zero_mem _) hns
    obtain ⟨u, hu, hdu⟩ := hU₀ _ (by rw [pow_two, mul_nsmul']; exact (S.stabilizer_subgroup_transcendence_setup P).nsmul_mem hj2 p)
    have hus : u ∉ S.stabilizer_subgroup_transcendence_setup P := fun h => hj1 (by simpa using add_mem hdu h)
    have hmem := (S.mem_iff_shift P _).1 (neg_mem hdu) _ (a_pow_n_minus_one_bound τ hτ j t ht).1.1
    apply ht.2 u (Finset.mem_filter.2 ⟨coset_rep_exists.mem_toFinset.2 hu, hus⟩)
    convert hmem using 1
    abel
  obtain ⟨⟨σ, sigma_2, q, hq, hσ⟩, h_card_avoidance⟩ := h_pos_5 F h_extra_12
  obtain ⟨Φ₀, frac_ring_lift, rho_eval_eq⟩ := h_ring S O cone_satisfaction bound_helper q σ hq hσ
  obtain ⟨c, hc, hc'⟩ := h_extension O cone_satisfaction hT₂ p hp w_pow_in_ring {τ | τ ∈ F.fixingSubgroup ∧ is_frobenius_approx O 1 τ}
    (fun τ hτ => ⟨h_spec_map_comp hτ.1, hτ.2⟩) h_card_avoidance
  refine ⟨F, A, c • Φ₀, stabilizer_fixed_point, h_extra_12, hA, fun t ht => ht.1.2, ?_, σ, sigma_2, fun τ hτ =>
    ⟨base_tag_true_all τ hτ, fun t ht => ⟨hAst τ hτ t ht, ?_⟩⟩⟩
  · intro j hj
    obtain ⟨a, b, R, hR, hab⟩ := frac_ring_lift j hj
    refine ⟨a, (c : Polynomial ℤ) * b, c * R, mul_ne_zero (by exact_mod_cast hc) hR, ?_⟩
    rw [nsmul_eq_mul, map_mul, ← hab, map_natCast]
    ring
  · obtain ⟨n, hn, hnt⟩ := ht.1.2
    have hy : n • (S.base_tag_true τ t - t) = 0 := by rw [smul_sub, ← map_nsmul, base_tag_true_all τ hτ _ hnt, sub_self]
    have specialization_transfer_preservation_polynomial_evaluation_and_n : IsOfFinAddOrder (S.base_tag_true τ t - t) :=
      isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, hy⟩
    rw [map_nsmul, LinearMap.smul_apply]
    refine hc' _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, by rw [← map_nsmul, hy, map_zero]⟩)
      (rho_eval_eq _ specialization_transfer_preservation_polynomial_evaluation_and_n) ?_
    rintro τ' ⟨h_42, h_tau_exists⟩
    let M : AddSubgroup (S.G.pointed_stalk_hom S.E) :=
      (S.stabilizer_subgroup_transcendence_setup P).comap (S.base_tag_true τ' - 1 : Module.End ℤ (S.G.pointed_stalk_hom S.E)).toAddMonoidHom
    have h_mem_iff_2 : ∀ z, z ∈ M ↔ S.base_tag_true τ' z - z ∈ S.stabilizer_subgroup_transcendence_setup P := fun z => Iff.rfl
    have y_is_n_smul_x : ∀ i : ℕ, ((S.base_tag_true σ) ^ i) (S.base_tag_true τ t - t) ∈ M := by
      intro i
      rw [h_mem_iff_2, map_sub]
      have ha := a_pow_n_minus_one_bound σ sigma_2 i _ (hAst τ hτ t ht)
      have hb := a_pow_n_minus_one_bound σ sigma_2 i t ht
      rw [map_sub, show ∀ a b : S.G.pointed_stalk_hom S.E, S.base_tag_true τ' a - S.base_tag_true τ' b - (a - b) = (S.base_tag_true τ' a - a) - (S.base_tag_true τ' b - b)
        from fun a b => by abel]
      exact sub_mem (opaque_X_property_from_group_data τ' h_42 h_tau_exists _ ha) (opaque_X_property_from_group_data τ' h_42 h_tau_exists _ hb)
    have frame_derivative_formula : Polynomial.aeval (S.base_tag_true σ) Φ₀ (S.base_tag_true τ t - t) ∈ M := by
      rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
      exact M.sum_mem fun i _ => by rw [LinearMap.smul_apply]; exact M.zsmul_mem (y_is_n_smul_x i) _
    exact (h_mem_iff_2 _).1 frame_derivative_formula

end valuation_height_bounds_3.derivation_height_main
