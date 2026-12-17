module
public import Proofs.specialization_transcendence
public import Proofs.valuation_ring_specialization
public import Proofs.residue_field_alg_closed
public import Proofs.valuation_basis_scaling

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace valuation_residue_reduction
open Polynomial

theorem module_end_int_poly_commute {M N : Type} [AddCommGroup M] [AddCommGroup N] (g : M →+ N) (A : Module.End ℤ M)
    (B : Module.End ℤ N) (h : ∀ m, g (A m) = B (g m)) (P : ℤ[X]) (m : M) :
    g (aeval A P m) = aeval B P (g m) := by
  have house_pow_le_pow_house : ∀ (k : ℕ) (m : M), g ((A ^ k) m) = (B ^ k) (g m) := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ih =>
      intro m
      rw [pow_succ, Module.End.mul_apply, ih, h, ← Module.End.mul_apply, ← pow_succ]
  induction P using Polynomial.induction_on' generalizing m with
  | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ]
  | monomial k a =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_zsmul, house_pow_le_pow_house]

theorem module_end_galois_vanishing : valuation_residue_reduction := by
  intro h_mem_t_3 hCE h_smul_collinear shift_span_pair_third S O hO bound_helper q σ hq hσ
  obtain ⟨H, H₁, hH, hH₁, h_height_def_2⟩ := h_smul_collinear S O hO
  obtain ⟨law, c, hc⟩ := existence_of_law_and_coefficients S O hO H H₁ hH h_height_def_2
  haveI := residue_field_alg_closed_valuation_residue_reduction O
  have h_sigma_2 : ∀ a, a ∈ O → σ a ∈ O := fun a => (hσ.1 a).1
  have valuation_preserved : ∀ a, O.valuation a = 1 → O.valuation (σ a) = 1 := fun a ha => by
    have h_aeval_integral : a ∈ O := (O.valuation_le_one_iff a).1 ha.le
    have h2 : O.valuation (a ^ q) = 1 := by rw [map_pow, ha, one_pow]
    refine le_antisymm ((O.valuation_le_one_iff _).2 (h_sigma_2 a h_aeval_integral)) (not_lt.1 fun hlt => ?_)
    have h3 : O.valuation (-(σ a - a ^ q)) < 1 := by rw [Valuation.map_neg]; exact hσ.2 a h_aeval_integral
    have := Valuation.map_add_lt O.valuation hlt h3
    rw [show σ a + -(σ a - a ^ q) = a ^ q by ring, h2] at this
    exact lt_irrefl _ this
  have h_j_bound_5 : ∀ d, O.valuation d < 1 → O.valuation (σ d) < 1 := fun d hd => by
    have h_derivation_vanishes_2 : d ∈ O := (O.valuation_le_one_iff d).1 hd.le
    have h2 : O.valuation (d ^ q) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le' hd (by omega)
    have := Valuation.map_add_lt O.valuation (hσ.2 d h_derivation_vanishes_2) h2
    rwa [sub_add_cancel] at this
  have h_main_bound_2 : ∀ a, a ∈ O → reduce O (σ a) = reduce O a ^ q := fun a ha => by
    rw [← reduce_pow O ha, reduce_eq_iff_valuation_lt_one O (h_sigma_2 a ha) (pow_mem ha q)]
    exact hσ.2 a ha
  have h_denom_clearing : ∀ y, S.integral_unital_tuple O y → S.integral_unital_tuple O fun l => σ (y l) := fun y hy =>
    ⟨fun l => h_sigma_2 _ (hy.1 l), hy.2.choose, hy.2.choose_spec.1, valuation_preserved _ hy.2.choose_spec.2⟩
  have h_mem_filter_2 : ∀ p ∈ H, S.base_tag_true σ p ∈ H := fun p hp => by
    obtain ⟨y, hy, hyp⟩ := (hH p).1 hp
    exact (hH _).2 ⟨_, S.G.base_change_map_ideal_hom_spec S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy, h_denom_clearing y hyp⟩
  have h_base_tag_mem_2 : ∀ p ∈ H₁, S.base_tag_true σ p ∈ H₁ := fun p hp => by
    obtain ⟨x, y, hx, hy, hxp, hxy⟩ := (hH₁ p).1 hp
    refine (hH₁ _).2 ⟨_, fun l => σ (y l), S.G.base_change_map_ideal_hom_spec S.homogeneous (σ : S.E →ₐ[S.k] S.E) hx, ?_, h_denom_clearing x hxp,
      fun l => ?_⟩
    · have := S.G.base_change_map_ideal_hom_spec S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy
      rwa [map_zero] at this
    · show O.valuation (σ (x l) - σ (y l)) < 1
      rw [← map_sub]
      exact h_j_bound_5 _ (hxy l)
  let f_cod_restrict : H →+ H := ((S.base_tag_true σ).toAddMonoidHom.comp H.subtype).codRestrict H fun p => h_mem_filter_2 p p.2
  let Hσ : Module.End ℤ H := f_cod_restrict.toIntLinearMap
  have hle : H₁.addSubgroupOf H ≤ (H₁.addSubgroupOf H).comap f_cod_restrict := fun p hp => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact h_base_tag_mem_2 _ hp
  let π : Module.End ℤ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.map _ _ f_cod_restrict hle).toIntLinearMap
  have hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q := by
    intro v x boolean_component_weight
    obtain ⟨p, rfl, y, hy, hyp, rfl⟩ := (hc v x).1 boolean_component_weight
    refine (hc _ _).2 ⟨Hσ p, rfl, fun l => σ (y l), S.G.base_change_map_ideal_hom_spec S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy,
      h_denom_clearing y hyp, ?_⟩
    funext l
    exact (h_main_bound_2 (y l) (hyp.1 l)).symm
  obtain ⟨H₀, hcomp⟩ := hCE S ⊤ fun _ _ => AddSubgroup.mem_top _
  obtain ⟨n, quadratic_form_real_part_nonnegativity, hn⟩ := number_field_setup.admissible_pair_transcendence_setup.subgroup_index_finite_torsion S hcomp
  have log_height_division_bound : divisible_subgroup H₀ := hcomp.2.2.1
  let W : AddSubgroup (S.G.pointed_stalk_hom S.E) := (AddCommGroup.torsion (S.G.pointed_stalk_hom S.E)).map (nsmulAddMonoidHom n)
  have prod_pow_in_set : ∀ w, w ∈ W ↔ ∃ u, IsOfFinAddOrder u ∧ n • u = w := fun w => by
    simp [W, AddSubgroup.mem_map, AddCommGroup.mem_torsion]
  have h_finite_add_order : ∀ w ∈ W, IsOfFinAddOrder w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (prod_pow_in_set w).1 hw
    exact hu.nsmul
  have log_height_bound_4 : W ≤ H := fun w hw => (hH w).2 (bound_helper w (h_finite_add_order w hw))
  have sigma_exists : ∀ w ∈ W, S.base_tag_true σ w ∈ W := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (prod_pow_in_set w).1 hw
    obtain ⟨N, hN, h_nu_in_lattice⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (prod_pow_in_set _).2 ⟨S.base_tag_true σ u, (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, ?_⟩, (map_nsmul _ _ _).symm⟩
    rw [← map_nsmul, h_nu_in_lattice, map_zero]
  let s : Module.End ℤ W :=
    (((S.base_tag_true σ).toAddMonoidHom.comp W.subtype).codRestrict W fun w => sigma_exists w w.2).toIntLinearMap
  let f : W →+ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.mk' _).comp (AddSubgroup.inclusion log_height_bound_4)
  have bilinear_form_sub_left : ∀ w, f (s w) = π (f w) := fun w => rfl
  have h_divisible_2 : divisible_subgroup (⊤ : AddSubgroup W) := by
    intro m hm w _
    obtain ⟨u, hu, hw⟩ := (prod_pow_in_set w).1 w.2
    obtain ⟨t, -, hmt⟩ := log_height_division_bound (m * n) (mul_ne_zero hm quadratic_form_real_part_nonnegativity) (n • u) (hn u (AddSubgroup.mem_top u))
    have h_norm_sq_nonneg : IsOfFinAddOrder t := by
      obtain ⟨N, hN, h_nu_in_lattice⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
      refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N * (m * n), Nat.mul_pos hN
        (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero quadratic_form_real_part_nonnegativity)), ?_⟩
      calc (N * (m * n)) • t = N • ((m * n) • t) := (smul_smul _ _ _).symm
        _ = N • (n • u) := by rw [hmt]
        _ = n • (N • u) := smul_comm _ _ _
        _ = 0 := by rw [h_nu_in_lattice, smul_zero]
    refine ⟨⟨n • t, (prod_pow_in_set _).2 ⟨t, h_norm_sq_nonneg, rfl⟩⟩, AddSubgroup.mem_top _, Subtype.ext ?_⟩
    change m • n • t = (w : S.G.pointed_stalk_hom S.E)
    rw [smul_smul, hmt, hw]
  have h_fin_add_order : ∀ w : W, IsOfFinAddOrder w := fun w => by
    obtain ⟨N, hN, h_beta_nat_multiple⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 (h_finite_add_order w w.2)
    exact (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, Subtype.ext h_beta_nat_multiple⟩
  have finrank_eq_m : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite := fun m hm =>
    ((h_mem_t_3 S m hm).preimage Subtype.val_injective.injOn).subset fun w hw => congrArg Subtype.val hw
  obtain ⟨F₀, hF₀, h_residue_field⟩ := shift_span_pair_third (IsLocalRing.ResidueField O) S.r S.G.n law (H ⧸ H₁.addSubgroupOf H) c q π hq hπ
    W s f bilinear_form_sub_left h_divisible_2 h_fin_add_order finrank_eq_m
  refine ⟨C (n : ℤ) * F₀, fun j hj => ?_, fun u hu => ?_⟩
  · obtain ⟨a, b, R, hR, hab⟩ := hF₀ j hj
    refine ⟨a, C (n : ℤ) * b, n * R, mul_ne_zero (by exact_mod_cast quadratic_form_real_part_nonnegativity) hR, ?_⟩
    rw [C_mul, ← hab]
    ring
  · have hw : n • u ∈ W := (prod_pow_in_set _).2 ⟨u, hu, rfl⟩
    let P : H := ⟨n • u, log_height_bound_4 hw⟩
    have hsub := module_end_int_poly_commute H.subtype Hσ (S.base_tag_true σ) (fun _ => rfl) F₀ P
    have main_conjunction_third_group_holds := module_end_int_poly_commute (QuotientAddGroup.mk' (H₁.addSubgroupOf H)) Hσ π (fun _ => rfl) F₀ P
    have h0 : QuotientAddGroup.mk' (H₁.addSubgroupOf H) (aeval Hσ F₀ P) = 0 := by
      rw [main_conjunction_third_group_holds]
      exact h_residue_field ⟨n • u, hw⟩
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    have key : aeval (S.base_tag_true σ) (C (n : ℤ) * F₀) u = aeval (S.base_tag_true σ) F₀ (n • u) := by
      rw [map_mul, aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply, map_nsmul, natCast_zsmul]
    rw [key]
    have := (hH₁ _).1 h0
    rw [AddSubgroup.coe_subtype] at hsub
    rw [hsub] at this
    exact this

end valuation_residue_reduction
end valuation_height_bounds_4.derivation_height_main
