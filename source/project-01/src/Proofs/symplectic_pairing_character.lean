module
public import Proofs.dual_valuation_props
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
namespace galois_module_structure_dual_space_heights
variable {E H : Type} [Field E] [Algebra dual_algebraic_closure_Q E] [AddCommGroup H] (Θ : galois_module_structure_dual_space_heights E H)

private theorem t_fixes_r_on_H0 {l m : H} (hm : m ∈ Θ.H₀) : Θ.t l (Θ.r m) = Θ.r m := by
  obtain ⟨a, ha⟩ := Θ.const m hm
  rw [← ha, AlgEquiv.commutes]

private theorem t_r_ratio_is_scalar (l m : H) :
    ∃ c : dual_algebraic_closure_Qˣ, l ∈ Θ.H₀ → Θ.t l (Θ.r m) = algebraMap dual_algebraic_closure_Q E c * Θ.r m := by
  by_cases hl : l ∈ Θ.H₀
  · obtain ⟨a, ha⟩ := Θ.const l hl
    obtain ⟨c, hc⟩ := Θ.addition_coefficent m l
    obtain ⟨c', hc'⟩ := Θ.addition_coefficent l m
    have ha0 : a ≠ 0 := by rintro rfl; exact Θ.rho_nonzero_on_v l (by simp [← ha])
    have hc0 : c ≠ 0 := by rintro rfl; exact Θ.rho_nonzero_on_v (m + l) (by simp [hc])
    have h_ratio_bound_5 : c' ≠ 0 := by rintro rfl; exact Θ.rho_nonzero_on_v (l + m) (by simp [hc'])
    refine ⟨Units.mk0 (c' / c) (div_ne_zero h_ratio_bound_5 hc0), fun _ => ?_⟩
    rw [add_comm, hc', ← ha, AlgEquiv.commutes] at hc
    simp only [Algebra.smul_def] at hc
    have hA : algebraMap dual_algebraic_closure_Q E a ≠ 0 := (map_ne_zero _).2 ha0
    have hC : algebraMap dual_algebraic_closure_Q E c ≠ 0 := (map_ne_zero _).2 hc0
    rw [Units.val_mk0, map_div₀, div_mul_eq_mul_div, eq_div_iff hC]
    apply mul_left_cancel₀ hA
    linear_combination -hc
  · exact ⟨1, fun h => absurd h hl⟩

private def swap_properties (l m : H) : dual_algebraic_closure_Qˣ := (Θ.t_r_ratio_is_scalar l m).choose

private theorem t_r_scalar_formula {l : H} (hl : l ∈ Θ.H₀) (m : H) :
    Θ.t l (Θ.r m) = algebraMap dual_algebraic_closure_Q E (Θ.swap_properties l m) * Θ.r m :=
  (Θ.t_r_ratio_is_scalar l m).choose_spec hl

private theorem pairing_sum_decompose {l m : H} (hl : l ∈ Θ.H₀) {c : dual_algebraic_closure_Q}
    (h : Θ.t l (Θ.r m) = algebraMap dual_algebraic_closure_Q E c * Θ.r m) : (Θ.swap_properties l m : dual_algebraic_closure_Q) = c := by
  rw [Θ.t_r_scalar_formula hl] at h
  exact (algebraMap dual_algebraic_closure_Q E).injective (mul_right_cancel₀ (Θ.rho_nonzero_on_v m) h)

private theorem character_eq_one_iff_fixed {l m : H} (hl : l ∈ Θ.H₀) :
    Θ.swap_properties l m = 1 ↔ Θ.t l (Θ.r m) = Θ.r m := by
  constructor
  · intro h; rw [Θ.t_r_scalar_formula hl, h, Units.val_one, map_one, one_mul]
  · intro h; exact Units.val_eq_one.1 (Θ.pairing_sum_decompose hl (by rw [map_one, one_mul, h]))

private theorem character_additive_in_first_arg_dual_galois_character {l l' : H} (hl : l ∈ Θ.H₀) (hl' : l' ∈ Θ.H₀) (m : H) :
    Θ.swap_properties (l + l') m = Θ.swap_properties l m * Θ.swap_properties l' m := by
  refine Units.ext (Θ.pairing_sum_decompose (add_mem hl hl') ?_)
  rw [Θ.moderate_growth_add, Θ.t_r_scalar_formula hl', map_mul, AlgEquiv.commutes, Θ.t_r_scalar_formula hl]
  simp only [Units.val_mul, map_mul]
  ring

private theorem character_additive_in_second_arg_dual_galois_character {l : H} (hl : l ∈ Θ.H₀) (m m' : H) :
    Θ.swap_properties l (m + m') = Θ.swap_properties l m * Θ.swap_properties l m' := by
  obtain ⟨c, hc⟩ := Θ.addition_coefficent m m'
  refine Units.ext (Θ.pairing_sum_decompose hl ?_)
  have hcomm : Θ.t l (Θ.t m' (Θ.r m)) = Θ.t m' (Θ.t l (Θ.r m)) := by
    rw [← Θ.moderate_growth_add, ← Θ.moderate_growth_add, add_comm]
  rw [hc, Algebra.smul_def, map_mul, map_mul, AlgEquiv.commutes, hcomm, Θ.t_r_scalar_formula hl m, Θ.t_r_scalar_formula hl m',
    map_mul, AlgEquiv.commutes]
  simp only [Units.val_mul, map_mul]
  ring

private theorem character_nsmul_first_arg {l : H} (hl : l ∈ Θ.H₀) (m : H) (n : ℕ) :
    Θ.swap_properties (n • l) m = Θ.swap_properties l m ^ n := by
  induction n with
  | zero =>
    rw [zero_smul, pow_zero, Θ.character_eq_one_iff_fixed Θ.H₀.zero_mem]
    have h0 : ∀ x, Θ.t 0 x = x := fun x => (Θ.t 0).injective (by rw [← Θ.moderate_growth_add, add_zero])
    exact h0 _
  | succ n ih => rw [succ_nsmul, Θ.character_additive_in_first_arg_dual_galois_character (nsmul_mem hl n) hl, ih, pow_succ]

private def stabilizer_subgroup_dual_galois_character (G : AddSubgroup H) (hG : G ≤ Θ.H₀) : AddSubgroup H where
  carrier := {m | ∀ l ∈ G, Θ.t l (Θ.r m) = Θ.r m}
  zero_mem' := fun _ _ => Θ.t_fixes_r_on_H0 Θ.H₀.zero_mem
  add_mem' := fun {m m'} hm hm' l hl => by
    have h1 := (Θ.character_eq_one_iff_fixed (hG hl)).2 (hm l hl)
    have h2 := (Θ.character_eq_one_iff_fixed (hG hl)).2 (hm' l hl)
    exact (Θ.character_eq_one_iff_fixed (hG hl)).1 (by rw [Θ.character_additive_in_second_arg_dual_galois_character (hG hl), h1, h2, one_mul])
  neg_mem' := fun {m} hm l hl => by
    have h1 := (Θ.character_eq_one_iff_fixed (hG hl)).2 (hm l hl)
    have h0 : Θ.swap_properties l (-m) * Θ.swap_properties l m = 1 := by
      rw [← Θ.character_additive_in_second_arg_dual_galois_character (hG hl), neg_add_cancel, Θ.character_eq_one_iff_fixed (hG hl)]
      exact Θ.t_fixes_r_on_H0 Θ.H₀.zero_mem
    exact (Θ.character_eq_one_iff_fixed (hG hl)).1 (by rwa [h1, mul_one] at h0)

private def root_of_unity_product (m : H) : Multiplicative Θ.H₀ →* dual_algebraic_closure_Qˣ :=
  MonoidHom.mk' (fun l : Multiplicative Θ.H₀ => Θ.swap_properties ((Multiplicative.toAdd l : Θ.H₀) : H) m)
    (fun a b => Θ.character_additive_in_first_arg_dual_galois_character (Multiplicative.toAdd a).2 (Multiplicative.toAdd b).2 m)

private def char_hom_in_second_arg : H →+ Additive (Multiplicative Θ.H₀ →* dual_algebraic_closure_Qˣ) :=
  AddMonoidHom.mk' (fun m => Additive.ofMul (Θ.root_of_unity_product m)) fun m m' =>
    congrArg Additive.ofMul (MonoidHom.ext fun l : Multiplicative Θ.H₀ =>
      Θ.character_additive_in_second_arg_dual_galois_character (Multiplicative.toAdd l).2 m m')

private def char_hom_in_second_arg_fixed_l (l : Θ.H₀) : Multiplicative H →* dual_algebraic_closure_Qˣ :=
  MonoidHom.mk' (fun m => Θ.swap_properties l (Multiplicative.toAdd m)) (fun a b => Θ.character_additive_in_second_arg_dual_galois_character l.2 _ _)

private theorem char_hom_kernel_is_H0 (m : H) : m ∈ Θ.char_hom_in_second_arg.ker ↔ m ∈ Θ.H₀ := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h
    refine Θ.right m fun l hl => (Θ.character_eq_one_iff_fixed hl).1 ?_
    exact congrArg (fun f : Additive (Multiplicative Θ.H₀ →* dual_algebraic_closure_Qˣ) =>
      (Additive.toMul f) (Multiplicative.ofAdd (⟨l, hl⟩ : Θ.H₀))) h
  · intro hm
    exact congrArg Additive.ofMul (MonoidHom.ext fun l : Multiplicative Θ.H₀ =>
      (Θ.character_eq_one_iff_fixed (Multiplicative.toAdd l).2).2 (Θ.t_fixes_r_on_H0 hm))

private theorem card_group_hom_to_units (A : Type) [CommGroup A] [Finite A] :
    Nat.card (A →* dual_algebraic_closure_Qˣ) = Nat.card A := by
  haveI : NeZero (Monoid.exponent A : dual_algebraic_closure_Q) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A dual_algebraic_closure_Q

private theorem card_H_eq_H0_sq_and_surjective [Finite H] :
    Nat.card H = Nat.card Θ.H₀ * Nat.card Θ.H₀ ∧ Function.Surjective Θ.char_hom_in_second_arg := by
  have hD : Nat.card (Additive (Multiplicative Θ.H₀ →* dual_algebraic_closure_Qˣ)) = Nat.card Θ.H₀ := by
    rw [Nat.card_congr Additive.toMul, card_group_hom_to_units, Nat.card_congr Multiplicative.toAdd]
  have h_a_pos : 0 < Nat.card Θ.H₀ := Nat.card_pos
  haveI : Finite (Additive (Multiplicative Θ.H₀ →* dual_algebraic_closure_Qˣ)) :=
    Nat.finite_of_card_ne_zero (by rw [hD]; exact h_a_pos.ne')
  have existence_of_differentiable_determinant_function : Θ.char_hom_in_second_arg.ker = Θ.H₀ := AddSubgroup.ext Θ.char_hom_kernel_is_H0
  have hH : Nat.card Θ.H₀ * Θ.H₀.index = Nat.card H := Θ.H₀.card_mul_index
  have homogeneous_poly_norm_bound_variety_ideal_tools : Θ.H₀.index ≤ Nat.card Θ.H₀ := by
    have hk := AddSubgroup.index_ker Θ.char_hom_in_second_arg
    rw [existence_of_differentiable_determinant_function] at hk
    rw [hk, ← hD]
    exact Nat.card_le_card_of_injective (fun x => x.1) Subtype.val_injective
  have ideal_restriction_norm_bound : Nat.card Θ.H₀ ≤ Θ.H₀.index := by
    let K : Subgroup (Multiplicative H) := AddSubgroup.toSubgroup Θ.H₀
    haveI : NeZero (Monoid.exponent (Multiplicative H) : dual_algebraic_closure_Q) :=
      ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
    haveI : Finite (Multiplicative H →* dual_algebraic_closure_Qˣ) := Nat.finite_of_card_ne_zero (by
      rw [card_group_hom_to_units]; exact Nat.card_pos.ne')
    have hK : Nat.card (MonoidHom.domRestrictHom K dual_algebraic_closure_Qˣ).ker = Θ.H₀.index := by
      rw [CommGroup.card_domRestrictHom_ker, ← Subgroup.index_eq_card, AddSubgroup.index_toSubgroup]
    have hmem : ∀ l : Θ.H₀, Θ.char_hom_in_second_arg_fixed_l l ∈ (MonoidHom.domRestrictHom K dual_algebraic_closure_Qˣ).ker := fun l =>
      MonoidHom.mem_ker.2 (MonoidHom.ext fun x =>
        (Θ.character_eq_one_iff_fixed l.2).2 (Θ.t_fixes_r_on_H0 x.2))
    have hinj : Function.Injective fun l : Θ.H₀ =>
        (⟨Θ.char_hom_in_second_arg_fixed_l l, hmem l⟩ : (MonoidHom.domRestrictHom K dual_algebraic_closure_Qˣ).ker) := by
      intro l l' h
      have h' : ∀ m, Θ.swap_properties l m = Θ.swap_properties l' m := fun m =>
        DFunLike.congr_fun (congrArg Subtype.val h) (Multiplicative.ofAdd m)
      have hd : (l : H) - l' ∈ Θ.H₀ := sub_mem l.2 l'.2
      refine Subtype.ext (sub_eq_zero.1 (Θ.left _ hd fun m => (Θ.character_eq_one_iff_fixed hd).1 ?_))
      have := Θ.character_additive_in_first_arg_dual_galois_character hd l'.2 m
      rw [sub_add_cancel, h' m] at this
      exact mul_eq_right.1 this.symm
    rw [← hK]
    exact Nat.card_le_card_of_injective _ hinj
  have hidx : Θ.H₀.index = Nat.card Θ.H₀ := le_antisymm homogeneous_poly_norm_bound_variety_ideal_tools ideal_restriction_norm_bound
  have hcard : Nat.card H = Nat.card Θ.H₀ * Nat.card Θ.H₀ := by rw [← hH, hidx]
  refine ⟨hcard, AddMonoidHom.surjective_of_card_ker_le_div _ ?_⟩
  rw [existence_of_differentiable_determinant_function, hcard, hD, Nat.mul_div_cancel _ h_a_pos]

private theorem card_mul_rel_index {G K : AddSubgroup H} (h : G ≤ K) :
    Nat.card G * G.relIndex K = Nat.card K := by
  rw [← Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv]
  exact (G.addSubgroupOf K).card_mul_index

private theorem card_dual_subgroup_relation [Finite H] {G G' : AddSubgroup H} (h : Θ.galois_descent_fixed_subgroup G G') :
    Nat.card G' = G.relIndex Θ.H₀ ^ 2 * Nat.card G := by
  obtain ⟨hsq, hsurj⟩ := Θ.card_H_eq_H0_sq_and_surjective
  let transfer_structure_congruence : Subgroup (Multiplicative Θ.H₀) := AddSubgroup.toSubgroup (G.addSubgroupOf Θ.H₀)
  haveI : NeZero (Monoid.exponent (Multiplicative Θ.H₀) : dual_algebraic_closure_Q) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  haveI : Finite (Multiplicative Θ.H₀ →* dual_algebraic_closure_Qˣ) := Nat.finite_of_card_ne_zero (by
    rw [card_group_hom_to_units]; exact Nat.card_pos.ne')
  let S := (MonoidHom.domRestrictHom transfer_structure_congruence dual_algebraic_closure_Qˣ).ker
  have hG' : G' = (Subgroup.toAddSubgroup S).comap Θ.char_hom_in_second_arg := by
    ext m
    rw [h.2 m, AddSubgroup.mem_comap, Additive.mem_toAddSubgroup, MonoidHom.mem_ker]
    constructor
    · intro hm
      exact MonoidHom.ext fun x => (Θ.character_eq_one_iff_fixed (Multiplicative.toAdd (x : Multiplicative Θ.H₀)).2).2
        (hm _ x.2)
    · intro hm l hl
      exact (Θ.character_eq_one_iff_fixed (h.1 hl)).1
        (DFunLike.congr_fun hm ⟨Multiplicative.ofAdd ⟨l, h.1 hl⟩, hl⟩)
  have hS : Nat.card S = G.relIndex Θ.H₀ := by
    rw [CommGroup.card_domRestrictHom_ker, ← Subgroup.index_eq_card, AddSubgroup.index_toSubgroup]
    rfl
  have e₁ : G.relIndex Θ.H₀ * S.index = Nat.card Θ.H₀ := by
    rw [← hS, S.card_mul_index, card_group_hom_to_units, Nat.card_congr Multiplicative.toAdd]
  have e₂ : Nat.card G' * S.index = Nat.card Θ.H₀ * Nat.card Θ.H₀ := by
    rw [← hsq, ← G'.card_mul_index, hG', AddSubgroup.index_comap_of_surjective _ hsurj,
      Subgroup.index_toAddSubgroup]
  have e₃ := card_mul_rel_index h.1
  have hj : 0 < S.index := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at e₁; exact Nat.card_pos.ne' e₁.symm
  apply Nat.eq_of_mul_eq_mul_right hj
  rw [e₂]
  nth_rw 1 [← e₃]
  rw [← e₁]
  ring

public theorem main_duality_theorem : dual_prop_alias_a := by
  intro E H _ _ _ _ Θ
  refine ⟨fun G hG => ⟨Θ.stabilizer_subgroup_dual_galois_character G hG, hG, fun m => Iff.rfl⟩,
    ⟨le_rfl, fun m => ⟨fun hm l _ => Θ.t_fixes_r_on_H0 hm, Θ.right m⟩⟩,
    fun G G' h => ⟨fun m hm => (h.2 m).2 fun l _ => Θ.t_fixes_r_on_H0 hm, Θ.card_dual_subgroup_relation h⟩, ?_⟩
  intro G₀ G₁ G₀' galois_group_eq l hG₀ hG₁ hle hl hidx
  have hsub : galois_group_eq ≤ G₀' := fun m hm => (hG₀.2 m).2 fun a ha => (hG₁.2 m).1 hm a (hle ha)
  have h_rel_index_eq : galois_group_eq.relIndex G₀' = l := by
    have c₀ := Θ.card_dual_subgroup_relation hG₀
    have c₁ := Θ.card_dual_subgroup_relation hG₁
    have e₁ := AddSubgroup.relIndex_mul_relIndex G₀ G₁ Θ.H₀ hle hG₁.1
    have e₂ := card_mul_rel_index hle
    have e₃ := card_mul_rel_index hsub
    have hpos : 0 < Nat.card galois_group_eq := Nat.card_pos
    rw [hidx] at e₁ e₂
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [e₃, c₀, c₁, ← e₁, ← e₂]
    ring
  refine ⟨hsub, h_rel_index_eq, ?_⟩
  have hnle : ¬ G₀' ≤ galois_group_eq := fun h' =>
    hl.one_lt.ne' (by rw [← h_rel_index_eq]; exact AddSubgroup.relIndex_eq_one.2 h')
  obtain ⟨b, hb₀, hb₁⟩ := SetLike.not_le_iff_exists.1 hnle
  have kernel_nonzero : ¬ ∀ a ∈ G₁, Θ.t a (Θ.r b) = Θ.r b := fun h' => hb₁ ((hG₁.2 b).2 h')
  push_neg at kernel_nonzero
  obtain ⟨a, ha, hab⟩ := kernel_nonzero
  have hom_component_ne_zero : a ∈ Θ.H₀ := hG₁.1 ha
  refine ⟨a, ha, b, hb₀, Θ.swap_properties a b, ?_, by rw [Algebra.smul_def]; exact Θ.t_r_scalar_formula hom_component_ne_zero b⟩
  rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf]
  haveI := Fact.mk hl
  refine orderOf_eq_prime ?_ fun h1 => hab ((Θ.character_eq_one_iff_fixed hom_component_ne_zero).1 h1)
  have hmem : l • a ∈ G₀ := by
    have hi : (G₀.addSubgroupOf G₁).index = l := hidx
    have := AddSubgroup.nsmul_index_mem (G₀.addSubgroupOf G₁) ⟨a, ha⟩
    rw [hi] at this
    simpa using AddSubgroup.mem_addSubgroupOf.1 this
  rw [← Θ.character_nsmul_first_arg hom_component_ne_zero]
  exact (Θ.character_eq_one_iff_fixed (nsmul_mem hom_component_ne_zero l)).2 ((hG₀.2 b).1 hb₀ _ hmem)

end galois_module_structure_dual_space_heights
end bounded_height_framework_2.gaussian_theta_transformations.Dual
