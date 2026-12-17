module
public import Proofs.valuation_ring_specialization
public import Proofs.valuation_residue_reduction

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
namespace galois_valuation_degree_bounds
open MvPolynomial valuation_residue_reduction

variable {S : number_field_setup} {O : ValuationSubring S.E}

private def lift_monomial_polynomial_galois_valuation_degree_bounds (hO : S.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) O :=
  ∑ α ∈ (S.G.law j l).support, monomial α ⟨algebraMap S.k S.E ((S.G.law j l).coeff α), hO.1 j l α⟩

private theorem map_subtype_law_eq_algebra_map (hO : S.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    map O.subtype (lift_monomial_polynomial_galois_valuation_degree_bounds hO j l) = map (algebraMap S.k S.E) (S.G.law j l) := by
  rw [lift_monomial_polynomial_galois_valuation_degree_bounds, map_sum]
  conv_rhs => rw [(S.G.law j l).as_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_monomial, map_monomial]
  rfl

private theorem residue_map_degree_bound_galois_valuation_degree_bounds (hO : S.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    (map (IsLocalRing.residue O) (lift_monomial_polynomial_galois_valuation_degree_bounds hO j l)).totalDegree ≤ (S.G.law j l).totalDegree := by
  refine (Finset.sup_mono (support_map_subset _ _)).trans ?_
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hα)

private theorem aeval_reduce_commutes (hO : S.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds O) (j : Fin S.G.n) (l : Fin (S.r + 1))
    (x : Fin (S.r + 1) ⊕ Fin (S.r + 1) → S.E) (hx : ∀ i, x i ∈ O) :
    aeval x (S.G.law j l) ∈ O ∧
      eval (fun i => reduce O (x i)) (map (IsLocalRing.residue O) (lift_monomial_polynomial_galois_valuation_degree_bounds hO j l)) =
        reduce O (aeval x (S.G.law j l)) := by
  set x' : Fin (S.r + 1) ⊕ Fin (S.r + 1) → O := fun i => ⟨x i, hx i⟩
  have complex_sign_to_zmod2 : aeval x (S.G.law j l) = (eval x' (lift_monomial_polynomial_galois_valuation_degree_bounds hO j l) : S.E) := by
    have h := eval₂_comp_left O.subtype (RingHom.id O) x' (lift_monomial_polynomial_galois_valuation_degree_bounds hO j l)
    rw [RingHom.comp_id] at h
    rw [aeval_def, eval₂_eq_eval_map, ← map_subtype_law_eq_algebra_map hO, eval_map]
    exact h.symm
  have h_main_bound_4 : (fun i => reduce O (x i)) = IsLocalRing.residue O ∘ x' := funext fun i => reduce_eq_residue_of_mem O (hx i)
  refine ⟨complex_sign_to_zmod2 ▸ (eval x' (lift_monomial_polynomial_galois_valuation_degree_bounds hO j l)).2, ?_⟩
  rw [complex_sign_to_zmod2, reduce_eq_residue, h_main_bound_4, eval_map]
  have h := eval₂_comp_left (IsLocalRing.residue O) (RingHom.id O) x' (lift_monomial_polynomial_galois_valuation_degree_bounds hO j l)
  rw [RingHom.comp_id] at h
  exact h.symm

private theorem valuation_one_iff_reduce_ne_zero {a : S.E} (ha : a ∈ O) :
    O.valuation a = 1 ↔ reduce O a ≠ 0 := by
  rw [Ne, reduce_eq_zero_iff_valuation_lt_one O ha, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm ((O.valuation_le_one_iff a).2 ha) h⟩

private theorem valuation_t_one_of_scaled_basis {e : Fin (S.r + 1) → S.E} (he : S.integral_unital_tuple O e) (t : S.E)
    (ht : ∀ l, t * e l ∈ O) (l : Fin (S.r + 1)) (hl : O.valuation (t * e l) = 1) : O.valuation t = 1 := by
  obtain ⟨he, o, -, ho⟩ := he
  have h1 : O.valuation t ≤ 1 := by
    have h := (O.valuation_le_one_iff _).2 (ht o)
    rwa [map_mul, ho, mul_one] at h
  refine le_antisymm h1 (not_lt.1 fun h => ?_)
  have h2 : O.valuation (t * e l) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (he l))) h
  exact h2.ne hl

private theorem scaling_preserves_basis_property {e : Fin (S.r + 1) → S.E} (he : S.integral_unital_tuple O e) {t : S.E}
    (ht : O.valuation t = 1) : S.integral_unital_tuple O (t • e) := by
  obtain ⟨he, o, ho, h_place_height⟩ := he
  have t_in_o : t ∈ O := (O.valuation_le_one_iff t).1 ht.le
  refine ⟨fun l => mul_mem t_in_o (he l), o, ho, ?_⟩
  change O.valuation (t * e o) = 1
  rw [map_mul, ht, h_place_height, one_mul]

private theorem nonscalar_mult_preserves_span {p : S.G.pointed_stalk_hom S.E} {x : Fin (S.r + 1) → S.E} (hx : p.compatibility_condition_extension_data_boundedness x) {t : S.E} (ht : t ≠ 0) :
    p.compatibility_condition_extension_data_boundedness (t • x) := by
  obtain ⟨h0, hp⟩ := hx
  refine ⟨smul_ne_zero ht h0, ?_⟩
  rw [← hp, Projectivization.mk_eq_mk_iff']
  exact ⟨t, rfl⟩

private theorem spanning_vectors_proportional {p : S.G.pointed_stalk_hom S.E} {x y : Fin (S.r + 1) → S.E} (hx : p.compatibility_condition_extension_data_boundedness x) (hy : p.compatibility_condition_extension_data_boundedness y) :
    ∃ t : S.E, t ≠ 0 ∧ t • x = y := by
  obtain ⟨hx0, hx⟩ := hx
  obtain ⟨hy0, hy⟩ := hy
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' S.E y x hy0 hx0).1 (hy.trans hx.symm)
  refine ⟨t, fun h => hy0 ?_, ht⟩
  rw [← ht, h, zero_smul]

private theorem reduce_smul_distributes {t : S.E} (ht : t ∈ O) {x : Fin (S.r + 1) → S.E} (hx : ∀ l, x l ∈ O) :
    (fun l => reduce O ((t • x) l)) = reduce O t • fun l => reduce O (x l) :=
  funext fun l => reduce_mul_valuation_residue_reduction O ht (hx l)

private theorem reduce_sum_elim_commutes (x y : Fin (S.r + 1) → S.E) :
    Sum.elim (fun l => reduce O (x l)) (fun l => reduce O (y l)) = fun i => reduce O (Sum.elim x y i) := by
  funext i
  cases i <;> rfl

theorem main_congruence_law_existence (S : number_field_setup) (O : ValuationSubring S.E) (hO : S.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds O)
    (H H₁ : AddSubgroup (S.G.pointed_stalk_hom S.E)) (hH : ∀ p, p ∈ H ↔ S.Integral O p)
    (h_height_def_2 : ∀ p ∈ H, ∀ q ∈ H, p - q ∈ H₁ ↔ S.congruent_mod_lattice_matrix_quadratic_forms_3 O p q) :
    ∃ (law : Fin S.G.n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) (IsLocalRing.ResidueField O))
      (c : coordinate_function_structure law (H ⧸ H₁.addSubgroupOf H)), (∀ j l, (law j l).totalDegree ≤ (S.G.law j l).totalDegree) ∧
        ∀ v x, c.Has v x ↔
        ∃ p : H, (p : H ⧸ H₁.addSubgroupOf H) = v ∧ ∃ y, (p : S.G.pointed_stalk_hom S.E).compatibility_condition_extension_data_boundedness y ∧ S.integral_unital_tuple O y ∧
          x = fun l => reduce O (y l) := by
  have h_sum_elim_mem_2 : ∀ {a b : Fin (S.r + 1) → S.E}, (∀ l, a l ∈ O) → (∀ l, b l ∈ O) → ∀ i, Sum.elim a b i ∈ O := by
    rintro a b ha hb (i | i)
    exacts [ha i, hb i]
  refine ⟨fun j l => map (IsLocalRing.residue O) (lift_monomial_polynomial_galois_valuation_degree_bounds hO j l),
    { Has := fun v x => ∃ p : H, (p : H ⧸ H₁.addSubgroupOf H) = v ∧ ∃ y, (p : S.G.pointed_stalk_hom S.E).compatibility_condition_extension_data_boundedness y ∧
        S.integral_unital_tuple O y ∧ x = fun l => reduce O (y l)
      common_zero_gives_projective_point := ?_, ne_zero := ?_, torsor_equiv_characterization := ?_, ext := ?_, complete := ?_, sound := ?_ },
    fun j l => residue_map_degree_bound_galois_valuation_degree_bounds hO j l, fun v x => Iff.rfl⟩
  · intro v
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective v
    obtain ⟨y, hy, hyp⟩ := (hH p).1 p.2
    exact ⟨_, p, rfl, y, hy, hyp, rfl⟩
  · rintro v x ⟨p, -, y, -, ⟨h_key_input, o, -, ho⟩, rfl⟩ h
    exact (valuation_one_iff_reduce_ne_zero (h_key_input o)).1 ho (congrFun h o)
  · rintro v x y ⟨p, rfl, a, hpa, ha, rfl⟩
    constructor
    · rintro ⟨q, hq, b, hqb, hb, rfl⟩
      have hpq : S.congruent_mod_lattice_matrix_quadratic_forms_3 O p q := by
        rw [← h_height_def_2 p p.2 q q.2]
        have h := QuotientAddGroup.eq_iff_sub_mem.1 hq.symm
        simpa [AddSubgroup.mem_addSubgroupOf] using h
      obtain ⟨x', y', h_state, hpq_second, hx', hxy'⟩ := hpq
      have hy_right : ∀ l, y' l ∈ O := fun l => by
        have h1 : x' l - y' l ∈ O := (O.valuation_le_one_iff _).1 (hxy' l).le
        simpa using O.sub_mem (hx'.1 l) h1
      have h_main_bound_4 : ∀ l, reduce O (x' l) = reduce O (y' l) := fun l =>
        (reduce_eq_iff_valuation_lt_one O (hx'.1 l) (hy_right l)).2 (hxy' l)
      obtain ⟨t, -, rfl⟩ := spanning_vectors_proportional hpa h_state
      obtain ⟨s, -, rfl⟩ := spanning_vectors_proportional hqb hpq_second
      obtain ⟨o, -, ho⟩ := hx'.2
      have ht : O.valuation t = 1 := valuation_t_one_of_scaled_basis ha t hx'.1 o ho
      have hs : O.valuation s = 1 := valuation_t_one_of_scaled_basis hb s hy_right o
        ((valuation_one_iff_reduce_ne_zero (hy_right o)).2
          (h_main_bound_4 o ▸ (valuation_one_iff_reduce_ne_zero (hx'.1 o)).1 ho))
      have t_in_o : t ∈ O := (O.valuation_le_one_iff t).1 ht.le
      have h_remainder_11 : s ∈ O := (O.valuation_le_one_iff s).1 hs.le
      have ht' := (valuation_one_iff_reduce_ne_zero t_in_o).1 ht
      have hs' := (valuation_one_iff_reduce_ne_zero h_remainder_11).1 hs
      refine ⟨(reduce O s)⁻¹ * reduce O t, mul_ne_zero (inv_ne_zero hs') ht', funext fun l => ?_⟩
      have h := h_main_bound_4 l
      change reduce O (t * a l) = reduce O (s * b l) at h
      rw [reduce_mul_valuation_residue_reduction O t_in_o (ha.1 l), reduce_mul_valuation_residue_reduction O h_remainder_11 (hb.1 l)] at h
      change reduce O (b l) = (reduce O s)⁻¹ * reduce O t * reduce O (a l)
      rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel₀ hs', one_mul]
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨u, hu, rfl⟩ := exists_unit_with_given_residue O hc
      have h_u_good : u ∈ O := (O.valuation_le_one_iff u).1 hu.le
      have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu; exact zero_ne_one hu
      exact ⟨p, rfl, u • a, nonscalar_mult_preserves_span hpa hu0, scaling_preserves_basis_property ha hu, (reduce_smul_distributes h_u_good ha.1).symm⟩
  · rintro v w x ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, hab⟩
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub,
      h_height_def_2 p p.2 q q.2]
    exact ⟨a, b, hpa, hqb, ha, fun l => (reduce_eq_iff_valuation_lt_one O (ha.1 l) (hb.1 l)).1 (congrFun hab l)⟩
  · rintro v w x y ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, rfl⟩
    obtain ⟨j, hj, o, -, ho⟩ := hO.2.2 p q a b hpa hqb ha hb
    refine ⟨j, o, ?_⟩
    rw [reduce_sum_elim_commutes, (aeval_reduce_commutes hO j o _ (h_sum_elim_mem_2 ha.1 hb.1)).2]
    exact (valuation_one_iff_reduce_ne_zero (hj o)).1 ho
  · rintro v w x y ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, rfl⟩ j l hjl
    have hmem : ∀ l, aeval (Sum.elim a b) (S.G.law j l) ∈ O := fun l =>
      (aeval_reduce_commutes hO j l _ (h_sum_elim_mem_2 ha.1 hb.1)).1
    have h_main_bound_4 : ∀ l, eval (Sum.elim (fun l => reduce O (a l)) fun l => reduce O (b l))
        (map (IsLocalRing.residue O) (lift_monomial_polynomial_galois_valuation_degree_bounds hO j l)) = reduce O (aeval (Sum.elim a b) (S.G.law j l)) :=
      fun l => by rw [reduce_sum_elim_commutes, (aeval_reduce_commutes hO j l _ (h_sum_elim_mem_2 ha.1 hb.1)).2]
    change eval _ (map (IsLocalRing.residue O) (lift_monomial_polynomial_galois_valuation_degree_bounds hO j l)) ≠ 0 at hjl
    rw [h_main_bound_4 l] at hjl
    have frame_derivative_formula := (valuation_one_iff_reduce_ne_zero (hmem l)).2 hjl
    have norm_nonneg_z : aeval (Sum.elim a b) (S.G.law j l) ≠ 0 := fun h => by
      rw [h, map_zero] at frame_derivative_formula
      exact zero_ne_one frame_derivative_formula
    have hpq : ((p : S.G.pointed_stalk_hom S.E) - q).compatibility_condition_extension_data_boundedness fun l => aeval (Sum.elim a b) (S.G.law j l) :=
      S.G.sound S.E p.1 q.1 a b hpa hqb j l norm_nonneg_z
    obtain ⟨e, hpe, he⟩ := (hH _).1 (sub_mem p.2 q.2)
    obtain ⟨t, -, h_height_pair_u_one⟩ := spanning_vectors_proportional hpe hpq
    have hz : ∀ l, t * e l = aeval (Sum.elim a b) (S.G.law j l) := fun l => congrFun h_height_pair_u_one l
    have ht : O.valuation t = 1 := valuation_t_one_of_scaled_basis he t (fun l => (hz l) ▸ hmem l) l ((hz l) ▸ frame_derivative_formula)
    refine ⟨p - q, QuotientAddGroup.mk_sub _ _ _, _, by rw [AddSubgroup.coe_sub]; exact hpq,
      h_height_pair_u_one ▸ scaling_preserves_basis_property he ht, funext fun l => h_main_bound_4 l⟩

end galois_valuation_degree_bounds
end valuation_height_bounds_3.derivation_height_main
