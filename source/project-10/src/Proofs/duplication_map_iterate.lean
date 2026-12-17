module

public import Proofs.elliptic_curve_height_2

public section

noncomputable section

namespace valuation_height_bounds_4

open Polynomial WeierstrassCurve

private theorem map_homogeneity {R : Type} [CommRing R] (A B : ℤ) (c : R) (v : Fin 2 → R) :
    duplication_map A B (c • v) = c ^ 4 • duplication_map A B v := by
  ext k
  fin_cases k <;> simp [duplication_map] <;> ring

private theorem map_commutes_with_ring_hom_valuation_height_bounds_5 {R S : Type} [CommRing R] [CommRing S] (A B : ℤ) (f : R →+* S)
    (v : Fin 2 → R) : duplication_map A B (f ∘ v) = f ∘ duplication_map A B v := by
  ext k
  fin_cases k <;> simp [duplication_map, map_ofNat]

private theorem iterate_commutes_with_ring_hom {R S : Type} [CommRing R] [CommRing S] (A B : ℤ)
    (f : R →+* S) (v : Fin 2 → R) (i : ℕ) :
    (duplication_map A B)^[i] (f ∘ v) = f ∘ (duplication_map A B)^[i] v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_commutes_with_ring_hom_valuation_height_bounds_5]

private theorem iterate_scalar_rep (hD : doubling_proportional_to_map) {A B : ℤ} (hAB : elliptic_curve_discriminant A B ≠ 0)
    (P : elliptic_curve_points_type A B) (i : ℕ) :
    ∃ s : ℚ, s ≠ 0 ∧ ((2 ^ i) • P).xRep = s • (duplication_map A B)^[i] P.xRep := by
  induction i with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ i ih =>
    obtain ⟨s, hs, hi⟩ := ih
    obtain ⟨t, ht, h2⟩ := hD A B hAB ((2 ^ i) • P)
    refine ⟨t * s ^ 4, mul_ne_zero ht (pow_ne_zero 4 hs), ?_⟩
    rw [pow_succ', mul_nsmul', h2, hi, map_homogeneity, Function.iterate_succ_apply', smul_smul]

private def polynomial_pair_sequence (A B : ℤ) (i : ℕ) : Fin 2 → ℚ[X] :=
  (duplication_map A B)^[i] ![X, 1]

private theorem polynomial_pair_recurrence (A B : ℤ) (i : ℕ) :
    polynomial_pair_sequence A B (i + 1) = duplication_map A B (polynomial_pair_sequence A B i) :=
  Function.iterate_succ_apply' _ _ _

private theorem polynomial_pair_eval (A B : ℤ) (i : ℕ) (x : ℚ) (k : Fin 2) :
    (polynomial_pair_sequence A B i k).eval x = (duplication_map A B)^[i] ![x, 1] k := by
  have h : (evalRingHom x) ∘ ![X, (1 : ℚ[X])] = ![x, 1] := by
    ext k
    fin_cases k <;> simp
  rw [← h, iterate_commutes_with_ring_hom]
  rfl

private theorem nat_degree_bound_linear_combination {p q r s : ℚ[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) (hr : r.natDegree ≤ n) (hs : s.natDegree ≤ n) :
    (p - q - r + s).natDegree ≤ n :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
    (max_le ((natDegree_sub_le _ _).trans (max_le hp hq)) hr)) hs)

private theorem polynomial_pair_degree_bounds (A B : ℤ) (i : ℕ) :
    (polynomial_pair_sequence A B i 0).natDegree ≤ 4 ^ i ∧ (polynomial_pair_sequence A B i 0).coeff (4 ^ i) = 1 ∧
      (polynomial_pair_sequence A B i 1).natDegree ≤ 4 ^ i - 1 ∧
      (polynomial_pair_sequence A B i 1).coeff (4 ^ i - 1) = 4 ^ i := by
  induction i with
  | zero => simp [polynomial_pair_sequence]
  | succ i ih =>
    obtain ⟨hu, hu1, boolean_component_weight, hv1⟩ := ih
    have hD : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
    have hD' : 4 ^ (i + 1) = 4 * 4 ^ i := pow_succ' 4 i
    have threshold_k : ((A : ℚ[X])).natDegree ≤ 0 := (natDegree_intCast A).le
    have beta_r_times_V_b1_eq_M1_c_minus_a : ((B : ℚ[X])).natDegree ≤ 0 := (natDegree_intCast B).le
    have nat_deg_le_zero : (2 * (A : ℚ[X])).natDegree ≤ 0 := by compute_degree
    have nat_degree_bound_2 : (8 * (B : ℚ[X])).natDegree ≤ 0 := by compute_degree
    have h_sq_degree : ((A : ℚ[X]) ^ 2).natDegree ≤ 0 := by compute_degree
    have pair_four_eq_neg_2 : (4 : ℚ[X]).natDegree ≤ 0 := by compute_degree
    rw [polynomial_pair_recurrence]
    simp only [duplication_map, Matrix.cons_val_zero, Matrix.cons_val_one]
    set u := polynomial_pair_sequence A B i 0
    set v := polynomial_pair_sequence A B i 1
    have t1 : (u ^ 4).natDegree ≤ 4 * 4 ^ i := natDegree_pow_le_of_le 4 hu
    have t2 : (2 * (A : ℚ[X]) * u ^ 2 * v ^ 2).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le nat_deg_le_zero (natDegree_pow_le_of_le 2 hu))
        (natDegree_pow_le_of_le 2 boolean_component_weight)).trans (by omega)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : (8 * (B : ℚ[X]) * u * v ^ 3).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le nat_degree_bound_2 hu)
        (natDegree_pow_le_of_le 3 boolean_component_weight)).trans (by omega)
    have symplectic_action_implies_matrix_en : ((A : ℚ[X]) ^ 2 * v ^ 4).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le h_sq_degree (natDegree_pow_le_of_le 4 boolean_component_weight)).trans (by omega)
    have between_points_inequality : ((A : ℚ[X]) * u * v ^ 2).natDegree ≤ 3 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le threshold_k hu)
        (natDegree_pow_le_of_le 2 boolean_component_weight)).trans (by omega)
    have weight_vector_root_height_bounds_3_3 : ((B : ℚ[X]) * v ^ 3).natDegree ≤ 3 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le beta_r_times_V_b1_eq_M1_c_minus_a (natDegree_pow_le_of_le 3 boolean_component_weight)).trans (by omega)
    have hw : (u ^ 3 + (A : ℚ[X]) * u * v ^ 2 + (B : ℚ[X]) * v ^ 3).natDegree ≤ 3 * 4 ^ i :=
      natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        (natDegree_pow_le_of_le 3 hu) (between_points_inequality.trans (by omega))) (weight_vector_root_height_bounds_3_3.trans (by omega))
    have hw1 : (u ^ 3 + (A : ℚ[X]) * u * v ^ 2 + (B : ℚ[X]) * v ^ 3).coeff (3 * 4 ^ i) = 1 := by
      rw [coeff_add, coeff_add, coeff_pow_of_natDegree_le hu, hu1,
        coeff_eq_zero_of_natDegree_lt (between_points_inequality.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (weight_vector_root_height_bounds_3_3.trans_lt (by omega))]
      norm_num
    have h4v : (4 * v).natDegree ≤ 4 ^ i - 1 :=
      (natDegree_mul_le_of_le pair_four_eq_neg_2 boolean_component_weight).trans (by omega)
    have h_coeff_eq_6 : (4 * v).coeff (4 ^ i - 1) = 4 * 4 ^ i := by
      rw [coeff_ofNat_mul, hv1]
    rw [hD']
    refine ⟨nat_degree_bound_linear_combination t1 (t2.trans (by omega)) (bound_on_bind_one_pow_lie_lattice_entry_bounds.trans (by omega))
      (symplectic_action_implies_matrix_en.trans (by omega)), ?_, (natDegree_mul_le_of_le h4v hw).trans (by omega), ?_⟩
    · rw [coeff_add, coeff_sub, coeff_sub, coeff_pow_of_natDegree_le hu, hu1,
        coeff_eq_zero_of_natDegree_lt (t2.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (bound_on_bind_one_pow_lie_lattice_entry_bounds.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (symplectic_action_implies_matrix_en.trans_lt (by omega))]
      norm_num
    · rw [show 4 * 4 ^ i - 1 = (4 ^ i - 1) + 3 * 4 ^ i by omega,
        coeff_mul_add_eq_of_natDegree_le h4v hw, h_coeff_eq_6, hw1]
      ring

private def cross_product_polynomial (A B : ℤ) (a b : ℕ) : ℚ[X] :=
  polynomial_pair_sequence A B b 0 * polynomial_pair_sequence A B a 1 - polynomial_pair_sequence A B b 1 * polynomial_pair_sequence A B a 0

private theorem poly_natDegree_bound (A B : ℤ) {a b : ℕ} (hab : a < b) :
    (cross_product_polynomial A B a b).natDegree ≤ 2 * 4 ^ b := by
  obtain ⟨hua, -, hva, -⟩ := polynomial_pair_degree_bounds A B a
  obtain ⟨select_local_pick_structure, -, hvb, -⟩ := polynomial_pair_degree_bounds A B b
  have hle : 4 ^ a ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) hab.le
  exact (natDegree_sub_le_of_le (natDegree_mul_le_of_le select_local_pick_structure hva)
    (natDegree_mul_le_of_le hvb hua)).trans (max_le (by omega) (by omega))

private theorem poly_nonzero_valuation_height_bounds_5 (A B : ℤ) {a b : ℕ} (hab : a < b) :
    cross_product_polynomial A B a b ≠ 0 := by
  obtain ⟨hua, h_deg_bound, hva, h_degree_bound⟩ := polynomial_pair_degree_bounds A B a
  obtain ⟨select_local_pick_structure, ub_in_weight_submodule, hvb, h_lift_second⟩ := polynomial_pair_degree_bounds A B b
  have ha : 1 ≤ 4 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have hb : 1 ≤ 4 ^ b := Nat.one_le_pow _ _ (by norm_num)
  have e : 4 ^ b + (4 ^ a - 1) = (4 ^ b - 1) + 4 ^ a := by omega
  intro h
  have hc := congrArg (fun p : ℚ[X] => p.coeff (4 ^ b + (4 ^ a - 1))) h
  simp only [cross_product_polynomial, coeff_sub, coeff_zero] at hc
  rw [coeff_mul_add_eq_of_natDegree_le select_local_pick_structure hva, e, coeff_mul_add_eq_of_natDegree_le hvb hua,
    ub_in_weight_submodule, h_degree_bound, h_lift_second, h_deg_bound] at hc
  have hlt : (4 : ℚ) ^ a < 4 ^ b := pow_lt_pow_right₀ (by norm_num) hab
  linarith

private theorem poly_eval_zero_at_torsion (hD : doubling_proportional_to_map) {A B : ℤ} (hAB : elliptic_curve_discriminant A B ≠ 0)
    {x y : ℚ} (h : (weierstrass_curve_from_int A B).toAffine.Nonsingular x y) {a b : ℕ}
    (hab : (2 ^ a) • (Affine.Point.some x y h : elliptic_curve_points_type A B) =
      (2 ^ b) • Affine.Point.some x y h) :
    (cross_product_polynomial A B a b).eval x = 0 := by
  obtain ⟨s, -, hsa⟩ := iterate_scalar_rep hD hAB (Affine.Point.some x y h) a
  obtain ⟨t, ht, product_valuation_bound_relation_valuation_construction⟩ := iterate_scalar_rep hD hAB (Affine.Point.some x y h) b
  rw [hab, product_valuation_bound_relation_valuation_construction, Affine.Point.xRep_some] at hsa
  have h0 := congrFun hsa 0
  have h1 := congrFun hsa 1
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
  simp only [cross_product_polynomial, eval_sub, eval_mul, polynomial_pair_eval]
  have hm : t * ((duplication_map A B)^[b] ![x, 1] 0 * (duplication_map A B)^[a] ![x, 1] 1 -
      (duplication_map A B)^[b] ![x, 1] 1 * (duplication_map A B)^[a] ![x, 1] 0) = 0 := by
    linear_combination (duplication_map A B)^[a] ![x, 1] 1 * h0 - (duplication_map A B)^[a] ![x, 1] 0 * h1
  exact (mul_eq_zero.mp hm).resolve_left ht

private theorem exists_two_power_torsion_collision {G : Type*} [AddMonoid G] {P : G}
    (hP : IsOfFinAddOrder P) {N : ℕ} (hN : addOrderOf P ≤ N) :
    ∃ a b : ℕ, a < b ∧ b ≤ N ∧ (2 ^ a) • P = (2 ^ b) • P := by
  classical
  have hpos := hP.addOrderOf_pos
  have hc : ((Finset.range (addOrderOf P)).image (· • P)).card < (Finset.range (N + 1)).card :=
    calc ((Finset.range (addOrderOf P)).image (· • P)).card
        ≤ (Finset.range (addOrderOf P)).card := Finset.card_image_le
      _ < (Finset.range (N + 1)).card := by simp only [Finset.card_range]; omega
  have hf : Set.MapsTo (fun i : ℕ => (2 ^ i) • P) (Finset.range (N + 1) : Set ℕ)
      ((Finset.range (addOrderOf P)).image (· • P) : Set G) := by
    intro i _
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨2 ^ i % addOrderOf P, Nat.mod_lt _ hpos, mod_addOrderOf_nsmul ..⟩
  obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hf
  rw [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, by omega, he⟩
  · exact ⟨j, i, h, by omega, he.symm⟩

private def point_to_coord_option {A B : ℤ} : elliptic_curve_points_type A B → Option (ℚ × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (0 ≤ y))

private theorem point_to_coord_injective {A B : ℤ} :
    Function.Injective (point_to_coord_option (A := A) (B := B)) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [point_to_coord_option] at h
  · simp [point_to_coord_option] at h
  · simp only [point_to_coord_option, Option.some.injEq, Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨rfl, hy⟩ := h
    obtain rfl : y₁ = y₂ := by
      rcases Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with e | e
      · exact e
      · have e' : y₁ = -y₂ := by simpa [Affine.negY, weierstrass_curve_from_int] using e
        rcases le_or_gt 0 y₂ with hy2 | hy2
        · have := hy.mpr hy2
          linarith
        · have := hy.mp (by linarith)
          linarith
    rfl

theorem descent_imply_target_valuation_height_bounds_5_3 : descent_imply_target_valuation_height_bounds_5_2 := by
  rintro hD ⟨N, hN⟩
  refine ⟨2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1, fun A B hAB s hs => ?_⟩
  classical
  set rule_pair_list := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun index_map_fin2_to_fin7 => index_map_fin2_to_fin7.1 < index_map_fin2_to_fin7.2)
  set xs : Finset ℚ := rule_pair_list.biUnion fun index_map_fin2_to_fin7 => (cross_product_polynomial A B index_map_fin2_to_fin7.1 index_map_fin2_to_fin7.2).roots.toFinset
  have hmaps : Set.MapsTo point_to_coord_option (s : Set (elliptic_curve_points_type A B))
      (insert none ((xs ×ˢ (Finset.univ : Finset Bool)).image some) :
        Finset (Option (ℚ × Bool))) := by
    intro P hP
    have h_bound_28 := hs P hP
    obtain ⟨a, b, hab, h_b_le_n, he⟩ := exists_two_power_torsion_collision h_bound_28 (hN A B hAB P h_bound_28)
    rcases P with _ | ⟨x, y, h⟩
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_product.mpr
        ⟨Finset.mem_biUnion.mpr ⟨(a, b), ?_, ?_⟩, Finset.mem_univ _⟩))
      · simp only [rule_pair_list, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, hab⟩
      · rw [Multiset.mem_toFinset, mem_roots (poly_nonzero_valuation_height_bounds_5 A B hab)]
        exact poly_eval_zero_at_torsion hD hAB h he
  have hxs : xs.card ≤ (N + 1) * (N + 1) * (2 * 4 ^ N) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ index_map_fin2_to_fin7 ∈ rule_pair_list, (cross_product_polynomial A B index_map_fin2_to_fin7.1 index_map_fin2_to_fin7.2).roots.toFinset.card
        ≤ ∑ _ab ∈ rule_pair_list, 2 * 4 ^ N := by
          refine Finset.sum_le_sum fun index_map_fin2_to_fin7 hab => ?_
          simp only [rule_pair_list, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
            ((poly_natDegree_bound A B hab.2).trans
              (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega)))))
      _ = rule_pair_list.card * (2 * 4 ^ N) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (N + 1) * (N + 1) * (2 * 4 ^ N) := by
          refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
          simp
  calc s.card ≤ (insert none ((xs ×ˢ (Finset.univ : Finset Bool)).image some) :
        Finset (Option (ℚ × Bool))).card :=
        Finset.card_le_card_of_injOn _ hmaps point_to_coord_injective.injOn
    _ ≤ ((xs ×ˢ (Finset.univ : Finset Bool)).image some).card + 1 := Finset.card_insert_le _ _
    _ ≤ xs.card * 2 + 1 := by
        gcongr
        exact Finset.card_image_le.trans (by simp)
    _ ≤ 2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1 := by omega

end valuation_height_bounds_4
