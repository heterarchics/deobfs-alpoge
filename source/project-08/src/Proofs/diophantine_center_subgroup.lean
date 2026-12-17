module
public import Proofs.traceless_matrix_decomp

@[expose] public section

namespace valuation_height_bounds_4

open Matrix MulAction valuation_height_bounds_4.matrix_two_by_two_structure

open scoped MatrixGroups Classical

section Count

private lemma diophantine_n_equals_12_24_60 {a b c g n : ℕ} (hs : a + b + c = n + 2) (ha : 2 * a = n)
    (hb : 3 * b = n) (hc : g * c = n) (hg : 2 ≤ g) (h_growth_bound_11 : 3 ≤ b) :
    (n = 12 ∨ n = 24 ∨ n = 60) ∧ g ≤ 5 := by
  have reduction_coordinate_height_dichotomy : 6 * c = n + 12 := by omega
  have h_exponent_ge_six : g < 6 := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.zero_le c)]
  interval_cases g <;> omega

private lemma diophantine_two_factors_bounded {a b c f g n : ℕ} (hs : a + b + c = n + 2) (ha : 2 * a = n)
    (hb : f * b = n) (hc : g * c = n) (hf : 2 ≤ f) (hg : 2 ≤ g) (h_growth_bound_11 : 3 ≤ b) (hc3 : 3 ≤ c) :
    (n = 12 ∨ n = 24 ∨ n = 60) ∧ f ≤ 5 ∧ g ≤ 5 := by
  have degree_bound_result : 3 ≤ f := by
    by_contra h
    have h' : f = 2 := by omega
    subst h'
    omega
  have hg3 : 3 ≤ g := by
    by_contra h
    have h' : g = 2 := by omega
    subst h'
    omega
  rcases (show f = 3 ∨ g = 3 ∨ (4 ≤ f ∧ 4 ≤ g) by omega) with h | h | ⟨h_transcendence, h_g4_le_a⟩
  · subst h
    obtain ⟨h1, h2⟩ := diophantine_n_equals_12_24_60 hs ha hb hc hg h_growth_bound_11
    exact ⟨h1, by norm_num, h2⟩
  · subst h
    obtain ⟨h1, h2⟩ := diophantine_n_equals_12_24_60 (by omega : a + c + b = n + 2) ha hc hb hf hc3
    exact ⟨h1, h2, by norm_num⟩
  · exfalso
    nlinarith [mul_le_mul_of_nonneg_right h_transcendence (Nat.zero_le b),
      mul_le_mul_of_nonneg_right h_g4_le_a (Nat.zero_le c)]

private lemma diophantine_three_factors_bounded {a b c e f g n : ℕ} (hs : a + b + c = n + 2) (ha : e * a = n)
    (hb : f * b = n) (hc : g * c = n) (he : 2 ≤ e) (hf : 2 ≤ f) (hg : 2 ≤ g) (analytic_equiv_property_implication : 3 ≤ a)
    (h_growth_bound_11 : 3 ≤ b) (hc3 : 3 ≤ c) : (n = 12 ∨ n = 24 ∨ n = 60) ∧ e ≤ 5 ∧ f ≤ 5 ∧ g ≤ 5 := by
  rcases (show e = 2 ∨ f = 2 ∨ g = 2 ∨ (3 ≤ e ∧ 3 ≤ f ∧ 3 ≤ g) by omega) with
    h | h | h | ⟨h_ratio_bound_2, degree_bound_result, hg3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := diophantine_two_factors_bounded hs ha hb hc hf hg h_growth_bound_11 hc3
    exact ⟨h1, by norm_num, h2, h3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := diophantine_two_factors_bounded (by omega : b + a + c = n + 2) hb ha hc he hg analytic_equiv_property_implication hc3
    exact ⟨h1, h2, by norm_num, h3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := diophantine_two_factors_bounded (by omega : c + a + b = n + 2) hc ha hb he hf analytic_equiv_property_implication h_growth_bound_11
    exact ⟨h1, h2, h3, by norm_num⟩
  · exfalso
    nlinarith [mul_le_mul_of_nonneg_right h_ratio_bound_2 (Nat.zero_le a),
      mul_le_mul_of_nonneg_right degree_bound_result (Nat.zero_le b),
      mul_le_mul_of_nonneg_right hg3 (Nat.zero_le c)]

variable {p : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin 2) (ZMod p))}

private abbrev center_subgroup_of_g (G : Subgroup (GL (Fin 2) (ZMod p))) : Subgroup G :=
  (Subgroup.center (GL (Fin 2) (ZMod p))).subgroupOf G

private lemma center_subgroup_le_stabilizer_extremal (J : cross_term_type G) : center_subgroup_of_g G ≤ stabilizer G J :=
  fun g hg =>
    mem_stabilizer_iff.mpr (central_element_fixes_commutant g (Subgroup.mem_subgroupOf.mp hg) J)

private lemma rel_index_at_least_two (J : cross_term_type G) :
    2 ≤ (center_subgroup_of_g G).relIndex (stabilizer G J) := by
  obtain ⟨_, _, h, h_maps_to_set, morphism_evaluation_at_points, hc⟩ := J.2
  have hmem : (⟨h, h_maps_to_set⟩ : G) ∈ stabilizer G J :=
    mem_stabilizer_iff.mpr ((commutant_equiv_centralizer_commute _ _).mpr hc)
  have h1 : (center_subgroup_of_g G).relIndex (stabilizer G J) ≠ 1 := by
    rw [Ne, Subgroup.relIndex_eq_one]
    intro hle
    exact morphism_evaluation_at_points (Subgroup.mem_subgroupOf.mp (hle hmem))
  have h0 : (center_subgroup_of_g G).relIndex (stabilizer G J) ≠ 0 := by
    have := Subgroup.relIndex_mul_index (center_subgroup_le_stabilizer_extremal J)
    intro h0
    rw [h0, zero_mul] at this
    exact Subgroup.index_ne_zero_of_finite this.symm
  omega

private lemma card_orbit_plus_two_index_eq (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) :
    Fintype.card (cross_term_type G) + 2 * (center_subgroup_of_g G).index =
      Fintype.card (orbitRel.Quotient G (cross_term_type G)) * (center_subgroup_of_g G).index + 2 := by
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (cross_term_type G)
  have hfix : ∀ g : G, Fintype.card (fixedBy (cross_term_type G) g) =
      if g ∈ center_subgroup_of_g G then Fintype.card (cross_term_type G) else 2 := by
    intro g
    split_ifs with hg
    · have : fixedBy (cross_term_type G) g = Set.univ := by
        ext J
        simp [mem_fixedBy, central_element_fixes_commutant g (Subgroup.mem_subgroupOf.mp hg) J]
      rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, this, Set.ncard_univ,
        Nat.card_eq_fintype_card]
    · exact fixed_commutant_card_two hp hG g fun h => hg (Subgroup.mem_subgroupOf.mpr h)
  rw [Finset.sum_congr rfl fun g _ => hfix g, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul] at hB
  set a := (Finset.univ.filter (· ∈ center_subgroup_of_g G)).card with ha
  set b := (Finset.univ.filter (· ∉ center_subgroup_of_g G)).card with hb
  have hab : a + b = Fintype.card G := Finset.card_filter_add_card_filter_not _
  have hca : Nat.card (center_subgroup_of_g G) = a := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hidx := Subgroup.card_mul_index (center_subgroup_of_g G)
  rw [hca, Nat.card_eq_fintype_card, ← hab] at hidx
  rw [← hab] at hB
  have h_a_pos : 0 < a := by
    rw [← hca]
    exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left h_a_pos
  zify at hB hidx ⊢
  linear_combination hB + (2 - (Fintype.card (orbitRel.Quotient G (cross_term_type G)) : ℤ)) * hidx

private lemma card_as_sum_stabilizer_indices : Fintype.card (cross_term_type G) =
    ∑ ω : orbitRel.Quotient G (cross_term_type G), (stabilizer G ω.out).index := by
  rw [Fintype.card_congr (MulAction.selfEquivSigmaOrbits G (cross_term_type G)), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [index_stabilizer, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

private lemma stabilizer_index_eq_of_quotient_rep (J : cross_term_type G) :
    (stabilizer G (Quotient.mk (orbitRel G (cross_term_type G)) J).out).index = (stabilizer G J).index := by
  rw [index_stabilizer, index_stabilizer, orbit_eq_iff.mpr]
  exact orbitRel_apply.mp (Quotient.exact (Quotient.out_eq _))

private lemma power_in_center_of_stabilizer (J : cross_term_type G) {g : GL (Fin 2) (ZMod p)} (hg : g ∈ G)
    (left_kernel_of_one_minus_eps : (⟨g, hg⟩ : G) ∈ stabilizer G J) :
    g ^ (center_subgroup_of_g G).relIndex (stabilizer G J) ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  set H := stabilizer G J
  set Z' := (center_subgroup_of_g G).subgroupOf H
  have hnorm : Z'.Normal := ⟨fun x hx y => by
    have hx' : ((x : G) : GL (Fin 2) (ZMod p)) ∈ Subgroup.center (GL (Fin 2) (ZMod p)) :=
      Subgroup.mem_subgroupOf.mp (Subgroup.mem_subgroupOf.mp hx)
    have hc : y * x = x * y := by
      apply Subtype.ext
      apply Subtype.ext
      exact Subgroup.mem_center_iff.mp hx' _
    rw [hc, mul_inv_cancel_right]
    exact hx⟩
  have := Subgroup.pow_index_mem Z' ⟨⟨g, hg⟩, left_kernel_of_one_minus_eps⟩
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf] at this
  exact (by simpa using this : g ^ Z'.index ∈ Subgroup.center (GL (Fin 2) (ZMod p)))

private lemma central_implies_exists_anti_commuting_matrix
    (center_eq_comap : ∀ g ∈ G, g ∈ Subgroup.center (GL (Fin 2) (ZMod p))) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), M.trace = 0 ∧ M.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * M = M * g.1 ∨ g.1 * M = -(M * g.1) := by
  refine ⟨!![1, 0; 0, -1], by simp [trace_fin_two], by simp [det_fin_two], fun g hg => Or.inl ?_⟩
  obtain ⟨a, ha⟩ := center_element_is_scalar_matrix (center_eq_comap g hg)
  rw [ha, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

private lemma small_index_implies_exists_anti_commuting_matrix (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (J : cross_term_type G)
    (left_kernel_of_one_minus_eps : (stabilizer G J).index ≤ 2) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), M.trace = 0 ∧ M.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * M = M * g.1 ∨ g.1 * M = -(M * g.1) := by
  obtain ⟨_, _, h, h_maps_to_set, morphism_evaluation_at_points, hc⟩ := J.2
  set h' : G := ⟨h, h_maps_to_set⟩
  obtain ⟨c, hc0, degree_bound_eq_2, hfix⟩ := fixed_commutant_classification hp hG h' morphism_evaluation_at_points
  refine ⟨traceless_part h.1, traceless_part_has_zero_trace (two_ne_zero_mod_p_tangent_vector_properties hp) _,
    noncentral_adjugate_nonsingular hp hG h_maps_to_set morphism_evaluation_at_points, fun g hg => ?_⟩
  have hnormal : (stabilizer G J).Normal := by
    have h0 : (stabilizer G J).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    rcases (show (stabilizer G J).index = 1 ∨ (stabilizer G J).index = 2 by omega) with hi | hi
    · rw [Subgroup.index_eq_one] at hi
      rw [hi]
      infer_instance
    · exact Subgroup.normal_of_index_eq_two hi
  set g' : G := ⟨g, hg⟩
  have hmem : h' ∈ stabilizer G J := mem_stabilizer_iff.mpr ((commutant_equiv_centralizer_commute h' J).mpr hc)
  have hconj : g'⁻¹ * h' * g'⁻¹⁻¹ ∈ stabilizer G J := hnormal.conj_mem h' hmem g'⁻¹
  have numerator_block_neg : h' • (g' • J) = g' • J := by
    have := mem_stabilizer_iff.mp hconj
    rw [inv_inv, mul_smul, mul_smul] at this
    calc h' • g' • J = g' • (g'⁻¹ • h' • g' • J) := by rw [smul_inv_smul]
      _ = g' • J := by rw [this]
  have hJ1 := (hfix J).mp ((commutant_equiv_centralizer_commute h' J).mpr hc)
  have hJ2 := (hfix (g' • J)).mp numerator_block_neg
  have key : (g' • J).1 = J.1 ∨ (g' • J).1 = -J.1 := by
    rcases hJ1 with e1 | e1 <;> rcases hJ2 with e2 | e2 <;> simp [e1, e2]
  set A := (gl_map_to_galois p g).1 with hA
  have hAB : A * (gl_map_to_galois p g)⁻¹.1 = 1 := (gl_map_to_galois p g).mul_inv
  have hBA : (gl_map_to_galois p g)⁻¹.1 * A = 1 := (gl_map_to_galois p g).inv_mul
  have bounded_dep_constant : A * J.1 = J.1 * A ∨ A * J.1 = -(J.1 * A) := by
    rcases key with e | e
    · exact Or.inl ((commutant_equiv_centralizer_commute g' J).mp (Subtype.ext e))
    · right
      rw [smul_balanced_partition_eval] at e
      calc A * J.1 = A * J.1 * (gl_map_to_galois p g)⁻¹.1 * A := by rw [mul_assoc _ _ A, hBA, mul_one]
        _ = -(J.1 * A) := by rw [e, Matrix.neg_mul]
  set T := traceless_part (gl_map_to_galois p h).1 with hT
  obtain ⟨d, moller_character_formula, nonneg_product_2⟩ : ∃ d : GaloisField p 2, d ≠ 0 ∧ J.1 = d • T := by
    rcases hJ1 with e | e
    · exact ⟨c, hc0, e⟩
    · exact ⟨-c, neg_ne_zero.mpr hc0, by rw [e, neg_smul]⟩
  have hinj : Function.Injective
      (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.map (algebraMap (ZMod p) (GaloisField p 2))) :=
    Matrix.map_injective (algebraMap (ZMod p) (GaloisField p 2)).injective
  have kt_bound := trace_map_compat_gf hp h
  rw [nonneg_product_2, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg] at bounded_dep_constant
  rcases bounded_dep_constant with e | e
  · left
    apply hinj
    dsimp only
    rw [Matrix.map_mul, Matrix.map_mul, kt_bound, ← gl_map_to_galois_apply]
    exact smul_right_injective _ moller_character_formula e
  · right
    apply hinj
    dsimp only
    rw [Matrix.map_neg _ fun a => map_neg _ a, Matrix.map_mul, Matrix.map_mul, kt_bound, ← gl_map_to_galois_apply]
    exact smul_right_injective _ moller_character_formula e

private lemma center_rel_index_in_twelve_twentyfour_sixty (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h0 : G)
    (zero_in_roots : (h0 : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p)))
    (h_vanishing_graded : ∀ J : cross_term_type G, 2 < (stabilizer G J).index) :
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
      ∀ g ∈ G, ∃ e ∈ Finset.Icc 1 5, g ^ e ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  have hrel : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G = (center_subgroup_of_g G).index := rfl
  have h_fixed_point_sum := card_orbit_plus_two_index_eq hp hG
  have hsum := card_as_sum_stabilizer_indices (G := G)
  have h_place_height : ∀ J : cross_term_type G, (center_subgroup_of_g G).relIndex (stabilizer G J) * (stabilizer G J).index =
      (center_subgroup_of_g G).index := fun J => Subgroup.relIndex_mul_index (center_subgroup_le_stabilizer_extremal J)
  obtain ⟨c, _, degree_bound_eq_2, _⟩ := fixed_commutant_classification hp hG h0 zero_in_roots
  set eisenstein_lambert_series : cross_term_type G := ⟨_, degree_bound_eq_2⟩
  have from_membership : 1 ≤ Fintype.card (orbitRel.Quotient G (cross_term_type G)) :=
    Fintype.card_pos_iff.mpr ⟨Quotient.mk _ eisenstein_lambert_series⟩
  have h_theta : 3 * Fintype.card (orbitRel.Quotient G (cross_term_type G)) ≤ Fintype.card (cross_term_type G) := by
    rw [hsum, mul_comm, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun ω _ => h_vanishing_graded ω.out
  have hP2 : 2 * Fintype.card (cross_term_type G) ≤
      Fintype.card (orbitRel.Quotient G (cross_term_type G)) * (center_subgroup_of_g G).index := by
    rw [hsum, Finset.mul_sum, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ω _ => ?_
    have h1 := h_place_height ω.out
    have h2 := rel_index_at_least_two ω.out
    nlinarith
  set k := Fintype.card (orbitRel.Quotient G (cross_term_type G)) with hk
  set n := (center_subgroup_of_g G).index with hn
  have k_at_least_three : k = 3 := by
    have : k ≤ 3 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul_of_nonneg_right hc (Nat.zero_le n)]
    interval_cases k <;> omega
  obtain ⟨x, y, z, hxy, hxz, hyz, huniv⟩ := Finset.card_eq_three.mp
    (by rw [Finset.card_univ]; exact k_at_least_three :
      (Finset.univ : Finset (orbitRel.Quotient G (cross_term_type G))).card = 3)
  have h_sum_le_iterate : Fintype.card (cross_term_type G) = (stabilizer G x.out).index + (stabilizer G y.out).index +
      (stabilizer G z.out).index := by
    rw [hsum, huniv, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
      Finset.sum_singleton, add_assoc]
  rw [k_at_least_three] at h_fixed_point_sum
  have hnum := diophantine_three_factors_bounded (by omega) (h_place_height x.out) (h_place_height y.out) (h_place_height z.out)
    (rel_index_at_least_two x.out) (rel_index_at_least_two y.out) (rel_index_at_least_two z.out)
    (h_vanishing_graded x.out) (h_vanishing_graded y.out) (h_vanishing_graded z.out)
  have h_e_sq_le_iterate : ∀ J : cross_term_type G, (center_subgroup_of_g G).relIndex (stabilizer G J) ≤ 5 := by
    intro J
    have hmem : Quotient.mk _ J ∈ (Finset.univ : Finset (orbitRel.Quotient G (cross_term_type G))) :=
      Finset.mem_univ _
    rw [huniv] at hmem
    have left_kernel_of_one_minus_eps := h_place_height J
    have h_applied_to_j := h_vanishing_graded J
    rw [← stabilizer_index_eq_of_quotient_rep J] at left_kernel_of_one_minus_eps h_applied_to_j
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with e | e | e <;> rw [e] at left_kernel_of_one_minus_eps h_applied_to_j
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (left_kernel_of_one_minus_eps.trans (h_place_height x.out).symm)
      omega
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (left_kernel_of_one_minus_eps.trans (h_place_height y.out).symm)
      omega
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (left_kernel_of_one_minus_eps.trans (h_place_height z.out).symm)
      omega
  refine ⟨?_, fun g hg => ?_⟩
  · rw [hrel]
    rcases hnum.1 with h | h | h <;> simp [h]
  · by_cases h_u_mem_2 : g ∈ Subgroup.center (GL (Fin 2) (ZMod p))
    · exact ⟨1, by simp, by simpa using h_u_mem_2⟩
    · obtain ⟨c, _, degree_bound_eq_2, hfix⟩ := fixed_commutant_classification hp hG ⟨g, hg⟩ h_u_mem_2
      set J : cross_term_type G := ⟨_, degree_bound_eq_2⟩
      have left_kernel_of_one_minus_eps : (⟨g, hg⟩ : G) ∈ stabilizer G J := mem_stabilizer_iff.mpr ((hfix J).mpr (Or.inl rfl))
      refine ⟨(center_subgroup_of_g G).relIndex (stabilizer G J),
        Finset.mem_Icc.mpr ⟨by have := rel_index_at_least_two J; omega, h_e_sq_le_iterate J⟩, ?_⟩
      exact power_in_center_of_stabilizer J hg left_kernel_of_one_minus_eps

end Count

theorem galois_image_classification_holds : galois_image_classification := by
  intro p _ G p_ge_five h_left_inverse
  have hp2 : p ≠ 2 := by omega
  by_cases center_eq_comap : ∀ g ∈ G, g ∈ Subgroup.center (GL (Fin 2) (ZMod p))
  · exact Or.inl (central_implies_exists_anti_commuting_matrix center_eq_comap)
  push Not at center_eq_comap
  obtain ⟨h0, comap_mem, zero_in_roots⟩ := center_eq_comap
  by_cases h_j_bound_2 : ∃ J : cross_term_type G, (stabilizer G J).index ≤ 2
  · obtain ⟨J, left_kernel_of_one_minus_eps⟩ := h_j_bound_2
    exact Or.inl (small_index_implies_exists_anti_commuting_matrix hp2 h_left_inverse J left_kernel_of_one_minus_eps)
  · push Not at h_j_bound_2
    exact Or.inr (center_rel_index_in_twelve_twentyfour_sixty hp2 h_left_inverse ⟨h0, comap_mem⟩ zero_in_roots h_j_bound_2)

end valuation_height_bounds_4
