import Mathlib
import Proofs.bivariate_poly_degree
import Proofs.bivariate_swap_degree

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

open Polynomial

namespace C.box_substitution_identities

variable {L : Type} [Field L]

theorem C_in_box (h : L[X]) : (C h : L[X][X]) ∈ box h.natDegree 0 := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (C h)).natDegree ≤ h.natDegree
    rw [Bivariate.swap_C]
    exact natDegree_map_le
  · show (C h : L[X][X]).natDegree ≤ 0
    rw [natDegree_C]

theorem map_C_in_box (q : L[X]) : (q.map C : L[X][X]) ∈ box 0 q.natDegree := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (q.map C)).natDegree ≤ 0
    rw [Bivariate.swap_map_C, natDegree_C]
  · show (q.map C).natDegree ≤ q.natDegree
    exact natDegree_map_le

theorem one_in_box_zero_zero : (1 : L[X][X]) ∈ box 0 0 := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (1 : L[X][X])).natDegree ≤ 0
    rw [map_one, natDegree_one]
  · show (1 : L[X][X]).natDegree ≤ 0
    rw [natDegree_one]

theorem pow_in_box {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) (n : ℕ) :
    G ^ n ∈ box (n * p) (n * q) := by
  induction n with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact one_in_box_zero_zero
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul, add_mul, one_mul]
    exact height_comparison_framework.C.box_mul_mem ih hG

noncomputable def of_level_set_bound (m : ℕ) (e_base_sequence sl2_triple_module_conversion q : L[X]) : L[X] :=
  ∑ i ∈ Finset.range (m + 1), C (q.coeff i) * e_base_sequence ^ i * sl2_triple_module_conversion ^ (m - i)

theorem weighted_binomial_sum_degree_bound {m E : ℕ} {e_base_sequence sl2_triple_module_conversion : L[X]} (h0 : e_base_sequence.natDegree ≤ E)
    (h1 : sl2_triple_module_conversion.natDegree ≤ E) (q : L[X]) : (of_level_set_bound m e_base_sequence sl2_triple_module_conversion q).natDegree ≤ m * E := by
  unfold of_level_set_bound
  refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (C (q.coeff i) * e_base_sequence ^ i * sl2_triple_module_conversion ^ (m - i)).natDegree
      ≤ (C (q.coeff i) * e_base_sequence ^ i).natDegree + (sl2_triple_module_conversion ^ (m - i)).natDegree := natDegree_mul_le
    _ ≤ (0 + i * E) + (m - i) * E :=
        add_le_add (natDegree_mul_le.trans
          (add_le_add (natDegree_C _).le (natDegree_pow_le_of_le i h0)))
          (natDegree_pow_le_of_le _ h1)
    _ = m * E := by rw [zero_add, ← add_mul, Nat.add_sub_cancel' hi']

theorem homogenize_eval_scales {m : ℕ} {e_base_sequence sl2_triple_module_conversion q : L[X]} (hq : q.natDegree ≤ m) (x : L)
    (hx : sl2_triple_module_conversion.eval x ≠ 0) :
    (of_level_set_bound m e_base_sequence sl2_triple_module_conversion q).eval x = sl2_triple_module_conversion.eval x ^ m * q.eval (e_base_sequence.eval x / sl2_triple_module_conversion.eval x) := by
  unfold of_level_set_bound
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.mul_sum, eval_finsetSum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have house_pow_le_pow_house : sl2_triple_module_conversion.eval x ^ m = sl2_triple_module_conversion.eval x ^ i * sl2_triple_module_conversion.eval x ^ (m - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi']
  simp only [eval_mul, eval_C, eval_pow]
  rw [house_pow_le_pow_house, div_pow]
  field_simp

noncomputable def subst (m : ℕ) (e_base_sequence sl2_triple_module_conversion h_c_prime_3 w_subst : L[X]) (G : L[X][X]) : L[X][X] :=
  ∑ j ∈ Finset.range (m + 1),
    C (of_level_set_bound m e_base_sequence sl2_triple_module_conversion (G.coeff j)) * (h_c_prime_3.map C) ^ j * (w_subst.map C) ^ (m - j)

theorem subst_in_box {m E : ℕ} {e_base_sequence sl2_triple_module_conversion h_c_prime_3 w_subst : L[X]} (h0 : e_base_sequence.natDegree ≤ E)
    (h1 : sl2_triple_module_conversion.natDegree ≤ E) (k_nonneg : h_c_prime_3.natDegree ≤ E) (h_coeff_eq_10 : w_subst.natDegree ≤ E)
    (G : L[X][X]) : subst m e_base_sequence sl2_triple_module_conversion h_c_prime_3 w_subst G ∈ box (m * E) (m * E) := by
  rw [← height_comparison_framework.C.box_submodule_mem_iff]
  refine Submodule.sum_mem _ (fun j hj => ?_)
  rw [height_comparison_framework.C.box_submodule_mem_iff]
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have a1 : (C (of_level_set_bound m e_base_sequence sl2_triple_module_conversion (G.coeff j)) : L[X][X]) ∈ box (m * E) 0 :=
    height_comparison_framework.C.box_superset (weighted_binomial_sum_degree_bound h0 h1 _) le_rfl (C_in_box _)
  have a2 : (h_c_prime_3.map C) ^ j ∈ box 0 (j * E) :=
    height_comparison_framework.C.box_superset (by simp) (Nat.mul_le_mul_left _ k_nonneg) (pow_in_box (map_C_in_box h_c_prime_3) j)
  have a3 : (w_subst.map C) ^ (m - j) ∈ box 0 ((m - j) * E) :=
    height_comparison_framework.C.box_superset (by simp) (Nat.mul_le_mul_left _ h_coeff_eq_10)
      (pow_in_box (map_C_in_box w_subst) (m - j))
  have := height_comparison_framework.C.box_mul_mem (height_comparison_framework.C.box_mul_mem a1 a2) a3
  refine height_comparison_framework.C.box_superset (by simp) ?_ this
  have : 0 + j * E + (m - j) * E = (j + (m - j)) * E := by ring
  rw [this, Nat.add_sub_cancel' hj']

theorem subst_eval_eval {m : ℕ} {e_base_sequence sl2_triple_module_conversion h_c_prime_3 w_subst : L[X]} {G : L[X][X]} (hG : G ∈ box m m)
    (x y : L) (hx : sl2_triple_module_conversion.eval x ≠ 0) (hy : w_subst.eval y ≠ 0) :
    evalEval x y (subst m e_base_sequence sl2_triple_module_conversion h_c_prime_3 w_subst G) = sl2_triple_module_conversion.eval x ^ m * w_subst.eval y ^ m *
      evalEval (e_base_sequence.eval x / sl2_triple_module_conversion.eval x) (h_c_prime_3.eval y / w_subst.eval y) G := by
  have h_nat_degree_lt : G.natDegree < m + 1 := Nat.lt_succ_of_le hG.2
  have co_intertwining : ∀ j, (G.coeff j).natDegree ≤ m := fun j => (height_comparison_framework.C.total_degree_le_iff_coeff_degree_le.mp hG.1) j
  unfold subst
  rw [evalEval_finsetSum]
  conv_rhs => rw [evalEval, eval_eq_sum_range' h_nat_degree_lt, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [evalEval_mul, evalEval_mul, evalEval_C, evalEval_pow, evalEval_pow, evalEval_map_C,
    evalEval_map_C, homogenize_eval_scales (co_intertwining j) x hx, eval_mul, eval_pow, eval_C]
  have house_pow_le_pow_house : w_subst.eval y ^ m = w_subst.eval y ^ j * w_subst.eval y ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj']
  rw [house_pow_le_pow_house, div_pow]
  field_simp


theorem one_eq_zero_box_substitution_identities : bivariate_swap_nat_degree (1 : L[X][X]) = 0 := by
  unfold bivariate_swap_nat_degree
  rw [map_one, natDegree_one]

theorem and_unit_eq_zero (u : (L[X][X])ˣ) : bivariate_swap_nat_degree (u : L[X][X]) = 0 ∧ bivariate_nat_degree (u : L[X][X]) = 0 := by
  have h := congrArg (fun G : L[X][X] => (bivariate_swap_nat_degree G, bivariate_nat_degree G)) u.mul_inv
  simp only [Prod.mk.injEq] at h
  rw [height_comparison_framework.C.nat_deg_x_mul_eq u.ne_zero u⁻¹.ne_zero, height_comparison_framework.C.nat_deg_y_mul_eq u.ne_zero u⁻¹.ne_zero, one_eq_zero_box_substitution_identities] at h
  have h2 : bivariate_nat_degree (1 : L[X][X]) = 0 := natDegree_one
  rw [h2] at h
  omega

theorem unit_eval_eval_nonzero (u : (L[X][X])ˣ) (x y : L) : evalEval x y (u : L[X][X]) ≠ 0 := by
  intro h
  have := congrArg (evalEval x y) u.mul_inv
  rw [evalEval_mul, h, zero_mul, evalEval_one] at this
  exact zero_ne_one this

theorem irreducible_degree_sum_bound {f : L[X][X]} (hf : Irreducible f) : 1 ≤ bivariate_swap_nat_degree f + bivariate_nat_degree f := by
  by_contra h
  have hX : bivariate_swap_nat_degree f = 0 := by omega
  have hY : bivariate_nat_degree f = 0 := by omega
  have h1 : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hY
  have h2 : (f.coeff 0).natDegree = 0 :=
    Nat.le_zero.mp (height_comparison_framework.C.total_degree_le_iff_coeff_degree_le.mp (le_of_eq hX) 0)
  have h3 : f.coeff 0 = C ((f.coeff 0).coeff 0) := eq_C_of_natDegree_eq_zero h2
  have hc : (f.coeff 0).coeff 0 ≠ 0 := by
    intro hc
    apply hf.ne_zero
    rw [h1, h3, hc, C_0, C_0]
  apply hf.not_isUnit
  rw [h1, h3]
  exact isUnit_C.mpr (isUnit_C.mpr (Ne.isUnit hc))

theorem irreducible_product_nonzero_degree_bound (s : Multiset L[X][X]) (hs : ∀ f ∈ s, Irreducible f) :
    s.prod ≠ 0 ∧ Multiset.card s ≤ bivariate_swap_nat_degree s.prod + bivariate_nat_degree s.prod := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, by simp⟩
  | cons a s ih =>
    have ha : Irreducible a := hs a (Multiset.mem_cons_self a s)
    obtain ⟨h0, hle⟩ := ih (fun f hf => hs f (Multiset.mem_cons_of_mem hf))
    refine ⟨?_, ?_⟩
    · rw [Multiset.prod_cons]
      exact mul_ne_zero ha.ne_zero h0
    · rw [Multiset.prod_cons, Multiset.card_cons, height_comparison_framework.C.nat_deg_x_mul_eq ha.ne_zero h0,
        height_comparison_framework.C.nat_deg_y_mul_eq ha.ne_zero h0]
      have := irreducible_degree_sum_bound ha
      omega

theorem divisibility_degree_monotone {f G : L[X][X]} (hG : G ≠ 0) (h : f ∣ G) :
    bivariate_swap_nat_degree f ≤ bivariate_swap_nat_degree G ∧ bivariate_nat_degree f ≤ bivariate_nat_degree G := by
  obtain ⟨r, rfl⟩ := h
  have hf : f ≠ 0 := left_ne_zero_of_mul hG
  have hr : r ≠ 0 := right_ne_zero_of_mul hG
  rw [height_comparison_framework.C.nat_deg_x_mul_eq hf hr, height_comparison_framework.C.nat_deg_y_mul_eq hf hr]
  omega

theorem many_roots_implies_positive {m : ℕ} {f : L[X][X]} (hf : f ≠ 0) (hb : bivariate_swap_nat_degree f ≤ m)
    (P : Finset (L × L)) (hP : ∀ z ∈ P, z ∈ bivariate_zero_set f)
    (hinj : Set.InjOn Prod.fst (↑P : Set (L × L))) (hc : m < P.card) : 1 ≤ bivariate_nat_degree f := by
  classical
  by_contra h
  have hY : bivariate_nat_degree f = 0 := by omega
  have h1 : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hY
  have total_coeff_degree : (f.coeff 0).natDegree ≤ m := height_comparison_framework.C.total_degree_le_iff_coeff_degree_le.mp hb 0
  have hz : f.coeff 0 = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (P.image Prod.fst)
    · intro x hx
      obtain ⟨z, element_in_b, rfl⟩ := Finset.mem_image.mp hx
      have := hP z element_in_b
      change evalEval z.1 z.2 f = 0 at this
      rw [h1, evalEval_C] at this
      exact this
    · rw [Finset.card_image_of_injOn hinj]
      omega
  apply hf
  rw [h1, hz, C_0]

theorem swap_nonzero {f : L[X][X]} (hf : f ≠ 0) : Bivariate.swap f ≠ 0 := by
  intro h
  apply hf
  rw [← Bivariate.swap_swap_apply f, h, map_zero]

theorem root_count_lower_bound {m : ℕ} {f : L[X][X]} (hf : f ≠ 0) (hb : bivariate_nat_degree f ≤ m)
    (P : Finset (L × L)) (hP : ∀ z ∈ P, z ∈ bivariate_zero_set f)
    (hinj : Set.InjOn Prod.snd (↑P : Set (L × L))) (hc : m < P.card) : 1 ≤ bivariate_swap_nat_degree f := by
  classical
  have key := many_roots_implies_positive (m := m) (swap_nonzero hf)
    (by rw [height_comparison_framework.C.total_degree_swap_eq_other_degree]; exact hb) (P.image Prod.swap) ?_ ?_ ?_
  · rwa [height_comparison_framework.C.other_degree_swap_eq_total_degree] at key
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rw [height_comparison_framework.C.bivariate_swap_zero_set, Prod.swap_swap]
    exact hP w hw
  · intro a ha b hb' hab
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb')
    have : z = w := hinj (Finset.mem_coe.mpr hz) (Finset.mem_coe.mpr hw) hab
    rw [this]
  · rw [Finset.card_image_of_injective _ Prod.swap_injective]
    exact hc

theorem eval_annihilator_finite_bound (G : L[X][X]) (hG : G ≠ 0) :
    ∃ S : Finset L, S.card ≤ bivariate_swap_nat_degree G ∧ ∀ x : L, G.map (evalRingHom x) = 0 → x ∈ S := by
  classical
  have hlc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hG
  refine ⟨G.leadingCoeff.roots.toFinset, ?_, fun x hx => ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (height_comparison_framework.C.total_degree_le_iff_coeff_degree_le.mp le_rfl G.natDegree))
  · rw [Multiset.mem_toFinset, mem_roots hlc, IsRoot.def]
    have := congrArg (fun P : L[X] => P.coeff G.natDegree) hx
    simpa [coeff_map] using this

theorem eval_swap_coeff_commute (G : L[X][X]) (y : L) (i : ℕ) :
    (G.eval (C y)).coeff i = ((Bivariate.swap G).coeff i).eval y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, eval_monomial, ← C_pow, coeff_mul_C]
    simp

end C.box_substitution_identities

theorem existence_of_good_step {L : Type} [Field L] {m E : ℕ} {G : L[X][X]} (hG : G ∈ box m m)
    (e_base_sequence sl2_triple_module_conversion h_c_prime_3 w_subst : L[X]) (h0 : e_base_sequence.natDegree ≤ E) (h1 : sl2_triple_module_conversion.natDegree ≤ E)
    (k_nonneg : h_c_prime_3.natDegree ≤ E) (h_coeff_eq_10 : w_subst.natDegree ≤ E) :
    ∃ tower_fixed_subgroup ∈ box (m * E) (m * E), ∀ x y : L, sl2_triple_module_conversion.eval x ≠ 0 → w_subst.eval y ≠ 0 →
      evalEval x y tower_fixed_subgroup = sl2_triple_module_conversion.eval x ^ m * w_subst.eval y ^ m *
        evalEval (e_base_sequence.eval x / sl2_triple_module_conversion.eval x) (h_c_prime_3.eval y / w_subst.eval y) G :=
  ⟨C.box_substitution_identities.subst m e_base_sequence sl2_triple_module_conversion h_c_prime_3 w_subst G, C.box_substitution_identities.subst_in_box h0 h1 k_nonneg h_coeff_eq_10 G,
    fun x y hx hy => C.box_substitution_identities.subst_eval_eval hG x y hx hy⟩

theorem monomial_decomposition {L : Type} [Field L] {m : ℕ} {relation_data_fast_growing_bounds_algebraic : L[X][X]} (height_product_bound : relation_data_fast_growing_bounds_algebraic ≠ 0) (height_product_bound_height_invariance_and_dependence : relation_data_fast_growing_bounds_algebraic ∈ box m m) :
    (∃ F : Finset L[X][X], F.card ≤ 2 * m ∧
      (∀ f ∈ F, Irreducible f ∧ f ∣ relation_data_fast_growing_bounds_algebraic ∧ f ∈ box m m) ∧
      (∀ f ∈ F, ∀ g ∈ F, Associated f g → f = g) ∧
      (∀ g : L[X][X], Irreducible g → g ∣ relation_data_fast_growing_bounds_algebraic → ∃ f ∈ F, Associated g f) ∧
      bivariate_zero_set relation_data_fast_growing_bounds_algebraic ⊆ ⋃ f ∈ F, bivariate_zero_set f ∧
      (∀ f ∈ F, ∀ P : Finset (L × L), (↑P : Set (L × L)) ⊆ bivariate_zero_set f →
        Set.InjOn Prod.fst (↑P : Set (L × L)) → Set.InjOn Prod.snd (↑P : Set (L × L)) →
        m < P.card → transcendental_extension_class_derivation_conductor_valuation m f)) ∧
    (∃ S : Finset L, S.card ≤ m ∧ ∀ x : L, relation_data_fast_growing_bounds_algebraic.map (evalRingHom x) = 0 → x ∈ S) ∧
    (∃ S : Finset L, S.card ≤ m ∧ ∀ y : L, relation_data_fast_growing_bounds_algebraic.eval (C y) = 0 → y ∈ S) := by
  classical
  set s := UniqueFactorizationMonoid.factors relation_data_fast_growing_bounds_algebraic with hs
  have hirr : ∀ f ∈ s, Irreducible f := UniqueFactorizationMonoid.irreducible_of_factor
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod height_product_bound
  obtain ⟨hp0, h_root_card_bound⟩ := C.box_substitution_identities.irreducible_product_nonzero_degree_bound s hirr
  have h_det_unit := (C.box_substitution_identities.and_unit_eq_zero u)
  have h_deg_eq_2 : bivariate_swap_nat_degree s.prod + bivariate_nat_degree s.prod = bivariate_swap_nat_degree relation_data_fast_growing_bounds_algebraic + bivariate_nat_degree relation_data_fast_growing_bounds_algebraic := by
    rw [← hu, height_comparison_framework.C.nat_deg_x_mul_eq hp0 u.ne_zero, height_comparison_framework.C.nat_deg_y_mul_eq hp0 u.ne_zero, h_det_unit.1, h_det_unit.2]
    omega
  let F : Finset L[X][X] := s.toFinset.image (fun q => Quot.out (Associates.mk q))
  have h_phi_in_intermediate_field : ∀ f ∈ F, ∃ q ∈ s, f = Quot.out (Associates.mk q) := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨q, Multiset.mem_toFinset.mp hq, rfl⟩
  have quot_out_mem : ∀ q ∈ s, Quot.out (Associates.mk q) ∈ F := by
    intro q hq
    exact Finset.mem_image.mpr ⟨q, Multiset.mem_toFinset.mpr hq, rfl⟩
  have log_height_div : ∀ f ∈ F, Irreducible f ∧ f ∣ relation_data_fast_growing_bounds_algebraic ∧ f ∈ box m m := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := h_phi_in_intermediate_field f hf
    have associated_of_dvd_2 := Associates.mk_quot_out q
    have hI : Irreducible (Quot.out (Associates.mk q)) := associated_of_dvd_2.irreducible_iff.mpr (hirr q hq)
    have hD : Quot.out (Associates.mk q) ∣ relation_data_fast_growing_bounds_algebraic :=
      (associated_of_dvd_2.dvd_iff_dvd_left).mpr (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
    have total_coeff_degree := C.box_substitution_identities.divisibility_degree_monotone height_product_bound hD
    exact ⟨hI, hD, total_coeff_degree.1.trans height_product_bound_height_invariance_and_dependence.1, total_coeff_degree.2.trans height_product_bound_height_invariance_and_dependence.2⟩
  refine ⟨⟨F, ?_, log_height_div, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · calc F.card ≤ s.toFinset.card := Finset.card_image_le
      _ ≤ Multiset.card s := Multiset.toFinset_card_le _
      _ ≤ 2 * m := by
        have := height_product_bound_height_invariance_and_dependence.1
        have := height_product_bound_height_invariance_and_dependence.2
        omega
  · intro f hf g hg hfg
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.mp hg
    have h : Associates.mk q = Associates.mk q' := Associates.mk_eq_mk_iff_associated.mpr
      (((Associates.mk_quot_out q).symm.trans hfg).trans (Associates.mk_quot_out q'))
    simp only [h]
  · intro g hg hdvd
    obtain ⟨q, hq, hgq⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd height_product_bound hg hdvd
    exact ⟨Quot.out (Associates.mk q), quot_out_mem q hq, hgq.trans (Associates.mk_quot_out q).symm⟩
  · intro z hz
    change evalEval z.1 z.2 relation_data_fast_growing_bounds_algebraic = 0 at hz
    rw [← hu, evalEval_mul, mul_eq_zero] at hz
    rcases hz with hz | hz
    · rw [evalEval_multiset_prod, Multiset.prod_eq_zero_iff] at hz
      obtain ⟨q, hq, zero_character_bounded_denominator⟩ := Multiset.mem_map.mp hz
      refine Set.mem_iUnion₂.mpr ⟨Quot.out (Associates.mk q), quot_out_mem q hq, ?_⟩
      obtain ⟨v, fatou_component⟩ := (Associates.mk_quot_out q).symm
      change evalEval z.1 z.2 (Quot.out (Associates.mk q)) = 0
      rw [← fatou_component, evalEval_mul, zero_character_bounded_denominator, zero_mul]
    · exact absurd hz (C.box_substitution_identities.unit_eval_eval_nonzero u z.1 z.2)
  · intro f hf P hP h1 h2 hc
    obtain ⟨hI, -, hb⟩ := log_height_div f hf
    have hP' : ∀ z ∈ P, z ∈ bivariate_zero_set f := fun z hz => hP (Finset.mem_coe.mpr hz)
    exact ⟨hI, C.box_substitution_identities.root_count_lower_bound hI.ne_zero hb.2 P hP' h2 hc, hb.1,
      C.box_substitution_identities.many_roots_implies_positive hI.ne_zero hb.1 P hP' h1 hc, hb.2⟩
  · obtain ⟨S, hS, filtered_set_2⟩ := C.box_substitution_identities.eval_annihilator_finite_bound relation_data_fast_growing_bounds_algebraic height_product_bound
    exact ⟨S, hS.trans height_product_bound_height_invariance_and_dependence.1, filtered_set_2⟩
  · obtain ⟨S, hS, filtered_set_2⟩ := C.box_substitution_identities.eval_annihilator_finite_bound (Bivariate.swap relation_data_fast_growing_bounds_algebraic) (C.box_substitution_identities.swap_nonzero height_product_bound)
    refine ⟨S, hS.trans (by rw [height_comparison_framework.C.total_degree_swap_eq_other_degree]; exact height_product_bound_height_invariance_and_dependence.2), fun y hy => filtered_set_2 y ?_⟩
    ext i
    rw [coeff_map, coe_evalRingHom, ← C.box_substitution_identities.eval_swap_coeff_commute, hy]

end height_comparison_framework
