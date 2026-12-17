import Proofs.witt_vector_frobenius_7

open Filter
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace witt_vector_ghost_map_congruence
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem zmod_divisibility_from_congruence {N : ℕ} {x : ZMod (p ^ (m + 1))} (h : (N : ZMod (p ^ (m + 1))) = x) :
    (p : witt_vector_over_Zp p) ^ (m + 1) ∣ (x.val : witt_vector_over_Zp p) - N := by
  have e : x.val ≡ N [MOD p ^ (m + 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, h]
  have d := map_dvd (Int.castRingHom (witt_vector_over_Zp p)) e.symm.dvd
  simpa using d

theorem p_divides_zero_coeff_witt_vector (z : witt_vector_over_Zp p) (h : z.coeff 0 = 0) : (p : witt_vector_over_Zp p) ∣ z := by
  by_cases hz : z = 0
  · exact hz ▸ dvd_zero _
  obtain ⟨n, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
  cases n with
  | zero => exact absurd (by simpa using h) hb
  | succ n => exact ⟨(p : witt_vector_over_Zp p) ^ n * b, by ring⟩

theorem exp_tower_bound (x : witt_vector_over_Zp p) (n : ℕ) : ∃ L : List (ℕ × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
    (p : witt_vector_over_Zp p) ^ n ∣ x - (L.map fun d =>
        (p : witt_vector_over_Zp p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨L, z, hz⟩ := ih
    obtain ⟨y, hy⟩ := p_divides_zero_coeff_witt_vector (z - WittVector.teichmuller p (z.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
          WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    refine ⟨L ++ [(n, z.coeff 0)], y, ?_⟩
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    linear_combination hz + (p : witt_vector_over_Zp p) ^ n * hy

theorem congruence_reflexive (v : witt_vector_finsupp p) : v.sub_module_monotone_structure (m + 1) v := fun l => by simp

theorem congruence_symmetric {v v' : witt_vector_finsupp p} (h : v.sub_module_monotone_structure (m + 1) v') : v'.sub_module_monotone_structure (m + 1) v := fun l => by
  rw [← neg_sub]
  exact dvd_neg.2 (h l)

theorem congruence_transitive {v v' v'' : witt_vector_finsupp p} (h : v.sub_module_monotone_structure (m + 1) v') (h' : v'.sub_module_monotone_structure (m + 1) v'') :
    v.sub_module_monotone_structure (m + 1) v'' := fun l => by
  rw [← sub_add_sub_cancel _ (v' l)]
  exact dvd_add (h l) (h' l)

theorem congruence_additive {v v' w w' : witt_vector_finsupp p} (h : v.sub_module_monotone_structure (m + 1) v') (h' : w.sub_module_monotone_structure (m + 1) w') :
    (v + w).sub_module_monotone_structure (m + 1) (v' + w') := fun l => by
  rw [Finsupp.add_apply, Finsupp.add_apply, add_sub_add_comm]
  exact dvd_add (h l) (h' l)

theorem scalar_mul_preserves_congruence_witt_vector_advanced_properties (c : witt_vector_over_Zp p) {v v' : witt_vector_finsupp p} (h : v.sub_module_monotone_structure (m + 1) v') :
    (c • v).sub_module_monotone_structure (m + 1) (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (h l) c

theorem ghost_component_eq_val (a : finsupp_zmod_p_pow p m) (l : ℕ) : witt_vector_of_poly a l = ((a l).val : witt_vector_over_Zp p) := rfl

theorem ghost_map_nil_zero : witt_vector_word_sum ([] : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = 0 := rfl

theorem ghost_map_cons (x : finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    witt_vector_word_sum (x :: u) = WittVector.teichmuller p x.2 • witt_vector_of_poly x.1 + witt_vector_word_sum u := by
  simp [witt_vector_word_sum]

theorem witt_polynomial_additive_on_lists (u u' : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : witt_vector_word_sum (u ++ u') =
    witt_vector_word_sum u + witt_vector_word_sum u' := by
  simp [witt_vector_word_sum]

def witt_digit_list (l : ℕ) (L : List (ℕ × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
  L.map fun d => ((p : ZMod (p ^ (m + 1))) ^ d.1 • single_finsupp_probabilistic_independence_bounds l, d.2)

theorem partial_sum_teichmuller_expansion (l : ℕ) (L : List (ℕ × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : witt_vector_word_sum (witt_digit_list (m := m) l L) =
    Finsupp.single l (L.map fun d =>
      WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : witt_vector_over_Zp p)).sum := by
  induction L with
  | nil => simp [witt_digit_list, ghost_map_nil_zero]
  | cons d L ih =>
    rw [witt_digit_list, List.map_cons, ghost_map_cons, ← witt_digit_list, ih, List.map_cons, List.sum_cons,
        Finsupp.single_add]
    congr 1
    simp only [witt_vector_of_poly, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem zeroth_coefficient_vanishes_for_nonzero_index {l : ℕ} (hl : l ≠ 0) (L : List (ℕ × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : ∀ y ∈ witt_digit_list (m := m) l L,
    y.1 0 = 0 := by
  intro y hy
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
  simp [hl]

theorem teichmuller_sum_congruence_mod_p_pow (L : List (ℕ × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : (p : witt_vector_over_Zp p) ^ (m + 1) ∣
    (L.map fun d => WittVector.teichmuller p d.2 *
        (((p : ZMod (p ^ (m + 1))) ^ d.1).val : witt_vector_over_Zp p)).sum -
      (L.map fun d => (p : witt_vector_over_Zp p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := zmod_divisibility_from_congruence (m := m) (N := p ^ d.1) (x := (p : ZMod (p ^ (m + 1))) ^ d.1)
        (by push_cast; rfl)
    push_cast at h
    have e : ∀ a b c e : witt_vector_over_Zp p, a + b - (c + e) = (a - c) + (b - e) := fun _ _ _ _ => by ring
    rw [e]
    refine dvd_add ?_ ih
    have e' : WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : witt_vector_over_Zp p) -
        (p : witt_vector_over_Zp p) ^ d.1 * WittVector.teichmuller p d.2 =
        WittVector.teichmuller p d.2 * ((((p : ZMod (p ^ (m + 1))) ^ d.1).val : witt_vector_over_Zp p) - (p :
            witt_vector_over_Zp p) ^ d.1) := by
      ring
    rw [e']
    exact dvd_mul_of_dvd_right h _

theorem ghost_map_surjective_at_level (l : ℕ) (x : witt_vector_over_Zp p) : ∃ L : List (ℕ × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
    (witt_vector_word_sum (witt_digit_list (m := m) l L)).sub_module_monotone_structure (m + 1) (Finsupp.single l x) := by
  obtain ⟨L, hL⟩ := exp_tower_bound x (m + 1)
  refine ⟨L, fun l' => ?_⟩
  rw [partial_sum_teichmuller_expansion]
  by_cases e : l' = l
  · subst e
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    have h := dvd_sub (teichmuller_sum_congruence_mod_p_pow (m := m) L) hL
    rwa [sub_sub_sub_cancel_right] at h
  · simp [Ne.symm e]

theorem preimage_of_generated_element (w : witt_vector_finsupp p) (hw : w 0 = 0) : ∃ u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
    (∀ y ∈ u, y.1 0 = 0) ∧
    (witt_vector_word_sum u).sub_module_monotone_structure (m + 1) w := by
  revert hw
  refine Finsupp.induction w (fun _ => ⟨[], by simp, by rw [ghost_map_nil_zero]; exact congruence_reflexive _⟩) ?_
  intro l x f hl hx ih hw
  have rational_in_zmultiples_implies_zero : f 0 = 0 ∨ l = 0 := by
    by_cases h : l = 0
    · exact .inr h
    · left
      simpa [Finsupp.single_apply, Ne.symm h] using hw
  have h_last_bound : l ≠ 0 := by
    rintro rfl
    apply hx
    simpa [Finsupp.notMem_support_iff.1 hl] using hw
  obtain ⟨u, hu, hc⟩ := ih (rational_in_zmultiples_implies_zero.resolve_right h_last_bound)
  obtain ⟨L, hL⟩ := ghost_map_surjective_at_level (m := m) l x
  refine ⟨witt_digit_list l L ++ u, fun y hy => ?_, ?_⟩
  · rcases List.mem_append.1 hy with h | h
    · exact zeroth_coefficient_vanishes_for_nonzero_index h_last_bound L y h
    · exact hu y h
  · rw [witt_polynomial_additive_on_lists]
    exact congruence_additive hL hc

theorem map_additive_on_witt_vectors (g : transfer_structure_congruence p m) (v v' : witt_vector_finsupp p) : apply_g_to_sum g (v + v') =
    apply_g_to_sum g v + apply_g_to_sum g v' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem map_commutes_with_scalar_mul (g : transfer_structure_congruence p m) (c : witt_vector_over_Zp p) (v : witt_vector_finsupp p) : apply_g_to_sum g (c • v) =
    c • apply_g_to_sum g v := by
  rw [apply_g_to_sum, Finsupp.sum_smul_index' fun k => zero_smul (witt_vector_over_Zp p) (witt_vector_of_poly (g.1 (single_finsupp_probabilistic_independence_bounds k))), apply_g_to_sum,
      Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]

theorem map_preserves_subtraction (g : transfer_structure_congruence p m) (v v' : witt_vector_finsupp p) : apply_g_to_sum g (v - v') =
    apply_g_to_sum g v - apply_g_to_sum g v' :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _

theorem frobenius_map_component_formula (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p) (l : ℕ) :
    apply_g_to_sum g v l = v.sum fun k x => x * witt_vector_of_poly (g.1 (single_finsupp_probabilistic_independence_bounds k)) l := by
  rw [apply_g_to_sum, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]

theorem frobenius_map_respects_congruence (g : transfer_structure_congruence p m) {v v' : witt_vector_finsupp p} (h : v.sub_module_monotone_structure (m + 1) v') :
    (apply_g_to_sum g v).sub_module_monotone_structure (m + 1) (apply_g_to_sum g v') := fun l => by
  rw [← Finsupp.sub_apply, ← map_preserves_subtraction, frobenius_map_component_formula, Finsupp.sum]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (by rw [Finsupp.sub_apply]; exact h k) _

theorem map_of_embedding_congruence (g : transfer_structure_congruence p m) (a : finsupp_zmod_p_pow p m) :
    (apply_g_to_sum g (witt_vector_of_poly a)).sub_module_monotone_structure (m + 1) (witt_vector_of_poly (g.1 a)) :=
  fun l => by
    have hs : (witt_vector_of_poly a).support ⊆ a.support := Finsupp.support_mapRange
    rw [frobenius_map_component_formula, Finsupp.sum_of_support_subset _ hs _ fun k _ =>
        zero_mul (witt_vector_of_poly (g.1 (single_finsupp_probabilistic_independence_bounds k)) l), ghost_component_eq_val]
    simp only [ghost_component_eq_val]
    have key : ((∑ k ∈ a.support, (a k).val * (g.1 (single_finsupp_probabilistic_independence_bounds k) l).val : ℕ) : ZMod (p ^ (m + 1))) =
        g.1 a l := by
      conv_rhs => rw [← Finsupp.sum_single a]
      rw [map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
      push_cast [ZMod.natCast_zmod_val]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have h := zmod_divisibility_from_congruence key
    push_cast at h
    rw [← dvd_neg, neg_sub]
    exact h

theorem ghost_map_commutes_with_trunc_witt_vector_ghost_map_congruence (g : transfer_structure_congruence p m) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    (apply_g_to_sum g (witt_vector_word_sum u)).sub_module_monotone_structure (m + 1) (witt_vector_word_sum (u.map fun x => (g.1 x.1, x.2))) := by
  induction u with
  | nil =>
    rw [ghost_map_nil_zero, List.map_nil, ghost_map_nil_zero, apply_g_to_sum, Finsupp.sum_zero_index]
    exact congruence_reflexive _
  | cons x u ih =>
    rw [ghost_map_cons, map_additive_on_witt_vectors, map_commutes_with_scalar_mul, List.map_cons, ghost_map_cons]
    exact congruence_additive (scalar_mul_preserves_congruence_witt_vector_advanced_properties _ (map_of_embedding_congruence g x.1)) ih

omit [Fact p.Prime] in
theorem fixed_point_implies_zeroth_coefficient_vanishes {g : transfer_structure_congruence p m} (hH : map_scalar_mult g (hyp 1 0) = hyp 1 0) {v : finsupp_zmod_p_pow p m}
    (boolean_component_weight : v 0 = 0) : g.1 v 0 = 0 :=
  hyperbolic_fixed_point.1 (hH.le (Submodule.mem_map_of_mem (hyperbolic_fixed_point.2 boolean_component_weight)))

omit [Fact p.Prime] in
theorem linear_action_decompose {g : transfer_structure_congruence p m} (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (v : finsupp_zmod_p_pow p m) : g.1 v =
    v 0 • single_finsupp_probabilistic_independence_bounds 0 + g.1 (v.erase 0) := by
  conv_lhs => rw [← Finsupp.single_add_erase 0 v]
  rw [map_add, ← Finsupp.smul_single_one, map_smul, hg]

omit [Fact p.Prime] in
theorem frobenius_commute_single {g : transfer_structure_congruence p m} (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (hH : map_scalar_mult g (hyp 1 0) = hyp 1 0) (u : finsupp_zmod_p_pow p m) :
    g * elementary_row_equiv 0 u = elementary_row_equiv 0 (g.1 u) * g := by
  have off : ∀ v : finsupp_zmod_p_pow p m, g.1 (v.erase 0) 0 = 0 :=
      fun v => fixed_point_implies_zeroth_coefficient_vanishes hH Finsupp.erase_same
  have zero : ∀ v : finsupp_zmod_p_pow p m, g.1 v 0 = v 0 := fun v => by
    rw [linear_action_decompose hg v, Finsupp.add_apply, off, add_zero, Finsupp.smul_apply, smul_eq_mul]
    simp
  have erase : (g.1 u).erase 0 = g.1 (u.erase 0) := by
    rw [linear_action_decompose hg u, Finsupp.erase_add,
        Finsupp.erase_of_notMem_support (f := g.1 (u.erase 0)) (by simpa using off u)]
    simp
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change g.1 ((elementary_row_equiv 0 u).1 v) = (elementary_row_equiv 0 (g.1 u)).1 (g.1 v)
  rw [elementary_row_equiv_apply, elementary_row_equiv_apply, map_add, map_smul, zero, erase]

section Action
variable {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {g : transfer_structure_congruence p m}

theorem ghost_frobenius_commute_single (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (hH : map_scalar_mult g (hyp 1 0) = hyp 1 0) (u : finsupp_zmod_p_pow p m) (D : ℕ)
    (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    X.a g * X.indicator_nnreal_module_map_teichmuller 0 u D t = X.indicator_nnreal_module_map_teichmuller 0 (g.1 u) D t * X.a g := by
  have fix : X.busemann_linf_action g (X.coordinate_cell 0) = X.coordinate_cell 0 := by
    rw [← X.zero_eq_single_index_zero, X.action_on_shift hH (u := 0) (by simpa using hg) 0]
    simp
  have comm : ∀ s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ, X.a g * units_to_order_iso ((X.coordinate_cell 0).tor p D s) =
      units_to_order_iso ((X.coordinate_cell 0).tor p D s) * X.a g :=
    fun s => by rw [X.tor_action_commute, fix]
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨s, rfl⟩
  · rw [X.conjugation_element_zero_t, X.conjugation_element_zero_t, mul_one, one_mul]
  · simp only [equivariant_zeta_structure.indicator_nnreal_module_map_teichmuller, s.ne_zero, dite_false, Units.mk0_val]
    rw [← map_inv]
    simp only [mul_assoc]
    rw [← mul_assoc (X.a g), comm, mul_assoc, ← mul_assoc (X.a g) (X.a (elementary_row_equiv 0 u)), ← map_mul,
        frobenius_commute_single hg hH,
      map_mul, mul_assoc, comm]

theorem ghost_frobenius_commute_list (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (hH : map_scalar_mult g (hyp 1 0) = hyp 1 0) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (D : ℕ) :
    X.a g * X.prod_X_over_list D u = X.prod_X_over_list D (u.map fun x => (g.1 x.1, x.2)) * X.a g := by
  induction u with
  | nil => simp [equivariant_zeta_structure.prod_X_over_list]
  | cons x u ih =>
    simp only [equivariant_zeta_structure.prod_X_over_list, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, ghost_frobenius_commute_single X hg hH, mul_assoc, ih, mul_assoc]

theorem ghost_frobenius_smul_list (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (hH : map_scalar_mult g (hyp 1 0) = hyp 1 0) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (D : ℕ) :
    X.a g • X.power_2 D u = X.power_2 D (u.map fun x => (g.1 x.1, x.2)) := by
  rw [equivariant_zeta_structure.power_2, equivariant_zeta_structure.power_2, ← mul_smul, ghost_frobenius_commute_list X hg hH, mul_smul,
      X.action_on_zeta_equiv g (.inl (Submodule.fg_span_singleton _))]
  congr 2
  rw [map_scalar_mult, Submodule.map_span, Set.image_singleton]
  simp [hg]

end Action

def split_at_index (a : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
  u.flatMap fun x => [(x.1 - x.1 a • single_finsupp_probabilistic_independence_bounds a, x.2), (x.1 a • single_finsupp_probabilistic_independence_bounds a, t * x.2)]

theorem teichmuller_insert_preserves_zero {a : ℕ} (ha : a ≠ 0) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}
    (hu : ∀ x ∈ u, x.1 0 = 0) :
    ∀ x ∈ split_at_index a t u, x.1 0 = 0 := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [hu y hy, Ne.symm ha]

theorem teichmuller_insert_coefficient (a : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (l : ℕ) :
    witt_vector_word_sum (split_at_index a t u) l = if l =
        a then WittVector.teichmuller p t * witt_vector_word_sum u l else witt_vector_word_sum u l := by
  induction u with
  | nil => simp [split_at_index, ghost_map_nil_zero]
  | cons x u ih =>
    rw [split_at_index, List.flatMap_cons, ← split_at_index, witt_polynomial_additive_on_lists, ghost_map_cons, ghost_map_cons,
        ghost_map_nil_zero,
      ghost_map_cons]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, ghost_component_eq_val, ih, map_mul,
        add_zero]
    by_cases e : l = a
    · subst e
      simp only [↓reduceIte, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      simp
      ring
    · simp [e]

theorem teichmuller_insert_congruence {a : ℕ} (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {w : witt_vector_finsupp p}
    (h : (witt_vector_word_sum u).sub_module_monotone_structure (m + 1) w) :
    (witt_vector_word_sum (split_at_index a t u)).sub_module_monotone_structure (m + 1) (w.update a (WittVector.teichmuller p t * w a)) :=
        fun l => by
  rw [teichmuller_insert_coefficient, Finsupp.update_apply]
  split_ifs with e
  · subst e
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (h l) _
  · exact h l

def lift_to_nat_witt (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : indexed_weighted_list_type p m ℕ :=
  u.map fun x => (x.1, fun i => inverse_iterate_frobenius i x.2)

def scalar_sum_at_index (a : ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : integer_monoid_algebra (ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
  (u.map fun x => ((x.1 a).val : ℤ) • single_element fun i => inverse_iterate_frobenius i x.2).sum

def filter_not_k_part (a : ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : adjoin_degree_subfield p m ℕ :=
  state_predicate (u.map fun x => (x.1 - x.1 a • single_finsupp_probabilistic_independence_bounds a, fun i => inverse_iterate_frobenius i x.2))

theorem int_smul_eq_zmod_smul (c : ZMod (p ^ (m + 1))) (v : finsupp_zmod_p_pow p m) : ((c.val : ℤ)) • v = c • v := by
  rw [← Int.cast_smul_eq_zsmul (ZMod (p ^ (m + 1))), Int.cast_natCast, ZMod.natCast_zmod_val]

theorem decomposition_formula_witt_vector_ghost_map_congruence (a : ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    state_predicate (lift_to_nat_witt u) = char_coeff_map_range (scalar_sum_at_index a u) (single_finsupp_probabilistic_independence_bounds a) + filter_not_k_part a u := by
  induction u with
  | nil => simp [lift_to_nat_witt, scalar_sum_at_index, filter_not_k_part, state_predicate, eval_zero_module_map_teichmuller]
  | cons x u ih =>
    simp only [lift_to_nat_witt, scalar_sum_at_index, filter_not_k_part, List.map_cons, List.sum_cons, to_finsupp_cons] at ih ⊢
    rw [ih, eval_add_module_map_teichmuller, eval_smul_single_module_map_teichmuller_2, int_smul_eq_zmod_smul]
    have e : (Finsupp.single (fun i => inverse_iterate_frobenius i x.2) x.1 : adjoin_degree_subfield p m ℕ) =
        Finsupp.single (fun i => inverse_iterate_frobenius i x.2) (x.1 a • single_finsupp_probabilistic_independence_bounds a) +
          Finsupp.single (fun i => inverse_iterate_frobenius i x.2) (x.1 - x.1 a • single_finsupp_probabilistic_independence_bounds a) := by
      rw [← Finsupp.single_add, add_sub_cancel]
    rw [e]
    abel

theorem teichmuller_insert_remainder_at_a (a : ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (s : ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    filter_not_k_part a u s a = 0 := by
  classical
  induction u with
  | nil => simp [filter_not_k_part, state_predicate]
  | cons x u ih =>
    simp only [filter_not_k_part, List.map_cons, to_finsupp_cons] at ih ⊢
    rw [Finsupp.add_apply, Finsupp.add_apply, ih, Finsupp.single_apply]
    split_ifs <;> simp

theorem teichmuller_multiplicative_witt_vector_ghost_map_congruence (D : ℕ) (t s : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : inverse_iterate_frobenius D (t * s) =
    inverse_iterate_frobenius D t * inverse_iterate_frobenius D s :=
  map_mul _ t s

theorem ghost_map_smul_mul (r s : ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (z : ℤ) : single_element r * (z • single_element s) = z • single_element (r * s) := by
  rw [mul_smul_comm, single_element, single_element, single_element, MonoidAlgebra.single_mul_single, one_mul]

theorem teichmuller_insert_decomposition (a : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    state_predicate (lift_to_nat_witt (split_at_index a (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) u)) =
      char_coeff_map_range ((single_element fun i => ((inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 i t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * scalar_sum_at_index a u)
                            (single_finsupp_probabilistic_independence_bounds a) + filter_not_k_part a u := by
  induction u with
  | nil => simp [lift_to_nat_witt, split_at_index, scalar_sum_at_index, filter_not_k_part, state_predicate, eval_zero_module_map_teichmuller]
  | cons x u ih =>
    have e : (fun i => inverse_iterate_frobenius i ((t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * x.2)) =
        (fun i => ((inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 i t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * fun i => inverse_iterate_frobenius i x.2 :=
      funext fun i => teichmuller_multiplicative_witt_vector_ghost_map_congruence i _ _
    simp only [lift_to_nat_witt, split_at_index, scalar_sum_at_index, filter_not_k_part, List.flatMap_cons, List.map_append,
        List.map_cons,
      List.map_nil, List.sum_cons, to_finsupp_add, to_finsupp_cons] at ih ⊢
    rw [ih, mul_add, eval_add_module_map_teichmuller, ghost_map_smul_mul, eval_smul_single_module_map_teichmuller_2, int_smul_eq_zmod_smul, ← e, show state_predicate ([] : indexed_weighted_list_type p m ℕ) =
        0 from rfl]
    abel

section Points
variable {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

def support_of_assignment (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (D : ℕ) : Ω.F := X.power_2 D (map_second_component_frobenius D u)

def represents_definition (w : witt_vector_finsupp p) (y : Ω.F) : Prop :=
  ∃ u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), (∀ x ∈ u, x.1 0 = 0) ∧
  (witt_vector_word_sum u).sub_module_monotone_structure (m + 1) w ∧ cauchy_seq_witt_vector p (support_of_assignment X u) y

def wittpoly_choice (w : witt_vector_finsupp p) : Ω.F := @Classical.epsilon _ ⟨X.ζ ⊥⟩ (represents_definition X w)

omit [Fact p.Prime] in
theorem represents_limit_transfer {L : Type} [valued_complete_lattice L] {x x' : ℕ → step_function_structure_entropy_decomposition_determinant L} {y : step_function_structure_entropy_decomposition_determinant L}
    (h : ∃ c : ℝ, ∀ᶠ D in atTop, witt_congruence_pair (x D) (x' D) (c / (p : ℝ) ^ D)) (h' : cauchy_seq_witt_vector p x' y) :
        cauchy_seq_witt_vector p x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD => add_div c c' ((p : ℝ) ^ D) ▸ hD.1.trans hD.2⟩

theorem witt_list_represents (lim : p_adic_separation_and_convergence) (hcg : asymptotic_equidistribution_prop X) (hca : witt_vector_word_cauchy X)
    (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (w : witt_vector_finsupp p) (hu : ∀ x ∈ u, x.1 0 = 0)
    (hw : (witt_vector_word_sum u).sub_module_monotone_structure (m + 1) w) :
    cauchy_seq_witt_vector p (support_of_assignment X u) (wittpoly_choice X w) := by
  obtain ⟨y, hy⟩ := (lim p Ω (support_of_assignment X u)).1 (hca u)
  obtain ⟨u', hu', hw', hl⟩ := Classical.epsilon_spec (p := represents_definition X w) ⟨y, u, hu, hw, hy⟩
  exact represents_limit_transfer (hcg u u' hu hu' (congruence_transitive hw (congruence_symmetric hw'))) hl

theorem g_action_on_representative (lim : p_adic_separation_and_convergence) (hcg : asymptotic_equidistribution_prop X) (hca : witt_vector_word_cauchy X) (g : transfer_structure_congruence p m)
    (w : witt_vector_finsupp p)
    (hw : w 0 = 0) (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (hH : map_scalar_mult g (hyp 1 0) = hyp 1 0) :
    X.a g • wittpoly_choice X w = wittpoly_choice X (apply_g_to_sum g w) := by
  obtain ⟨u, hu, hc⟩ := preimage_of_generated_element (m := m) w hw
  have hu' : ∀ x ∈ u.map (fun x => (g.1 x.1, x.2)), x.1 0 = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact fixed_point_implies_zeroth_coefficient_vanishes hH (hu y hy)
  have indicator_weighted_sum_circuit_complexity_encoding : cauchy_seq_witt_vector p (support_of_assignment X (u.map fun x => (g.1 x.1, x.2)))
      (X.a g • wittpoly_choice X w) := by
    obtain ⟨c, hc'⟩ := witt_list_represents X lim hcg hca u w hu hc
    refine ⟨c, hc'.mono fun D hD => ?_⟩
    have e : support_of_assignment X (u.map fun x => (g.1 x.1, x.2)) D = X.a g • support_of_assignment X u D := by
      rw [support_of_assignment, support_of_assignment, ghost_frobenius_smul_list X hg hH]
      simp [map_second_component_frobenius, List.map_map, Function.comp_def]
    rw [e]
    exact hD.smul _
  exact (lim p Ω _).2.1 _ _ indicator_weighted_sum_circuit_complexity_encoding (witt_list_represents X lim hcg hca _ _ hu'
    (congruence_transitive (congruence_symmetric (ghost_map_commutes_with_trunc_witt_vector_ghost_map_congruence g u)) (frobenius_map_respects_congruence g hc)))

theorem exists_limit_coefficient_tor_witt_vector {a : ℕ} (ha : a ≠ 0) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, witt_congruence_pair (units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)) • support_of_assignment X u D)
      (support_of_assignment X (split_at_index a (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) u) D) (c / (p : ℝ) ^ D) := by
  have s₁ := (X.coeff_equiv_coeff_map (lift_to_nat_witt u)).smul fun D i => units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 i t))
  rw [decomposition_formula_witt_vector_ghost_map_congruence a u] at s₁
  have s₂ := X.coeff_map_unit_scaling ha (scalar_sum_at_index a u) (teichmuller_insert_remainder_at_a a u) fun i => inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 i t
  have s₃ := X.coeff_equiv_coeff_map (lift_to_nat_witt (split_at_index a (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) u))
  rw [teichmuller_insert_decomposition a t u] at s₃
  obtain ⟨c, hc⟩ := s₁.trans (s₂.trans s₃.symm)
  have e : ∀ v : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), ∀ D, X.field_element_at_index_definition (lift_to_nat_witt v) D D = support_of_assignment X v D :=
      fun v D => by
    simp [equivariant_zeta_structure.field_element_at_index_definition, indexed_weighted_list_type.at, lift_to_nat_witt, support_of_assignment, map_second_component_frobenius, List.map_map, Function.comp_def]
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have h := hD D
  simp only at h
  rwa [e, e] at h

theorem teichmuller_update_witt_vector_limit (lim : p_adic_separation_and_convergence) (hcg : asymptotic_equidistribution_prop X) (hca : witt_vector_word_cauchy X) {a : ℕ}
    (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ)
    (w : witt_vector_finsupp p) (ha : a ≠ 0) (hw : w 0 = 0) :
    cauchy_seq_witt_vector p (fun D => units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)) • wittpoly_choice X w)
      (wittpoly_choice X (w.update a (WittVector.teichmuller p (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * w a))) := by
  obtain ⟨u, hu, hc⟩ := preimage_of_generated_element (m := m) w hw
  obtain ⟨c₁, h₁⟩ := witt_list_represents X lim hcg hca u w hu hc
  obtain ⟨c₂, h₂⟩ := exists_limit_coefficient_tor_witt_vector X ha t u
  obtain ⟨c₃, h₃⟩ := witt_list_represents X lim hcg hca _ _ (teichmuller_insert_preserves_zero ha _ hu)
      (teichmuller_insert_congruence (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hc)
  refine ⟨c₁ + c₂ + c₃, (h₁.and (h₂.and h₃)).mono fun D hD => ?_⟩
  have h := ((hD.1.smul (units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)))).symm.trans hD.2.1).trans hD.2.2
  rwa [← add_div, ← add_div] at h

end Points

end witt_vector_ghost_map_congruence

open witt_vector_ghost_map_congruence in
theorem main_result_algebraic_number_theory_minkowski_2 : witt_vector_ghost_map_congruence := by
  intro lim p _ m Ω κ X _ hcg hca
  exact ⟨{ pt := wittpoly_choice X
           word := fun u w hu hw => witt_list_represents X lim hcg hca u w hu hw
           move := fun g w hw hg hH => g_action_on_representative X lim hcg hca g w hw hg hH
           normalized_weyl_element := fun a t w ha hw => teichmuller_update_witt_vector_limit X lim hcg hca t w ha hw }⟩

end bounded_height_framework.algebraic_number_theory_minkowski
