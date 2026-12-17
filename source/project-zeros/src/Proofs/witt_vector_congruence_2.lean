module
public import Proofs.witt_vector_frobenius
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties
public import Proofs.dense_orbit_transform
public import Proofs.level_set_submodule
public import Proofs.witt_conjugation_wedge
public import Proofs.gaussian_weighted_products
public import Proofs.finsupp_char_coeff

@[expose] public section

open Filter
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)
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

theorem exp_double_exp_bound (x : witt_vector_over_Zp p) (n : ℕ) : ∃ L : List (ℕ × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p),
    (p : witt_vector_over_Zp p) ^ n ∣ x - (L.map fun d => (p : witt_vector_over_Zp p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨L, z, hz⟩ := ih
    obtain ⟨y, hy⟩ := p_divides_zero_coeff_witt_vector (z - WittVector.teichmuller p (z.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    refine ⟨L ++ [(n, z.coeff 0)], y, ?_⟩
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    linear_combination hz + (p : witt_vector_over_Zp p) ^ n * hy

theorem congruence_reflexive (v : witt_vector_finsupp p) : v.SubmoduleRelation (m + 1) v := fun l => by simp

theorem congruence_symmetric {v v' : witt_vector_finsupp p} (h : v.SubmoduleRelation (m + 1) v') : v'.SubmoduleRelation (m + 1) v := fun l => by
  rw [← neg_sub]
  exact dvd_neg.2 (h l)

theorem congruence_transitive {v v' v'' : witt_vector_finsupp p} (h : v.SubmoduleRelation (m + 1) v') (h' : v'.SubmoduleRelation (m + 1) v'') :
    v.SubmoduleRelation (m + 1) v'' := fun l => by
  rw [← sub_add_sub_cancel _ (v' l)]
  exact dvd_add (h l) (h' l)

theorem congruence_additive {v v' w w' : witt_vector_finsupp p} (h : v.SubmoduleRelation (m + 1) v') (h' : w.SubmoduleRelation (m + 1) w') :
    (v + w).SubmoduleRelation (m + 1) (v' + w') := fun l => by
  rw [Finsupp.add_apply, Finsupp.add_apply, add_sub_add_comm]
  exact dvd_add (h l) (h' l)

theorem congruence_smul_compatible (c : witt_vector_over_Zp p) {v v' : witt_vector_finsupp p} (h : v.SubmoduleRelation (m + 1) v') : (c • v).SubmoduleRelation (m + 1) (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (h l) c

theorem ghost_component_eq_val (a : finsupp_zmod_p_pow p m) (l : ℕ) : finsupp_zmod_to_witt_vector_map a l = ((a l).val : witt_vector_over_Zp p) := rfl

theorem ghost_map_nil_zero : witt_vector_word_sum ([] : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = 0 := rfl

theorem ghost_map_cons (x : finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    witt_vector_word_sum (x :: u) = WittVector.teichmuller p x.2 • finsupp_zmod_to_witt_vector_map x.1 + witt_vector_word_sum u := by
  simp [witt_vector_word_sum]

theorem ghost_map_append (u u' : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : witt_vector_word_sum (u ++ u') = witt_vector_word_sum u + witt_vector_word_sum u' := by
  simp [witt_vector_word_sum]


def witt_digit_list (l : ℕ) (L : List (ℕ × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :=
  L.map fun d => ((p : ZMod (p ^ (m + 1))) ^ d.1 • single_finsupp_probabilistic_independence_bounds l, d.2)

theorem witt_sum_of_digit_list (l : ℕ) (L : List (ℕ × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : witt_vector_word_sum (witt_digit_list (m := m) l L) =
    Finsupp.single l (L.map fun d =>
      WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : witt_vector_over_Zp p)).sum := by
  induction L with
  | nil => simp [witt_digit_list, ghost_map_nil_zero]
  | cons d L ih =>
    rw [witt_digit_list, List.map_cons, ghost_map_cons, ← witt_digit_list, ih, List.map_cons, List.sum_cons, Finsupp.single_add]
    congr 1
    simp only [finsupp_zmod_to_witt_vector_map, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem build_witt_list_zeroth_component_zero {l : ℕ} (hl : l ≠ 0) (L : List (ℕ × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : ∀ y ∈ witt_digit_list (m := m) l L, y.1 0 = 0 := by
  intro y hy
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
  simp [hl]

theorem teichmuller_power_val_congruence (L : List (ℕ × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : (p : witt_vector_over_Zp p) ^ (m + 1) ∣
    (L.map fun d => WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : witt_vector_over_Zp p)).sum -
      (L.map fun d => (p : witt_vector_over_Zp p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := zmod_divisibility_from_congruence (m := m) (N := p ^ d.1) (x := (p : ZMod (p ^ (m + 1))) ^ d.1) (by push_cast; rfl)
    push_cast at h
    have e : ∀ a b c e : witt_vector_over_Zp p, a + b - (c + e) = (a - c) + (b - e) := fun _ _ _ _ => by ring
    rw [e]
    refine dvd_add ?_ ih
    have e' : WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : witt_vector_over_Zp p) -
        (p : witt_vector_over_Zp p) ^ d.1 * WittVector.teichmuller p d.2 =
        WittVector.teichmuller p d.2 * ((((p : ZMod (p ^ (m + 1))) ^ d.1).val : witt_vector_over_Zp p) - (p : witt_vector_over_Zp p) ^ d.1) := by
      ring
    rw [e']
    exact dvd_mul_of_dvd_right h _

theorem ghost_map_surjective_at_level (l : ℕ) (x : witt_vector_over_Zp p) : ∃ L : List (ℕ × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p),
    (witt_vector_word_sum (witt_digit_list (m := m) l L)).SubmoduleRelation (m + 1) (Finsupp.single l x) := by
  obtain ⟨L, hL⟩ := exp_double_exp_bound x (m + 1)
  refine ⟨L, fun l' => ?_⟩
  rw [witt_sum_of_digit_list]
  by_cases e : l' = l
  · subst e
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    have h := dvd_sub (teichmuller_power_val_congruence (m := m) L) hL
    rwa [sub_sub_sub_cancel_right] at h
  · simp [Ne.symm e]

theorem preimage_of_generated_element (w : witt_vector_finsupp p) (hw : w 0 = 0) : ∃ u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p), (∀ y ∈ u, y.1 0 = 0) ∧
    (witt_vector_word_sum u).SubmoduleRelation (m + 1) w := by
  revert hw
  refine Finsupp.induction w (fun _ => ⟨[], by simp, by rw [ghost_map_nil_zero]; exact congruence_reflexive _⟩) ?_
  intro l x f hl hx ih hw
  have rational_in_zmultiples_implies_zero : f 0 = 0 ∨ l = 0 := by
    by_cases h : l = 0
    · exact .inr h
    · left
      simpa [Finsupp.single_apply, Ne.symm h] using hw
  have h_last_bound_3 : l ≠ 0 := by
    rintro rfl
    apply hx
    simpa [Finsupp.notMem_support_iff.1 hl] using hw
  obtain ⟨u, hu, hc⟩ := ih (rational_in_zmultiples_implies_zero.resolve_right h_last_bound_3)
  obtain ⟨L, hL⟩ := ghost_map_surjective_at_level (m := m) l x
  refine ⟨witt_digit_list l L ++ u, fun y hy => ?_, ?_⟩
  · rcases List.mem_append.1 hy with h | h
    · exact build_witt_list_zeroth_component_zero h_last_bound_3 L y h
    · exact hu y h
  · rw [ghost_map_append]
    exact congruence_additive hL hc

theorem frobenius_map_additive (g : transfer_structure_congruence p m) (v v' : witt_vector_finsupp p) : witt_vector_group_action g (v + v') = witt_vector_group_action g v + witt_vector_group_action g v' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem frobenius_map_smul (g : transfer_structure_congruence p m) (c : witt_vector_over_Zp p) (v : witt_vector_finsupp p) : witt_vector_group_action g (c • v) = c • witt_vector_group_action g v := by
  rw [witt_vector_group_action, Finsupp.sum_smul_index' fun k => zero_smul (witt_vector_over_Zp p) (finsupp_zmod_to_witt_vector_map (g.1 (single_finsupp_probabilistic_independence_bounds k))), witt_vector_group_action, Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]

theorem frobenius_map_sub_witt_vector_ghost_map_congruence (g : transfer_structure_congruence p m) (v v' : witt_vector_finsupp p) : witt_vector_group_action g (v - v') = witt_vector_group_action g v - witt_vector_group_action g v' :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _

theorem frobenius_map_component_formula (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p) (l : ℕ) :
    witt_vector_group_action g v l = v.sum fun k x => x * finsupp_zmod_to_witt_vector_map (g.1 (single_finsupp_probabilistic_independence_bounds k)) l := by
  rw [witt_vector_group_action, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]

theorem frobenius_map_respects_congruence (g : transfer_structure_congruence p m) {v v' : witt_vector_finsupp p} (h : v.SubmoduleRelation (m + 1) v') :
    (witt_vector_group_action g v).SubmoduleRelation (m + 1) (witt_vector_group_action g v') := fun l => by
  rw [← Finsupp.sub_apply, ← frobenius_map_sub_witt_vector_ghost_map_congruence, frobenius_map_component_formula, Finsupp.sum]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (by rw [Finsupp.sub_apply]; exact h k) _

theorem frobenius_map_ghost_compatible (g : transfer_structure_congruence p m) (a : finsupp_zmod_p_pow p m) : (witt_vector_group_action g (finsupp_zmod_to_witt_vector_map a)).SubmoduleRelation (m + 1) (finsupp_zmod_to_witt_vector_map (g.1 a)) :=
  fun l => by
    have hs : (finsupp_zmod_to_witt_vector_map a).support ⊆ a.support := Finsupp.support_mapRange
    rw [frobenius_map_component_formula, Finsupp.sum_of_support_subset _ hs _ fun k _ => zero_mul (finsupp_zmod_to_witt_vector_map (g.1 (single_finsupp_probabilistic_independence_bounds k)) l), ghost_component_eq_val]
    simp only [ghost_component_eq_val]
    have key : ((∑ k ∈ a.support, (a k).val * (g.1 (single_finsupp_probabilistic_independence_bounds k) l).val : ℕ) : ZMod (p ^ (m + 1))) = g.1 a l := by
      conv_rhs => rw [← Finsupp.sum_single a]
      rw [map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
      push_cast [ZMod.natCast_zmod_val]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have h := zmod_divisibility_from_congruence key
    push_cast at h
    rw [← dvd_neg, neg_sub]
    exact h

theorem ghost_map_commutes_with_trunc_witt_vector_ghost_map_congruence (g : transfer_structure_congruence p m) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    (witt_vector_group_action g (witt_vector_word_sum u)).SubmoduleRelation (m + 1) (witt_vector_word_sum (u.map fun x => (g.1 x.1, x.2))) := by
  induction u with
  | nil =>
    rw [ghost_map_nil_zero, List.map_nil, ghost_map_nil_zero, witt_vector_group_action, Finsupp.sum_zero_index]
    exact congruence_reflexive _
  | cons x u ih =>
    rw [ghost_map_cons, frobenius_map_additive, frobenius_map_smul, List.map_cons, ghost_map_cons]
    exact congruence_additive (congruence_smul_compatible _ (frobenius_map_ghost_compatible g x.1)) ih

end witt_vector_ghost_map_congruence
end spectral_character_approximation.witt_vector_p_adic_framework
