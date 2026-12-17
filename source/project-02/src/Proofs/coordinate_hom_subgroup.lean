import Proofs.cocycle_weight_differences
import Proofs.group_action_permutation_cocycle

open Equiv bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.stabilizer_of_fixed_point.group_action_permutation_and_cocycle_identities

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference

section Parity
variable {d : ℕ}

private def coordinate_hom_to_zmod2 (p : Fin d) : Order.involution_group d →* Multiplicative (ZMod 2) :=
  PresentedGroup.toGroup (f := fun i => if i = p then Multiplicative.ofAdd 1 else 1) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    split_ifs <;> decide)

private theorem coordinate_hom_gen_eval (p i : Fin d) :
    coordinate_hom_to_zmod2 p (gen i) = if i = p then Multiplicative.ofAdd 1 else 1 :=
  PresentedGroup.toGroup.of _

private theorem coordinate_hom_trivial_on_subgroup {p : Fin d} {S : Finset (Fin d)} (hp : p ∉ S) {g : Order.involution_group d}
    (hg : g ∈ sub_2 S) : coordinate_hom_to_zmod2 p g = 1 := by
  have hle : sub_2 S ≤ (coordinate_hom_to_zmod2 p).ker := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, hi, rfl⟩
    have hip : i ≠ p := by rintro rfl; exact hp hi
    simp [coordinate_hom_gen_eval, hip]
  exact hle hg

private theorem word_in_subgroup_of_its_support (l : List (Fin d)) : product_eval l ∈ sub_2 l.toFinset := by
  unfold product_eval
  apply Subgroup.list_prod_mem (K := sub_2 l.toFinset)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

end Parity

section Paths
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private theorem coordinate_hom_trivial_on_commutator_word (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) {p : Fin (d + 2)}
    {l : List (Fin (d + 2))} (hp : p ∉ l) (y : V) : coordinate_hom_to_zmod2 p (minimal_poly_product ε y (product_eval l)) = 1 :=
  coordinate_hom_trivial_on_subgroup (by simpa using hp)
    (((hW d V ε y).2.2.2.2 (product_eval l)).2.2.2.2.2 _ (word_in_subgroup_of_its_support l)).1

private theorem nontrivial_power_implies_nonzero (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (w : V) {z : ℤ}
    (hz : z ≠ 0) (h : minimal_poly_product ε w (involution_of_finset Finset.univ ^ z) = 1) : ring_like_structure_on_relation ε Finset.univ w := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · refine ⟨(-z).toNat, by omega, ?_⟩
    have hd : transport_vertex ε w (involution_of_finset Finset.univ ^ z) = w := by rw [← cocycle_idempotent_group_action_permutation_and_cocycle_identities hW, h, action_identity_fixes_group_action_permutation_and_cocycle_identities hW]
    have h1 := action_composition_law_group_action_permutation_and_cocycle_identities hW ε w (involution_of_finset Finset.univ ^ z) (involution_of_finset Finset.univ ^ (-z))
    rw [← zpow_add, add_neg_cancel, zpow_zero, cocycle_identity_is_one_group_action_permutation_and_cocycle_identities hW, h, hd, one_mul] at h1
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    exact h1.symm
  · refine ⟨z.toNat, by omega, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    exact h

private theorem power_comparison_via_generator (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (g δ : Order.involution_group (d + 2))
    (h : ∀ x, ∃ m : ℤ, minimal_poly_product ε x g = minimal_poly_product ε x (δ ^ m)) (x : V) (n : ℕ) :
    ∃ M : ℤ, minimal_poly_product ε x (g ^ n) = minimal_poly_product ε x (δ ^ M) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨m, hm⟩ := h (transport_vertex ε x (g ^ n))
    have hd : transport_vertex ε x (g ^ n) = transport_vertex ε x (δ ^ M) := by
      rw [← cocycle_idempotent_group_action_permutation_and_cocycle_identities hW ε x (g ^ n), hM, cocycle_idempotent_group_action_permutation_and_cocycle_identities hW]
    refine ⟨M + m, ?_⟩
    rw [pow_succ, action_composition_law_group_action_permutation_and_cocycle_identities hW, hM, hm, hd, zpow_add, action_composition_law_group_action_permutation_and_cocycle_identities hW ε x (δ ^ M)]

end Paths

theorem main_result_226 : hypothesis_bundle_implies_column_monotonicity_transfer := by
  intro feasible_set_def erase d D V _ _ j ε ε' group_morphism_eq_of_hom_eq col v hcyc hnc hcol H
  have hW := feasible_set_def.vanishing_ideal_implies_cocycle_axioms_2
  obtain ⟨π, σ, -, -, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, frame_derivative_formula⟩ := erase d D V j ε ε' group_morphism_eq_of_hom_eq
  have pi_involution_eq : π (involution_of_finset (Finset.univ : Finset (Fin (D + 2)))) = involution_of_finset (Finset.univ : Finset (Fin (d + 2))) := by
    rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]; congr 1; ext; simp
  have h_offset_bound : ∀ x g, transport_vertex ε' x g = transport_vertex ε x (π g) := fun x g => ((frame_derivative_formula x).1 g).1.symm
  have h_deriv_formula : ∀ x g, π (minimal_poly_product ε' x g) = minimal_poly_product ε x (π g) := fun x g => ((frame_derivative_formula x).1 g).2.symm
  refine ⟨fun n t hoff => ?_, fun p hp => ?_⟩
  · obtain ⟨z, hz⟩ : ∃ z : ℤ, minimal_poly_product ε' v (involution_of_finset Finset.univ ^ n * involution_of_finset {q | col q ≤ t}) =
        minimal_poly_product ε' v (involution_of_finset Finset.univ ^ z) := by
      have h := H n t
      simp only [twisted_all_steps_in_complement, not_forall, not_not] at h
      exact h
    apply hoff z
    have hπ : π (involution_of_finset Finset.univ ^ n * involution_of_finset {q | col q ≤ t}) =
        involution_of_finset Finset.univ ^ n * involution_of_finset {i | col (j i) ≤ t} := by
      rw [map_mul, map_pow, pi_involution_eq, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]; congr 2; ext; simp
    rw [← hπ, ← h_deriv_formula, hz, h_deriv_formula, map_zpow, pi_involution_eq]
  · by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    have pi_involution_eq_2 : π (involution_of_finset ({q | col q = col p} : Finset (Fin (D + 2)))) = involution_of_finset {i | col (j i) = col p} := by
      rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]; congr 1; ext; simp
    have h_defect_zero : ∀ n t : ℕ, ∃ z : ℤ, minimal_poly_product ε' v (involution_of_finset Finset.univ ^ n * involution_of_finset {q | col q < t}) =
        minimal_poly_product ε' v (involution_of_finset Finset.univ ^ z) := by
      intro n t
      cases t with
      | zero =>
        refine ⟨n, ?_⟩
        have he : ({q | col q < 0} : Finset (Fin (D + 2))) = ∅ := by ext; simp
        rw [he, empty_eq_one_group_action_permutation_and_cocycle_identities, mul_one, zpow_natCast]
      | succ k =>
        have he : (involution_of_finset {q | col q < k + 1} : Order.involution_group (D + 2)) = involution_of_finset {q | col q ≤ k} := by
          congr 1; ext; simp
        have h := H n k
        simp only [twisted_all_steps_in_complement, not_forall, not_not] at h
        rw [he]
        exact h
    have h_claim : ∀ x, ∃ m : ℤ, minimal_poly_product ε' x (involution_of_finset ({q | col q = col p} : Finset (Fin (D + 2)))) =
        minimal_poly_product ε' x (involution_of_finset Finset.univ ^ m) := by
      intro x
      obtain ⟨n, hn⟩ := hcyc v (transport_vertex ε' x (involution_of_finset ({q | col q < col p} : Finset (Fin (D + 2))))⁻¹)
      have hx : transport_vertex ε' v (involution_of_finset Finset.univ ^ n * involution_of_finset ({q | col q < col p} : Finset (Fin (D + 2)))) = x := by
        rw [mul_composition_group_action_permutation_and_cocycle_identities hW, h_offset_bound v (involution_of_finset Finset.univ ^ n), map_pow, pi_involution_eq, hn, ← mul_composition_group_action_permutation_and_cocycle_identities hW, inv_mul_cancel,
          action_identity_fixes_group_action_permutation_and_cocycle_identities hW]
      obtain ⟨derivation_pair_in_closure, h1⟩ := h_defect_zero n (col p)
      obtain ⟨total_scale, h2⟩ := h_defect_zero n (col p + 1)
      rw [succ_split hcol, ← mul_assoc, action_composition_law_group_action_permutation_and_cocycle_identities hW, hx, h1] at h2
      have moller_column_decomposition : transport_vertex ε' v (involution_of_finset Finset.univ ^ derivation_pair_in_closure) = x := by
        rw [← cocycle_idempotent_group_action_permutation_and_cocycle_identities hW, ← h1, cocycle_idempotent_group_action_permutation_and_cocycle_identities hW, hx]
      refine ⟨total_scale - derivation_pair_in_closure, mul_left_cancel (h2.trans ?_)⟩
      rw [← moller_column_decomposition, ← action_composition_law_group_action_permutation_and_cocycle_identities hW, ← zpow_add, add_sub_cancel]
    obtain ⟨u, hu⟩ : ∃ u, Sym2.diag u = ε' p := ⟨_, Sym2.diag_diagElem (group_morphism_eq_of_hom_eq.2 p hp)⟩
    obtain ⟨s, t, hst⟩ := List.append_of_mem (a := p)
      (l := (List.finRange (D + 2)).filter (· ∈ ({q | col q = col p} : Finset (Fin (D + 2))))) (by simp)
    have hnd : (s ++ p :: t).Nodup := hst ▸ (List.nodup_finRange _).filter _
    rw [List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hnd
    have hC : involution_of_finset ({q | col q = col p} : Finset (Fin (D + 2))) = product_eval s * gen p * product_eval t := by
      unfold involution_of_finset
      rw [hst]
      simp [product_eval, List.prod_append, mul_assoc]
    have embed_extended_into_augmented : ∀ y, coordinate_hom_to_zmod2 p (minimal_poly_product ε' y (involution_of_finset ({q | col q = col p} : Finset (Fin (D + 2))))) =
        if transport_vertex ε' y (product_eval s) = u then Multiplicative.ofAdd 1 else 1 := by
      intro y
      rw [hC, action_composition_law_group_action_permutation_and_cocycle_identities hW, action_composition_law_group_action_permutation_and_cocycle_identities hW, map_mul, map_mul, coordinate_hom_trivial_on_commutator_word hW ε' hnd.1.1,
        coordinate_hom_trivial_on_commutator_word hW ε' hnd.1.2, one_mul, mul_one, ((hW D V ε' _).2.2.2.1 p).2, ← hu]
      by_cases h : transport_vertex ε' y (product_eval s) = u
      · simp [h, Sym2.diag, coordinate_hom_gen_eval]
      · simp [h, Sym2.diag]
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, transport_vertex ε' w₀ (product_eval s) = u :=
      ⟨transport_vertex ε' u (product_eval s)⁻¹, by rw [← mul_composition_group_action_permutation_and_cocycle_identities hW, inv_mul_cancel, action_identity_fixes_group_action_permutation_and_cocycle_identities hW]⟩
    obtain ⟨K, hK, cubic_bound_result⟩ := cubic_diophantine_bound_for_helper_fn w₀
    have h_compact_covering : transport_vertex ε w₀ (involution_of_finset {i | col (j i) = col p} ^ K) = w₀ := by
      rw [← cocycle_idempotent_group_action_permutation_and_cocycle_identities hW, cubic_bound_result, action_identity_fixes_group_action_permutation_and_cocycle_identities hW]
    classical
    have h_frobenius_prop : ∃ n, 0 < n ∧ transport_vertex ε' w₀ (involution_of_finset ({q | col q = col p} : Finset (Fin (D + 2))) ^ n) = w₀ :=
      ⟨K, hK, by rw [h_offset_bound, map_pow, pi_involution_eq_2, h_compact_covering]⟩
    have hodd : ∀ n, 0 < n → n ≤ Nat.find h_frobenius_prop →
        coordinate_hom_to_zmod2 p (minimal_poly_product ε' w₀ (involution_of_finset ({q | col q = col p} : Finset (Fin (D + 2))) ^ n)) =
          Multiplicative.ofAdd 1 := by
      intro n hn hle
      induction n with
      | zero => omega
      | succ n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · rw [pow_one, embed_extended_into_augmented]
          simp [hw₀]
        · have kernel_nonzero : transport_vertex ε' (transport_vertex ε' w₀ (involution_of_finset ({q | col q = col p} : Finset (Fin (D + 2))) ^ n)) (product_eval s) ≠ u :=
            fun heq => Nat.find_min h_frobenius_prop (show n < Nat.find h_frobenius_prop by omega)
              ⟨hpos, (perm_from_group_action hW ε' (product_eval s)).injective (heq.trans hw₀.symm)⟩
          rw [pow_succ, action_composition_law_group_action_permutation_and_cocycle_identities hW, map_mul, ih hpos (by omega), embed_extended_into_augmented]
          simp [kernel_nonzero]
    obtain ⟨hℓ, h_has_deriv_at_2⟩ := Nat.find_spec h_frobenius_prop
    obtain ⟨M, hM⟩ := power_comparison_via_generator hW ε' _ _ h_claim w₀ (Nat.find h_frobenius_prop)
    have hE : minimal_poly_product ε w₀ (involution_of_finset {i | col (j i) = col p} ^ Nat.find h_frobenius_prop) =
        minimal_poly_product ε w₀ (involution_of_finset Finset.univ ^ M) := by
      rw [← pi_involution_eq_2, ← map_pow, ← h_deriv_formula, hM, h_deriv_formula, map_zpow, pi_involution_eq]
    have d_le_e : transport_vertex ε w₀ (involution_of_finset {i | col (j i) = col p} ^ Nat.find h_frobenius_prop) = w₀ := by
      rw [← pi_involution_eq_2, ← map_pow, ← h_offset_bound, h_has_deriv_at_2]
    have hdU : transport_vertex ε w₀ (involution_of_finset Finset.univ ^ M) = w₀ := by
      rw [← cocycle_idempotent_group_action_permutation_and_cocycle_identities hW, ← hE, cocycle_idempotent_group_action_permutation_and_cocycle_identities hW, d_le_e]
    have kt_bound : minimal_poly_product ε w₀ (involution_of_finset Finset.univ ^ (M * K)) = 1 := by
      calc minimal_poly_product ε w₀ (involution_of_finset Finset.univ ^ (M * K)) = minimal_poly_product ε w₀ ((involution_of_finset Finset.univ ^ M) ^ K) := by
            rw [zpow_mul, zpow_natCast]
        _ = minimal_poly_product ε w₀ (involution_of_finset {i | col (j i) = col p} ^ Nat.find h_frobenius_prop) ^ K := by
            rw [cocycle_pow_of_fixed_point hW ε _ w₀ hdU, hE]
        _ = minimal_poly_product ε w₀ ((involution_of_finset {i | col (j i) = col p} ^ K) ^ Nat.find h_frobenius_prop) := by
            rw [← cocycle_pow_of_fixed_point hW ε _ w₀ d_le_e, ← pow_mul, ← pow_mul, mul_comm]
        _ = 1 := by rw [cocycle_pow_of_fixed_point hW ε _ w₀ h_compact_covering, cubic_bound_result, one_pow]
    have omega1_relation : M = 0 := by
      by_contra omega1_relation
      exact no_universal_edge_cover hW ⟨fun i => (group_morphism_eq_of_hom_eq.1 i).2, hcyc⟩ hnc w₀
        (nontrivial_power_implies_nonzero hW ε w₀ (mul_ne_zero omega1_relation (by exact_mod_cast hK.ne')) kt_bound)
    have h1 := hodd _ hℓ le_rfl
    rw [hM, omega1_relation, zpow_zero, cocycle_identity_is_one_group_action_permutation_and_cocycle_identities hW, map_one] at h1
    exact absurd h1 (by decide)

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
