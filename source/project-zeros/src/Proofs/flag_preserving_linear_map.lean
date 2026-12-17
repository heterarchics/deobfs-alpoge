module
public import Proofs.step_filter_decomp
public import Proofs.modular_lattice_metric_2

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
namespace matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def perm_agreeing_below (p : M.W →ₗ[K] M.W) (c c' : pair_with_step_bound M) : Prop :=
  (∀ m, ∀ w ∈ (step_at_integer c.z m).submodule_of_sub, p w ∈ (step_at_integer c'.z m).submodule_of_sub) ∧ ∀ m, ∀ w ∈ (step_at_integer c.z' m).submodule_of_sub, p w ∈ (step_at_integer c'.z' m).submodule_of_sub

theorem perm_agreeing_below.swap {p : M.W →ₗ[K] M.W} {c c' : pair_with_step_bound M} (h : perm_agreeing_below p c c') : perm_agreeing_below p (swap c) (swap c') :=
    ⟨h.2, h.1⟩

private theorem dim_modular_inequality {ι : Type} [Fintype ι] {U X Y : M.Sub ι} (h : U ≤ X ⊔ Y) :
    finite_strict_complete_distance.is_pow_of_succ U - finite_strict_complete_distance.is_pow_of_succ (U ⊓ X) ≤ finite_strict_complete_distance.is_pow_of_succ Y - finite_strict_complete_distance.is_pow_of_succ (X ⊓ Y) := by
  have := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation U X; have := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation X Y
  have := finite_strict_complete_distance.val_strictMono_x.monotone (sup_le h (le_sup_left : X ≤ X ⊔ Y))
  linarith

private theorem dim_intersection_monotone_bound {ι : Type} [Fintype ι] (J : M.Sub ι) {X Y : M.Sub ι} (h : Y ≤ X) :
    finite_strict_complete_distance.is_pow_of_succ (J ⊓ X) - finite_strict_complete_distance.is_pow_of_succ (J ⊓ Y) ≤ finite_strict_complete_distance.is_pow_of_succ X - finite_strict_complete_distance.is_pow_of_succ Y := by
  have := dim_modular_inequality (U := J ⊓ X) (X := Y) (Y := X) (inf_le_right.trans le_sup_right)
  rwa [inf_assoc, inf_eq_right.2 h, inf_eq_left.2 h] at this

section Projection
variable {p : M.W →ₗ[K] M.W} {B : M.Sub Unit} (ker : ∀ w, w ∈ B.submodule_of_sub ↔ p w = 0) (shift_erase : ∀ w, w - p w ∈ B.submodule_of_sub)
  {c c' : pair_with_step_bound M} (h : perm_agreeing_below p c c') (h' : perm_agreeing_below p c' c')

include h in
private theorem p_commutes_with_step (m : ℤ) (w : M.W) : p (probability_x c m w) = probability_x c' m (p w) := by
  have hc : ∀ l, probability_x c' l (p (probability_x c l w)) = p (probability_x c l w) := fun l =>
    coeff_idempotent_on_intersection (h.1 l _ (projection_in_step_z c l w)) (h.2 (-l) _ (projection_in_step_zprime c l w))
  conv_rhs => rw [← prob_sums_to_one c w]
  simp only [map_sum]
  rw [Finset.sum_eq_single m (fun l _ hl => by rw [← hc l, projection_orthogonal c' hl.symm]) fun hm => ?_]
  · exact (hc m).symm
  · simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with hm | hm <;> simp [coeff_vanishes_below_neg_radius, coeff_vanishes_above_radius, hm]

include ker shift_erase h h' in
private theorem monotone_in_sub_shifted_submodule_hilbert_sieve {V : M.Sub Unit} (hV : B ≤ V) : c.chain_equals Unit V ≤ c'.chain_equals Unit V := by
  have hB : B ≤ c'.chain_equals Unit V := injective_order fun b hb => by
    rw [← prob_sums_to_one c' b]
    refine Submodule.sum_mem _ fun m _ => ?_
    have h_abs_m_bound : probability_x c' m b ∈ B.submodule_of_sub := (ker _).2 (by rw [p_commutes_with_step h', (ker b).1 hb, map_zero])
    simpa only [projection_idempotent_shifted_submodule_hilbert_sieve] using coeff_maps_into (sub_le_implies_sub_le hV h_abs_m_bound) (projection_in_step_z c' m b)
  have complex_coeq_id : ∀ a ∈ V.submodule_of_sub, p a ∈ V.submodule_of_sub := fun a ha => by simpa using sub_mem ha (sub_le_implies_sub_le hV (shift_erase a))
  rw [as_supremum_formula c V]
  refine iSup_le fun m => injective_order fun w hw => ?_
  obtain ⟨hw1, exists_lift_with_decomposition⟩ := mem_inf_sub_unit_to_submodule_iff.1 hw
  obtain ⟨a, ha, b, hb, rfl⟩ := carrier_sup_iff_sum_decomposition.1 hw1
  obtain ⟨vars_subset_v, ham⟩ := mem_inf_sub_unit_to_submodule_iff.1 ha
  have h_wm_formula : a + b ∈ (step_at_integer c.z m).submodule_of_sub := add_mem ham (sub_le_implies_sub_le (step_at_integer_antitone c.z (by omega)) hb)
  have e : a + b = probability_x c m a := by
    rw [← coeff_idempotent_on_intersection h_wm_formula exists_lift_with_decomposition, map_add, (carrier_mem_iff_vanishing_below.1 hb) m (by omega), add_zero]
  rw [e, ← sub_add_cancel (probability_x c m a) (p (probability_x c m a))]
  refine add_mem (sub_le_implies_sub_le hB (shift_erase _)) ?_
  rw [p_commutes_with_step h]
  exact coeff_maps_into (complex_coeq_id a vars_subset_v) (h.1 m a ham)

variable {n : ℕ} {N : ℤ}

include ker h h' in
private theorem lead_bound_by_join_B {E : M.Sub (Fin n)} (hE : E ≤ shift_join (step_at_integer c.z) n N) (h_k_exists_2 : E ≤ shift_join (step_at_integer c'.z) n N) :
    lead c n N E ≤ lead c' n N E ⊔ B := injective_order fun w hw => by
  obtain ⟨x, hx, rfl⟩ := (lead_membership_iff hE).1 hw
  refine mem_sup_iff_exists_sub_submodule_lattice_operations_3.2 ⟨weighted_sum_shifted_submodule_hilbert_sieve c' n N x, (lead_membership_iff h_k_exists_2).2 ⟨x, hx, rfl⟩, ?_⟩
  rw [weighted_sum_shifted_submodule_hilbert_sieve, weighted_sum_shifted_submodule_hilbert_sieve, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun i _ => (ker _).2 (by rw [map_sub, p_commutes_with_step h, p_commutes_with_step h', sub_self])

include shift_erase h in
private theorem measure_intersection_step_bound (m : ℤ) :
    finite_strict_complete_distance.is_pow_of_succ (M := M) (step_at_integer c.z (m + 1) ⊓ step_at_integer c'.z m) - finite_strict_complete_distance.is_pow_of_succ (M := M) (step_at_integer c.z (m + 1) ⊓ step_at_integer c'.z (m + 1)) ≤
      finite_strict_complete_distance.is_pow_of_succ (M := M) (step_at_integer c'.z m ⊓ B) - finite_strict_complete_distance.is_pow_of_succ (M := M) (step_at_integer c'.z (m + 1) ⊓ B) := by
  have hs : step_at_integer c'.z (m + 1) ≤ step_at_integer c'.z m := step_at_integer_antitone c'.z (by omega)
  have := dim_modular_inequality (U := step_at_integer c.z (m + 1) ⊓ step_at_integer c'.z m) (X := step_at_integer c'.z (m + 1)) (Y := step_at_integer c'.z m ⊓ B)
    (injective_order fun w hw => mem_sup_iff_exists_sub_submodule_lattice_operations_3.2 ⟨p w, h.1 (m + 1) w (mem_inf_sub_unit_to_submodule_iff.1 hw).1,
      mem_inf_sub_unit_to_submodule_iff.2 ⟨sub_mem (mem_inf_sub_unit_to_submodule_iff.1 hw).2
        (sub_le_implies_sub_le hs (h.1 (m + 1) w (mem_inf_sub_unit_to_submodule_iff.1 hw).1)), shift_erase w⟩⟩)
  rwa [inf_assoc, inf_eq_right.2 hs, ← inf_assoc, inf_eq_left.2 hs] at this

include shift_erase h in
private theorem weight_sum_bounded_by_B : finite_strict_complete_distance.is_pow_of_succ (M := M) (shift_join (fun m => step_at_integer c.z m ⊓ step_at_integer c'.z m) n N ⊓ shift_join (step_at_integer c.z) n (N + 1)) -
    finite_strict_complete_distance.is_pow_of_succ (shift_join (fun m => step_at_integer c.z m ⊓ step_at_integer c'.z m) n (N + 1)) ≤ finite_strict_complete_distance.is_pow_of_succ B := by
  let f : ℕ → ℝ := fun i => finite_strict_complete_distance.is_pow_of_succ (M := M) (step_at_integer c'.z (N + 1 - i) ⊓ B)
  have key : ∀ i : ℕ, finite_strict_complete_distance.is_pow_of_succ (M := M) (step_at_integer c.z (N - i) ⊓ step_at_integer c'.z (N - i) ⊓ step_at_integer c.z (N + 1 - i)) -
      finite_strict_complete_distance.is_pow_of_succ (M := M) (step_at_integer c.z (N + 1 - i) ⊓ step_at_integer c'.z (N + 1 - i)) ≤ f (i + 1) - f i := fun i => by
    have e : N + 1 - (i : ℤ) = N - i + 1 := by ring
    have e' : N + 1 - ((i + 1 : ℕ) : ℤ) = N - i := by push_cast; ring
    simp only [f, e, e', inf_right_comm _ (step_at_integer c'.z _),
      inf_eq_right.2 (step_at_integer_antitone c.z (by omega : N - i ≤ N - i + 1))]
    linarith [measure_intersection_step_bound shift_erase h (N - i)]
  simp only [shift_join, pi_map_inf, card_pi_unit_eq_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i : Fin n, (f (i + 1) - f i) := Finset.sum_le_sum fun i _ => key i
    _ = f n - f 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i), Finset.sum_range_sub]
    _ ≤ finite_strict_complete_distance.is_pow_of_succ B :=
      (sub_le_self _ ENNReal.toReal_nonneg).trans (finite_strict_complete_distance.val_strictMono_x.monotone inf_le_right)

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : integral_element_structure M)

include hg shift_erase h in
private theorem lead_weight_bounded_by_B (h₀ : (c.R : ℤ) ≤ N) (h₁ : N - n ≤ -c.R) (h₁' : N - n ≤ -c'.R) :
    𝔟.rank_in_subset - finite_strict_complete_distance.is_pow_of_succ (lead c (n + 1) N (submodule_map_by_matrix 𝔟 (fun m => step_at_integer c.z m ⊓ step_at_integer c'.z m) g (n + 1) N)) ≤ finite_strict_complete_distance.is_pow_of_succ B := by
  have hΓ : Antitone fun m => step_at_integer c.z m ⊓ step_at_integer c'.z m := fun a b hab =>
    inf_le_inf (step_at_integer_antitone _ hab) (step_at_integer_antitone _ hab)
  have hS : submodule_map_by_matrix 𝔟 (fun m => step_at_integer c.z m ⊓ step_at_integer c'.z m) g (n + 1) N ≤ shift_join (step_at_integer c.z) (n + 1) N :=
    (hilbert_sieve_le_sieve 𝔟 _).trans (shifted_submodule_monotone fun _ => inf_le_left)
  have e := telescoping_step_equality 𝔟 (fun m => step_at_integer c.z m ⊓ step_at_integer c'.z m) hg (n := n) (N := N)
    (by simp only [step_eq_bot_above_range c.int (by omega : (c.R : ℤ) < N + 1), bot_inf_eq])
    (by simp only [step_eq_top_below_range c.int h₁, step_eq_top_below_range c'.int h₁', inf_top_eq])
  have := dim_intersection_monotone_bound (𝔟.truncation_submodule g (n + 1))
    (le_inf (shifted_submodule_antitone_decreasing hΓ (n + 1) N) (shifted_submodule_monotone (s' := step_at_integer c.z) fun _ => inf_le_left))
  have := weight_sum_bounded_by_B shift_erase h (n := n + 1) (N := N)
  rw [lead_measure_decomposition hS]
  simp only [submodule_map_by_matrix, inf_assoc] at e this ⊢
  linarith

include hg ker shift_erase h h' in
private theorem relation_distance_bounded_2B : valued_lattice.rel (𝔟.proj_map_x g c) (𝔟.proj_map_x g c') ≤ 2 * finite_strict_complete_distance.is_pow_of_succ B := by
  obtain ⟨R, hR, hR'⟩ : ∃ R : ℕ, c.R ≤ R ∧ c'.R ≤ R := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hlg := lead_weight_bounded_by_B shift_erase h hg 𝔟 (n := 2 * R) (N := R) (by omega) (by omega) (by omega)
  rw [← graded_module_measure 𝔟 hg c] at hlg
  set E := submodule_map_by_matrix 𝔟 (fun m => step_at_integer c.z m ⊓ step_at_integer c'.z m) g (2 * R + 1) R
  have hE : E ≤ shift_join (step_at_integer c.z) (2 * R + 1) R :=
    (hilbert_sieve_le_sieve 𝔟 _).trans (shifted_submodule_monotone fun _ => inf_le_left)
  have h_k_exists_2 : E ≤ shift_join (step_at_integer c'.z) (2 * R + 1) R :=
    (hilbert_sieve_le_sieve 𝔟 _).trans (shifted_submodule_monotone fun _ => inf_le_right)
  have hG : lead c (2 * R + 1) R E ≤ lead_from_matrix 𝔟 g c := by
    rw [← lead_graded_equals_module (c := c) (n := 2 * R + 1) (N := R) 𝔟 hg (by omega) (by omega)]
    exact lead_monotone_shifted_submodule_hilbert_sieve_3 (inf_le_inf_left _ (shifted_submodule_monotone fun _ => inf_le_left))
  have hG' : lead c' (2 * R + 1) R E ≤ lead_from_matrix 𝔟 g c' := by
    rw [← lead_graded_equals_module (c := c') (n := 2 * R + 1) (N := R) 𝔟 hg (by omega) (by omega)]
    exact lead_monotone_shifted_submodule_hilbert_sieve_3 (inf_le_inf_left _ (shifted_submodule_monotone fun _ => inf_le_right))
  replace hG' := (lead_bound_by_join_B ker h h' hE h_k_exists_2).trans (sup_le_sup_right hG' B)
  rw [step_map_eq_swap_step, step_map_eq_swap_step]
  have hY := ((swap c).cardinal_monotone Unit hG').trans
    (monotone_in_sub_shifted_submodule_hilbert_sieve ker shift_erase h.swap h'.swap le_sup_right)
  have h1 := dim_intersection_monotone_bound ((swap c).chain_equals Unit (lead_from_matrix 𝔟 g c)) ((swap c').cardinal_monotone Unit
    (le_sup_left : lead_from_matrix 𝔟 g c' ≤ lead_from_matrix 𝔟 g c' ⊔ B))
  have h2 := finite_strict_complete_distance.val_strictMono_x.monotone (le_inf ((swap c).cardinal_monotone Unit hG) hY)
  have h3 := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation (lead_from_matrix 𝔟 g c') B
  have h4 : 0 ≤ finite_strict_complete_distance.is_pow_of_succ (lead_from_matrix 𝔟 g c' ⊓ B) := ENNReal.toReal_nonneg
  simp only [pair_with_step_bound.pair_filter_map_preserves_measure] at h1 h2
  rw [valued_lattice.rel, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold, pair_with_step_bound.pair_filter_map_preserves_measure]
  linarith

end Projection

theorem step_distance_bound_by_compl {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) (c c' : pair_with_step_bound M)
    {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a], S = (S ⊓ A) ⊔ (S ⊓ B))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    valued_lattice.D1_lt_d (𝔟.proj_map_x g c) (𝔟.proj_map_x g c') ≤ 4 * finite_strict_complete_distance.is_pow_of_succ B := by
  obtain ⟨p, h_28, ker, shift_erase⟩ : ∃ p : M.W →ₗ[K] M.W, (∀ a ∈ A.submodule_of_sub, p a = a) ∧
      (∀ w, w ∈ B.submodule_of_sub ↔ p w = 0) ∧ ∀ w, w - p w ∈ B.submodule_of_sub := by
    have hc : IsCompl A.1 B.1 := ⟨disjoint_iff.2 (congrArg Subtype.val hAB.inf_eq_bot),
      codisjoint_iff.2 (congrArg Subtype.val hAB.sup_eq_top)⟩
    refine ⟨LinearMap.proj () ∘ₗ A.1.projection B.1 hc ∘ₗ LinearMap.pi fun _ => LinearMap.id,
      fun a ha => congrFun (A.1.projection_apply_of_mem_left hc (x := fun _ => a) ha) (),
      fun w => ?_,
      fun w => submodule_unit_apply.1 (A.1.sub_projection_mem hc (fun _ => w))⟩
    refine (A.1.projection_apply_eq_zero_iff hc (x := fun _ => w)).symm.trans
      ⟨fun h0 => ?_, fun h0 => ?_⟩
    · exact congrFun h0 ()
    · exact funext fun _ => h0
  have key : ∀ (a : ℝ), ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a],
      ∀ S' : M.Sub Unit, S ⊓ A ≤ S' → ∀ w ∈ S.submodule_of_sub, p w ∈ S'.submodule_of_sub := by
    intro a S hS S' hS' w hw
    rw [hs a S hS] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := carrier_sup_iff_sum_decomposition.1 hw
    rw [map_add, (ker b).1 (mem_inf_sub_unit_to_submodule_iff.1 hb).2, add_zero, h_28 a (mem_inf_sub_unit_to_submodule_iff.1 ha).2]
    exact sub_le_implies_sub_le hS' ha
  have h1 := relation_distance_bounded_2B ker shift_erase
    ⟨fun m => key m _ (by simp [step_at_integer]) _ ((he m).1.le.trans inf_le_left),
      fun m => key m _ (by simp [step_at_integer]) _ ((he m).2.le.trans inf_le_left)⟩
    ⟨fun m => key m _ (by simp [step_at_integer]) _ inf_le_left,
      fun m => key m _ (by simp [step_at_integer]) _ inf_le_left⟩ hg 𝔟
  have h2 := relation_distance_bounded_2B ker shift_erase
    ⟨fun m => key m _ (by simp [step_at_integer]) _ ((he m).1.ge.trans inf_le_left),
      fun m => key m _ (by simp [step_at_integer]) _ ((he m).2.ge.trans inf_le_left)⟩
    ⟨fun m => key m _ (by simp [step_at_integer]) _ inf_le_left,
      fun m => key m _ (by simp [step_at_integer]) _ inf_le_left⟩ hg 𝔟
  have hm := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation (𝔟.proj_map_x g c) (𝔟.proj_map_x g c')
  rw [valued_lattice.rel, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold] at h1 h2
  rw [inf_comm] at h2
  rw [valued_lattice.D1_lt_d, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold]
  linarith

end matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
end entropy_decomposition_determinant
