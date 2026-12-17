import Proofs.composite_algebraic_frame

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
open Set Filter bounded_height_framework.height_bound_conjectures_2.Order group_cocycle_and_valuation_axioms root_continuation_monodromy
open cocycle_weight_difference (reduced_hypotheses_structure)

private theorem injective_beta_from_intervals {a : ℕ → ℝ} {β : ℕ → ℂ} {L t t' : ℕ} (ha : StrictMono a)
    (hβ : ∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) (ht : t < L) (ht' : t' < L) (h : β t = β t') : t = t' := by
  by_contra kernel_nonzero
  rcases Nat.lt_or_gt_of_ne kernel_nonzero with hlt | hlt
  · have h1 := hβ t ht
    have h2 := hβ t' ht'
    rw [h] at h1
    have : a (t + 1) ≤ a t' := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith [h1.2, h2.1]
  · have h1 := hβ t ht
    have h2 := hβ t' ht'
    rw [h] at h1
    have : a (t' + 1) ≤ a t := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith [h1.1, h2.2]

private theorem sym2_covers_vertex (hw : cocycle_action_axioms) {m : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (m + 2) → Sym2 V) (v : V) : ring_like_structure_on_relation ε ∅ v := by
  refine ⟨1, one_pos, ?_⟩
  have hc : involution_of_finset (∅ : Finset (Fin (m + 2))) = 1 := by simp [involution_of_finset, product_eval]
  rw [hc, one_pow]
  exact (hw m V ε v).2.2.1

theorem composite_algebraic_column_fiber_equality : cond_a_f_l_m_n_implies_o := by
  intro forall_transfer type_instance_cocycle_weight_difference_3 cond_a_implies_l_2 cond_implies_m cond_a_d_implies k d n Q u₀ L a β h_k_g_snd
  obtain ⟨O₁, h_gaussian_2, h₁⟩ := cond_a_implies_l_2 k d n Q u₀ L a β h_k_g_snd
  obtain ⟨O₂, h_open_embedding, h₂⟩ := cond_implies_m k d n Q u₀ L a β h_k_g_snd
  obtain ⟨h_transfer_8, witness_exists_6, h₃⟩ := cond_a_d_implies k d n Q u₀ L a β h_k_g_snd
  refine ⟨O₁ ∩ O₂ ∩ h_transfer_8, inter_mem (inter_mem h_gaussian_2 h_open_embedding) witness_exists_6, ?_⟩
  rintro u ⟨⟨hu₁, hu₂⟩, hu₃⟩ col hcol
  obtain ⟨-, hβ, hnorm⟩ := (h₁ u hu₁).2 col hcol
  have h_branch := h₂ u hu₂
  have h_intro_var_45 := h₃ u hu₃
  have hm : Function.Injective (Q.m u) := by
    intro i i' h
    apply u.2.2.2
    show (u.1.2 i).1 = (u.1.2 i').1
    rw [← (Q.point u i).1, ← (Q.point u i').1, h]
  have hp_prime_exists : ∀ p, p ∉ range (Q.j u) → ∃ i, Q.m u i = p := fun p hp => (Q.cover u p).1 hp
  constructor
  · rintro ⟨hN, hinj⟩ p v
    refine type_instance_cocycle_weight_difference_3.sep_preservation d (d + n) (Fin k) (Q.j u) (Q.ε u.def_X) (Q.ε' u) (Q.extend u) (transport_object col p) ?_ ?_ v
    · intro w
      have hw := (hnorm (col p) (hcol.2 p).1).1 (hN _) w
      convert hw using 2
      simp [transport_object]
    · intro p' hp' q' hq' hpj q_pow_ne_zero w hw g hg h_offset_bound
      obtain ⟨i, rfl⟩ := hp_prime_exists p' hpj
      obtain ⟨i', rfl⟩ := hp_prime_exists q' q_pow_ne_zero
      simp only [transport_object, Finset.mem_filter, Finset.mem_univ, true_and] at hp' hq'
      exact congrArg (Q.m u) (hinj (h_branch col (col p) i i' hcol hp' hq' w hw g hg h_offset_bound))
  · intro hgen cubic_diophantine_bound_for_helper_fn
    have hN : u₀.1.sub_equiv_mapped_inductive := by
      intro T
      by_cases hT : ∃ t < L, T = β t
      · obtain ⟨t, ht, rfl⟩ := hT
        refine (hnorm t ht).2 fun w => ?_
        by_cases kernel_nonzero : ∃ i, col (Q.j u i) = t
        · obtain ⟨i, hi⟩ := kernel_nonzero
          obtain ⟨π, σ, -, -, h_normalized_blowup, hπ⟩ :=
            type_instance_cocycle_weight_difference_3.erase d (d + n) (Fin k) (Q.j u) (Q.ε u.def_X) (Q.ε' u) (Q.extend u)
          obtain ⟨N, valuation_bound_submodule_2, hN1⟩ := cubic_diophantine_bound_for_helper_fn (Q.j u i) w
          have hclosed : ring_like_structure_on_relation (Q.ε u.def_X) {i' | Q.j u i' ∈ transport_object col (Q.j u i)} w := by
            refine ⟨N, valuation_bound_submodule_2, ?_⟩
            rw [← h_normalized_blowup, ← map_pow, ((hπ w).1 _).2, hN1, map_one]
          convert hclosed using 2
          simp [transport_object, hi]
        · push Not at kernel_nonzero
          convert sym2_covers_vertex forall_transfer.valuation_subring_conditions_hold.apply_swaps_along_list (Q.ε u.def_X) w using 2
          simp [kernel_nonzero _]
      · push Not at hT
        exact (forall_transfer.h_prop_e k d Q.tomain_prop_structure u₀.1 L a β h_k_g_snd.1).1 T hT
    refine ⟨hN, fun i i' h => ?_⟩
    by_contra kernel_nonzero
    have hε := h_intro_var_45 i i' (hgen hN i) h
    obtain ⟨-, v, -, frame_derivative_formula⟩ := Q.point u i
    have ht : col (Q.m u i) = col (Q.m u i') :=
      injective_beta_from_intervals h_k_g_snd.1.1 h_k_g_snd.1.2.1 (hcol.2 _).1 (hcol.2 _).1
        ((hβ i).trans ((congrArg Prod.fst h).trans (hβ i').symm))
    exact type_instance_cocycle_weight_difference_3.h_diagonal_obstruction (d + n) (Fin k) (Q.ε' u) (transport_object col (Q.m u i)) v (Q.m u i) (by simp [transport_object])
      (Q.m u i') (by simp [transport_object, ht]) (fun e => kernel_nonzero (hm e)) frame_derivative_formula (hε.symm.trans frame_derivative_formula) (cubic_diophantine_bound_for_helper_fn _ v)

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
