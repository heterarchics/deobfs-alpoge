module

public import Proofs.chain_weight_antitone
public import Proofs.trivial_character_props
public import Proofs.canonical_energy_state

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.character_equivalence_chain
variable {I : Finset Nat_index_type} {j : ℕ}

structure dyadic_partition_structure (c : chain_data I) (j : ℕ) (n : Fin c.q → ℕ) where
  e : evaluation_continuity_factorization I j ≃ ∀ i, Fin (n i)
  log : ∀ i, Real.log (n i) = entropy_of_partition (c.Y i.castSucc) I j - entropy_of_partition (c.Y i.succ) I j
  approximation_step_frobenius_approximation_convergence : ∀ m ω ω', ω.approximation_step_frobenius_approximation_convergence (c.Y m) = ω'.approximation_step_frobenius_approximation_convergence (c.Y m) ↔ ∀ i : Fin c.q, m ≤ i.castSucc → e ω i = e ω' i

theorem dyadic_limit_convergence (I : Finset Nat_index_type) (Y : tree_node_tree_pullback_submodule Nat_index_type) :
    Tendsto (fun j => entropy_of_partition Y I j / 2 ^ j) atTop (𝓝 (entropy_entropy_decomposition_determinant I Y)) := by
  obtain ⟨C, hC⟩ := approximation_bound_indexed_norm_entropy_fiber I
  have hlim : Tendsto (fun j : ℕ => C * ((j + 1) / 2 ^ j : ℝ)) atTop (𝓝 0) := by
    have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))
    have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 (one_lt_two (α := ℝ))
    simpa [add_div] using (h₁.add h₀).const_mul C
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop #I] with j hj
  have hpos : (0 : ℝ) < 2 ^ j := by positivity
  rw [Real.dist_eq, ← mul_div_assoc, le_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul,
    div_mul_cancel₀ _ hpos.ne', mul_comm (entropy_entropy_decomposition_determinant I Y)]
  exact hC Y j hj

theorem exists_dyadic_partition_with_log_limit (c : chain_data I) : ∃ n : ℕ → Fin c.q → ℕ, (∀ j, #I ≤ j → Nonempty (dyadic_partition_structure c j (n j))) ∧
    ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (c.e i)) := by
  have key : ∀ j, ∃ n : Fin c.q → ℕ, #I ≤ j → Nonempty (dyadic_partition_structure c j n) := fun j => by
    by_cases hj : #I ≤ j
    · obtain ⟨n, e, h₁, h₂⟩ := chain_factorization hj c.Y c.mono.monotone c.bot.le c.top
      exact ⟨n, fun _ => ⟨⟨e, h₁, h₂⟩⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose n hn using key
  refine ⟨n, hn, fun i => ((dyadic_limit_convergence I _).sub (dyadic_limit_convergence I _)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop #I] with j hj
  obtain ⟨R⟩ := hn j hj
  rw [R.log, sub_div]

private theorem scaled_point_in_convex_hull {S : Set euclidean_plane} {a b w : ℝ} (h0 : 0 ∈ S) (hb : !₂[b * w, 0] ∈ S) (ha : 0 ≤ a)
    (hab : a ≤ b) : !₂[a * w, 0] ∈ convexHull ℝ S := by
  have h := (convex_convexHull ℝ S).smul_mem_of_zero_mem (subset_convexHull ℝ S h0) (subset_convexHull ℝ S hb)
    (t := a / b) ⟨div_nonneg ha (ha.trans hab), div_le_one_of_le₀ hab (ha.trans hab)⟩
  have hmul : a / b * b = a := by
    rcases eq_or_ne b 0 with rfl | hb
    · rw [mul_zero, le_antisymm hab ha]
    · exact div_mul_cancel₀ a hb
  convert h using 1
  ext i
  fin_cases i <;> simp [← mul_assoc, hmul]

private theorem path_zero_segment_vanishes {a w : ℝ} (h : a = 0) : (!₂[a * w, 0] : euclidean_plane) = 0 := by
  ext i
  fin_cases i <;> simp [h]

namespace dyadic_partition_structure
variable {c : chain_data I} {n : Fin c.q → ℕ} (R : dyadic_partition_structure c j n) {x : path_x Nat_index_type} {ξ : Fin c.q → ℝ}
include R

theorem Y_eval_as_log_sum (m : Fin (c.q + 1)) :
    entropy_of_partition (c.Y m) I j = ∑ i : Fin c.q, if m ≤ i.castSucc then Real.log (n i) else 0 := by
  induction m using Fin.reverseInduction with
  | last =>
    rw [c.top, top_is_zero_indexed_norm_entropy_fiber]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right (Fin.castSucc_lt_last i).not_ge).symm
  | cast k ih =>
    have split : ∀ i : Fin c.q, (if k.castSucc ≤ i.castSucc then Real.log (n i) else 0) =
        (if i = k then Real.log (n i) else 0) + if k.succ ≤ i.castSucc then Real.log (n i) else 0 := fun i => by
      simp only [Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl fun i _ => split i, Finset.sum_add_distrib, ← ih, Finset.sum_ite_eq' univ k,
      ite_eq_left (mem_univ k), R.log, sub_add_cancel]

theorem transform_kernel_integral_formula (h : c.chain_threshold_structure x ξ) : scaled_entropy_integral x I j = eval_option_pl_u j / 2 * ∑ i, ξ i * Real.log (n i) := by
  have key : ∀ t ∈ Set.Ioi (0 : ℝ), entropy_of_partition (x t) I j =
      ∑ i, (Set.Iic (ξ i)).indicator (fun _ => Real.log (n i)) t := fun t ht => by
    obtain ⟨m, hm, hi⟩ := h.eq t ht
    rw [hm, R.Y_eval_as_log_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [hi, Set.indicator_apply, Set.mem_Iic]
  have hint : ∀ i, Integrable ((Set.Iic (ξ i)).indicator fun _ => Real.log (n i))
      (volume.restrict (Set.Ioi (0 : ℝ))) := fun i => by
    rw [integrable_indicator_iff measurableSet_Iic]
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi]
    exact measure_Ioc_lt_top.ne
  rw [scaled_entropy_integral, setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum _ fun i _ => hint i]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc_of_le (h.nonneg i), sub_zero, smul_eq_mul]

theorem holds_entropy_log_sum_identities_2 (h : c.chain_threshold_structure x ξ) (hx : x.is_admissible_path_admissible_path_inner_product) : ((multi_index_state_construction n j ξ).reindex_T R.e).structure_dominance_transitive_closure (canonical_energy_state I j x) := by
  have hmem : ∀ i, ξ i ≠ 0 → ξ i ∈ common_energy_set_of_element x := fun i hi =>
    h.step_repr_positive_coeff_in_support_set (opaque_theorem_3 hx) ((h.nonneg i).lt_of_ne' hi)
  refine ((trivial_character_nat_construction n j ξ).reindex_T R.e).mapped_sub (has_property_one I j x (common_energy_set_of_element x)) ?_ (neg_le_neg (R.transform_kernel_integral_formula h).le) ?_
  · rintro (_ | i)
    · exact .inl rfl
    · by_cases hi : ξ i = 0
      · exact .inl (path_zero_segment_vanishes hi)
      · exact .inr ⟨some ⟨ξ i, hmem i hi⟩, rfl⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg R.e (hω none rfl)
    · by_cases hi : ξ i = 0
      · exact congrArg (R.e · i) (hω none (path_zero_segment_vanishes hi).symm)
      · obtain ⟨m, hm, hle⟩ := h.eq (ξ i) ((h.nonneg i).lt_of_ne' hi)
        have almost_every : ω.approximation_step_frobenius_approximation_convergence (x (ξ i)) = ω'.approximation_step_frobenius_approximation_convergence (x (ξ i)) := hω (some ⟨ξ i, hmem i hi⟩) rfl
        rw [hm] at almost_every
        exact (R.approximation_step_frobenius_approximation_convergence m ω ω').1 almost_every i ((hle i).2 le_rfl)

theorem holds_entropy_log_sum_identities_3 (h : c.chain_threshold_structure x ξ) : (canonical_energy_state I j x).refinement_with_convex_hull_condition ((multi_index_state_construction n j ξ).reindex_T R.e) := by
  classical
  have energy_set_pos : ∀ t ∈ common_energy_set_of_element x, 0 < t ∧ ∃ i, ξ i = t := fun t ht => by
    have := mem_filter.1 (minimal_set_subset h.step_repr_positive_coefficients_in_support ht)
    exact ⟨this.2, by simpa using this.1⟩
  refine ⟨common_energy_set_of_element x × Fin c.q, inferInstance, fun p => Option (Fin (n p.2)), inferInstance,
    fun p ω => some (R.e ω p.2), fun p => !₂[min (p.1 : ℝ) (ξ p.2) * eval_option_pl_u j, 0], ?_, ?_⟩
  · refine (has_property_one I j x (common_energy_set_of_element x)).mapped_sub (((trivial_character_nat_construction n j ξ).reindex_T R.e).tensor_preserves _ _ _) ?_
      (neg_le_neg (R.transform_kernel_integral_formula h).ge) ?_
    · rintro (_ | t)
      · exact .inl rfl
      · obtain ⟨i, hi⟩ := (energy_set_pos t t.2).2
        exact .inr ⟨.inl (some i), congrArg (fun s => (!₂[s * eval_option_pl_u j, 0] : euclidean_plane)) hi⟩
    · rintro (_ | t) ω ω' hω
      · exact R.e.injective (hω (.inl none) rfl)
      · obtain ⟨m, hm, hle⟩ := h.eq t (energy_set_pos t t.2).1
        change ω.approximation_step_frobenius_approximation_convergence (x t) = ω'.approximation_step_frobenius_approximation_convergence (x t)
        rw [hm, R.approximation_step_frobenius_approximation_convergence]
        exact fun i hi => Option.some.inj (hω (.inr (t, i))
          (congrArg (fun s => (!₂[s * eval_option_pl_u j, 0] : euclidean_plane)) (min_eq_left ((hle i).1 hi))))
  · rintro ⟨t, i⟩
    refine ⟨{none, some i}, Option.rec (fun ω => some (ω i)) fun i' a => if e : i' = i then some (e ▸ a) else none,
      scaled_point_in_convex_hull ⟨none, .inl rfl, rfl⟩ ⟨some i, .inr rfl, rfl⟩
        (le_min (energy_set_pos t t.2).1.le (h.nonneg i)) (min_le_right _ _), fun ω z hz => ?_⟩
    rw [((trivial_character_nat_construction n j ξ).reindex_T R.e).trivial_character_support hz]
    rintro _ (rfl | rfl)
    · rfl
    · exact dite_eq_left rfl

theorem T_r_determine_point (h : c.chain_threshold_structure x ξ) (hx : x.is_admissible_path_admissible_path_inner_product) : equivalent_characters (canonical_energy_state I j x) ((multi_index_state_construction n j ξ).reindex_T R.e) :=
  ⟨R.holds_entropy_log_sum_identities_3 h, (R.holds_entropy_log_sum_identities_2 h hx).implies_indexed_norm_entropy_fiber_2⟩

end dyadic_partition_structure

section glue
variable {q q' : ℕ}

def piSum_of_families {α : Type} (f : Fin q → α) (g : Fin q' → α) (i : Fin (q + q')) : α := Sum.elim f g (finSumFinEquiv.symm i)

theorem fin_sum_fin_concat_equiv {α : Type} (f : Fin q → α) (g : Fin q' → α) (p : Fin q ⊕ Fin q') :
    piSum_of_families f g (finSumFinEquiv p) = Sum.elim f g p := by rw [piSum_of_families, Equiv.symm_apply_apply]

theorem fin_sum_fin_concat_smul (y : ℝ) (f : Fin q → ℝ) (g : Fin q' → ℝ) : y • piSum_of_families f g = piSum_of_families (y • f) (y • g) := by
  funext i
  obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [Pi.smul_apply, fin_sum_fin_concat_equiv] <;> rfl

theorem sum_split_fin_sum_fin (φ : Fin (q + q') → ℝ) :
    ∑ i, φ i = ∑ a, φ (finSumFinEquiv (.inl a)) + ∑ b, φ (finSumFinEquiv (.inr b)) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]

variable (n : Fin q → ℕ) (n' : Fin q' → ℕ)

def pi_sum_fin_equiv : ((∀ i, Fin (n i)) × ∀ i, Fin (n' i)) ≃ ∀ i, Fin (piSum_of_families n n' i) :=
  (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm.trans (Equiv.piCongrLeft' _ finSumFinEquiv)

theorem pi_sum_fin_equiv_eq_iff (ω ω' : (∀ i, Fin (n i)) × ∀ i, Fin (n' i)) (i : Fin (q + q')) :
    pi_sum_fin_equiv n n' ω i = pi_sum_fin_equiv n n' ω' i ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) (finSumFinEquiv.symm i) := by
  change (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω (finSumFinEquiv.symm i) =
    (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω' (finSumFinEquiv.symm i) ↔ _
  generalize finSumFinEquiv.symm i = p
  cases p <;> exact Iff.rfl

theorem mul_equiv (j : ℕ) (ξ : Fin q → ℝ) (index_map_x : Fin q' → ℝ) :
    ((multi_index_state_construction n j ξ).mul (multi_index_state_construction n' j index_map_x)).Eqv ((multi_index_state_construction (piSum_of_families n n') j (piSum_of_families ξ index_map_x)).reindex_T (pi_sum_fin_equiv n n')) := by
  have h₁ := (trivial_character_nat_construction n j ξ).mul (trivial_character_nat_construction n' j index_map_x)
  have h₂ := (trivial_character_nat_construction (piSum_of_families n n') j (piSum_of_families ξ index_map_x)).reindex_T (pi_sum_fin_equiv n n')
  have hw : ((multi_index_state_construction n j ξ).mul (multi_index_state_construction n' j index_map_x)).kronecker_delta_index = (multi_index_state_construction (piSum_of_families n n') j (piSum_of_families ξ index_map_x)).kronecker_delta_index := by
    simp only [weighted_family.mul, multi_index_state_construction, sum_split_fin_sum_fin (q := q) (q' := q'), fin_sum_fin_concat_equiv, Sum.elim_inl, Sum.elim_inr]
    ring
  have hd : ∀ p, ((multi_index_state_construction (piSum_of_families n n') j (piSum_of_families ξ index_map_x)).reindex_T (pi_sum_fin_equiv n n')).d (some (finSumFinEquiv p)) =
      ((multi_index_state_construction n j ξ).mul (multi_index_state_construction n' j index_map_x)).d (p.map some some) := fun p => by
    change (!₂[piSum_of_families ξ index_map_x (finSumFinEquiv p) * eval_option_pl_u j, 0] : euclidean_plane) = _
    rw [fin_sum_fin_concat_equiv]
    cases p <;> rfl
  refine ⟨h₁.mapped_sub h₂ ?_ hw.le ?_, h₂.mapped_sub h₁ ?_ hw.ge ?_⟩
  · rintro ((_ | a) | (_ | b))
    exacts [.inl rfl, .inr ⟨_, hd (.inl a)⟩, .inl rfl, .inr ⟨_, hd (.inr b)⟩]
  · rintro ((_ | a) | (_ | b)) ω ω' hω
    · exact congrArg Prod.fst ((pi_sum_fin_equiv n n').injective (hω none rfl))
    · have := (pi_sum_fin_equiv_eq_iff n n' ω ω' _).1 (hω _ (hd (.inl a)))
      rwa [Equiv.symm_apply_apply] at this
    · exact congrArg Prod.snd ((pi_sum_fin_equiv n n').injective (hω none rfl))
    · have := (pi_sum_fin_equiv_eq_iff n n' ω ω' _).1 (hω _ (hd (.inr b)))
      rwa [Equiv.symm_apply_apply] at this
  · rintro (_ | i)
    · exact .inl rfl
    · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
      exact .inr ⟨_, (hd p).symm⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg (pi_sum_fin_equiv n n') (Prod.ext (hω (.inl none) rfl) (hω (.inr none) rfl))
    · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
      refine (pi_sum_fin_equiv_eq_iff n n' ω ω' _).2 ?_
      rw [Equiv.symm_apply_apply]
      have := hω _ (hd p).symm
      cases p <;> exact this

end glue

theorem dyadic_partition_structure.mul_product_character_equivalence_chain {I' : Finset Nat_index_type} {c : chain_data I} {c' : chain_data I'} {n : Fin c.q → ℕ} {n' : Fin c'.q → ℕ}
    (R : dyadic_partition_structure c j n) (R' : dyadic_partition_structure c' j n') {x x' : path_x Nat_index_type} {ξ : Fin c.q → ℝ} {index_map_x : Fin c'.q → ℝ}
    (h : c.chain_threshold_structure x ξ) (h' : c'.chain_threshold_structure x' index_map_x) (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) :
    ∃ e, equivalent_characters ((canonical_energy_state I j x).mul (canonical_energy_state I' j x')) e ∧
      equivalent_characters e ((multi_index_state_construction (piSum_of_families n n') j (piSum_of_families ξ index_map_x)).reindex_T ((R.e.prodCongr R'.e).trans (pi_sum_fin_equiv n n'))) :=
  ⟨_, (R.T_r_determine_point h hx).mul (R'.T_r_determine_point h' hx'), ((mul_equiv n n' j ξ index_map_x).1.reindex_T (R.e.prodCongr R'.e)).implies_indexed_norm_entropy_fiber_2,
    ((mul_equiv n n' j ξ index_map_x).2.reindex_T (R.e.prodCongr R'.e)).implies_indexed_norm_entropy_fiber_2⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.character_equivalence_chain
