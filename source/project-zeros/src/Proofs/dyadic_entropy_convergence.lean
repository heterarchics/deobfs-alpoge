module

public import Proofs.chain_entropy_decomposition
public import Proofs.trivial_character_props
public import Proofs.energy_set_equivalence

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.character_equivalence_chain
variable {I : Finset Nat_index_type} {j : ℕ}

structure dyadic_partition_structure (c : chain_data I) (j : ℕ) (n : Fin c.q → ℕ) where
  e : evaluation_continuity_factorization I j ≃ ∀ i, Fin (n i)
  log : ∀ i, Real.log (n i) = entropy_of_partition (c.Y i.castSucc) I j - entropy_of_partition (c.Y i.succ) I j
  approximation_step_frobenius_approximation_convergence : ∀ m ω ω', ω.approximation_step_frobenius_approximation_convergence (c.Y m) = ω'.approximation_step_frobenius_approximation_convergence (c.Y m) ↔ ∀ i : Fin c.q, m ≤ i.castSucc → e ω i = e ω' i

theorem tendsto_scaled_sum_to_limit (I : Finset Nat_index_type) (Y : tree_node_tree_pullback_submodule Nat_index_type) :
    Tendsto (fun j => entropy_of_partition Y I j / 2 ^ j) atTop (𝓝 (main_entropy_bound_existence I Y)) := by
  obtain ⟨C, hC⟩ := measure_approximation_bound I
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (r := (2 : ℝ)) one_lt_two
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (r := (2 : ℝ)) one_lt_two
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun j : ℕ => C * ((j : ℝ) ^ 1 / 2 ^ j + (j : ℝ) ^ 0 / 2 ^ j))
    (.of_forall fun _ => dist_nonneg) ?_ (by simpa using (h1.add h0).const_mul C)
  filter_upwards [eventually_ge_atTop #I] with j hj
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have e : entropy_of_partition Y I j / 2 ^ j - main_entropy_bound_existence I Y = (entropy_of_partition Y I j - 2 ^ j * main_entropy_bound_existence I Y) / 2 ^ j := by
    field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc _ ≤ C * (j + 1) := hC Y j hj
    _ = _ := by field_simp

theorem existence_naturals_with_log_growth (c : chain_data I) :
    ∃ n : ℕ → Fin c.q → ℕ, (∀ j, #I ≤ j → Nonempty (dyadic_partition_structure c j (n j))) ∧
    ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (c.e i)) := by
  have H : ∀ j, #I ≤ j → ∃ n, Nonempty (dyadic_partition_structure c j n) := fun j hj => by
    obtain ⟨n, e, hl, he⟩ := exists_extension_mod_p_pow hj c.Y c.mono.monotone c.bot.le c.top
    exact ⟨n, ⟨⟨e, hl, he⟩⟩⟩
  choose! n hn using H
  refine ⟨n, hn, fun i => ?_⟩
  refine ((tendsto_scaled_sum_to_limit I (c.Y i.castSucc)).sub (tendsto_scaled_sum_to_limit I (c.Y i.succ))).congr' ?_
  filter_upwards [eventually_ge_atTop #I] with j hj
  obtain ⟨R⟩ := hn j hj
  rw [R.log, sub_div]

private theorem dirac_zero_eq_zero {a w : ℝ} (h : a = 0) : (!₂[a * w, 0] : euclidean_plane) = 0 := by
  subst h
  ext i
  fin_cases i <;> simp

private theorem binary_vector_in_convex_hull {S : Set euclidean_plane} {a b w : ℝ} (h0 : 0 ∈ S) (hb : !₂[b * w, 0] ∈ S)
    (ha : 0 ≤ a) (hab : a ≤ b) : !₂[a * w, 0] ∈ convexHull ℝ S := by
  rcases (ha.trans hab).eq_or_lt with corollary_Q | corollary_Q
  · obtain rfl : a = 0 := le_antisymm (corollary_Q ▸ hab) ha
    rw [dirac_zero_eq_zero rfl]
    exact subset_convexHull ℝ S h0
  · have := (convex_convexHull ℝ S).smul_mem_of_zero_mem (subset_convexHull ℝ S h0)
      (subset_convexHull ℝ S hb) (t := a / b) ⟨div_nonneg ha corollary_Q.le, div_le_one_of_le₀ hab corollary_Q.le⟩
    convert this using 1
    ext i
    fin_cases i <;> simp
    field_simp

namespace dyadic_partition_structure
variable {c : chain_data I} {n : Fin c.q → ℕ} (R : dyadic_partition_structure c j n) {x : path_x Nat_index_type} {ξ : Fin c.q → ℝ}
include R

theorem as_partial_log_sum (m : Fin (c.q + 1)) :
    entropy_of_partition (c.Y m) I j = ∑ i : Fin c.q, if m ≤ i.castSucc then Real.log (n i) else 0 := by
  refine Fin.reverseInduction ?_ (fun k ih => ?_) m
  · rw [c.top, top_element_measure_zero]
    exact (Finset.sum_eq_zero fun i _ => by simp [not_le.2 (Fin.castSucc_lt_last i)]).symm
  · have hk : Real.log (n k) = ∑ i, if i = k then Real.log (n i) else 0 := by simp
    rw [show entropy_of_partition (c.Y k.castSucc) I j = entropy_of_partition (c.Y k.succ) I j + Real.log (n k) by
      linarith [R.log k], ih, hk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.succ_le_castSucc_iff, Fin.castSucc_le_castSucc_iff]
    rcases lt_trichotomy k i with h | rfl | h
    · simp [h, h.le, h.ne']
    · simp
    · simp [not_le.2 h, not_lt.2 h.le, h.ne]

theorem as_weighted_log_sum (h : c.chain_threshold_structure x ξ) : weighted_integral x I j = log_ratio_expr j / 2 * ∑ i, ξ i * Real.log (n i) := by
  have key : ∀ t ∈ Set.Ioi (0 : ℝ),
      entropy_of_partition (x t) I j = ∑ i, (Set.Iic (ξ i)).indicator (fun _ => Real.log (n i)) t := by
    intro t ht
    obtain ⟨m, hm, hmi⟩ := h.eq t ht
    rw [hm, R.as_partial_log_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Set.indicator, Set.mem_Iic, hmi]
  rw [weighted_integral, setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
      Real.volume_real_Ioc_of_le (h.nonneg i), smul_eq_mul, sub_zero]
  · intro i _
    rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
    exact integrableOn_const measure_Ioc_lt_top.ne

theorem property_under_hypothesis_entropy_log_sum_identities_2 (h : c.chain_threshold_structure x ξ) (hx : x.is_admissible_path_admissible_path_inner_product) : ((multi_index_state_construction n j ξ).preimage_2 R.e).structure_dominance_transitive_closure (canonical_energy_state I j x) := by
  have key : ∀ i, ξ i = 0 ∨ ξ i ∈ common_energy_set_of_element x := fun i =>
    (h.nonneg i).eq_or_lt.imp Eq.symm (h.positive_coefficient_in_support_set (x_has_min_set hx))
  refine ((fin_seq n j ξ).preimage_2 R.e).g_S_bound (option_rec I j x (common_energy_set_of_element x)) ?_ ?_ ?_
  · rintro (_ | i)
    · exact .inl rfl
    · rcases key i with h0 | hm
      · exact .inl (dirac_zero_eq_zero h0)
      · exact .inr ⟨some ⟨ξ i, hm⟩, rfl⟩
  · show -(log_ratio_expr j / 2 * ∑ i, ξ i * Real.log (n i)) ≤ -weighted_integral x I j
    rw [R.as_weighted_log_sum h]
  · rintro (_ | i) ω ω' hω
    · exact congrArg R.e (hω none rfl)
    · rcases key i with h0 | hm
      · exact congrArg (R.e · i) (hω none (dirac_zero_eq_zero h0).symm)
      · obtain ⟨m, hm', hmi⟩ := h.eq (ξ i) ((x_has_min_set hx).1 _ hm)
        refine (R.approximation_step_frobenius_approximation_convergence m ω ω').1 ?_ i ((hmi i).2 le_rfl)
        have e := hω (some ⟨ξ i, hm⟩) rfl
        rw [← hm']
        exact e

theorem property_under_hypothesis_entropy_log_sum_identities_3 (h : c.chain_threshold_structure x ξ) : (canonical_energy_state I j x).is_fiber_refinement ((multi_index_state_construction n j ξ).preimage_2 R.e) := by
  classical
  have hb := min_set_subset h.positive_coefficients_form_support_set
  let M : common_energy_set_of_element x × Fin c.q → Type := fun p => Option (Fin (n p.2))
  let approximation_step_frobenius_approximation_convergence : ∀ p, evaluation_continuity_factorization I j → M p := fun p ω => some (R.e ω p.2)
  let q : common_energy_set_of_element x × Fin c.q → euclidean_plane := fun p => !₂[min (p.1 : ℝ) (ξ p.2) * log_ratio_expr j, 0]
  refine ⟨common_energy_set_of_element x × Fin c.q, inferInstance, M, inferInstance, approximation_step_frobenius_approximation_convergence, q, ?_, fun p => ?_⟩
  · refine (option_rec I j x (common_energy_set_of_element x)).g_S_bound (((fin_seq n j ξ).preimage_2 R.e).pi_map_x M approximation_step_frobenius_approximation_convergence q) ?_ ?_ ?_
    · rintro (_ | ⟨t, ht⟩)
      · exact .inl rfl
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (hb ht)).1
        refine .inr ⟨.inr (⟨_, ht⟩, i), ?_⟩
        show (!₂[min (ξ i) (ξ i) * log_ratio_expr j, 0] : euclidean_plane) = !₂[ξ i * log_ratio_expr j, 0]
        rw [min_self]
    · show -weighted_integral x I j ≤ -(log_ratio_expr j / 2 * ∑ i, ξ i * Real.log (n i))
      rw [R.as_weighted_log_sum h]
    · rintro (_ | ⟨t, ht⟩) ω ω' hω
      · exact R.e.injective (hω (.inl none) rfl)
      · obtain ⟨m, hm, hmi⟩ := h.eq t (Finset.mem_filter.1 (hb ht)).2
        show ω.approximation_step_frobenius_approximation_convergence (x t) = ω'.approximation_step_frobenius_approximation_convergence (x t)
        rw [hm, R.approximation_step_frobenius_approximation_convergence]
        intro i hi
        refine Option.some_injective _ (hω (.inr (⟨t, ht⟩, i)) ?_)
        show (!₂[min t (ξ i) * log_ratio_expr j, 0] : euclidean_plane) = !₂[t * log_ratio_expr j, 0]
        rw [min_eq_left ((hmi i).1 hi)]
  · obtain ⟨⟨t, ht⟩, i⟩ := p
    refine ⟨{none, some i}, fun
      | none => fun z => some (z i)
      | some i' => fun z => if hi : i' = i then some (hi ▸ z) else none, ?_, ?_⟩
    · exact binary_vector_in_convex_hull ⟨none, .inl rfl, rfl⟩ ⟨some i, .inr rfl, rfl⟩
        (le_min (Finset.mem_filter.1 (hb ht)).2.le (h.nonneg i)) (min_le_right _ _)
    · intro ω z hz l hl
      obtain rfl := ((fin_seq n j ξ).preimage_2 R.e).eval_ne_zero hz
      rcases hl with rfl | rfl
      · rfl
      · show (if hi : i = i then some (hi ▸ R.e ω i) else none) = some (R.e ω i)
        simp

theorem T_r_injective (h : c.chain_threshold_structure x ξ) (hx : x.is_admissible_path_admissible_path_inner_product) : equivalent_characters (canonical_energy_state I j x) ((multi_index_state_construction n j ξ).preimage_2 R.e) := by
  exact ⟨R.property_under_hypothesis_entropy_log_sum_identities_3 h, (R.property_under_hypothesis_entropy_log_sum_identities_2 h hx).implies_indexed_norm_entropy_fiber_4⟩

end dyadic_partition_structure

section glue
variable {q q' : ℕ}

def fin_sum_concat {α : Type} (f : Fin q → α) (g : Fin q' → α) (i : Fin (q + q')) : α :=
  Sum.elim f g (finSumFinEquiv.symm i)

theorem fin_sum_concat_commutes {α : Type} (f : Fin q → α) (g : Fin q' → α) (p : Fin q ⊕ Fin q') :
    fin_sum_concat f g (finSumFinEquiv p) = Sum.elim f g p := by
  simp [fin_sum_concat]

theorem smul_sum_fin_equiv (y : ℝ) (f : Fin q → ℝ) (g : Fin q' → ℝ) :
    y • fin_sum_concat f g = fin_sum_concat (y • f) (y • g) := by
  funext i
  simp only [fin_sum_concat, Pi.smul_apply]
  cases finSumFinEquiv.symm i <;> rfl

theorem sum_split_fin_sum_fin_equiv (φ : Fin (q + q') → ℝ) :
    ∑ i, φ i = ∑ a, φ (finSumFinEquiv (.inl a)) + ∑ b, φ (finSumFinEquiv (.inr b)) := by
  exact (finSumFinEquiv.sum_comp φ).symm.trans (Fintype.sum_sum_type _)

variable (n : Fin q → ℕ) (n' : Fin q' → ℕ)

def piSigma_equiv_prod : ((∀ i, Fin (n i)) × ∀ i, Fin (n' i)) ≃ ∀ i, Fin (fin_sum_concat n n' i) :=
  (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm.trans
    (Equiv.piCongrLeft' _ finSumFinEquiv)

theorem pi_sum_fin_equiv_eq_iff (ω ω' : (∀ i, Fin (n i)) × ∀ i, Fin (n' i)) (i : Fin (q + q')) :
    piSigma_equiv_prod n n' ω i = piSigma_equiv_prod n n' ω' i ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) (finSumFinEquiv.symm i) := by
  change (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω (finSumFinEquiv.symm i) =
    (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω' (finSumFinEquiv.symm i) ↔ _
  generalize finSumFinEquiv.symm i = p
  cases p <;> exact Iff.rfl

theorem mul_eqv_sum_pi_reindex (j : ℕ) (ξ : Fin q → ℝ) (index_map_x : Fin q' → ℝ) :
    ((multi_index_state_construction n j ξ).mul (multi_index_state_construction n' j index_map_x)).Eqv
      ((multi_index_state_construction (fin_sum_concat n n') j (fin_sum_concat ξ index_map_x)).preimage_2 (piSigma_equiv_prod n n')) := by
  have hd := (fin_seq n j ξ).mul (fin_seq n' j index_map_x)
  have hg := (fin_seq (fin_sum_concat n n') j (fin_sum_concat ξ index_map_x)).preimage_2 (piSigma_equiv_prod n n')
  have kronecker_delta_index : ((multi_index_state_construction n j ξ).mul (multi_index_state_construction n' j index_map_x)).kronecker_delta_index =
      ((multi_index_state_construction (fin_sum_concat n n') j (fin_sum_concat ξ index_map_x)).preimage_2 (piSigma_equiv_prod n n')).kronecker_delta_index := by
    simp only [multi_index_state_construction, weighted_family.mul, weighted_family.preimage_2, sum_split_fin_sum_fin_equiv, fin_sum_concat_commutes, Sum.elim_inl, Sum.elim_inr]
    ring
  have pl : ∀ p, (!₂[fin_sum_concat ξ index_map_x (finSumFinEquiv p) * log_ratio_expr j, 0] : euclidean_plane) =
      !₂[Sum.elim ξ index_map_x p * log_ratio_expr j, 0] := fun p => by rw [fin_sum_concat_commutes]
  have g : ∀ p ω ω', piSigma_equiv_prod n n' ω (finSumFinEquiv p) = piSigma_equiv_prod n n' ω' (finSumFinEquiv p) ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) p := fun p ω ω' => by
    rw [pi_sum_fin_equiv_eq_iff, Equiv.symm_apply_apply]
  refine ⟨hd.g_S_bound hg ?_ kronecker_delta_index.le ?_, hg.g_S_bound hd ?_ kronecker_delta_index.ge ?_⟩
  · rintro ((_ | a) | (_ | b))
    exacts [.inl rfl, .inr ⟨some (finSumFinEquiv (.inl a)), pl (.inl a)⟩, .inl rfl,
      .inr ⟨some (finSumFinEquiv (.inr b)), pl (.inr b)⟩]
  · rintro ((_ | a) | (_ | b)) ω ω' hω
    exacts [congrArg Prod.fst ((piSigma_equiv_prod n n').injective (hω none rfl)),
      (g (.inl a) ω ω').1 (hω (some (finSumFinEquiv (.inl a))) (pl (.inl a))),
      congrArg Prod.snd ((piSigma_equiv_prod n n').injective (hω none rfl)),
      (g (.inr b) ω ω').1 (hω (some (finSumFinEquiv (.inr b))) (pl (.inr b)))]
  · rintro (_ | i)
    · exact .inl rfl
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
      exacts [.inr ⟨.inl (some a), (pl (.inl a)).symm⟩, .inr ⟨.inr (some b), (pl (.inr b)).symm⟩]
  · rintro (_ | i) ω ω' hω
    · exact congrArg (piSigma_equiv_prod n n') (Prod.ext (hω (.inl none) rfl) (hω (.inr none) rfl))
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
      exacts [(g _ ω ω').2 (hω (.inl (some a)) (pl (.inl a)).symm),
        (g _ ω ω').2 (hω (.inr (some b)) (pl (.inr b)).symm)]

end glue

theorem dyadic_partition_structure.exists_mul_eqv_combined_reindex {I' : Finset Nat_index_type} {c : chain_data I} {c' : chain_data I'} {n : Fin c.q → ℕ}
    {n' : Fin c'.q → ℕ}
    (R : dyadic_partition_structure c j n) (R' : dyadic_partition_structure c' j n') {x x' : path_x Nat_index_type} {ξ : Fin c.q → ℝ} {index_map_x : Fin c'.q → ℝ}
    (h : c.chain_threshold_structure x ξ) (h' : c'.chain_threshold_structure x' index_map_x) (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) :
    ∃ e, equivalent_characters ((canonical_energy_state I j x).mul (canonical_energy_state I' j x')) e ∧
      equivalent_characters e ((multi_index_state_construction (fin_sum_concat n n') j (fin_sum_concat ξ index_map_x)).preimage_2
        ((R.e.prodCongr R'.e).trans (piSigma_equiv_prod n n'))) := by
  refine ⟨_, (R.T_r_injective h hx).mul (R'.T_r_injective h' hx'), ?_⟩
  have H := mul_eqv_sum_pi_reindex n n' j ξ index_map_x
  exact ⟨(H.1.preimage_2 (Prod.map R.e R'.e)).implies_indexed_norm_entropy_fiber_4, (H.2.preimage_2 (Prod.map R.e R'.e)).implies_indexed_norm_entropy_fiber_4⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.character_equivalence_chain
