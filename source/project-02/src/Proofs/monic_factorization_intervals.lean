import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.monic_factorization_intervals
open _root_.bounded_height_framework.height_bound_conjectures_2.Order _root_.bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms Complex

variable {k d : ℕ}

private theorem interval_index_uniqueness_monic_factorization_intervals {a : ℕ → ℝ} (ha : StrictMono a) {m n : ℕ} {x : ℝ}
    (hm : x ∈ Ioo (a m) (a (m + 1))) (hn : x ∈ Ioo (a n) (a (n + 1))) : m = n := by
  by_contra kernel_nonzero
  rcases lt_or_gt_of_ne kernel_nonzero with h | h
  · have : a (m + 1) ≤ a n := ha.monotone (by omega)
    linarith [hm.2, hn.1]
  · have : a (n + 1) ≤ a m := ha.monotone (by omega)
    linarith [hm.1, hn.2]

private theorem monic_polynomial_splits {n : ℕ} {p : ℂ[X]} (h_nat_degree_bound_3 : p.Monic) (total_coeff_degree : p.natDegree = n) :
    ∃ y : Fin n → ℂ, p = ∏ i, (X - C (y i)) := by
  have hcard : p.roots.toList.length = n := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, total_coeff_degree]
  refine ⟨fun i => p.roots.toList[(i : ℕ)]'(by rw [hcard]; exact i.2), ?_⟩
  have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_nat_degree_bound_3
    IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← h1, ← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe,
    ← Fin.prod_univ_getElem]
  rw [← Fin.prod_congr' _ (by simp [hcard] : n = _)]
  simp [List.getElem_map]

private theorem root_of_split_product {n : ℕ} {y : Fin n → ℂ} {z : ℂ}
    (hz : (∏ i, (X - C (y i))).IsRoot z) : ∃ j, z = y j := by
  rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨j, -, hj⟩ := hz
  exact ⟨j, by simpa [sub_eq_zero] using hj⟩

theorem real_part_interval_characterization (root_continuity_axiom_2 : root_continuity_axiom) (Q : main_prop_structure k (d + 2)) (u : ℂ → integral_data k (d + 2)) (L : ℕ)
    (a : ℕ → ℝ) (β : ℕ → ℂ) (t : ℕ) (hu : ContinuousAt u 0) (h_k_g_snd : is_valid_configuration (u 0) L a β) (h' : ℝ)
    (hh' : (β t).im < h') :
    ∀ᶠ s in 𝓝 (0 : ℂ), ∀ (w : good_function_structure_probabilistic_independence_bounds k (d + 2)) col, w.1 = u s → coordinate_interval_assignment Q.R w L a col →
      Q.R.at w {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < h'} = {i | col i = t} := by
  have ha := h_k_g_snd.1
  obtain ⟨h_nat_degree_bound_3, total_coeff_degree, -, -, box_extension_bound⟩ := root_continuity_axiom_2 (d + 2) (u 0).2
  obtain ⟨y, hy⟩ := monic_polynomial_splits h_nat_degree_bound_3 total_coeff_degree
  have bounded_integral_power_and_root : ∀ j, (pad_with_N (u 0).2).IsRoot (y j) := by
    intro j
    rw [hy, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  choose T h_tl_upper_bound hyT using fun j => h_k_g_snd.2.2 (y j) (Or.inr (bounded_integral_power_and_root j))
  set U : Fin (d + 2) → Set ℂ := fun j =>
    {z | z.re ∈ Ioo (a (T j)) (a (T j + 1)) ∧ z.im < (y j).im + (h' - (β t).im)} with hU
  have hUo : ∀ j, IsOpen (U j) := fun j =>
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_lt continuous_im continuous_const)
  have hyU : ∀ j, y j ∈ U j := by
    intro j
    refine ⟨?_, by linarith⟩
    rw [hyT j]
    exact h_k_g_snd.2.1 (T j) (h_tl_upper_bound j)
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, ball (y j) δ ⊆ U j := by
    refine Filter.eventually_all.2 fun j => ?_
    obtain ⟨h_radius_6, h_open_ball, hsub⟩ := Metric.isOpen_iff.mp (hUo j) (y j) (hyU j)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h_open_ball)] with δ hδ
    exact (ball_subset_ball (le_of_lt hδ)).trans hsub
  obtain ⟨δ, h_ssup_mem, h_delta_4⟩ := (hδ.and self_mem_nhdsWithin).exists
  have hsnd : Tendsto (fun s => (u s).2) (𝓝 0) (𝓝 (u 0).2) := (continuous_snd.tendsto _).comp hu
  filter_upwards [hsnd.eventually (box_extension_bound y hy δ h_delta_4)] with s hs
  obtain ⟨y', hy', hyy'⟩ := hs
  intro w col hw hcol
  ext i
  simp only [braid_monodromy_data.at, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
  have h_col_inner := (hcol.2 i).2
  constructor
  · rintro ⟨hasFDeriv_re_of_hasDerivAt, -⟩
    exact interval_index_uniqueness_monic_factorization_intervals ha h_col_inner hasFDeriv_re_of_hasDerivAt
  · intro hci
    rw [hci] at h_col_inner
    refine ⟨h_col_inner, ?_⟩
    have hz : (∏ j, (X - C (y' j))).IsRoot (Q.R.y w.valid_frame_to_embedding i) := by
      rw [← hy']
      have hp := Q.R.prod w.valid_frame_to_embedding
      have h1 : (w.valid_frame_to_embedding).1 = (u s).2 := by simp [good_function_structure_probabilistic_independence_bounds.valid_frame_to_embedding, hw]
      rw [h1] at hp
      rw [hp, IsRoot, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    obtain ⟨j, hj⟩ := root_of_split_product hz
    have term_wtdmkz : Q.R.y w.valid_frame_to_embedding i ∈ U j := by
      refine h_ssup_mem j ?_
      rw [hj, mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt (norm_le_pi_norm (y' - y) j) hyy'
    have hsn_consequence : T j = t := interval_index_uniqueness_monic_factorization_intervals ha term_wtdmkz.1 h_col_inner
    have h_rxj_in_o : y j = β t := by rw [hyT j, hsn_consequence]
    have := term_wtdmkz.2
    rw [h_rxj_in_o] at this
    linarith

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.monic_factorization_intervals
