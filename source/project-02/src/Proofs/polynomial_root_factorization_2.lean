import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Polynomial Equiv

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
open _root_.bounded_height_framework.height_bound_conjectures_2.Order

variable {d : ℕ}

private def lex_pair_of_complex (z : ℂ) : ℝ ×ₗ ℝ := toLex (z.re, z.im)

private theorem lex_pair_injective : Function.Injective lex_pair_of_complex := by
  intro z w h
  simp only [lex_pair_of_complex, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact Complex.ext h.1 h.2

private def root_list_nth_element (b : Fin d → ℂ) (i : Fin d) : ℂ := (pad_with_N b).roots.toList.getD i 0

private theorem root_list_length_eq_degree (hR : root_continuity_axiom) (b : Fin d → ℂ) : (pad_with_N b).roots.toList.length = d := by
  obtain ⟨-, total_coeff_degree, -⟩ := hR d b
  rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, total_coeff_degree]

private theorem poly_from_roots_factorization (hR : root_continuity_axiom) (b : Fin d → ℂ) :
    pad_with_N b = ∏ i, (X - C (root_list_nth_element b i)) := by
  obtain ⟨h_nat_degree_bound_3, total_coeff_degree, -⟩ := hR d b
  have hl := root_list_length_eq_degree hR b
  have hcard : (pad_with_N b).roots.card = (pad_with_N b).natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree]
  calc pad_with_N b = ((pad_with_N b).roots.map fun a => X - C a).prod :=
        (prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_nat_degree_bound_3 hcard).symm
    _ = (((pad_with_N b).roots.toList.map fun a => X - C a)).prod := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    _ = ∏ i, (X - C (root_list_nth_element b i)) := by
        rw [← Fin.prod_univ_getElem]
        refine Fintype.prod_equiv (finCongr (by simp [hl])) _ _ fun i => ?_
        have hi : (i : ℕ) < (pad_with_N b).roots.toList.length := by simpa using i.2
        simp [root_list_nth_element, List.getElem?_eq_getElem hi]

private theorem roots_map_injective (hR : root_continuity_axiom) (b : finite_dg_structure d) : Function.Injective (root_list_nth_element b.1) := by
  intro i j h
  have hl := root_list_length_eq_degree hR b.1
  have hn : ((pad_with_N b.1).roots.toList).Nodup := by
    rw [← Multiset.coe_nodup, Multiset.coe_toList]
    exact nodup_roots b.2
  have hi : (i : ℕ) < (pad_with_N b.1).roots.toList.length := by rw [hl]; exact i.2
  have hj : (j : ℕ) < (pad_with_N b.1).roots.toList.length := by rw [hl]; exact j.2
  simp only [root_list_nth_element, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] at h
  exact Fin.ext (hn.getElem_inj_iff.mp h)

private def sorted_roots (b : finite_dg_structure d) (i : Fin d) : ℂ :=
  root_list_nth_element b.1 (Tuple.sort (fun j => lex_pair_of_complex (root_list_nth_element b.1 j)) i)

private theorem sorted_roots_factorization (hR : root_continuity_axiom) (b : finite_dg_structure d) : pad_with_N b.1 = ∏ i, (X - C (sorted_roots b i)) := by
  rw [poly_from_roots_factorization hR b.1]
  exact (Equiv.prod_comp _ fun i => X - C (root_list_nth_element b.1 i)).symm

private theorem sorted_roots_strictly_monotone_lex (hR : root_continuity_axiom) (b : finite_dg_structure d) :
    StrictMono fun i => toLex ((sorted_roots b i).re, (sorted_roots b i).im) := by
  have hm := Tuple.monotone_sort fun j => lex_pair_of_complex (root_list_nth_element b.1 j)
  exact hm.strictMono_of_injective
    (lex_pair_injective.comp ((roots_map_injective hR b).comp (Tuple.sort _).injective))

private theorem sorted_roots_injective (hR : root_continuity_axiom) (b : finite_dg_structure d) : Function.Injective (sorted_roots b) :=
  (roots_map_injective hR b).comp (Tuple.sort _).injective

private theorem factorization_permutation_unique (hR : root_continuity_axiom) (b : finite_dg_structure d) (a : Fin d → ℂ)
    (h : pad_with_N b.1 = ∏ i, (X - C (a i))) : ∃ σ : Perm (Fin d), ∀ i, sorted_roots b (σ i) = a i := by
  have key : ∀ c : Fin d → ℂ, (∏ i, (X - C (c i))).roots = Finset.univ.val.map c := by
    intro c
    rw [Finset.prod_eq_multiset_prod, show (fun i => X - C (c i)) = (fun a => X - C a) ∘ c from rfl,
      ← Multiset.map_map, roots_multiset_prod_X_sub_C]
  have hroots : Finset.univ.val.map a = Finset.univ.val.map (sorted_roots b) := by
    rw [← key, ← key, ← h, ← sorted_roots_factorization hR b]
  have hmem : ∀ i, ∃ j, sorted_roots b j = a i := fun i => by
    have : a i ∈ Finset.univ.val.map a := Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    rw [hroots, Multiset.mem_map] at this
    obtain ⟨j, -, hj⟩ := this
    exact ⟨j, hj⟩
  choose τ hτ using hmem
  have hsurj : Function.Surjective τ := fun j => by
    have : sorted_roots b j ∈ Finset.univ.val.map a := by
      rw [hroots]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp this
    exact ⟨i, sorted_roots_injective hR b (by rw [hτ, hi])⟩
  exact ⟨Equiv.ofBijective τ ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩, hτ⟩

open Classical in
private def min_pairwise_distance (z : Fin d → ℂ) : ℝ :=
  if h : ∃ δ : ℝ, 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ then h.choose else 1

private theorem min_pairwise_distance_positive {z : Fin d → ℂ} (hz : Function.Injective z) :
    0 < min_pairwise_distance z ∧ ∀ p r, p ≠ r → min_pairwise_distance z ≤ ‖z p - z r‖ := by
  have h : ∃ δ : ℝ, 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ := by
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ := by
      have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_mem_nhdsWithin
      refine hδ.and ?_
      simp only [eventually_all]
      intro p r hpr
      have hpos : 0 < ‖z p - z r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne hpr))
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hpos)] with δ hδ using hδ.le
    exact homogeneous_form_eval_diophantine_approximation_main_2.exists
  simp only [min_pairwise_distance, h, ↓reduceDIte]
  exact h.choose_spec

private def perm_approximates (z z' : Fin d → ℂ) (ε : ℝ) (σ : Perm (Fin d)) : Prop := ∀ p, ‖z' (σ p) - z p‖ < ε

private theorem approximating_perm_unique {z z' : Fin d → ℂ} (hz : Function.Injective z) {σ τ : Perm (Fin d)}
    (hσ : perm_approximates z z' (min_pairwise_distance z / 3) σ) (hτ : perm_approximates z z' (min_pairwise_distance z / 3) τ) : σ = τ := by
  ext p
  by_contra kernel_nonzero
  set r := σ.symm (τ p)
  have hr : σ r = τ p := σ.apply_symm_apply _
  have hrp : p ≠ r := fun h => kernel_nonzero (by rw [← hr, ← h])
  obtain ⟨hpos, hle⟩ := min_pairwise_distance_positive hz
  have h₁ := hσ r
  have h₂ := hτ p
  rw [hr] at h₁
  have := hle p r hrp
  have h₃ : ‖z p - z r‖ ≤ ‖z' (τ p) - z r‖ + ‖z' (τ p) - z p‖ := by
    calc ‖z p - z r‖ = ‖(z' (τ p) - z r) - (z' (τ p) - z p)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  linarith

open Classical in
private def canonical_aligning_perm (z z' : Fin d → ℂ) : Perm (Fin d) :=
  if h : ∃ σ, perm_approximates z z' (min_pairwise_distance z / 3) σ then h.choose else 1

private theorem canonical_perm_is_unique_choice {z z' : Fin d → ℂ} (hz : Function.Injective z) {σ : Perm (Fin d)}
    (hσ : perm_approximates z z' (min_pairwise_distance z / 3) σ) : canonical_aligning_perm z z' = σ := by
  have h : ∃ σ, perm_approximates z z' (min_pairwise_distance z / 3) σ := ⟨σ, hσ⟩
  simp only [canonical_aligning_perm, h, ↓reduceDIte]
  exact approximating_perm_unique hz h.choose_spec hσ

private theorem sorted_roots_continuous_via_alignment (hR : root_continuity_axiom) (b : finite_dg_structure d) (p : Fin d) :
    Tendsto (fun b' => sorted_roots b' (canonical_aligning_perm (sorted_roots b) (sorted_roots b') p)) (𝓝 b) (𝓝 (sorted_roots b p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨hpos, -⟩ := min_pairwise_distance_positive (sorted_roots_injective hR b)
  have hδ : 0 < min ε (min_pairwise_distance (sorted_roots b) / 3) := lt_min hε (by linarith)
  have homogeneous_form_eval_diophantine_approximation_main_2 := ((hR d b.1).2.2.2.2 (sorted_roots b) (sorted_roots_factorization hR b) _ hδ)
  filter_upwards [(continuous_subtype_val.tendsto b).eventually homogeneous_form_eval_diophantine_approximation_main_2] with b' ⟨a, ha, hna⟩
  obtain ⟨σ, hσ⟩ := factorization_permutation_unique hR b' a ha
  have h_approx_bound_7 : ∀ q, ‖sorted_roots b' (σ q) - sorted_roots b q‖ < min ε (min_pairwise_distance (sorted_roots b) / 3) := fun q => by
    rw [hσ]
    exact lt_of_le_of_lt (norm_le_pi_norm (a - sorted_roots b) q) hna
  have hm : canonical_aligning_perm (sorted_roots b) (sorted_roots b') = σ :=
    canonical_perm_is_unique_choice (sorted_roots_injective hR b) fun q => (h_approx_bound_7 q).trans_le (min_le_right _ _)
  rw [hm, dist_eq_norm]
  exact (h_approx_bound_7 p).trans_le (min_le_left _ _)

private def is_fixed_by_group_element (z w : Fin d → ℂ) : Prop :=
  ∀ p q, ((z p).re < (z q).re → (w p).re < (w q).re) ∧ ((z p).im < (z q).im → (w p).im < (w q).im)

private theorem eventually_preserves_ordering (hR : root_continuity_axiom) (b : finite_dg_structure d) :
    ∀ᶠ b' in 𝓝 b, is_fixed_by_group_element (sorted_roots b) fun p => sorted_roots b' (canonical_aligning_perm (sorted_roots b) (sorted_roots b') p) := by
  have ht := sorted_roots_continuous_via_alignment hR b
  have hasFDeriv_re_of_hasDerivAt : ∀ p, Tendsto (fun b' => (sorted_roots b' (canonical_aligning_perm (sorted_roots b) (sorted_roots b') p)).re) (𝓝 b)
      (𝓝 (sorted_roots b p).re) := fun p => (Complex.continuous_re.tendsto _).comp (ht p)
  have hasFDeriv_im_of_hasDerivAt : ∀ p, Tendsto (fun b' => (sorted_roots b' (canonical_aligning_perm (sorted_roots b) (sorted_roots b') p)).im) (𝓝 b)
      (𝓝 (sorted_roots b p).im) := fun p => (Complex.continuous_im.tendsto _).comp (ht p)
  unfold is_fixed_by_group_element
  simp only [eventually_all]
  intro p q
  refine Eventually.and ?_ ?_
  · by_cases h : (sorted_roots b p).re < (sorted_roots b q).re
    · filter_upwards [(hasFDeriv_re_of_hasDerivAt p).eventually_lt (hasFDeriv_re_of_hasDerivAt q) h] with b' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  · by_cases h : (sorted_roots b p).im < (sorted_roots b q).im
    · filter_upwards [(hasFDeriv_im_of_hasDerivAt p).eventually_lt (hasFDeriv_im_of_hasDerivAt q) h] with b' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h

private theorem local_continuity_of_root_section (hR : root_continuity_axiom) (b : finite_dg_structure d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b' in 𝓝 b, perm_approximates (sorted_roots b) (sorted_roots b') ε (canonical_aligning_perm (sorted_roots b) (sorted_roots b')) := by
  unfold perm_approximates
  simp only [eventually_all]
  intro p
  have := (Metric.tendsto_nhds.mp (sorted_roots_continuous_via_alignment hR b p)) ε hε
  simpa only [dist_eq_norm] using this

private theorem cocycle_transitivity_root_continuation_monodromy (hR : root_continuity_axiom) {b b' b'' : finite_dg_structure d}
    (h₁ : is_fixed_by_group_element (sorted_roots b) fun p => sorted_roots b' (canonical_aligning_perm (sorted_roots b) (sorted_roots b') p))
    (h₂ : is_fixed_by_group_element (sorted_roots b') fun p => sorted_roots b'' (canonical_aligning_perm (sorted_roots b') (sorted_roots b'') p)) :
    order_reversing_compatible (canonical_aligning_perm (sorted_roots b) (sorted_roots b')) (canonical_aligning_perm (sorted_roots b') (sorted_roots b'')) := by
  intro p q hpq hqp
  have key : ∀ (c : finite_dg_structure d) (i j : Fin d), i < j ↔
      (sorted_roots c i).re < (sorted_roots c j).re ∨ (sorted_roots c i).re = (sorted_roots c j).re ∧ (sorted_roots c i).im < (sorted_roots c j).im :=
    fun c i j => ((sorted_roots_strictly_monotone_lex hR c).lt_iff_lt).symm.trans Prod.Lex.toLex_lt_toLex
  rw [key b] at hpq
  rw [key b'] at hqp
  rw [key b'']
  rcases hpq with h | ⟨-, h⟩
  · have := (h₁ p q).1 h
    rcases hqp with h' | ⟨h', -⟩ <;> linarith
  · have := (h₁ p q).2 h
    rcases hqp with h' | ⟨-, h'⟩
    · exact Or.inl ((h₂ _ _).1 h')
    · linarith

private theorem lift_preserves_identity {lift : Perm (Fin d) → MulAut (Order.involution_group d)}
    (hmul : ∀ π π', order_reversing_compatible π π' → lift (π' * π) = lift π' * lift π) : lift 1 = 1 := by
  have h := hmul 1 1 fun p q hpq hqp => absurd hqp (by simpa using hpq.le)
  rw [mul_one] at h
  exact left_eq_mul.mp h

theorem main_result_prop_3 : perm_lift_and_root_continuity_to_braid_data_implication := by
  intro hL hR d
  obtain ⟨lift, hlift, hmul, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := hL d
  refine ⟨⟨sorted_roots, fun b b' => canonical_aligning_perm (sorted_roots b) (sorted_roots b'),
    fun b b' => lift (canonical_aligning_perm (sorted_roots b) (sorted_roots b')), sorted_roots_factorization hR, sorted_roots_strictly_monotone_lex hR,
    sorted_roots_continuous_via_alignment hR, ⟨fun b => ?_, fun b => ?_⟩, fun b b' => hlift _, fun b b' P hP => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ P hP⟩⟩
  · have h1 : canonical_aligning_perm (sorted_roots b) (sorted_roots b) = 1 :=
      canonical_perm_is_unique_choice (sorted_roots_injective hR b) fun p => by simpa using (min_pairwise_distance_positive (sorted_roots_injective hR b)).1
    simp only [h1, lift_preserves_identity hmul]
  · have hε : 0 < min_pairwise_distance (sorted_roots b) / 6 := by linarith [(min_pairwise_distance_positive (sorted_roots_injective hR b)).1]
    filter_upwards [local_continuity_of_root_section hR b hε, eventually_preserves_ordering     hR b] with b' m₁ k₁
    filter_upwards [local_continuity_of_root_section hR b' hε,            eventually_preserves_ordering hR b'] with b'' m₂ k₂
    have hm : canonical_aligning_perm (sorted_roots b) (sorted_roots b'')  =
        canonical_aligning_perm (sorted_roots b') (sorted_roots b'') * canonical_aligning_perm (sorted_roots b) (sorted_roots b') := by
      refine canonical_perm_is_unique_choice (sorted_roots_injective hR b)              fun p => ?_
      have e₁ := m₁ p
      have e₂ := m₂ (canonical_aligning_perm (sorted_roots b) (sorted_roots b') p)
      have := norm_sub_le_of_le e₂.le e₁.le
      simp only [Perm.mul_apply]
      calc _ = ‖(sorted_roots b'' (canonical_aligning_perm (sorted_roots   b') (sorted_roots b'') (canonical_aligning_perm (sorted_roots b) (sorted_roots b') p)) -
              sorted_roots b' (canonical_aligning_perm (sorted_roots b)    (sorted_roots b') p)) +
            (sorted_roots b' (canonical_aligning_perm (sorted_roots b) (sorted_roots b') p) - sorted_roots b p)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ < min_pairwise_distance (sorted_roots b) / 6 + min_pairwise_distance (sorted_roots b) / 6 := add_lt_add e₂ e₁
        _ = _ := by ring
    simp only [hm, hmul _ _ (cocycle_transitivity_root_continuation_monodromy hR k₁       k₂)]

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
