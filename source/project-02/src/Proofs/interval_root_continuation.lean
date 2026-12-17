import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Metric Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
open bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms

variable {k d L : ℕ} {u₀ : integral_data k d} {a : ℕ → ℝ} {β : ℕ → ℂ}

private lemma interval_index_unique_root_continuation_monodromy (ha : StrictMono a) {x : ℝ} {s t : ℕ} (hs : x ∈ Ioo (a s) (a (s + 1)))
    (ht : x ∈ Icc (a t) (a (t + 1))) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · have : a (s + 1) ≤ a t := ha.monotone h
    linarith [hs.2, ht.1]
  · exact h
  · have : a (t + 1) ≤ a s := ha.monotone h
    linarith [hs.1, ht.2]

private lemma nonregular_point_in_interval (h : is_valid_configuration u₀ L a β) {x y : ℝ} {t : ℕ} (hx : x ∈ Icc (a t) (a (t + 1)))
    (hreg : ¬is_wth_power_form u₀ x y) : t < L ∧ (⟨x, y⟩ : ℂ) = β t := by
  obtain ⟨s, hs, he⟩ := h.2.2 ⟨x, y⟩ (Or.inl hreg)
  have hasFDeriv_re_of_hasDerivAt := h.2.1 s hs
  rw [← he] at hasFDeriv_re_of_hasDerivAt
  obtain rfl := interval_index_unique_root_continuation_monodromy h.1 hasFDeriv_re_of_hasDerivAt hx
  exact ⟨hs, he⟩

private lemma avoiding_beta_implies (hP : gram_and_fibre_conditions) (hk : 0 < k) (h : is_valid_configuration u₀ L a β) {T : ℂ}
    (hT : ∀ t < L, T ≠ β t) : u₀.is_normalized_x T := by
  obtain ⟨-, -, hu⟩ := hP k d hk
  obtain ⟨-, -, -, commutator_in_r, -⟩ := hu u₀
  have hsep : (u₀.F T).Separable := by
    by_contra hs
    obtain ⟨t, ht, rfl⟩ := h.2.2 T (Or.inl hs)
    exact hT t ht rfl
  have bounded_integral_power_and_root : ¬(pad_with_N u₀.2).IsRoot T := by
    intro hr
    obtain ⟨t, ht, rfl⟩ := h.2.2 T (Or.inr hr)
    exact hT t ht rfl
  exact ⟨k, commutator_in_r T hsep, by rw [rootMultiplicity_eq_zero bounded_integral_power_and_root, zero_add]⟩

private lemma beta_t_separation_and_multiplicity (hO : frame_winding_number_local_connectivity) (hk : 0 < k) (S : Frame k d) (h : is_valid_configuration u₀ L a β) {t : ℕ}
    (ht : t < L) : ext_is_good u₀ (a t) (a (t + 1)) ((β t).im + 1) ∧
      u₀.local_component_count (β t) (Nat.card (Quot fun v w => S.M u₀ (a t) (a (t + 1)) ((β t).im + 1) v = w)) := by
  have hasFDeriv_re_of_hasDerivAt := h.2.1 t ht
  have hab : a t ≤ a (t + 1) := (h.1 (Nat.lt_succ_self t)).le
  have frame_derivative_formula : ∀ y, is_wth_power_form u₀ (a t) y ∧ is_wth_power_form u₀ (a (t + 1)) y := by
    intro y
    constructor
    · by_contra hr
      have he : a t = (β t).re := by simpa using congrArg Complex.re (nonregular_point_in_interval h ⟨le_rfl, hab⟩ hr).2
      linarith [hasFDeriv_re_of_hasDerivAt.1]
    · by_contra hr
      have he : a (t + 1) = (β t).re := by
        simpa using congrArg Complex.re (nonregular_point_in_interval h ⟨hab, le_rfl⟩ hr).2
      linarith [hasFDeriv_re_of_hasDerivAt.2]
  have hadm : ∀ c, c ≠ (β t).im → ext_is_good u₀ (a t) (a (t + 1)) c := by
    intro c hc
    refine ⟨hab, frame_derivative_formula, fun x hx => ?_⟩
    by_contra hr
    exact hc (by simpa using congrArg Complex.im (nonregular_point_in_interval h hx hr).2)
  obtain ⟨c, ideal_restriction_norm_bound, hc⟩ := ((S.low u₀).and (eventually_lt_atBot (β t).im)).exists
  have house_one_le_one_house_function_and_theta_polynomials := hO k d S u₀ (a t) (a (t + 1)) c ((β t).im + 1) (β t) hk hasFDeriv_re_of_hasDerivAt ⟨hc, by linarith⟩ (by
    intro x hx y hxy
    by_contra hr
    have he := (nonregular_point_in_interval h hx hr).2
    have h1 : x = (β t).re := by simpa using congrArg Complex.re he
    have h2 : y = (β t).im := by simpa using congrArg Complex.im he
    rcases hxy with hxy | ⟨-, hy⟩
    · exact hxy h1
    · exact hy h2)
  rw [ideal_restriction_norm_bound _ _ (hadm c hc.ne), inv_one, mul_one] at house_one_le_one_house_function_and_theta_polynomials
  exact ⟨hadm _ (by linarith), house_one_le_one_house_function_and_theta_polynomials.1⟩

private lemma monic_poly_splits {n : ℕ} {p : ℂ[X]} (hm : p.Monic) (hn : p.natDegree = n) :
    ∃ y : Fin n → ℂ, p = ∏ i, (X - C (y i)) := by
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = p.roots := ⟨_, Multiset.coe_toList _⟩
  have hlen : l.length = n := by
    rw [← Multiset.coe_card, hl, IsAlgClosed.card_roots_eq_natDegree, hn]
  subst hlen
  refine ⟨fun i => l[i.1], ?_⟩
  have is_unit_preserved_under_ring_map := List.ofFn_getElem_eq_map l (fun a => X - C a)
  rw [← List.prod_ofFn, is_unit_preserved_under_ring_map]
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree, ← hl]
  rw [Multiset.map_coe, Multiset.prod_coe]

private lemma root_multiplicity_as_filter_card {n : ℕ} {y y' z : Fin n → ℂ} {p q : ℂ[X]} {P : ℂ → Prop}
    [DecidablePred P] {c : ℂ} (hp : p = ∏ i, (X - C (y i))) (hq : q = ∏ i, (X - C (y' i)))
    (hz : q = ∏ i, (X - C (z i))) (hP : ∀ j, P (y' j) ↔ y j = c) :
    (Finset.univ.filter fun i => P (z i)).card = p.rootMultiplicity c := by
  classical
  have hroots : ∀ f : Fin n → ℂ, (∏ i, (X - C (f i))).roots = Finset.univ.val.map f := by
    intro f
    have : (∏ i, (X - C (f i))) = ((Finset.univ.val.map f).map fun a => X - C a).prod := by
      rw [Multiset.map_map]
      rfl
    rw [this, roots_multiset_prod_X_sub_C]
  have h1 : (Finset.univ.filter fun i => P (z i)).card = Multiset.countP P (Finset.univ.val.map z) := by
    rw [Multiset.countP_map]
    rfl
  have h2 : Multiset.countP P (Finset.univ.val.map y') = Multiset.count c (Finset.univ.val.map y) := by
    rw [Multiset.countP_map, Multiset.count_map]
    congr 1
    exact Multiset.filter_congr fun j _ => (hP j).trans eq_comm
  rw [h1, ← hroots z, ← hz, hq, hroots y', h2, ← hroots y, ← hp, count_roots]

private lemma degree_uniqueness {u : integral_data k d} {T : ℂ} {m n : ℕ} (hm : u.local_component_count T m)
    (hn : u.local_component_count T n) : m = n := by
  obtain ⟨r, hr⟩ := (hm.and hn).exists
  exact hr.1.symm.trans hr.2

private lemma beta_re_strictly_interior (h : is_valid_configuration u₀ L a β) : ∃ δ > 0,
    (∀ t < L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1)) ∧ δ < 1 := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ t ∈ Finset.range L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1)) ∧ δ < 1 := by
    refine ((eventually_all_finset _).2 fun t ht => ?_).and ?_
    · have hb := h.2.1 t (Finset.mem_range.1 ht)
      filter_upwards [nhdsWithin_le_nhds
        ((eventually_lt_nhds (sub_pos.2 hb.1)).and (eventually_lt_nhds (sub_pos.2 hb.2)))] with δ hδ
      exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    · exact nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
  obtain ⟨δ, hδ, h_delta_nonneg⟩ := (homogeneous_form_eval_diophantine_approximation_main_2.and self_mem_nhdsWithin).exists
  exact ⟨δ, h_delta_nonneg, fun t ht => hδ.1 t (Finset.mem_range.2 ht), hδ.2⟩

theorem main_result_via_prop_e : prop_e_implication_chain := by
  intro intro_vars h_log_bound_10 h_param_21 intro_vars_4 h_identity_fixes_period k d Q u₀ L a β h_k_g_snd
  refine ⟨fun T hT => avoiding_beta_implies h_param_21 Q.pos h_k_g_snd hT, ?_⟩
  obtain ⟨δ, hδ, delta_pow_ne_zero, hδ1⟩ := beta_re_strictly_interior h_k_g_snd
  have hball : ∀ s < L, ∀ w ∈ ball (β s) δ, w.re ∈ Ioo (a s) (a (s + 1)) ∧ w.im < (β s).im + 1 := by
    intro s hs w hw
    rw [mem_ball, dist_eq_norm] at hw
    have h1 := (abs_le.1 (Complex.abs_re_le_norm (w - β s)))
    have h2 := (abs_le.1 (Complex.abs_im_le_norm (w - β s)))
    simp only [Complex.sub_re, Complex.sub_im] at h1 h2
    obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := delta_pow_ne_zero s hs
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  obtain ⟨hmonic, total_coeff_degree, -, -, box_extension_bound⟩ := h_log_bound_10 (d + 2) u₀.2
  obtain ⟨y, hy⟩ := monic_poly_splits hmonic total_coeff_degree
  have hcol := fun t (ht : t < L) => beta_t_separation_and_multiplicity h_identity_fixes_period Q.pos Q.S h_k_g_snd ht
  have hloc : ∀ᶠ u in 𝓝 u₀, ∀ t ∈ Finset.range L, ext_is_good u (a t) (a (t + 1)) ((β t).im + 1) ∧
      Q.S.M u (a t) (a (t + 1)) ((β t).im + 1) = Q.S.M u₀ (a t) (a (t + 1)) ((β t).im + 1) :=
    (eventually_all_finset _).2 fun t ht =>
      (intro_vars_4 k (d + 2) Q.S u₀ _ _ _ Q.pos (hcol t (Finset.mem_range.1 ht)).1).2.2
  refine ⟨_, ((continuous_snd.tendsto u₀).eventually (box_extension_bound y hy δ hδ)).and hloc, fun u hu => ?_⟩
  obtain ⟨⟨y', hy', hyy'⟩, hM⟩ := hu
  classical
  set z := Q.R.y u.valid_frame_to_embedding
  have h_witness_140 : pad_with_N u.1.2 = ∏ i, (X - C (z i)) := Q.R.prod u.valid_frame_to_embedding
  have hy_applied : ∀ j, ∃ s < L, y j = β s := fun j => h_k_g_snd.2.2 _ (Or.inr (by
    rw [hy, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)))
  have z_covered_by_y : ∀ i, ∃ j, z i = y' j := by
    intro i
    have hr : (∏ j, (X - C (y' j))).IsRoot (z i) := by
      rw [← hy', h_witness_140, IsRoot, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hr
    obtain ⟨j, -, hj⟩ := hr
    exact ⟨j, by simpa [sub_eq_zero] using hj⟩
  have exists_close_beta : ∀ j, ∃ s < L, y j = β s ∧ y' j ∈ ball (β s) δ := by
    intro j
    obtain ⟨s, hs, unique_derivation_implies_homogeneous_irreducibility⟩ := hy_applied j
    refine ⟨s, hs, unique_derivation_implies_homogeneous_irreducibility, ?_⟩
    rw [mem_ball, dist_eq_norm, ← unique_derivation_implies_homogeneous_irreducibility]
    exact (norm_le_pi_norm (y' - y) j).trans_lt hyy'
  have huniq : ∀ s < L, ∀ t, ∀ w ∈ ball (β s) δ, w.re ∈ Ioo (a t) (a (t + 1)) → s = t := by
    intro s hs t w hw hwt
    exact (interval_index_unique_root_continuation_monodromy h_k_g_snd.1 hwt (Ioo_subset_Icc_self (hball s hs w hw).1)).symm
  have h_ball_subset_3 : ∀ i, ∃ s, s < L ∧ z i ∈ ball (β s) δ := by
    intro i
    obtain ⟨j, hj⟩ := z_covered_by_y i
    obtain ⟨s, hs, -, hb⟩ := exists_close_beta j
    exact ⟨s, hs, hj ▸ hb⟩
  choose col h_block h_morphism_unique using h_ball_subset_3
  have col_eq_t : ∀ t < L, ∀ i, col i = t ↔ z i ∈ ball (β t) δ := by
    intro t ht i
    constructor
    · rintro rfl
      exact h_morphism_unique i
    · intro hb
      exact huniq _ (h_block i) t _ (h_morphism_unique i) (hball t ht _ hb).1
  have hS : ∀ t < L, (Finset.univ.filter fun i => col i = t) =
      Q.R.at u {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < (β t).im + 1} := by
    intro t ht
    ext i
    simp only [braid_monodromy_data.at, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact hball _ (h_block i) _ (h_morphism_unique i)
    · rintro ⟨h1, -⟩
      exact huniq _ (h_block i) t _ (h_morphism_unique i) h1
  refine ⟨col, ⟨fun i j hij => ?_, fun i => ⟨h_block i, (hball _ (h_block i) _ (h_morphism_unique i)).1⟩⟩, fun t ht => ?_⟩
  · by_contra hlt'
    have hlt := not_le.1 hlt'
    have hle := (Q.R.sorted u.valid_frame_to_embedding).monotone hij
    rw [Prod.Lex.toLex_le_toLex] at hle
    have hasFDeriv_re_of_hasDerivAt : (z i).re ≤ (z j).re := by
      rcases hle with hle | ⟨hle, -⟩
      · exact hle.le
      · exact hle.le
    have hi := (hball _ (h_block i) _ (h_morphism_unique i)).1
    have hj := (hball _ (h_block j) _ (h_morphism_unique j)).1
    have : a (col j + 1) ≤ a (col i) := h_k_g_snd.1.monotone hlt
    linarith [hi.1, hj.2]
  have hcard : (Finset.univ.filter fun i => col i = t).card = (pad_with_N u₀.2).rootMultiplicity (β t) := by
    rw [Finset.filter_congr fun i _ => col_eq_t t ht i]
    refine root_multiplicity_as_filter_card (P := (· ∈ ball (β t) δ)) hy hy' h_witness_140 fun j => ?_
    obtain ⟨s, hs, unique_derivation_implies_homogeneous_irreducibility, hb⟩ := exists_close_beta j
    constructor
    · intro j_plus_one_le_t
      obtain rfl := huniq s hs t _ hb (hball t ht _ j_plus_one_le_t).1
      exact unique_derivation_implies_homogeneous_irreducibility
    · intro j_plus_one_le_t
      rw [← j_plus_one_le_t, unique_derivation_implies_homogeneous_irreducibility]
      exact hb
  have hrel : (fun v w => Q.S.M u₀ (a t) (a (t + 1)) ((β t).im + 1) v = w) =
      fun v w => transport_vertex (Q.ε u) v (involution_of_finset (Finset.univ.filter fun i => col i = t)) = w := by
    funext v w
    obtain ⟨hA, norm_sum_eq_m⟩ := hM t (Finset.mem_range.2 ht)
    rw [← norm_sum_eq_m, (Q.edges u).2.2 _ _ _ v hA, hS t ht]
  have commutator_in_r : u₀.local_component_count (β t) (orbit_cardinality (Q.ε u) (Finset.univ.filter fun i => col i = t)) := by
    unfold orbit_cardinality
    rw [← hrel]
    exact (hcol t ht).2
  refine ⟨hcard, commutator_in_r, ?_⟩
  rw [← intro_vars.prop_chain_5 d (Fin k) (Q.ε u) _ (Q.edges u).1.1, Fintype.card_fin, hcard]
  constructor
  · rintro ⟨n, hn, hnk⟩
    rwa [degree_uniqueness commutator_in_r hn]
  · intro hk
    exact ⟨_, commutator_in_r, hk⟩

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
