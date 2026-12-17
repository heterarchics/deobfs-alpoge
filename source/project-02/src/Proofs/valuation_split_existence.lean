import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace approximation_data_dual_basis_matrix_structure

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem sup_det_log_bound (k : main_prop_structure) (hb : transcendental_extension_setup L t) (N : finite_intermediate_fields L t) (b₀ : ring_hom_data L t) (s : ℝ≥0) : ∃ c : Ω, c ≠ 0 ∧
    ∀ b, (ring_hom_data.equivalent_characters N b b₀ → s ≤ b.1 c) ∧ (¬ring_hom_data.equivalent_characters N b b₀ → b.1 c ≤ 1) := by
  obtain ⟨hc, π, -, h1, h2, -⟩ := (k.local_existence_main hb).nonempty_extension_existence_valuation_ideal_multiplicative_properties N
  obtain ⟨Q, hQ⟩ := @exists_ne _ (@Infinite.instNontrivial _ (k.def_X.infinitely_many_valuations_2 L N.1)) (π b₀)
  obtain ⟨f, f1, f2⟩ := k.def_X.approx_one_extra_reg L N.1 {Q} (π b₀) (fun _ => Q.frame_K_of_other_place) (fun _ => 2) (by simpa using hQ.symm)
  have q_bracket_bound := Q.valuation_uniformizer_val k.def_X.h_val_surjective
  have eval_mv_poly_times_discriminant_power : Q.to_fin_conversion f = 1 := by
    rcases f1 Q (by simp) with h | h
    · rw [sub_eq_zero.1 h, q_bracket_bound]
    · rw [← add_sub_cancel Q.frame_K_of_other_place f, Q.valuation_of_sum_dominated k.def_X (Q.valuation_uniformizer_is_nonzero k.def_X.h_val_surjective) (by omega), q_bracket_bound]
  have pair_zero_eq_encode_decode_state : f ≠ 0 := fun h => by simp [h, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at eval_mv_poly_times_discriminant_power
  have reg : ∀ P, P ≠ π b₀ → P.upper_tail_sup 0 f := fun P hP => by
    by_cases h : P = Q
    · exact .inr (by rw [h, eval_mv_poly_times_discriminant_power]; norm_num)
    · exact f2 P (by simpa using h) hP
  have neg : (π b₀).to_fin_conversion f < 0 := not_le.1 fun h => by
    obtain ⟨c, rfl⟩ := k.def_X.valuation_ring_implies_base_2 L N.1 f fun P => (em (P = π b₀)).elim (fun e => .inr (e ▸ h)) (reg P)
    rw [k.def_X.trivial_on_base L N.1 Q c (by simpa using pair_zero_eq_encode_decode_state)] at eval_mv_poly_times_discriminant_power
    omega
  have v0 : ∀ b : ring_hom_data L t, b.1 (f : Ω) ≠ 0 := fun b => by simpa using pair_zero_eq_encode_decode_state
  have sigma_tendsto_at_top : 1 < b₀.1 (f : Ω) := not_le.1 fun h => by
    have := (valuation_antitone_reduced_basis_valuation_3 one_ne_zero (v0 b₀)).2 h
    rw [valuation_one_eq_zero_reduced_basis_valuation, h2] at this
    exact absurd (mul_neg_of_neg_of_pos (by exact_mod_cast neg) ((k.local_existence_main hb).pair_AD_satisfies N b₀).1) this.not_gt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt s sigma_tendsto_at_top
  refine ⟨(f : Ω) ^ m, pow_ne_zero _ (by simpa using pair_zero_eq_encode_decode_state), fun b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [map_pow, h _ f.2]
    exact hm.le
  · rw [map_pow]
    refine pow_le_one₀ zero_le ((valuation_antitone_reduced_basis_valuation_3 one_ne_zero (v0 b)).1 ?_)
    rw [valuation_one_eq_zero_reduced_basis_valuation, h2]
    exact mul_nonneg (by exact_mod_cast ((π b).iff_le_valuation pair_zero_eq_encode_decode_state).1 (reg _ (mt (h1 b b₀).1 h))) ((k.local_existence_main hb).pair_AD_satisfies N b).1.le

end approximation_data_dual_basis_matrix_structure

theorem extended_scheme_implies_uniform_domain : prop_four_hypothesis_chain := by
  intro k L Ω _ _ _ t hb I N smul_2 mv p dom hc hm hex hg hmono hs homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have extended_model := k.local_existence_main hb
  choose D hD using hex
  choose lv hlv using hc
  obtain ⟨b₀⟩ := k.nonempty_scheme_height_bounds hb
  obtain ⟨a, a0, ha⟩ := hg b₀ _ (hD b₀)
  obtain ⟨s, hs₁⟩ := extended_model.finite N (fun b => b.1 a = 1) ⟨a, a0, fun _ h => h⟩
  obtain ⟨N₁, n1, shift_two_2, degree_triple, square_cubic_bound⟩ := bracketing_existence_bound extended_model (s.biUnion D) lv N {a}
  have step : ∀ b : ring_hom_data L t, ∃ d, (b.1 a = 1 → d = D b₀) ∧ ∀ b', ring_hom_data.equivalent_characters N₁ b' b → p b' d := fun b => by
    by_cases h : b.1 a = 1
    · exact ⟨_, fun _ => rfl, fun b' e => ha b' ((e a (degree_triple a (by simp))).trans h)⟩
    obtain ⟨b₁, hb₁, e⟩ := (hs₁ b).resolve_left h
    obtain ⟨γ, hγ⟩ := extended_model.conj N b b₁ e
    refine ⟨(D b₁).image (mv γ), fun h' => (h h').elim, fun b' e' => ?_⟩
    obtain ⟨δ, hδ⟩ := extended_model.conj N₁ b' b e'
    have := hm (γ.trans (quadratic_integral_bound n1 δ)) b' b₁ _ (fun c => by rw [hγ c, hδ]; rfl) (hD b₁)
    rwa [Finset.image_congr (g := mv γ) fun i hi => hlv i _ _ fun c hc => ?_] at this
    have hc' : c ∈ N₁.1 := shift_two_2 i (Finset.mem_biUnion.2 ⟨b₁, hb₁, hi⟩) hc
    have e2 := ((γ.restrictScalars L⟮t⟯).restrictNormal_commutes N₁.1 ⟨c, hc'⟩).symm
    have : γ c ∈ N₁.1 := by
      rw [show γ c = _ from e2]
      exact SetLike.coe_mem _
    exact δ.commutes ⟨γ c, this⟩
  choose D' hD1 local_cont_diff_congruence_2 using step
  obtain ⟨s₁, hs₂⟩ := extended_model.finite N₁ (fun b => b.1 a = 1) ⟨a, a0, fun _ h => h⟩
  set T : Finset (Finset I) := insert (D b₀) (s₁.image D') with hT
  have h_cd_positive : ∀ d ∈ T, ∃ b, p b d := fun d hd => by
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact ⟨_, hD b₀⟩
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hd
      exact ⟨b, local_cont_diff_congruence_2 b b fun _ _ => rfl⟩
  have hA : ∀ d d' : T, ∃ A : Finset Ω, ∀ b c c', c ≠ 0 → b.1 c' ≤ b.1 c → (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) →
      ∀ i ∈ d'.1, dom b (d.1.image (smul_2 c)) (smul_2 c' i) := fun d d' =>
    let ⟨b, h⟩ := h_cd_positive d.1 d.2
    let ⟨b', h'⟩ := h_cd_positive d'.1 d'.2
    homogeneous_poly_eval_bound_galois_valuation_analytic_structure b b' _ _ h h'
  choose A hA using hA
  set A₀ : Finset Ω := insert 1 (Finset.univ.biUnion fun q : T × T => A q.1 q.2) with hA₀
  obtain ⟨N₂, m1, double_poly_map, -⟩ := extended_model.level N₁ A₀
  obtain ⟨hc₂, π, hπ, hπ', -⟩ := extended_model.nonempty_extension_existence_valuation_ideal_multiplicative_properties N₂
  obtain ⟨s₂, hs₃⟩ := extended_model.finite N₂ _ (extended_model.both _ _ ⟨a, a0, fun _ h => h⟩ (valuation_bound_on_transcendental extended_model A₀))
  choose rep hrep using hπ
  have pick : ∀ b : ring_hom_data L t, ∃ d : T, ∀ b', ring_hom_data.equivalent_characters N₂ b' b → p b' d.1 := fun b => by
    rcases hs₂ b with h | ⟨b₁, hb₁, e⟩
    · exact ⟨⟨_, Finset.mem_insert_self _ _⟩, fun b' e => ha b' ((e a (m1 (degree_triple a (by simp)))).trans h)⟩
    · exact ⟨⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem D' hb₁)⟩,
        fun b' e' => local_cont_diff_congruence_2 b₁ b' fun c hc => (e' c (m1 hc)).trans (e c hc)⟩
  choose U hU using pick
  choose c c0 hc using fun b : ring_hom_data L t => approximation_data_dual_basis_matrix_structure.sup_det_log_bound k hb N₂ b (A₀.sup b.1)
  have one : (1 : Ω) ∈ A₀ := Finset.mem_insert_self _ _
  have sub : ∀ d d', ∀ a ∈ A d d', a ∈ A₀ := fun d d' a ha =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨(d, d'), Finset.mem_univ _, ha⟩)
  have key : ∀ (b : ring_hom_data L t) (d d' : T) e e', e ≠ 0 → (∀ a ∈ A₀, b.1 a ≤ b.1 e) → b.1 e' ≤ 1 →
      ∀ i ∈ d'.1.image (smul_2 e'), dom b (d.1.image (smul_2 e)) i := fun b d d' e e' e0 h1 h2 i hi => by
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.1 hi
    refine hA d d' b e e' e0 (h2.trans (by simpa using h1 1 one)) (fun a ha => ?_) i hi'
    rw [map_mul]
    exact (mul_le_of_le_one_left' h2).trans (h1 a (sub d d' a ha))
  refine ⟨(D b₀).image (smul_2 1) ∪ (s₂.image π).biUnion fun P => (U (rep P)).1.image (smul_2 (c (rep P))), fun b => ?_⟩
  have tail_span : ∀ P, P ≠ π b → b.1 (c (rep P)) ≤ 1 := fun P hP =>
    (hc _ b).2 fun e => hP ((hrep P).symm.trans ((hπ' _ _).2 e).symm)
  by_cases h : π b ∈ s₂.image π
  · have e : ring_hom_data.equivalent_characters N₂ b (rep (π b)) := (hπ' _ _).1 (hrep _).symm
    have sigma_tendsto_at_top : ∀ a ∈ A₀, b.1 a ≤ b.1 (c (rep (π b))) := fun a ha =>
      ((e a (double_poly_map a ha)).le.trans (Finset.le_sup (f := (rep (π b)).1) ha)).trans ((hc _ b).1 e)
    refine hmono b _ _ (hs b _ _ (c0 (rep (π b))) (hU _ b e))
      (fun i hi => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, h, hi⟩)) fun i hi => ?_
    rcases Finset.mem_union.1 hi with hi | hi
    · exact .inr (key b _ ⟨_, Finset.mem_insert_self _ _⟩ _ 1 (c0 _) sigma_tendsto_at_top (by simp) i hi)
    obtain ⟨P, -, hi⟩ := Finset.mem_biUnion.1 hi
    by_cases hP : P = π b
    · exact .inl (hP ▸ hi)
    · exact .inr (key b _ _ _ _ (c0 _) sigma_tendsto_at_top (tail_span P hP) i hi)
  · obtain ⟨g1, g2⟩ := (hs₃ b).resolve_right fun ⟨b', hb', e⟩ => h (Finset.mem_image.2 ⟨b', hb', ((hπ' _ _).2 e).symm⟩)
    refine hmono b _ _ (hs b _ 1 one_ne_zero (ha b g1)) Finset.subset_union_left fun i hi => ?_
    refine (Finset.mem_union.1 hi).imp id fun hi => ?_
    obtain ⟨P, hP, hi⟩ := Finset.mem_biUnion.1 hi
    exact key b ⟨_, Finset.mem_insert_self _ _⟩ _ 1 _ one_ne_zero (fun a ha => by simpa using (g2 a ha).1)
      (tail_span P fun e => h (e ▸ hP)) i hi

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
