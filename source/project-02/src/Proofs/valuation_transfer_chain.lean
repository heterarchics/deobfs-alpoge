import Proofs.scaled_span_lattice

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

theorem main_result_a : valuation_transfer_implication_chain := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE z n d hz hd hG
  obtain ⟨k, hA, hC, hP, hY, hH⟩ : main_prop_structure ∧ cofinal_bound_existence ∧ galois_descent_valuation_frame ∧ integer_span_valuation ∧ mordell_heights_and_laurent_derivatives ∧ valuation_frame_properties :=
    ⟨o.k, o.apply_endo_to_family, o.galois_descent_frame, o.integer_span_val, o.exists_derivation_on_quotient_by_principal_ideal, o.neg_low_s⟩
  have extended_model := k.local_existence_main hb
  have := hb.valuation_field_infinite
  obtain ⟨b₀⟩ := k.nonempty_scheme_height_bounds hb
  obtain ⟨⟨relative_measure_of_cell_submodule, -⟩, hh⟩ := hH L Ω F t hb hg ρ r E η ξ hE
  obtain ⟨⟨s0, -⟩, ⟨g_at_base, -⟩, hR⟩ := hh n d hd
  obtain ⟨⟨N₀, hN₀⟩, norm_nonneg_z⟩ := hz
  obtain ⟨N, j, hN, hj⟩ := hA L Ω F t hb hg ρ r E η ξ hE N₀
  choose lv hlv using hj.cont
  obtain ⟨N', h0, h1, h2, -⟩ := bracketing_existence_bound extended_model (d.biUnion fun i => Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}) lv N
    (d.biUnion fun i => insert i.c (Finset.univ.image i.e))
  have fix : ∀ γ : Ω ≃ₐ[N'.1] Ω, ∀ i ∈ d, ExtData.map_4 (j (quadratic_integral_bound h0 γ)) i = i := fun γ i hi => by
    have e1 : ∀ f ∈ Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}, (j (quadratic_integral_bound h0 γ)).σ f = f := fun f hf => by
      rw [hlv f _ 1 fun a ha => γ.commutes ⟨a, h1 f (Finset.mem_biUnion.2 ⟨i, hi, hf⟩) ha⟩, hj.one]
    have e2 : ∀ a ∈ insert i.c (Finset.univ.image i.e), (j (quadratic_integral_bound h0 γ)).τ a = a := fun a ha => by
      rw [hj.base]
      exact γ.commutes ⟨a, h2 a (Finset.mem_biUnion.2 ⟨i, hi, ha⟩)⟩
    obtain ⟨⟨w, σ⟩, s, e, c, φ⟩ := i
    simp only [ExtData.map_4, ExtData.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨funext fun m => e1 _ (by simp), e1 _ (by simp)⟩, e1 _ (by simp), funext fun m => e2 _ (by simp),
      e2 _ (by simp), e1 _ (by simp)⟩
  obtain ⟨s, hs⟩ := extended_model.finite N' _ (extended_model.both _ _ norm_nonneg_z (hP L Ω F t hb hg ρ r E η ξ hE n d hd))
  choose z' μ 𝒱 hpr hc using hG
  have main : ∀ (ι : Type) [Fintype ι] (u : ι → F) (m : ℤ) (ζ : ring_hom_data L t → ℝ), u ≠ 0 → (∀ i, u i ∈ E.X.R m 0) →
      (∀ (γ : Ω ≃ₐ[N'.1] Ω) i, (j (quadratic_integral_bound h0 γ)).σ (u i) = u i) → (∀ b, z b = 0 → ζ b = 0) →
      (∀ b b', ring_hom_data.equivalent_characters N' b b' → ζ b = ζ b') → (∀ b, ∀ q ∈ E.X.R m 0, q ≠ 0 →
        (∀ V ∈ 𝒱 b, V.valuation q = Finset.univ.sup fun i => V.valuation (u i)) → weighted_sum_with_shift E.X (μ b) m q ≤ ζ b) →
      almost_every_def L Ω u (uniform_measure_bound L t E d m ζ) := by
    intro ι _ u m ζ u0 hu hfix obtain_laurent h_periodic_root hw
    obtain ⟨Z, morphism_evaluation_at_points, hl⟩ := (hY L Ω F ι u).2 u0 (s.biUnion 𝒱) fun V hV => by
      obtain ⟨b, -, hV⟩ := Finset.mem_biUnion.1 hV
      exact over_valuation_subring_extended_scheme_cofinal_bounds ((hc b).t_maps_to_aeval V hV)
    refine ⟨Z, morphism_evaluation_at_points, fun l hl' b => ?_⟩
    obtain ⟨q0, hq⟩ := hl l hl'
    rcases hs b with ⟨e, -, -, -, h, -⟩ | ⟨b', hb', e⟩
    · exact ⟨0, h.depth, by simp [weighted_sum_with_shift, obtain_laurent b e]⟩
    obtain ⟨γ, hm⟩ := extended_model.conj N' b b' e
    have hf := hj.fixed (quadratic_integral_bound h0 γ)
    obtain ⟨μ', sub_index_family, p1, p2⟩ := hC L Ω F t hb hg ρ r E η ξ hE _ hf b b' n d _ _ _
      (fun a => by rw [hj.base, coercion_compat_galois_action, hm a]) (hc b')
    rw [Finset.image_congr (g := id) (fix γ), Finset.image_id] at p1
    have eval_one_neg_three_sum_twelve : (j (quadratic_integral_bound h0 γ)).σ (∑ i, card_le_pow_self Ω (l i) * u i) = ∑ i, card_le_pow_self Ω (l i) * u i := by
      simp only [map_sum, map_mul, hfix, card_le_pow_self, FieldIsomorphism.comm, hf.const]
    refine ⟨μ', p1.depth, ?_⟩
    rw [← eval_one_neg_three_sum_twelve, p2 _ _ q0, h_periodic_root b b' e]
    refine hw b' _ (Submodule.sum_mem _ fun i _ => ?_) q0 fun V hV => hq V (Finset.mem_biUnion.2 ⟨b', hb', hV⟩)
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hu i)
  refine ⟨main _ _ _ z g_at_base (fun i => (hR i.1 i.2).2) (fun γ i => congrArg (·.g.2) (fix γ i.1 i.2)) (fun _ => id)
    (fun b b' e => hN₀ b b' fun a ha => e a (h0 (hN ha))) fun b q hq q0 h => ?_,
    main _ _ _ 0 s0 (fun i => (hR i.1 i.2).1) (fun γ i => congrArg (·.s) (fix γ i.1 i.2)) (fun _ _ => rfl)
      (fun _ _ _ => rfl) fun b q hq q0 h => ?_,
    main _ _ _ 0 relative_measure_of_cell_submodule (fun i => ((hE.can b₀).1 i.1 i.2).1) (fun γ i => (hj.fixed _).l i.1 i.2) (fun _ _ => rfl)
      (fun _ _ _ => rfl) fun b q hq q0 h => ?_⟩
  · exact ((hc b).top q hq q0 fun V hV => (h V hV).trans (Finset.sup_attach d fun i => V.valuation i.g.2)).trans
      (hpr b)
  · exact (hc b).twist q hq q0 fun V hV => (h V hV).trans (Finset.sup_attach d fun i => V.valuation i.s)
  · exact (hc b).can q hq q0 fun V hV => (h V hV).trans (Finset.sup_attach E.l V.valuation)

theorem main_result_b : main_number_theoretic_result := by
  intro o hL hO hF L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE φ ε hφ hc hε
  obtain ⟨k, hT, hA, hP⟩ : main_prop_structure ∧ geometric_data ∧ cofinal_bound_existence ∧ dominated_by_weights := ⟨o.k, o.twist, o.apply_endo_to_family, o.case_split_fn⟩
  have extended_model := k.local_existence_main hb
  obtain ⟨a, ha0, ha⟩ := extended_model.both _ _ hφ.2 (hP L Ω F t hb hg ρ r E η ξ hE).2
  have hi : finite_dg_structure fun b : ring_hom_data L t => if neg_log (b.1 a) = 0 then (0 : ℝ) else 1 :=
    extended_model.map₂ (fun u _ => if u = 0 then (0 : ℝ) else 1) _ _ (by simp) (extended_model.product a ha0).1 hφ
  set χ : ring_hom_data L t → ℝ := fun b => if neg_log (b.1 a) = 0 then (0 : ℝ) else 1 with hχ
  have hm : 0 ≤ step_mean χ := extended_model.integral_axioms_2.nonneg χ hi fun b => by
    simp only [hχ, Pi.zero_apply]
    split_ifs <;> norm_num
  have he : 0 < ε / (step_mean χ + 1) := by positivity
  have hs : finite_dg_structure ((ε / (step_mean χ + 1)) • χ) := extended_model.map₂ (fun u _ => (ε / (step_mean χ + 1)) * u) _ _ (by simp) hi hi
  have hy : finite_dg_structure (φ + (ε / (step_mean χ + 1)) • χ) := extended_model.map₂ (fun u v => u + v) _ _ (by simp) hφ hs
  set y := φ + (ε / (step_mean χ + 1)) • χ with h_directed
  have good : ∀ b : ring_hom_data L t, b.1 a = 1 → ∀ n ≥ 3, ∃ d d', good_function_structure_probabilistic_independence_bounds L t E (n * n) n b.1 d d' (y b) := fun b h n hn => by
    obtain ⟨h0, S, M, hM, hS, hc⟩ := ha b h
    obtain ⟨G, hG⟩ := (hT L Ω F t hb hg E.X b S M hM.model ∅ hM).2.2 hS n hn
    exact hO L Ω F t hb hg ρ r E η ξ hE b S M ∅ 0 n G 1 _ hM (by omega) hG
      ⟨fun _ => rfl, fun _ => ⟨le_rfl, show 1 ≤ n by omega⟩, by simp⟩
      (by simpa [h_directed, hχ, h0, h, valuation_one_eq_zero_reduced_basis_valuation, threshold_power, extended_scheme_cofinal_bounds.threshold_power, eta_set_definition, special_element_set_scheme_height_bounds_3] using hc)
  have all : ∀ b : ring_hom_data L t, ∃ n₀ > 0, ∀ n > 0, n₀ ∣ n → ∃ d d', good_function_structure_probabilistic_independence_bounds L t E (n * n) n b.1 d d' (y b) := fun b => by
    by_cases h : b.1 a = 1
    · exact ⟨3, by norm_num, fun n h0 hn => good b h n (Nat.le_of_dvd h0 hn)⟩
    obtain ⟨S, M, P, ω, hM, hω, hc⟩ := hc b _ he
    obtain ⟨n₁, h₁, hn₁⟩ := hL L Ω F t hb hg E.X b S M hM.model P hM ω hω
    obtain ⟨n₀, hn₀⟩ := (hT L Ω F t hb hg E.X b S M hM.model P hM).2.1
    refine ⟨(n₀ + 1) * n₁, by positivity, fun n h0 hn => ?_⟩
    obtain ⟨G, hG⟩ := hn₀ n ((Nat.le_succ _).trans (Nat.le_of_dvd h0 ((dvd_mul_right _ _).trans hn)))
    obtain ⟨k', hk'⟩ := hn₁ n h0 ((dvd_mul_left _ _).trans hn)
    have h' : neg_log (b.1 a) ≠ 0 := fun e => h <| by
      have h0 : b.1 a ≠ 0 := by simpa using ha0
      exact le_antisymm ((valuation_antitone_reduced_basis_valuation_3 one_ne_zero h0).1 (by rw [valuation_one_eq_zero_reduced_basis_valuation, e]))
        ((valuation_antitone_reduced_basis_valuation_3 h0 one_ne_zero).1 (by rw [valuation_one_eq_zero_reduced_basis_valuation, e]))
    exact hO L Ω F t hb hg ρ r E η ξ hE b S M P ω n G k' _ hM h0 hG hk' (by simpa [h_directed, hχ, h', threshold_power] using hc)
  choose n₀ h₀ hn₀ using all
  obtain ⟨N₀, hN₀⟩ := hy.1
  obtain ⟨N, j, hN, hj⟩ := hA L Ω F t hb hg ρ r E η ξ hE N₀
  obtain ⟨s, hs'⟩ := extended_model.finite N (fun b => b.1 a = 1) ⟨a, ha0, fun _ h => h⟩
  have hp : 0 < 3 * ∏ b ∈ s, n₀ b := mul_pos (by norm_num) (Finset.prod_pos fun b _ => h₀ b)
  refine ⟨y, (3 * ∏ b ∈ s, n₀ b) * (3 * ∏ b ∈ s, n₀ b), _, hp, hy, ?_, fun b => ?_⟩
  · rw [h_directed, extended_model.integral_axioms_2.add _ _ hφ hs, extended_model.integral_axioms_2.smul _ _ hi, add_le_add_iff_left, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  rcases hs' b with h | ⟨b', hb', h⟩
  · exact good b h _ (Nat.le_of_dvd hp (dvd_mul_right _ _))
  obtain ⟨γ, hm⟩ := extended_model.conj N b b' h
  obtain ⟨d, d', h1⟩ := hn₀ b' _ hp ((Finset.dvd_prod_of_mem _ hb').mul_left 3)
  have hm' : b.row_op_closed_property (j γ).τ b' := fun a => by rw [hj.base, hm a]
  have e : y b = y b' := hN₀ b b' fun a ha' => h a (hN ha')
  exact ⟨_, _, e ▸ hF L Ω F t hb hg ρ r E η ξ hE _ (hj.fixed γ) b b' _ _ d d' _ hm' h1⟩

theorem main_result_c : long_chain_implies_uniform_derivation_witness := by
  intro o hF hM hS hP hB L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE y n N valuation_bound_submodule_2 hy hex
  have extended_model := o.k.local_existence_main hb
  obtain ⟨⟨N₀, hN₀⟩, hy0⟩ := hy
  obtain ⟨T, j, hN, ha⟩ := o.apply_endo_to_family L Ω F t hb hg ρ r E η ξ hE N₀
  have l1 : ∀ (f : ExtData Ω F ρ → ExtData Ω F ρ) (d : Finset (ExtData Ω F ρ ⊕ ExtData Ω F ρ)),
      (d.image (Sum.map f f)).toLeft = d.toLeft.image f ∧ (d.image (Sum.map f f)).toRight = d.toRight.image f :=
    fun f d => ⟨by ext; simp, by ext; simp⟩
  have norm_ratio_bound_special : ∀ i : ExtData Ω F ρ, ∃ N' : finite_intermediate_fields L t, ∀ γ γ', (∀ a ∈ N'.1, γ a = γ' a) → i.map_4 (j γ) = i.map_4 (j γ') := by
    intro i
    choose lv hlv using ha.cont
    obtain ⟨N', -, h1, h2, -⟩ := bracketing_existence_bound extended_model (Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}) lv T
      (insert i.c (Finset.univ.image i.e))
    refine ⟨N', fun γ γ' h => ?_⟩
    have e1 : ∀ f ∈ Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}, (j γ).σ f = (j γ').σ f :=
      fun f hf => hlv f γ γ' fun a ha' => h a (h1 f hf ha')
    have e2 : ∀ a ∈ insert i.c (Finset.univ.image i.e), (j γ).τ a = (j γ').τ a :=
      fun a ha' => by rw [ha.base, ha.base, h a (h2 a ha')]
    simp only [ExtData.map_4, ExtData.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨funext fun m => e1 _ (by simp), e1 _ (by simp)⟩, e1 _ (by simp), funext fun m => e2 _ (by simp),
      e2 _ (by simp), e1 _ (by simp)⟩
  refine (o.glue L Ω t hb (ExtData Ω F ρ ⊕ ExtData Ω F ρ) T (fun c => Sum.map (ExtData.smul_2 c) (ExtData.smul_2 c))
    (fun γ => Sum.map (ExtData.map_4 (j γ)) (ExtData.map_4 (j γ))) (fun b d => good_function_structure_probabilistic_independence_bounds L t E n N b.1 d.toLeft d.toRight (y b))
    (fun b d => Sum.elim (val_subring_condition b.1 d.toLeft) (index_membership_condition_integral_section_main b.1 d.toRight)) (fun i => ?_) (fun γ b b' d hm h => ?_)
    (fun b => ?_) (fun b d h => ?_) (fun b d d' h hs hd => ?_) (fun b d c hc h => ?_)
    fun b₀ b₁ d d' h h' => ?_).elim fun d hd => ⟨_, _, hd⟩
  · rcases i with i | i <;> exact (norm_ratio_bound_special i).imp fun _ h γ γ' e => by simp [h γ γ' e]
  · have e : y b = y b' := hN₀ b b' fun a ha' => by
      rw [hm a]
      exact congrArg b.1 (γ.commutes ⟨a, hN ha'⟩).symm
    have := hF L Ω F t hb hg ρ r E η ξ hE _ (ha.fixed γ) b b' n N _ _ _ (fun a => by rw [ha.base, hm a]) h
    rw [← (l1 _ d).1, ← (l1 _ d).2, ← e] at this
    convert this
  · obtain ⟨d, d', h⟩ := hex b
    exact ⟨d.disjSum d', by simpa using h⟩
  · refine nonempty_prop_monotone (extended_model.both _ _ hy0 (extended_model.both _ _ (hP L Ω F t hb hg ρ r E η ξ hE b n N _ _ valuation_bound_submodule_2 h.1)
      (o.integer_span_val L Ω F t hb hg ρ r E η ξ hE n _ h.1.adm))) fun b' ⟨h0, h1, _, h2, _, h3, _⟩ => ?_
    exact ⟨h1.1, 0, 0, ∅, h0 ▸ h2, by rwa [mul_zero]⟩
  · refine hM L Ω F t hb hg ρ r E η ξ hE b n N _ _ _ _ _ h (Finset.toLeft_subset_toLeft hs)
      (Finset.toRight_subset_toRight hs) (fun i hi => by simpa using hd (.inl i) (by simpa using hi)) fun i hi => ?_
    rcases hd (.inr i) (by simpa using hi) with h1 | h1
    · exact fun V _ => Submodule.subset_span (Finset.mem_image_of_mem ExtData.g (by simpa using h1))
    · exact h1
  · have := hS L Ω F t hb hg ρ r E η ξ hE b n N _ _ _ c hc h
    rw [← (l1 _ d).1, ← (l1 _ d).2] at this
    convert this
  · obtain ⟨b₂, -, h2⟩ := nonempty_measurable_set o.k hb (hP L Ω F t hb hg ρ r E η ξ hE b₀ n N _ _ valuation_bound_submodule_2 h.1)
    obtain ⟨A, hA⟩ := o.bounded L Ω F t hb hg ρ r E η ξ hE b₂ n _ _ h2 h'.1.adm
    obtain ⟨A', hA'⟩ := hB L Ω F t hb hg ρ r E η ξ hE b₀ b₁ n N _ _ _ _ h.1 h'.1
    refine ⟨A ∪ A', fun b c c' hc h1 h2 i hi => ?_⟩
    rcases i with i | i
    · have := hA b c c' hc h1 (fun a ha => h2 a (by simp [ha])) i (by simpa using hi)
      rw [← (l1 _ d).1] at this
      simp only [Sum.map_inl, Sum.elim_inl]
      convert this
    · have := hA' b c c' hc h1 (fun a ha => h2 a (by simp [ha])) i (by simpa using hi)
      rw [← (l1 _ d).2] at this
      simp only [Sum.map_inr, Sum.elim_inr]
      convert this

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup
