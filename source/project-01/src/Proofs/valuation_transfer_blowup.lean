import Proofs.blowup_subalgebra
set_option autoImplicit false

namespace transcendence_bounded_freeness.reduction_norm_bound
open MvPolynomial IntermediateField reduction_valuation_roth reduction_valuation_roth.compatible_tau_lie
noncomputable section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

structure auxiliary_structure_for_height_bound (T : Set (k →+* k)) {M : ℕ} (δ n : ℕ) (F : Fin (M + 1) → tangent_space_structure M k) (Y : Set (Fin (M + 1) → k)) where
  (N r : ℕ)
  I : Ideal (tangent_space_structure N k)
  G : Fin (N + 1) → tangent_space_structure N k
  Γ : Ideal (MvPolynomial (Fin (M + 1) ⊕ Fin (N + 1)) k)
  prime : I.IsPrime
  hom : Hom I
  is_homogeneous_9 : ∀ j, (G j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ G P ∈ I
  nd : ∀ z : Fin (N + 1) → k, I ≤ witt_ideal k z → primrec_fst_of_tuple G z = 0 → z = 0
  dim : Algebra.trdeg k (tangent_space_structure N k ⧸ I) = n
  lin : ∀ P ∈ I, P.IsHomogeneous 1 → P = 0
  transfer_ideal_transfer : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (N + 1) → L), witt_ideal k x = I → ∀ a ∈ adjoin k (Set.range x),
    (∀ O : ValuationSubring L, Over k O → O.valuation a ≤ value_group_of_family O x) → a ∈ Submodule.span k (Set.range x)
  step : ∀ (v : Fin (M + 1) → k) z, Γ ≤ witt_ideal k (Sum.elim v z) → Γ ≤ witt_ideal k (Sum.elim (primrec_fst_of_tuple F v) (primrec_fst_of_tuple G z))
  scale : ∀ (v : Fin (M + 1) → k) z (c : k), c ≠ 0 → Γ ≤ witt_ideal k (Sum.elim v z) → Γ ≤ witt_ideal k (Sum.elim (c • v) (c ^ r • z))
  fin : ∀ v : Fin (M + 1) → k, {z | Γ ≤ witt_ideal k (Sum.elim v z)}.Finite
  dense : ∀ P ∉ I, ∃ p ∈ Y, ∃ z, Γ ≤ witt_ideal k (Sum.elim p z) ∧ I ≤ witt_ideal k z ∧ (∀ τ ∈ T, ∀ j, τ (z j) = z j) ∧ aeval z P ≠ 0
  twist : ∀ τ ∈ T, ∀ j l, MvPolynomial.map τ (G j) * G l - MvPolynomial.map τ (G l) * G j ∈ I

theorem val_compatibility [IsAlgClosed k] [CharZero k] (T : Set (k →+* k)) {M δ n : ℕ} {F : Fin (M + 1) → tangent_space_structure M k} {Y : Set (Fin (M + 1) → k)}
    {x : Fin (M + 1) → L} (hδ : δ ≠ 0) (h : Top k x) (hh : Hom (witt_ideal k x)) {l : Fin (M + 1)} (hl : x l ≠ 0)
    (hF : ∀ j, (F j).IsHomogeneous δ) (maps : ∀ P ∈ witt_ideal k x, bind₁ F P ∈ witt_ideal k x)
    (nd : ∀ v : Fin (M + 1) → k, witt_ideal k x ≤ witt_ideal k v → primrec_fst_of_tuple F v = 0 → v = 0) (dim : Algebra.trdeg k (tangent_space_structure M k ⧸ witt_ideal k x) = n)
    (hY : ∀ p ∈ Y, witt_ideal k x ≤ witt_ideal k p) (hd : ∀ G ∉ witt_ideal k x, ∃ p ∈ Y, aeval p G ≠ 0)
    (hT : ∀ p ∈ Y, ∀ τ ∈ T, (∀ i, τ (p i) = p i) ∧ ∃ c : k, c ≠ 0 ∧ ∀ i, τ (c * primrec_fst_of_tuple F p i) = c * primrec_fst_of_tuple F p i) :
    Nonempty (auxiliary_structure_for_height_bound T δ n F Y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hδ
  have hx : x ≠ 0 := Function.ne_iff.2 ⟨l, hl⟩
  obtain ⟨φ, hφ⟩ := h.top_extend_algebra_hom (y := primrec_fst_of_tuple F x) (kernel_ideal_uniqueness (fun i => IsIntegral.of_pow m.succ_pos (bounded_implies_integral (valuation_log_sup hh hx hF nd i)))
    (fun P hP => (aeval_bind₁ x F P).symm.trans (maps P hP)) dim)
  obtain ⟨r, hr⟩ := h.gen hh hl
  haveI : Module.Finite k (B k x (r + 1)) := Module.Finite.iff_fg.2 (hr _).1
  obtain ⟨N, β, q, hq⟩ := h.extend_derivations_to_adjoin hY hd (B k x (r + 1))
  haveI : Nontrivial (B k x (r + 1)) := ⟨⟨⟨_, power_mem_B l _⟩, 0, fun e => pow_ne_zero _ hl (congrArg Subtype.val e)⟩⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos_iff_nonempty.2 β.index_nonempty).ne'
  obtain ⟨w, embed_torsion⟩ : ∃ w : Fin (N + 1) → L, w = fun j => (β j : L) := ⟨_, rfl⟩
  have hw : ∀ j, w j ∈ B k x (r + 1) := fun j => embed_torsion ▸ (β j).2
  have sp : B k x (r + 1) ≤ Submodule.span k (Set.range w) := by
    rw [embed_torsion, show (Set.range fun j => (β j : L)) = (B k x (r + 1)).subtype '' Set.range β from Set.range_comp _ _,
      ← Submodule.map_span, β.span_eq, Submodule.map_subtype_top]
  have li : LinearIndependent k w := embed_torsion ▸ β.linearIndependent.map' (B k x (r + 1)).subtype (Submodule.ker_subtype _)
  choose G hG gb_result using fun j => triple_from_pair (fun j hj => (hr j).2 (Nat.le_of_succ_le hj)) sp m (mul_comm (m + 1) (r + 1) ▸
    bounded_set_power_inclusion (w := fun i => φ.toRingHom (x i)) (fun i O hO => by
      rw [show φ.toRingHom (x i) = _ from hφ i]; exact valuation_bound_homogeneous_eval_reduction_valuation_roth O hO x (hF i))
      (ring_hom_preserves_bounded_valuation_transfer_blowup_scaling φ.toRingHom (fun c => ⟨c, φ.commutes c⟩) hx (hw j)))
  replace gb_result : ∀ j, φ (w j) = primrec_fst_of_tuple G w j := fun j => (gb_result j).symm
  have hs : ∀ c : k, c ≠ 0 → ∃ s : L →ₐ[k] L, (∀ i, s (x i) = algebraMap k L c * x i) ∧
      ∀ j, s (w j) = algebraMap k L (c ^ (r + 1)) * w j := fun c hc => by
    obtain ⟨s, hs⟩ := h.loc_scale hh hc
    exact ⟨s, hs, fun j => by rw [map_pow]; exact h.alg_equiv_scales_bounded_element hh hl s ((map_ne_zero _).2 hc) hs (hw j)⟩
  have choice_I2_lower_bound : ∀ i, IsIntegral (Algebra.adjoin k (Set.range w)) (x i) := fun i =>
    IsIntegral.of_pow r.succ_pos (subalgebra_member_is_integral (Algebra.span_le_adjoin k _ (sp (power_mem_B i _))))
  have step : ∀ (v : Fin (M + 1) → k) z, witt_ideal k (Sum.elim x w) ≤ witt_ideal k (Sum.elim v z) →
      witt_ideal k (Sum.elim x w) ≤ witt_ideal k (Sum.elim (primrec_fst_of_tuple F v) (primrec_fst_of_tuple G z)) := fun v z ratio_le_sum_cross => by
    convert kernel_transfer_via_polynomials ratio_le_sum_cross φ (Sum.elim (fun i => rename Sum.inl (F i)) fun j => rename Sum.inr (G j)) (by
      rintro (i | j) <;> simp [aeval_rename, primrec_fst_of_tuple, hφ, gb_result]) using 2
    ext (i | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, aeval_rename, primrec_fst_of_tuple, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have scale : ∀ (v : Fin (M + 1) → k) z (c : k), c ≠ 0 → witt_ideal k (Sum.elim x w) ≤ witt_ideal k (Sum.elim v z) →
      witt_ideal k (Sum.elim x w) ≤ witt_ideal k (Sum.elim (c • v) (c ^ (r + 1) • z)) := fun v z c hc ratio_le_sum_cross => by
    obtain ⟨s, s1, s2⟩ := hs c hc
    convert kernel_transfer_via_polynomials ratio_le_sum_cross s (Sum.elim (fun i => C c * X (.inl i)) fun j => C (c ^ (r + 1)) * X (.inr j)) (by
      rintro (i | j) <;> simp [s1, s2]) using 2
    ext (i | j) <;> simp
  have fin := lead_from_matrix fun j => bounded_implies_integral (hw j)
  have hψ : ∀ τ ∈ T, ∃ ψ : L →+* L, (∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ P)) ∧ ∀ j, ψ (w j) = w j := fun τ hτ => by
    have e : ∀ p ∈ Y, ∀ P, aeval p (MvPolynomial.map τ P) = 0 ↔ aeval p P = 0 := fun p hp P => by
      rw [← ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling τ τ (fun _ => rfl) (hT p hp τ hτ).1, map_eq_zero]
    obtain ⟨ψ, hψ⟩ := h.lift ((aeval x : tangent_space_structure M k →ₐ[k] L).toRingHom.comp (MvPolynomial.map τ)) fun P =>
      ⟨fun a => by_contra fun b => by obtain ⟨p, hp, c⟩ := hd P b; exact c ((e p hp P).1 (hY p hp a)),
        fun a => by_contra fun b => by obtain ⟨p, hp, c⟩ := hd _ b; exact c ((e p hp P).2 (hY p hp a))⟩
    refine ⟨ψ, hψ, fun j => ?_⟩
    have a1 : (fun i => ψ (x i)) = x := funext fun i => by simpa using hψ (X i)
    have a2 : ψ (w j) ∈ B k x (r + 1) := by
      have := ring_hom_preserves_bounded_valuation_transfer_blowup_scaling ψ (fun c => ⟨τ c, by simpa using hψ (C c)⟩) hx (hw j)
      rwa [a1] at this
    subst embed_torsion
    refine congrArg Subtype.val (β.ext_elem (x := ⟨_, a2⟩) (y := β j) fun i => ?_)
    refine (blowup_second_component_unique (hY _ (hq i).1) ((hq i).2 ⟨_, a2⟩) (eval_comp_ring_hom τ ψ hψ (hT _ (hq i).1 τ hτ).1 ((hq i).2 (β j)))).trans ?_
    rw [β.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  refine ⟨⟨N, r + 1, witt_ideal k w, G, witt_ideal k (Sum.elim x w), RingHom.ker_isPrime _, fun P hP j => homogeneous_component_vanishing_valuation_filtration (fun c hc => ?_) j, hG,
    fun P hP => ?_, fun z hz h0 => ?_, (le_antisymm (trdeg_quotient_bound fun j => bounded_implies_integral (hw j)) (trdeg_quotient_bound choice_I2_lower_bound)).trans dim, fun P hP h1 => ?_,
    fun L' _ _ y hy a ha hO => ?_, step, scale, fin, fun P hP => ?_, fun τ hτ j j' => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c r.succ_pos
    obtain ⟨s, -, h⟩ := hs c fun h => hc (by simp [h])
    rw [← funext h, ← comp_aeval_apply, show aeval w P = 0 from hP, map_zero]
  · rw [mem_kernel_iff_aeval_zero, aeval_bind₁, show (fun i => aeval w (G i)) = fun i => φ (w i) from (funext gb_result).symm, ← comp_aeval_apply,
      mem_kernel_iff_aeval_zero.1 hP, map_zero]
  · obtain ⟨u, u1, rfl⟩ := kernel_extension_algebraically_closed (Sum.elim x w) Sum.inr (by
      rintro (i | j)
      exacts [choice_I2_lower_bound i, subalgebra_member_is_integral (Algebra.subset_adjoin ⟨j, rfl⟩)]) z hz
    rw [← Sum.elim_comp_inl_inr u] at u1
    have a1 := step _ _ u1
    have a2 : u ∘ Sum.inl = 0 := nd _ (fun P hP => by
      have := mem_kernel_iff_aeval_zero.1 (u1 (x := rename Sum.inl P) (mem_kernel_iff_aeval_zero.2 (by rw [aeval_rename]; exact hP)))
      rwa [aeval_rename] at this) (funext fun i => by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (sp (power_mem_B i _))
        have := mem_kernel_iff_aeval_zero.1 (a1 (x := ∑ j, c j • X (.inr j) - X (.inl i) ^ (r + 1)) (mem_kernel_iff_aeval_zero.2 (by
          simp [-Fintype.sum_sum_type, hc])))
        simpa [-Fintype.sum_sum_type, h0] using this)
    by_contra a3
    refine ((Set.finite_singleton (0 : k)).infinite_compl.image (smul_left_injective k a3).injOn) ((fin 0).subset ?_)
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c r.succ_pos
    have := scale _ _ c (fun h => hc (by simp [h])) u1
    rwa [a2, smul_zero] at this
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (homogeneousSubmodule_one_eq_span_X.le h1)
    have := Fintype.linearIndependent_iff.1 li c (by simpa [mem_kernel_iff_aeval_zero] using hP)
    simp [this]
  · obtain ⟨ρ, hρ⟩ := (top_up_generates (k := k) (x := y)).top_extend_algebra_hom (y := w) (hy.symm.trans kernel_up_eq_kernel.symm)
    have a0 : up k y ≠ 0 := fun e => li.ne_zero 0 (by rw [← hρ, e]; exact map_zero ρ)
    have a1 := ring_hom_preserves_bounded_valuation_transfer_blowup_scaling ρ.toRingHom (fun c => ⟨c, ρ.commutes c⟩) a0 (alg_equiv_reflects_bounded (adjoin k (Set.range y)).val a0
      (s := ⟨a, ha⟩) (j := 1) fun O h => by rw [pow_one]; exact hO O h)
    rw [show (fun i => ρ.toRingHom (up k y i)) = w from funext hρ] at a1
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (sp (mul_one (r + 1) ▸ bounded_set_power_inclusion hw a1))
    have a2 : ∑ j, c j • up k y j = ⟨a, ha⟩ := ρ.toRingHom.injective (by
      rw [← hc]; show ρ _ = _; simp [hρ])
    refine (Submodule.mem_span_range_iff_exists_fun k).2 ⟨c, ?_⟩
    have := congrArg (adjoin k (Set.range y)).val a2
    simp only [map_sum, map_smul] at this
    exact this
  · obtain ⟨p, hp, z, a1, a2⟩ := h.blowup_nonvanishing_second_component hY hd w (b := aeval w P) hP
    refine ⟨p, hp, z, blowup_preserves_rank_inequality (hY p hp) (by rintro (i | j); exacts [blowup_contains_diagonal i, a1 j]), blowup_preserves_rank_inequality (hY p hp) a1, fun τ hτ j => ?_,
      a2 _ (ev_multivariate_polynomial a1 P)⟩
    obtain ⟨ψ, box_power, box_scalar_multiple⟩ := hψ τ hτ
    exact blowup_second_component_unique (hY p hp) (box_scalar_multiple j ▸ eval_comp_ring_hom τ ψ box_power (hT p hp τ hτ).1 (a1 j)) (a1 j)
  · obtain ⟨ψ, box_power, box_scalar_multiple⟩ := hψ τ hτ
    have card_le_two_pow_threshold : ∀ c, ψ (algebraMap k L c) = algebraMap k L (τ c) := fun c => by simpa using box_power (C c)
    have complex_expression_le_bound : ∀ i, ψ (x i) = x i := fun i => by simpa using box_power (X i)
    have bound_le_two_pow_threshold : ψ (φ (w j / w j')) = φ (ψ (w j / w j')) := alg_hom_agree_on_adjoin (ψ.comp φ.toRingHom) (φ.toRingHom.comp ψ)
      (fun c => by show ψ (φ _) = φ (ψ _); rw [φ.commutes, card_le_two_pow_threshold, φ.commutes]) (fun i i' => by
        show ψ (φ _) = φ (ψ _)
        by_cases h0 : x i' = 0
        · simp [h0]
        have c1 := (map_ne_zero φ).2 h0
        have c2 : MvPolynomial.map τ (F i) * F i' - MvPolynomial.map τ (F i') * F i ∈ witt_ideal k x := by_contra fun e => by
          obtain ⟨p, hp, d⟩ := hd _ e
          obtain ⟨d1, c, d2, d3⟩ := hT p hp τ hτ
          refine d (mul_left_cancel₀ ((map_ne_zero τ).2 d2) ?_)
          have two_le_W3_two_pow_2 := d3 i
          have complex_sum_le := d3 i'
          simp only [map_sub, map_mul, ← ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling τ τ (fun _ => rfl) d1, primrec_fst_of_tuple] at two_le_W3_two_pow_2 complex_sum_le ⊢
          linear_combination aeval p (F i') * two_le_W3_two_pow_2 - aeval p (F i) * complex_sum_le
        rw [mem_kernel_iff_aeval_zero, map_sub, map_mul, map_mul, ← box_power, ← box_power, sub_eq_zero] at c2
        rw [map_div₀, map_div₀, map_div₀, complex_expression_le_bound, complex_expression_le_bound, map_div₀, div_eq_div_iff ((map_ne_zero ψ).2 c1) c1, hφ, hφ]
        exact c2.trans (mul_comm _ _)) _ (h.ratio_of_same_ball_in_adjoin hh hl (hw j) (hw j'))
    have c1 := (map_ne_zero φ).2 (li.ne_zero j')
    rw [map_div₀, map_div₀, map_div₀, box_scalar_multiple, box_scalar_multiple, map_div₀, div_eq_div_iff ((map_ne_zero ψ).2 c1) c1, gb_result, gb_result] at bound_le_two_pow_threshold
    rw [mem_kernel_iff_aeval_zero, map_sub, map_mul, map_mul, ← ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling τ ψ card_le_two_pow_threshold box_scalar_multiple, ← ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling τ ψ card_le_two_pow_threshold box_scalar_multiple, sub_eq_zero]
    exact bound_le_two_pow_threshold.trans (mul_comm _ _)

end
end transcendence_bounded_freeness.reduction_norm_bound
