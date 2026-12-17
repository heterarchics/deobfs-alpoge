import Proofs.ideal_saturation_main_2
set_option autoImplicit false

open MvPolynomial ideal_saturation_main_theorems derivation_frame_existence

theorem ideal_saturation_main_theorems.main_implication_chain_5_2 : ideal_saturation_main_theorems.saturation_axioms → ideal_saturation_main_theorems.graded_system_axioms → ideal_saturation_main_theorems.is_denominator → ideal_saturation_main_theorems.ideal_characterization_by_property := by
  intro hSB h_extra_18 const_fn_bound N n d a b K J _ _ _ I G hM h_shift_integrality hG
  obtain ⟨h1, h2, -, -, h5, reduction_coordinate_height_dichotomy, -⟩ := hSB N K (ideal_saturation_main_theorems.gen G)
  obtain ⟨existence_special_eigenvector, -, -, -⟩ := h_extra_18 N K J G
  have hgen : ideal_saturation_main_theorems.gen G = Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} := by
    show Ideal.span (Set.range G) = _
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 fun g hg => ?_)
    · rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ((hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩))
    · exact (Submodule.span_le (p := (Ideal.span (Set.range G)).restrictScalars K)).2
        (fun x hx => Ideal.subset_span hx) ((hG g).2 hg)
  have h_t_mem_invariant : ideal_saturation_main_theorems.saturation_2 (ideal_saturation_main_theorems.gen G) = I := by
    ext f
    rw [hM.cut f, ← hgen]
    exact Iff.rfl
  obtain ⟨P, hPp, integral_poly, h_integral_7⟩ := hM.integral K (RingHom.id K)
  have map_id_eq_x : I.map (MvPolynomial.map (RingHom.id K)) = I := by
    rw [show (MvPolynomial.map (RingHom.id K) : ideal_saturation_main_theorems.exponential_map_posdef N K →+* ideal_saturation_main_theorems.exponential_map_posdef N K) = RingHom.id _ from
      RingHom.ext MvPolynomial.map_id, Ideal.map_id]
  have inf_pow_neg_pow_sub_eq : ideal_saturation_main_theorems.saturation_2 I = I := by rw [← h_t_mem_invariant]; exact h2
  have hIP : ∀ f ∈ I, f ∈ P := fun f hf => (integral_poly f).2 (by rw [map_id_eq_x]; exact fun _ => ⟨0, by simpa using hf⟩)
  have local_hyp_2 : ∀ f ∈ P, f ∈ I := fun f hf => by
    have h := (integral_poly f).1 hf
    rw [map_id_eq_x] at h
    rw [← inf_pow_neg_pow_sub_eq]
    exact h
  have norm_map_le_2 : ∀ l, (X l : ideal_saturation_main_theorems.exponential_map_posdef N K) ∉ P := fun l h =>
    MvPolynomial.X_ne_zero l (h_integral_7 _ h (MvPolynomial.isHomogeneous_X (R := K) l))
  obtain ⟨e, γ, hc⟩ := hM.canonical
  have power_series_homogenized_eval : ideal_saturation_main_theorems.exists_good_kahler_form n a b e (ideal_saturation_main_theorems.gen G) γ := (reduction_coordinate_height_dichotomy n a b e γ).1 (by rw [h_t_mem_invariant]; exact hc)
  have hfr : ∀ (k : Type) [Field k] (φ : K →+* k) (x : Fin N → k), ideal_saturation_main_theorems.is_pull_family (ideal_saturation_main_theorems.gen G) φ x →
      ∃ w : Fin (n + 1) → Fin N → k, ideal_saturation_main_theorems.matrix_submodule_retraction (ideal_saturation_main_theorems.gen G) φ x w := by
    intro k _ φ x hx
    obtain ⟨w, -, hw, hs, -⟩ := power_series_homogenized_eval.2 k φ x hx.1 hx.2
    exact ⟨w, hw, hs⟩
  have eval_homogeneous_scaling_integral_nullstellensatz : ideal_saturation_main_theorems.strong_effective_nullstellensatz_c (N - (n + 1)) G := by
    refine const_fn_bound N (N - (n + 1)) K J G (fun k _ φ x hx => ?_) (fun ι κ => ?_)
    · obtain ⟨w, hw⟩ := hfr k φ x hx
      exact (((existence_special_eigenvector k φ x).2 hx).2 n w hw).2.1
    · intro l
      obtain ⟨f, hf⟩ := h5 (det_update_col_def G ι κ) (fun k _ φ x hx => by
        obtain ⟨w, hw⟩ := hfr k φ x hx
        exact (((existence_special_eigenvector k φ x).2 hx).2 n w hw).2.2 ι κ) l
      have hfI : (X l * det_update_col_def G ι κ) ^ f ∈ I := by rw [← h_t_mem_invariant]; exact h1 hf
      have hm : det_update_col_def G ι κ ∈ P :=
        (hPp.mem_or_mem (hPp.mem_of_pow_mem f (hIP _ hfI))).resolve_left (norm_map_le_2 l)
      have h_def_6 : det_update_col_def G ι κ ∈ ideal_saturation_main_theorems.saturation_2 (ideal_saturation_main_theorems.gen G) := by rw [h_t_mem_invariant]; exact local_hyp_2 _ hm
      exact h_def_6 l
  have homogeneous_submodule_as_span : ideal_saturation_main_theorems.has_rational_expansion (ideal_saturation_main_theorems.gen G) := by
    intro k _ _ φ l hl
    obtain ⟨Q, hQp, h_integral_bound_2, integral_q⟩ := hM.integral k φ
    have hbound_3 : ∀ p ∈ I.map (MvPolynomial.map φ), p ∈ Q := fun p hp =>
      (h_integral_bound_2 p).2 fun _ => ⟨0, by simpa using hp⟩
    have delta_bound_hypothesis : (∑ i, C (l i) * X i : ideal_saturation_main_theorems.exponential_map_posdef N k) ∈ (I.map (MvPolynomial.map φ)).radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k), MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      by_cases h0 : x = 0
      · subst h0
        simp
      · have hon : ideal_saturation_main_theorems.is_pull_family (ideal_saturation_main_theorems.gen G) φ x := ⟨h0, fun f hf => by
          have hfI : f ∈ I := by rw [← h_t_mem_invariant]; exact h1 hf
          have := MvPolynomial.mem_zeroLocus_iff.1 hx _ (Ideal.mem_map_of_mem (MvPolynomial.map φ) hfI)
          simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] using this⟩
        have := hl x hon
        simpa [MvPolynomial.aeval_def, map_sum] using this
    obtain ⟨m, hm⟩ := delta_bound_hypothesis
    have l_pos : (∑ i, C (l i) * X i : ideal_saturation_main_theorems.exponential_map_posdef N k) = 0 := integral_q _ (hQp.mem_of_pow_mem m (hbound_3 _ hm))
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => (MvPolynomial.isHomogeneous_X (R := k) i).C_mul (l i))
    funext i
    have := congrArg (MvPolynomial.eval (Pi.single i (1 : k))) l_pos
    simpa [Pi.single_apply] using this
  refine ⟨?_, h_t_mem_invariant⟩
  unfold ideal_saturation_main_theorems.full_structural_property ideal_saturation_main_theorems.homogeneous_effective_property
  refine ⟨⟨fun j => ((hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)).2, eval_homogeneous_scaling_integral_nullstellensatz, e, γ, power_series_homogenized_eval⟩, homogeneous_submodule_as_span,
    by rw [h_t_mem_invariant]; exact h_shift_integrality, fun f hf hd => (hG f).2 ⟨by rw [← h_t_mem_invariant]; exact hf, hd⟩⟩
