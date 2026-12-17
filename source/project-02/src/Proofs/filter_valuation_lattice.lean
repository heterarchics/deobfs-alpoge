import Proofs.ultraproduct_fiber_transfer

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework

open reduced_basis_valuation Filter

namespace filter_eventually_and_valuation_bounds

theorem filter_eventually_iff_prop {I : Type} {l : Filter I} [l.NeBot] {A : I → Prop} {B : Prop}
    (h : ∀ᶠ i in l, (A i ↔ B)) : (∀ᶠ i in l, A i) ↔ B := by
  refine ⟨fun hA => ?_, fun hB => h.mono fun i hi => hi.2 hB⟩
  obtain ⟨i, h1, h2⟩ := (hA.and h).exists
  exact h2.1 h1

theorem ultrafilter_eventually_iff {I : Type} (U : Ultrafilter I) {A : I → Prop} {B : Prop}
    (h : (∀ᶠ i in U, A i) ↔ B) : ∀ᶠ i in U, (A i ↔ B) := by
  by_cases hB : B
  · exact (h.2 hB).mono fun i hi => iff_of_true hi hB
  · have hn : ∀ᶠ i in U, ¬A i := Ultrafilter.eventually_not.2 (mt h.1 hB)
    exact hn.mono fun i hi => iff_of_false hi hB

theorem valuation_neg_twice_K {k F : Type} [Field k] [Field F] [Algebra k F] (P : valuation_subring_data_reduced_basis_valuation k F) {n : ℤ} {a : F}
    (ha : a ∈ P.R) (hn : n ≤ 0) : P.upper_tail_sup n a := by
  refine Or.inr ?_
  unfold valuation_subring_data_reduced_basis_valuation.to_fin_conversion
  simp only [ha, ↓reduceIte]
  exact hn.trans (Int.natCast_nonneg _)

theorem frame_characterization_filter_eventually_and_valuation_bounds {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) : tower_solution X b ↔ Function.Injective b ∧ 2 ≤ s ∧
      (∀ y : valuation_subring_data_reduced_basis_valuation k K, y.upper_tail_sup 0 X.x → X.K y ≠ 0 → y.val X.x ∈ Set.range b) ∧
      ∀ y : valuation_subring_data_reduced_basis_valuation k K, y.upper_tail_sup (-1) X.x :=
  ⟨fun h => ⟨h.inj, h.two, h.restricted_degree, h.inf⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

end filter_eventually_and_valuation_bounds

open filter_eventually_and_valuation_bounds in
theorem lattice_reduction_implies_special_element_transfer : lattice_reduction_implication_chain_a := by
  intro hL hC I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ h_intro_130 X₀ X sp hx homogeneous_submodule_as_span s b
  obtain ⟨hK, submodule_prop_2, -⟩ := hC I U k₀ F₀ k F φ Φ h_intro_130 X₀ X sp hx homogeneous_submodule_as_span
  have hinj : ∀ᶠ i in U, (Function.Injective (fun j => φ i (b j)) ↔ Function.Injective b) := by
    have h2 : ∀ᶠ i in U, ∀ p : Fin s × Fin s, (φ i (b p.1) = φ i (b p.2) ↔ b p.1 = b p.2) :=
      eventually_all.2 fun p => h_intro_130.const.map_eq_iff_x (b p.1) (b p.2)
    filter_upwards [h2] with i hi
    exact ⟨fun h j j' e => h ((hi (j, j')).2 e), fun h j j' e => h ((hi (j, j')).1 e)⟩
  have h_diff_det_hyp : (∀ᶠ i in U, ∀ y : valuation_subring_data_reduced_basis_valuation k (F i), y.upper_tail_sup 0 (X i).x → (X i).K y ≠ 0 →
      y.val (X i).x ∈ Set.range (fun j => φ i (b j))) ↔
      ∀ y : valuation_subring_data_reduced_basis_valuation k₀ F₀, y.upper_tail_sup 0 X₀.x → X₀.K y ≠ 0 → y.val X₀.x ∈ Set.range b := by
    constructor
    · intro h P hP hKP
      have h1 : ∀ᶠ i in (U : Filter I), P.val X₀.x ∈ Set.range b := by
        filter_upwards [h, hx, homogeneous_submodule_as_span.ge P 0 X₀.x, hK P, homogeneous_submodule_as_span.val P X₀.x,
          eventually_all.2 fun j => h_intro_130.const.map_eq_iff_x (P.val X₀.x) (b j)] with i hi hxi independent_on_Z mem_range_fn frame_derivative_formula heq
        obtain ⟨j, hj⟩ := hi (sp i P) (by rw [hxi]; exact independent_on_Z.2 hP) (by rw [mem_range_fn]; exact hKP)
        rw [hxi, frame_derivative_formula] at hj
        exact ⟨j, ((heq j).1 hj.symm).symm⟩
      exact h1.exists.elim fun _ h => h
    · intro h0
      filter_upwards [submodule_prop_2, hx, (eventually_all_finset X₀.K.support).2 fun P _ => homogeneous_submodule_as_span.ge P 0 X₀.x,
        (eventually_all_finset X₀.K.support).2 fun P _ => homogeneous_submodule_as_span.val P X₀.x] with i h1 hxi h2 h3
      intro y hy h_nf_bounds
      obtain ⟨P, hP, rfl⟩ := h1 y h_nf_bounds
      have h_weighted_homog_sum : P ∈ X₀.K.support := Finsupp.mem_support_iff.2 hP
      rw [hxi] at hy ⊢
      obtain ⟨j, hj⟩ := h0 P ((h2 P h_weighted_homog_sum).1 hy) hP
      exact ⟨j, by rw [h3 P h_weighted_homog_sum, ← hj]⟩
  have hinf : (∀ᶠ i in U, ∀ y : valuation_subring_data_reduced_basis_valuation k (F i), y.upper_tail_sup (-1) (X i).x) ↔ ∀ y : valuation_subring_data_reduced_basis_valuation k₀ F₀, y.upper_tail_sup (-1) X₀.x := by
    constructor
    · intro h P
      have h1 : ∀ᶠ i in (U : Filter I), P.upper_tail_sup (-1) X₀.x := by
        filter_upwards [h, hx, homogeneous_submodule_as_span.ge P (-1) X₀.x] with i hi hxi independent_on_Z
        exact independent_on_Z.1 (hxi ▸ hi (sp i P))
      exact h1.exists.elim fun _ h => h
    · intro h0
      have : ∀ i, Nonempty (valuation_subring_data_reduced_basis_valuation k (F i)) := fun i => @Infinite.nonempty _ (hL.infinitely_many_valuations_2 k (F i))
      refine ultrafilter_eventually_forall U (fun i (y : valuation_subring_data_reduced_basis_valuation k (F i)) => y.upper_tail_sup (-1) (X i).x) fun Q => ?_
      rcases homogeneous_submodule_as_span.all Q with h_generic | ⟨P, hP⟩
      · filter_upwards [h_generic X₀.x, hx] with i h1 h2
        rw [h2]
        exact valuation_neg_twice_K (Q i) h1 (by norm_num)
      · filter_upwards [hP, hx, homogeneous_submodule_as_span.ge P (-1) X₀.x] with i h1 h2 h3
        rw [h1, h2]
        exact h3.2 (h0 P)
  refine ⟨ultrafilter_eventually_iff U ?_, fun h => eventually_all.2 fun j => ?_⟩
  · simp only [frame_characterization_filter_eventually_and_valuation_bounds, eventually_and, eventually_const]
    rw [filter_eventually_iff_prop hinj, h_diff_det_hyp, hinf]
  · rcases h j with ⟨n, hn⟩ | ⟨y, hy0, y_hyp, hyv⟩
    · filter_upwards [h_intro_130.const.natCast n] with i hi
      exact Or.inl ⟨n, by rw [hn, hi]⟩
    · filter_upwards [hx, homogeneous_submodule_as_span.ge y 0 X₀.x, hK y, homogeneous_submodule_as_span.val y X₀.x] with i h1 h2 h3 h4
      exact Or.inr ⟨sp i y, by rw [h1]; exact h2.2 hy0, by rw [h3]; exact y_hyp, by rw [h1, h4, hyv]⟩

end bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework
