import Proofs.submodule_rank_pair_property
import Proofs.laurent_series_valuation_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair.pair_galois_descent_twist

open Module IntermediateField bounded_height_framework.reduced_basis_valuation
open scoped NNReal Classical

section valuation_resultant_size

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem galois_aut_fixes_base (σ : Ω ≃ₐ[L⟮t⟯] Ω) (x : Ω) (hx : x ∈ L⟮t⟯) : σ x = x :=
  σ.commutes (⟨x, hx⟩ : L⟮t⟯)

def twist_by_automorphism_pair_galois_descent_twist (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : ring_hom_data L t) : ring_hom_data L t :=
  ⟨b.1.comap (σ : Ω →+* Ω), fun a ha => by
      have h := b.2.1 a ha
      simpa [galois_aut_fixes_base σ _ (IntermediateField.algebraMap_mem _ a)] using h, by
      have ht : σ t = t := galois_aut_fixes_base σ t (mem_adjoin_simple_self L t)
      have h := b.2.2
      simpa [ht, galois_aut_fixes_base σ _ (IntermediateField.algebraMap_mem _ _)] using h⟩

theorem twist_unique (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b b' : ring_hom_data L t) (h : b.row_op_closed_property σ b') : twist_by_automorphism_pair_galois_descent_twist σ b = b' :=
  Subtype.ext (Valuation.ext fun a => (h a).symm)

theorem pair_valuation_nonneg (N : finite_intermediate_fields L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : ring_hom_data L t) : 0 ≤ galois_invariant_weight N σ b := by
  unfold galois_invariant_weight ring_hom_data.stdBasis_x
  split_ifs
  · exact Real.sInf_nonneg fun x hx => hx.1.le
  · exact le_rfl

theorem fixed_implies_in_base (hB : transcendental_extension_setup L t) (N : finite_intermediate_fields L t) (x : Ω)
    (h : ∀ γ : Ω ≃ₐ[N.1] Ω, γ x = x) : x ∈ N.1 := by
  have := hB.char
  have := hB.closed
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have : CharZero N.1 := (algebraMap N.1 Ω).charZero
  have : Algebra.IsAlgebraic N.1 Ω := ⟨fun x => (hB.alg.isAlgebraic x).tower_top N.1⟩
  have : Normal N.1 Ω := normal_iff.mpr fun x =>
    ⟨(Algebra.IsAlgebraic.isAlgebraic x).isIntegral, IsAlgClosed.splits _⟩
  have : IsGalois N.1 Ω := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hx := (InfiniteGalois.mem_bot_iff_fixed x).mpr h
  rw [IntermediateField.mem_bot] at hx
  obtain ⟨y, rfl⟩ := hx
  exact y.2

end valuation_resultant_size


section good_tuple_structure_truncated_gauge_approximation

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}
  (C : derivation_interpolation_data L F t)

theorem rho_smul_compat (γ : Ω ≃ₐ[C.N.1] Ω) (c : Ω) (v : F) : C.ρ γ (c • v) = γ c • C.ρ γ v := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, C.aeval_intertwining]

theorem rho_sum_compat {r : ℕ} (γ : Ω ≃ₐ[C.N.1] Ω) (a : Fin r → Ω) (e : Fin r → F) :
    C.ρ γ (∑ i, a i • e i) = ∑ i, γ (a i) • C.ρ γ (e i) := by
  rw [map_sum]
  simp only [rho_smul_compat]

theorem span_membership {r : ℕ} (N : finite_intermediate_fields L t) (e : Fin r → F) {q : F} (hq : q ∈ lattice_span_set N e) :
    q ∈ Submodule.span Ω (Set.range e) := by
  obtain ⟨g, -, rfl⟩ := hq
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem fixed_element_in_span {r : ℕ} (e : Fin r → F) (he : ∀ γ i, C.ρ γ (e i) = e i) {q : F} (hq : q ∈ lattice_span_set C.N e)
    (γ : Ω ≃ₐ[C.N.1] Ω) : C.ρ γ q = q := by
  obtain ⟨g, hg, rfl⟩ := hq
  rw [rho_sum_compat]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hgi : γ (g i) = g i := γ.commutes ⟨g i, hg i⟩
  rw [he, hgi]

theorem galois_descent_characterization (hB : transcendental_extension_setup L t) {r : ℕ} (e : Fin r → F) (hli : LinearIndependent Ω e)
    (he : ∀ γ i, C.ρ γ (e i) = e i) (q : F) :
    q ∈ lattice_span_set C.N e ↔ q ∈ Submodule.span Ω (Set.range e) ∧ ∀ γ, C.ρ γ q = q := by
  refine ⟨fun hq => ⟨span_membership C.N e hq, fixed_element_in_span C e he hq⟩, fun ⟨hq, hfix⟩ => ?_⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hq
  refine ⟨a, fun i => fixed_implies_in_base hB C.N (a i) fun γ => ?_, rfl⟩
  have h := hfix γ
  rw [rho_sum_compat] at h
  simp only [he] at h
  have h0 := Fintype.linearIndependent_iff.mp hli (fun i => γ (a i) - a i)
    (by simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact sub_eq_zero.mp (h0 i)

theorem graded_component_mul [alg_closed_char_zero_with_transcendental_ext Ω F] (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) {m m' : ℤ} {x y : F} (hx : x ∈ X.R m 0)
    (hy : y ∈ X.R m' 0) : x * y ∈ X.R (m + m') 0 := by
  unfold Frame.R at *
  rw [hL.valuation_ring_membership] at *
  intro P
  have h := P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (hx P) (hy P)
  convert h using 1
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, add_mul]
  ring

variable {F' : Type} [Field F'] [Algebra Ω F'] (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F')

theorem semilinear_map_smul (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) (c : Ω) (v : F) :
    j (c • v) = σ c • j v := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, hj]

theorem semilinear_map_preserves_span (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {r : ℕ} (e : Fin r → F)
    {v : F} (frame_derivative_formula : v ∈ Submodule.span Ω (Set.range e)) : j v ∈ Submodule.span Ω (Set.range (j ∘ e)) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp frame_derivative_formula
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [semilinear_map_smul σ j hj]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem semilinear_map_symm_preserves_span (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {r : ℕ} (e : Fin r → F)
    {w : F'} (hw : w ∈ Submodule.span Ω (Set.range (j ∘ e))) : j.symm w ∈ Submodule.span Ω (Set.range e) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hw
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h : a i • (j ∘ e) i = j (σ.symm (a i) • e i) := by
    rw [semilinear_map_smul σ j hj, AlgEquiv.apply_symm_apply, Function.comp_apply]
  rw [h, RingEquiv.symm_apply_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

def hat_norm_transfer (n : ℤ) (b : ring_hom_data L t) (q : F') : ℝ≥0 := C.hat n (twist_by_automorphism_pair_galois_descent_twist σ b) (j.symm q)

theorem hat_galois_equivariance [alg_closed_char_zero_with_transcendental_ext Ω F] (make_bound_element : valuation_growth_and_submultiplicativity) (hB : transcendental_extension_setup L t) (hg : 2 ≤ genus_2 Ω F) {n : ℤ} (hn : 2 ≤ n) {q : F}
    (hq : q ∈ C.X.R n 0) (γ : Ω ≃ₐ[C.N.1] Ω) (b b' : ring_hom_data L t) (h : b.row_op_closed_property γ b') :
    C.hat n b' q = C.hat n b (C.ρ γ q) := by
  obtain ⟨r, e, hs, hli, hinv, -, log_height_rational_bound⟩ := (make_bound_element L Ω F t hB hg C n hn).2.2.1
  rw [← hs] at hq
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hq
  rw [log_height_rational_bound γ b b' h a, rho_sum_compat]
  simp only [hinv]

theorem hat_norm_diagonalization [alg_closed_char_zero_with_transcendental_ext Ω F] (hA : combined_axioms_bundle) (make_bound_element : valuation_growth_and_submultiplicativity) (hB : transcendental_extension_setup L t) (hg : 2 ≤ genus_2 Ω F)
    (row_op_closed : ∃ c ∈ C.N.1, σ c ≠ c) (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {n : ℤ}
    (hn : 2 ≤ n) {r : ℕ} (e : Fin r → F) (hli : LinearIndependent Ω e) (hR : ∀ i, e i ∈ C.X.R n 0)
    (hinv : ∀ γ i, C.ρ γ (e i) = e i) :
    admissible_pair_structure C.N σ j.toAddEquiv (C.hat n) (hat_norm_transfer C σ j n) e where
  sieve_swap_invariance := row_op_closed
  aeval_intertwining c v := semilinear_map_smul σ j hj c v
  conj b b' h v := by
    show C.hat n (twist_by_automorphism_pair_galois_descent_twist σ b) (j.symm (j v)) = _
    rw [twist_unique σ b b' h, RingEquiv.symm_apply_apply]
  ind := hli
  combined_axioms := (hA.degree L Ω t hB F F F).sub _ _ _ (make_bound_element L Ω F t hB hg C n hn).2.1
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hR))
  analytic_clear_denominator γ b b' h a := by
    have hq : ∑ i, a i • e i ∈ C.X.R n 0 :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hR i)
    rw [hat_galois_equivariance C make_bound_element hB hg hn hq γ b b' h, rho_sum_compat]
    simp only [hinv]
  value b v frame_derivative_formula := ((make_bound_element L Ω F t hB hg C n hn).2.2.2.1 b v
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hR) (span_membership C.N e frame_derivative_formula))).2
    (fixed_element_in_span C e hinv frame_derivative_formula)

end good_tuple_structure_truncated_gauge_approximation

section Agree

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}
  (C : derivation_interpolation_data L F t) {F' : Type} [Field F'] [Algebra Ω F'] (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F')

theorem product_le_eps (w u v : ℝ≥0) (ε : ℝ) (h : w ≤ u * v) (hu : u ≤ 1) (frame_derivative_formula : v ≤ 1)
    (hε : (u : ℝ) ≤ ε ∨ (v : ℝ) ≤ ε) : (w : ℝ) ≤ ε := by
  have hw : (w : ℝ) ≤ u * v := by exact_mod_cast h
  have hu' : (u : ℝ) ≤ 1 := by exact_mod_cast hu
  have hv' : (v : ℝ) ≤ 1 := by exact_mod_cast frame_derivative_formula
  have hu0 := u.2
  have cons_le_sum_pairs := v.2
  rcases hε with h1 | h1
  · nlinarith
  · nlinarith

theorem pair_set_membership_characterization (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ} {r : ℕ}
    (e : Fin r → F) (hR : ∀ i, e i ∈ C.X.R m 0) (b : ring_hom_data L t) {p : F × F'}
    (hp : p ∈ pair_test_set C.N σ j.toAddEquiv (C.hat m) (hat_norm_transfer C σ j m) e b) :
    p.1 ∈ C.X.R m 0 ∧ j.symm p.2 ∈ C.X.R m 0 ∧ C.hat m b p.1 ≤ 1 ∧ hat_norm_transfer C σ j m b p.2 ≤ 1 ∧
      ((p.1 ∈ lattice_span_set C.N e ∧ p.2 = j p.1) ∨
        ((C.hat m b p.1 : ℝ) ≤ Real.exp (-galois_invariant_weight C.N σ b) ∧
          (hat_norm_transfer C σ j m b p.2 : ℝ) ≤ Real.exp (-galois_invariant_weight C.N σ b))) := by
  have homogeneous_submodule_as_span : Submodule.span Ω (Set.range e) ≤ C.X.R m 0 :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  have hε : Real.exp (-galois_invariant_weight C.N σ b) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pair_valuation_nonneg C.N σ b))
  rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · have h2' : p.2 = j p.1 := h2
    refine ⟨homogeneous_submodule_as_span (span_membership C.N e h1), ?_, h3, h4, Or.inl ⟨h1, h2'⟩⟩
    rw [h2', RingEquiv.symm_apply_apply]
    exact homogeneous_submodule_as_span (span_membership C.N e h1)
  · have ha : (C.hat m b p.1 : ℝ) ≤ Real.exp (-galois_invariant_weight C.N σ b) :=
      le_trans (by exact_mod_cast le_sup_left) h3
    have hb : (hat_norm_transfer C σ j m b p.2 : ℝ) ≤ Real.exp (-galois_invariant_weight C.N σ b) :=
      le_trans (by exact_mod_cast le_sup_right) h3
    refine ⟨homogeneous_submodule_as_span h1, homogeneous_submodule_as_span (semilinear_map_symm_preserves_span σ j hj e h2), ?_, ?_, Or.inr ⟨ha, hb⟩⟩
    · exact_mod_cast ha.trans hε
    · exact_mod_cast hb.trans hε

theorem pair_set_multiplicativity [alg_closed_char_zero_with_transcendental_ext Ω F] (hL : conjecture_bundle_reduced_basis_valuation) (make_bound_element : valuation_growth_and_submultiplicativity) (hB : transcendental_extension_setup L t) (hg : 2 ≤ genus_2 Ω F)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m m' : ℤ} (hm : 2 ≤ m) (hm' : 2 ≤ m')
    {r r' r'' : ℕ} (e : Fin r → F) (e' : Fin r' → F) (e'' : Fin r'' → F) (hR : ∀ i, e i ∈ C.X.R m 0)
    (hR' : ∀ i, e' i ∈ C.X.R m' 0) (hinv : ∀ γ i, C.ρ γ (e i) = e i)
    (hinv' : ∀ γ i, C.ρ γ (e' i) = e' i) (h_lin_indep_17 : LinearIndependent Ω e'')
    (hs'' : Submodule.span Ω (Set.range e'') = C.X.R (m + m') 0) (h_rho_fixed : ∀ γ i, C.ρ γ (e'' i) = e'' i)
    (b : ring_hom_data L t) {p p' : F × F'}
    (hp : p ∈ pair_test_set C.N σ j.toAddEquiv (C.hat m) (hat_norm_transfer C σ j m) e b)
    (hp' : p' ∈ pair_test_set C.N σ j.toAddEquiv (C.hat m') (hat_norm_transfer C σ j m') e' b) :
    p * p' ∈ pair_test_set C.N σ j.toAddEquiv (C.hat (m + m')) (hat_norm_transfer C σ j (m + m')) e'' b := by
  obtain ⟨x1, C0prime_lower_bound, n0_cubed_le_n, delta_le_v0_times_2T, choice_dimension_positive⟩ := pair_set_membership_characterization C σ j hj e hR b hp
  obtain ⟨parameter_y_at_least_one, y2, h_zero_set_cover, def_delta_weighted_term, h_self_of_nhds_2⟩ := pair_set_membership_characterization C σ j hj e' hR' b hp'
  have hmul := (make_bound_element L Ω F t hB hg C m hm).2.2.2.2 m' hm'
  have hx := (hmul b p.1 x1 p'.1 parameter_y_at_least_one).2
  have hy := (hmul (twist_by_automorphism_pair_galois_descent_twist σ b) (j.symm p.2) C0prime_lower_bound (j.symm p'.2) y2).2
  have hx' : C.hat (m + m') b (p * p').1 ≤ C.hat m b p.1 * C.hat m' b p'.1 := hx
  have hy' : hat_norm_transfer C σ j (m + m') b (p * p').2 ≤ hat_norm_transfer C σ j m b p.2 * hat_norm_transfer C σ j m' b p'.2 := by
    show C.hat (m + m') (twist_by_automorphism_pair_galois_descent_twist σ b) (j.symm (p.2 * p'.2)) ≤ _
    rw [map_mul]
    exact hy
  have hR1 : (p * p').1 ∈ C.X.R (m + m') 0 := graded_component_mul hL C.X x1 parameter_y_at_least_one
  have valuation_compat : j.symm (p * p').2 ∈ C.X.R (m + m') 0 := by
    show j.symm (p.2 * p'.2) ∈ _
    rw [map_mul]
    exact graded_component_mul hL C.X C0prime_lower_bound y2
  rcases choice_dimension_positive with ⟨n_le_T_choice_cardinality_bounds_2, C_h_le_C0_v0_2T⟩ | ⟨n_le_T_choice_cardinality_bounds_2, C_h_le_C0_v0_2T⟩
  · rcases h_self_of_nhds_2 with ⟨h_pred, h_growth_bound_13⟩ | ⟨h_pred, h_growth_bound_13⟩
    · refine Or.inl ⟨?_, ?_, ?_, ?_⟩
      · refine (galois_descent_characterization C hB e'' h_lin_indep_17 h_rho_fixed _).mpr ⟨hs'' ▸ hR1, fun γ => ?_⟩
        show C.ρ γ (p.1 * p'.1) = p.1 * p'.1
        rw [map_mul, fixed_element_in_span C e hinv n_le_T_choice_cardinality_bounds_2, fixed_element_in_span C e' hinv' h_pred]
      · show p.2 * p'.2 = j (p.1 * p'.1)
        rw [map_mul, C_h_le_C0_v0_2T, h_growth_bound_13]
      · exact hx'.trans (mul_le_one' n0_cubed_le_n h_zero_set_cover)
      · exact hy'.trans (mul_le_one' delta_le_v0_times_2T def_delta_weighted_term)
    · refine Or.inr ⟨hs'' ▸ hR1, ?_, ?_⟩
      · have h := semilinear_map_preserves_span σ j hj e'' (hs'' ▸ valuation_compat)
        rwa [RingEquiv.apply_symm_apply] at h
      · rw [NNReal.coe_max, max_le_iff]
        exact ⟨product_le_eps _ _ _ _ hx' n0_cubed_le_n h_zero_set_cover (Or.inr h_pred), product_le_eps _ _ _ _ hy' delta_le_v0_times_2T def_delta_weighted_term (Or.inr h_growth_bound_13)⟩
  · refine Or.inr ⟨hs'' ▸ hR1, ?_, ?_⟩
    · have h := semilinear_map_preserves_span σ j hj e'' (hs'' ▸ valuation_compat)
      rwa [RingEquiv.apply_symm_apply] at h
    · rw [NNReal.coe_max, max_le_iff]
      exact ⟨product_le_eps _ _ _ _ hx' n0_cubed_le_n h_zero_set_cover (Or.inl n_le_T_choice_cardinality_bounds_2), product_le_eps _ _ _ _ hy' delta_le_v0_times_2T def_delta_weighted_term (Or.inl C_h_le_C0_v0_2T)⟩

theorem pair_set_basis_independence (hB : transcendental_extension_setup L t) (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ}
    {r s : ℕ} (e : Fin r → F) (f : Fin s → F) (hR : ∀ i, e i ∈ C.X.R m 0)
    (hinv : ∀ γ i, C.ρ γ (e i) = e i) (hli : LinearIndependent Ω f)
    (hs : Submodule.span Ω (Set.range f) = C.X.R m 0) (h_rho_fixed_2 : ∀ γ i, C.ρ γ (f i) = f i) (b : ring_hom_data L t) :
    pair_test_set C.N σ j.toAddEquiv (C.hat m) (hat_norm_transfer C σ j m) e b ⊆
      pair_test_set C.N σ j.toAddEquiv (C.hat m) (hat_norm_transfer C σ j m) f b := by
  have homogeneous_submodule_as_span : Submodule.span Ω (Set.range e) ≤ Submodule.span Ω (Set.range f) :=
    hs ▸ Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  rintro p (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
  · exact Or.inl ⟨(galois_descent_characterization C hB f hli h_rho_fixed_2 _).mpr ⟨homogeneous_submodule_as_span (span_membership C.N e h1), fixed_element_in_span C e hinv h1⟩,
      h2, h3, h4⟩
  · refine Or.inr ⟨homogeneous_submodule_as_span h1, ?_, h3⟩
    have h := semilinear_map_preserves_span σ j hj f (homogeneous_submodule_as_span (semilinear_map_symm_preserves_span σ j hj e h2))
    rwa [RingEquiv.apply_symm_apply] at h

theorem both_mem_iff (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ} {s : ℕ}
    (f : Fin s → F) (hs : Submodule.span Ω (Set.range f) = C.X.R m 0) (p : F × F') :
    p ∈ both Ω j.toAddEquiv f ↔ p.1 ∈ C.X.R m 0 ∧ j.symm p.2 ∈ C.X.R m 0 := by
  rw [both, Submodule.mem_prod, ← hs]
  refine and_congr_right fun _ => ⟨semilinear_map_symm_preserves_span σ j hj f, fun h => ?_⟩
  have h' := semilinear_map_preserves_span σ j hj f h
  rwa [RingEquiv.apply_symm_apply] at h'

end Agree

end bounded_height_framework.reduced_basis_valuation.Pair.pair_galois_descent_twist
