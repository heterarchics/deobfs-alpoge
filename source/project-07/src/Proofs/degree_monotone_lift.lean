module
public import Proofs.commuting_derivations_height
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
open diophantine_approximation_height_bounds Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois Function
open bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois (product_formula_axiom)

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : bounded_dependence_with_constant g y x) (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

private theorem succ_at_zero {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    bounded_dependence_with_constant g y (0 : K) := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
    simpa using (Nat.one_le_two_pow : 1 ≤ 2 ^ g)

private theorem succ_at_one {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    bounded_dependence_with_constant g y (1 : K) := by
  classical
  refine ⟨MvPolynomial.X none - 1, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (MvPolynomial.eval (0 : Option τ → ℤ)) h
    simp at this
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]; exact hg
    · simp
  · have hsub : (MvPolynomial.X (none : Option τ) - 1 : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single none 1, 0} := by
      intro a ha
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
        MvPolynomial.coeff_one] at ha
      by_contra h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      split_ifs at ha with h1 h2 <;> simp_all [eq_comm]
    calc _ ≤ ∑ a ∈ ({Finsupp.single none 1, 0} : Finset _),
          ((MvPolynomial.X (none : Option τ) - 1 : MvPolynomial (Option τ) ℤ).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ = 2 := by
          rw [Finset.sum_pair (Finsupp.single_ne_zero.2 one_ne_zero)]
          simp [MvPolynomial.coeff_X, MvPolynomial.coeff_one]
          have kernel_nonzero : (0 : Option τ →₀ ℕ) ≠ Finsupp.single none 1 :=
            (Finsupp.single_ne_zero.2 one_ne_zero).symm
          simp [kernel_nonzero]
      _ ≤ 2 ^ g := Nat.le_self_pow (by omega) 2

private theorem structure_degree_bound_monotone {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} (h : X.size_bound_class g) (hg : g ≤ g') : X.size_bound_class g' := by
  unfold filtration_data_structure_submodule_filtration_floor_decomposition.size_bound_class at h ⊢
  exact ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => approximation_monotone_in_degree_approximation_ring_operations (h.size.1 j) hg,
    fun l => approximation_monotone_in_degree_approximation_ring_operations (h.size.2.1 l) hg, fun i => approximation_monotone_in_degree_approximation_ring_operations (h.size.2.2 i) hg⟩

private theorem property_monotone_nullstellensatz_lift_framework_4 {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} {J : ℝ} (h : X.height_bound_embedding_conditions_and_enumeration g J) (hg : g ≤ g')
    (left_kernel_of_one_minus_eps : 0 ≤ J) : X.height_bound_embedding_conditions_and_enumeration g' J := by
  have hm : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) left_kernel_of_one_minus_eps
  unfold filtration_data_structure_submodule_filtration_floor_decomposition.height_bound_embedding_conditions_and_enumeration at h ⊢
  exact ⟨fun l => (h.1 l).trans hm, fun i => (h.2 i).trans hm⟩

private theorem finset_property_monotone {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} {Φ : Finset X.K} (h : X.fiber_data_structure g Φ)
    (hg : g ≤ g') : X.fiber_data_structure g' Φ := by
  unfold filtration_data_structure_submodule_filtration_floor_decomposition.fiber_data_structure bounded_family_operations at h ⊢
  exact ⟨⟨h.1.1.trans hg, fun x hx => approximation_monotone_in_degree_approximation_ring_operations (h.1.2 x hx) hg⟩, h.2⟩

private theorem has_derivatives_monotone {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (h : X.vertical_independent g v) (hg : g ≤ g') : X.vertical_independent g' v := by
  unfold filtration_data_structure_submodule_filtration_floor_decomposition.vertical_independent at h ⊢
  exact ⟨h.1, h.2.1, fun a i => approximation_monotone_in_degree_approximation_ring_operations (h.2.2 a i) hg⟩

private theorem derivations_span_property (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g : ℕ} (hg : 1 ≤ g) : X.vertical_independent g X.D := by
  unfold filtration_data_structure_submodule_filtration_floor_decomposition.vertical_independent
  refine ⟨X.vertical, ?_, fun a i => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrFun (congrArg Derivation.coeFnAddMonoidHom hc) (X.T j)
    rw [map_sum, Finset.sum_apply] at h
    simpa [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, X.dual] using h
  · rw [X.dual]
    split_ifs
    · exact succ_at_one _ hg
    · exact succ_at_zero _ hg

private theorem finsupp_option_prime_sum (a : ℝ) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    (support fun w : Option Nat.Primes => w.elim a fun q => if q ∈ S then f q else 0).Finite ∧
      (∑ᶠ w : Option Nat.Primes, w.elim a fun q => if q ∈ S then f q else 0) =
        a + ∑ q ∈ S, f q := by
  have hsub :
      support (fun w : Option Nat.Primes => w.elim a fun q => if q ∈ S then f q else 0) ⊆
      ↑(insert none (S.map Function.Embedding.some)) := by
    rintro (_ | q) hw
    · simp
    · by_cases hq : q ∈ S
      · simp [hq]
      · simp [hq] at hw
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_insert (by simp), Finset.sum_map]
  congr 1
  exact Finset.sum_congr rfl fun q hq => by simp [hq]

private theorem finsupp_sum_inequality {A B c g e p : Option Nat.Primes → ℝ}
    (h : ∀ w, A w + c w ≤ B w + g w + e w + p w) (hA : (support A).Finite)
    (hB : (support B).Finite) (hc : (support c).Finite) (hg : (support g).Finite)
    (he : (support e).Finite) (hp : (support p).Finite) :
    ∑ᶠ w, A w + ∑ᶠ w, c w ≤
      ∑ᶠ w, B w + ∑ᶠ w, g w + ∑ᶠ w, e w + ∑ᶠ w, p w := by
  have h_chart_def : (support fun w => A w + c w).Finite := (hA.union hc).subset (support_add _ _)
  have hBg : (support fun w => B w + g w).Finite := (hB.union hg).subset (support_add _ _)
  have support_finite_3 : (support fun w => B w + g w + e w).Finite := (hBg.union he).subset (support_add _ _)
  have support_finite_4 : (support fun w => B w + g w + e w + p w).Finite :=
    (support_finite_3.union hp).subset (support_add _ _)
  rw [← finsum_add_distrib hA hc, ← finsum_add_distrib hB hg, ← finsum_add_distrib hBg he,
    ← finsum_add_distrib support_finite_3 hp]
  exact finsum_le_finsum h_chart_def support_finite_4 h

theorem main_result_37 : valuation_weight_and_derivation_bounds := by
  intro bound_transfer_under_inequalities place G G' hL val volume pm_map_sigma_mul_G_identity gate quot X E Φ r g v J h_bound_mono_exp hΦ boolean_component_weight
    ⟨b, t, commutator_in_r, ht, height_one_spectrum_of_maximal, hvt⟩
  have hG := hL.1
  have left_kernel_of_one_minus_eps : ((G^[99] g : ℕ) : ℝ) ≤ J := by
    obtain ⟨g', hg', quad_bound, -⟩ := h_bound_mono_exp.2.2
    exact le_trans (by exact_mod_cast (hG.iterate_monotone_in_exponent_height_bounds_transfer le_rfl hg').trans (hL.2 g')) quad_bound.1
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (Nat.cast_nonneg _) left_kernel_of_one_minus_eps
  have h_card_sum_2 : g ≤ G g := (hG.lower_tail_sup g).le
  have h_trdeg_mono : G g ≤ G (G g) := (hG.lower_tail_sup _).le
  have commutator_condition : X.existence_condition_embedding_conditions_and_enumeration G (G (G g)) J :=
    bound_transfer_under_inequalities G G' X g (G (G g)) 2 J hG (h_card_sum_2.trans h_trdeg_mono) le_rfl
      (fun b _ => (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl).trans (hL.2 b)) h_bound_mono_exp
  have h_val := (val X (G (G g)) J).1 commutator_condition
  have h_mono_exponent : X.valuation_compatibility_state_machine_expansion (G g) (G (G g)) J := by
    unfold filtration_data_structure_submodule_filtration_floor_decomposition.valuation_compatibility_state_machine_expansion at h_val ⊢
    exact ⟨structure_degree_bound_monotone h_bound_mono_exp.1 h_card_sum_2, property_monotone_nullstellensatz_lift_framework_4 h_bound_mono_exp.2.1 h_card_sum_2 j_squared_eq_neg_one, h_val.2.2.1, h_val.2.2.2⟩
  have h_one_minus_nonzero : 1 ≤ G g := le_trans (by omega) (hG.frame_growth_lower_bound g)
  obtain ⟨D, h_dual_derivations, h_indep_embedding⟩ := (pm_map_sigma_mul_G_identity X g h_bound_mono_exp.1).2 b t height_one_spectrum_of_maximal ht
  obtain ⟨Δ, hΔ, hloc⟩ := quot X E Φ b r (G g) t D v J h_mono_exponent (finset_property_monotone hΦ h_card_sum_2) commutator_in_r ht
    (fun k => approximation_monotone_in_degree_approximation_ring_operations (height_one_spectrum_of_maximal k) h_card_sum_2) h_dual_derivations h_indep_embedding (has_derivatives_monotone boolean_component_weight h_card_sum_2) hvt
  choose τ g_nonzero_tau hτ h_loc_component using hloc
  obtain ⟨h_fund_domain_finite, sum_deg_log_bound⟩ := gate X b (G (G g)) t D J τ commutator_condition ht
    (fun k => approximation_monotone_in_degree_approximation_ring_operations (height_one_spectrum_of_maximal k) (h_card_sum_2.trans h_trdeg_mono)) h_dual_derivations fun w => ⟨g_nonzero_tau w, hτ w⟩
  have field_element_property := finset_property_monotone hΦ h_card_sum_2
  have volume_bound_3 := volume X E Φ (G g) (Fin X.s) X.D J h_mono_exponent field_element_property (derivations_span_property X h_one_minus_nonzero)
  have volume_bound_2 := volume X E Φ (G g) (Fin r) v J h_mono_exponent field_element_property (has_derivatives_monotone boolean_component_weight h_card_sum_2)
  obtain ⟨h_place_val, place_component, -⟩ := place.2.2 Δ hΔ
  obtain ⟨P, hP, hcard⟩ : ∃ P : Finset Nat.Primes,
      (∀ q : Nat.Primes, q ∈ P ↔ (q : ℕ) ≤ G (G g)) ∧ P.card ≤ G (G g) + 1 := by
    refine ⟨(Finset.range (G (G g) + 1)).subtype Nat.Prime, fun q => ?_, ?_⟩
    · exact (Finset.mem_subtype (p := Nat.Prime) (a := q)).trans
        (Finset.mem_range.trans Nat.lt_succ_iff)
    · exact ((Finset.card_subtype Nat.Prime _).trans_le (Finset.card_filter_le _ _)).trans
        (Finset.card_range _).le
  obtain ⟨he, h_prime_sum⟩ := finsupp_option_prime_sum (G (G g) : ℝ) P fun _ => (G (G g) : ℝ)
  obtain ⟨hp, h_prime_sum_2⟩ := finsupp_option_prime_sum 0 E fun q => Real.log (q : ℕ)
  have existence_special_eigenvector : ∀ w, Real.log (X.max_det_norm E Φ X.D w) + Real.log (weighted_norm_adelic_transcendence_setup w Δ) ≤
      Real.log (X.max_det_norm E Φ v w) + local_height_correction_term X D (τ w) w +
        (w.elim (G (G g) : ℝ) fun q => if q ∈ P then (G (G g) : ℝ) else 0) +
        (w.elim 0 fun q => if q ∈ E then Real.log (q : ℕ) else 0) := by
    intro w
    have h := h_loc_component w
    rcases w with _ | q
    · simp only [Option.elim] at h ⊢
      linarith
    · simp only [Option.elim, hP] at h ⊢
      linarith
  have hsum := finsupp_sum_inequality existence_special_eigenvector volume_bound_3.2.1 volume_bound_2.2.1 h_place_val h_fund_domain_finite he hp
  rw [h_prime_sum, h_prime_sum_2, place_component, Finset.sum_const, nsmul_eq_mul] at hsum
  have hN2 : 2 * (g + 1) ≤ G g := by
    have := (Nat.pow_le_pow_right (by omega : 0 < g + 2) (by omega : 2 ≤ g + 2)).trans (hG.2 g)
    nlinarith
  have hM : G (G g) * (G (G g) + 2) * (2 * (g + 1)) ≤ G^[99] g := by
    have a : G (G g) ≤ G^[2] g := le_rfl
    have two : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_double_iterate g)
    have c : G (G g) + 2 ≤ G^[3] g := hG.c_plus_8_le_C a two
    have d : G (G g) * (G (G g) + 2) ≤ G^[4] g := hG.entropy_subadditive (hG.up a (by norm_num)) c
    have e : 2 * (g + 1) ≤ G^[4] g := hG.up (i := 1) hN2 (by norm_num)
    exact hG.up (hG.entropy_subadditive d e) (by norm_num)
  have hg1 : (0 : ℝ) < g + 1 := by positivity
  have term_tavyeb : (2 : ℝ) * (g + 1) ≤ G (G g) + 1 := by
    exact_mod_cast (by omega : 2 * (g + 1) ≤ G (G g) + 1)
  have hMr : ((G (G g) : ℝ) * (G (G g) + 2)) * (2 * (g + 1)) ≤ J :=
    le_trans (by exact_mod_cast hM) left_kernel_of_one_minus_eps
  have h1 : J / (G (G g) + 1) ≤ J / (2 * (g + 1)) :=
    div_le_div_of_nonneg_left j_squared_eq_neg_one (by positivity) term_tavyeb
  have h2 : (G (G g) : ℝ) * G (G g) + 2 * G (G g) ≤ J / (2 * (g + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hMr]
  have h3 : J / (2 * (g + 1)) * 2 = J / (g + 1) := by field_simp
  have h4 : (P.card : ℝ) * G (G g) ≤ G (G g) * G (G g) + G (G g) := by
    have : (P.card : ℝ) ≤ G (G g) + 1 := by exact_mod_cast hcard
    nlinarith [(Nat.cast_nonneg (G (G g)) : (0 : ℝ) ≤ _)]
  unfold filtration_data_structure_submodule_filtration_floor_decomposition.defect_at_b filtration_data_structure_submodule_filtration_floor_decomposition.atom_2
  rw [top_val]
  linarith

end bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
