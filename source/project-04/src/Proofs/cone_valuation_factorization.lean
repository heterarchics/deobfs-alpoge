import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open bounded_height_framework.V.algebraic_independence_bounding

private lemma evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨total_coeff_degree, hsum⟩, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := hx
  exact ⟨H, hH, ⟨total_coeff_degree.trans h, hsum.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, house_zero_eq_zero_house_function_and_theta_polynomials⟩

private lemma monotone_growth_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b := by
  have h1 : b < (b + 2) ^ (b + 2) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) (b + 2))
  exact (h1.trans_le (hG.2 b)).le

private lemma cone_iterated_composition_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (s : ℕ) : G (G s) ≤ G^[99] s := by
  have fiber_product_construction : id ≤ G := monotone_growth_bound hG
  exact Function.monotone_iterate_of_id_le fiber_product_construction (show 2 ≤ 99 by norm_num) s

private lemma field_power_nonzero_base {K : Type} [Field K] {a b : K} {w : ℤ} (hw : 0 < w) (h : a ^ w = b) (hb : b ≠ 0) :
    a ≠ 0 := by
  rintro rfl
  exact hb (h ▸ zero_zpow w hw.ne')

private lemma valuation_subring_power_monotone_cone_fundamental_theory {K : Type} [Field K] (O : ValuationSubring K) {a c : K} {w : ℤ} (hw : 0 ≤ w)
    (h : O.valuation a ≤ O.valuation c) : O.valuation (a ^ w) ≤ O.valuation (c ^ w) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hw
  simp only [zpow_natCast, map_pow]
  exact pow_le_pow_left' h k

namespace System
variable (Q : System) {n : ℕ} (X : transcendence_cone_data n)

private lemma cone_system_minimal_element_existence {Γ : Type} [LinearOrder Γ] (v : X.K → Γ) (s : ℕ) (z : Fin Q.r × (Fin Q.N → X.K))
    (hw : ∀ p ∈ Q.discriminant_bound_polynomial_coefficient_height_bounds, 0 < Q.wt p) (kernel_nonzero : ∃ p ∈ Q.discriminant_bound_polynomial_coefficient_height_bounds, z.2 p ≠ 0)
    (bounded_integral_power_and_root : ∀ p ∈ Q.discriminant_bound_polynomial_coefficient_height_bounds, ∃ a, bounded_dependence_with_constant s X.τ a ∧ a ^ Q.wt p = z.2 p) :
    ∃ m : X.K, m ≠ 0 ∧ bounded_dependence_with_constant s X.τ m ∧ (∃ p ∈ Q.discriminant_bound_polynomial_coefficient_height_bounds, m ^ Q.wt p = z.2 p) ∧
      ∀ p ∈ Q.discriminant_bound_polynomial_coefficient_height_bounds, z.2 p = 0 ∨ ∃ a', bounded_dependence_with_constant s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v m := by
  classical
  choose! relative_trdeg_of_embeddings monic_root_height_bound using bounded_integral_power_and_root
  set S := Q.discriminant_bound_polynomial_coefficient_height_bounds.filter fun p => z.2 p ≠ 0
  have nonempty_set : S.Nonempty := by
    obtain ⟨p, hp, hz⟩ := kernel_nonzero
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hz⟩⟩
  obtain ⟨p₁, hp₁, hmax⟩ := S.exists_max_image (fun p => v (relative_trdeg_of_embeddings p)) nonempty_set
  obtain ⟨h_mem_8, h_mem_filter_11⟩ := Finset.mem_filter.1 hp₁
  refine ⟨relative_trdeg_of_embeddings p₁, field_power_nonzero_base (hw p₁ h_mem_8) (monic_root_height_bound p₁ h_mem_8).2 h_mem_filter_11, (monic_root_height_bound p₁ h_mem_8).1,
    ⟨p₁, h_mem_8, (monic_root_height_bound p₁ h_mem_8).2⟩, fun p hp => ?_⟩
  by_cases hz : z.2 p = 0
  · exact Or.inl hz
  · exact Or.inr ⟨relative_trdeg_of_embeddings p, (monic_root_height_bound p hp).1, (monic_root_height_bound p hp).2, hmax p (Finset.mem_filter.2 ⟨hp, hz⟩)⟩

end System

theorem cone_valuation_factorization_main : cone_property_8 := by
  classical
  intro G G' h_inj_result intro_hypothesis_2 s n Q X x Γ _ v hQ hR
  obtain ⟨_, h_card_2, ⟨h_bound_42, -, hcard, -, -⟩, h_bound_72⟩ := hR
  have hw : ∀ p ∈ Q.discriminant_bound_polynomial_coefficient_height_bounds, 0 < Q.wt p := hQ.weights.2.2
  have h_point_eq := hQ.point X.K x h_bound_42
  have hM : ∀ z ∈ Q.triple_from_pair x, ∃ m : X.K, m ≠ 0 ∧ bounded_dependence_with_constant s X.τ m ∧ (∃ p ∈ Q.discriminant_bound_polynomial_coefficient_height_bounds, m ^ Q.wt p = z.2 p) ∧
      ∀ p ∈ Q.discriminant_bound_polynomial_coefficient_height_bounds, z.2 p = 0 ∨ ∃ a', bounded_dependence_with_constant s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v m :=
    fun z hz => Q.cone_system_minimal_element_existence X v s z hw (h_point_eq.2.2.1 z hz) (h_bound_72 z hz).2
  choose! M m_admissibility h_w m_choice h_comap_ideal using hM
  have hfin : (Q.triple_from_pair x).Finite := Set.finite_of_encard_le_coe hcard
  set T := hfin.toFinset
  have type_nonempty : T.Nonempty := ⟨(Q.base, x), hfin.mem_toFinset.2 h_point_eq.1⟩
  obtain ⟨z₀, h_min_image, exists_orthogonal_nilpotent_element⟩ := T.exists_min_image (fun z => v (M z)) type_nonempty
  have hz₀ : z₀ ∈ Q.triple_from_pair x := hfin.mem_toFinset.1 h_min_image
  have hTcard : T.card ≤ s := by
    have := hfin.encard_eq_coe_toFinset_card ▸ hcard
    exact_mod_cast this
  let c : Fin T.card → X.K := fun i => M (T.equivFin.symm i).1
  have h_not_mem_2 : ∀ i, (T.equivFin.symm i).1 ∈ Q.triple_from_pair x := fun i => hfin.mem_toFinset.1 (T.equivFin.symm i).2
  let E : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := Fin n, y := X.τ, indep := h_card_2.1 }
  have h_iso : G (G s) ≤ G' s := (cone_iterated_composition_bound h_inj_result.1 s).trans (h_inj_result.2 s)
  have hsG : s ≤ G' s := (monotone_growth_bound h_inj_result.1 s).trans ((monotone_growth_bound h_inj_result.1 (G s)).trans h_iso)
  refine ⟨M z₀, T.card, c, m_admissibility z₀ hz₀, h_w z₀ hz₀, ⟨hTcard, fun i => h_w _ (h_not_mem_2 i)⟩,
    ⟨hTcard.trans hsG, fun i => ?_⟩, fun i => ⟨m_admissibility _ (h_not_mem_2 i), exists_orthogonal_nilpotent_element _ (T.equivFin.symm i).2⟩, ?_,
    z₀, hz₀, h_comap_ideal z₀ hz₀⟩
  ·
    have bound_add_diophantine_approximation_bounds_7 := intro_hypothesis_2.1 E
    have hinv : bounded_dependence_with_constant (G s) X.τ (c i)⁻¹ := (bound_add_diophantine_approximation_bounds_7 s (c i) (c i) (h_w _ (h_not_mem_2 i)) (h_w _ (h_not_mem_2 i))).2.2.2.1
    have ha : bounded_dependence_with_constant (G s) X.τ (M z₀) := evaluation_divisibility_monotone (monotone_growth_bound h_inj_result.1 s) (h_w z₀ hz₀)
    have hmul := (bound_add_diophantine_approximation_bounds_7 (G s) (M z₀) (c i)⁻¹ ha hinv).2.1
    show bounded_dependence_with_constant (G' s) X.τ (M z₀ / c i)
    rw [div_eq_mul_inv]
    exact evaluation_divisibility_monotone h_iso hmul
  ·
    intro O hO z hz
    obtain ⟨p, hp, hpz⟩ := m_choice z hz
    refine ⟨p, hp, ?_⟩
    set i := T.equivFin ⟨z, hfin.mem_toFinset.2 hz⟩
    have hci : c i = M z := by simp [c, i]
    have hq : O.valuation (M z₀ / M z) ≤ 1 := hci ▸ O.valuation_le_one ⟨M z₀ / c i, hO.2 i⟩
    have h_m_le_z : O.valuation (M z) ≠ 0 := by simpa using m_admissibility z hz
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 h_m_le_z)] at hq
    rw [← hpz]
    exact valuation_subring_power_monotone_cone_fundamental_theory O (hw p hp).le hq

end bounded_height_framework.height_bound_conjectures_2.Cone
