import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.artin_l_function
import Proofs.cyclic_group_character
import Proofs.prime_order_divisibility
import Proofs.primitive_root_galois_ext
import Proofs.frobenius_splitting_compatibility
import Proofs.prime_ideal_frobenius
import Proofs.galois_root_of_unity
import Proofs.number_field_sign_conditions
import Proofs.norm_sign_congruence
import Proofs.hecke_character_norm
import Proofs.norm_preserves_congruence
import Proofs.ideal_norm_coefficients

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma primitive_root_power_eq_iff_zmod_eq {L' : Type} [Field L'] [NumberField L'] {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (a b : ℕ) : ζ ^ a = ζ ^ b ↔ ((a : ZMod Q) = b) := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [ZMod.natCast_eq_natCast_iff, hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq

private lemma product_of_nonzero_ideals_nonzero {R : Type} [CommRing R] [IsDomain R] (I J : Ideal R) (hI : I ≠ ⊥)
    (left_kernel_of_one_minus_eps : J ≠ ⊥) : I * J ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI left_kernel_of_one_minus_eps ⊢
  exact mul_ne_zero hI left_kernel_of_one_minus_eps

private lemma cyclic_group_unique_involution {G : Type} [Group G] [Finite G] [IsCyclic G] (x y : G)
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) : x = y := by
  classical
  have := Fintype.ofFinite G
  have hle := IsCyclic.card_pow_eq_one_le (α := G) (n := 2) (by norm_num)
  by_contra hxy
  have hsub : ({1, x, y} : Finset G) ⊆ Finset.univ.filter (fun a : G => a ^ 2 = 1) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [hx, hy]
  have hcard : ({1, x, y} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hx1, Ne.symm hy1⟩
  have h3 := Finset.card_le_card hsub
  have h4 : (Finset.univ.filter (fun a : G => a ^ 2 = 1)).card ≤ 2 := by convert hle
  omega

theorem existence_of_sign_discriminant_ideal (hH : Hecke_functional_equation_and_growth) (h₁ : conductor_degree_bound_exists) (h₂ : class_count_degree_bound)
    {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ has_ramification_above K L p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → ∀ v ∈ complex_places_filter K L, ∃ b : 𝓞 K, b ≠ 0 ∧ b - 1 ∈ m ∧
        embedding_of_isReal v.2 (b : K) < 0 ∧
        (∀ w ∈ complex_places_filter K L, w ≠ v → 0 < embedding_of_isReal w.2 (b : K)) ∧
        L_function_partial_product K L ψ (Ideal.span {b}) = -1 := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := fun a b => hψ (by rw [map_mul, map_mul, mul_comm])
  have hcyc : IsCyclic Gal(L/K) := injective_char_implies_cyclic ψ hψ
  obtain ⟨m₀, hm₀, det_differentiability, -⟩ := h₁ K L hcyc
  refine ⟨m₀, hm₀, det_differentiability, ?_⟩
  intro m hm find_min_le v boolean_component_weight
  obtain ⟨g₀, hg₀⟩ := hcyc.exists_generator
  have card_sum_bound_3 : orderOf g₀ = Nat.card Gal(L/K) := orderOf_eq_card_of_forall_mem_zpowers hg₀
  have quadratic_form_real_part_nonnegativity : 0 < orderOf g₀ := orderOf_pos g₀
  obtain ⟨q₀, hq₀, -, h_coprime_ideal, u, hu, hfu⟩ := existence_coprime_ideal_frobenius hab g₀ (𝔞 := ⊤) top_ne_bot
  have nonunit_preservation : orderOf (main_conclusion_under_induction K L q₀) = orderOf g₀ := by rw [hfu]; exact hu.symm.orderOf_pow
  have h_q0 : q₀ ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField hq₀ (NumberField.RingOfIntegers.not_isField K)
  have hN₀ : 2 ≤ Ideal.absNorm q₀ := by
    have h0 : Ideal.absNorm q₀ ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    have h1 : Ideal.absNorm q₀ ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hq₀.ne_top
    omega
  obtain ⟨Q, hQ, -, h_sign_map, j, hj, add_order_eq_n_2⟩ := prime_order_divisibility_existence hN₀ quadratic_form_real_part_nonnegativity 2
  have h_log_height_nonneg_2 : 0 < Q := hQ.pos
  have : Fact Q.Prime := ⟨hQ⟩
  have h_q_lt_q0 : (Q : 𝓞 K) ∉ q₀ := by
    intro hmem
    have hN : ((Ideal.absNorm q₀ : ℕ) : 𝓞 K) ∈ q₀ := Ideal.absNorm_mem q₀
    obtain ⟨a, b, h_embedding_prop_2⟩ :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hQ).mpr h_sign_map)
    have h1 : (((a * Q + b * Ideal.absNorm q₀ : ℤ)) : 𝓞 K) ∈ q₀ := by
      push_cast
      exact q₀.add_mem (q₀.mul_mem_left _ hmem) (q₀.mul_mem_left _ hN)
    rw [h_embedding_prop_2, Int.cast_one] at h1
    exact hq₀.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨L', _, _, _, _, _, _, ζ, hζ, h_faithful_smul, hunr⟩ :=
    primitive_root_galois_extension (K := K) (L := L) hQ
  have h_gal_action_exponent : ∀ g : Gal(L'/K), ∃ a : ℕ, g • ζ = ζ ^ a := by
    intro g
    have h1 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨i, hi.symm⟩
  have hab' : ∀ a b : Gal(L'/K), a * b = b * a := by
    intro a b
    obtain ⟨i, hi⟩ := h_gal_action_exponent a
    obtain ⟨j, hj⟩ := h_gal_action_exponent b
    refine galois_injectivity_from_primitive_root hζ h_faithful_smul ?_ ?_
    · change AlgEquiv.restrictNormalHom L (a * b) = AlgEquiv.restrictNormalHom L (b * a)
      rw [map_mul, map_mul, hab]
    · rw [mul_smul, mul_smul, hi, hj, smul_pow', smul_pow', hi, hj, ← pow_mul, ← pow_mul, mul_comm]
  have h_unr_result := hunr q₀ hq₀ h_q_lt_q0 h_coprime_ideal
  obtain ⟨h_extra_hypothesis_5, h_normalized_ratio⟩ := frobenius_frobenius_splitting_compatibility hζ h_faithful_smul hab hab' hq₀ h_q_lt_q0 h_coprime_ideal h_unr_result
  have h_diophantine_result : ∀ k : ℕ, main_conclusion_under_induction K L' q₀ ^ k • ζ = ζ ^ (Ideal.absNorm q₀) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, h_normalized_ratio, smul_pow', ih, ← pow_mul, ← pow_succ]
  have hres : ∀ k : ℕ, (main_conclusion_under_induction K L' q₀ ^ k).restrictNormal L = main_conclusion_under_induction K L q₀ ^ k := by
    intro k
    change AlgEquiv.restrictNormalHom L (main_conclusion_under_induction K L' q₀ ^ k) = _
    rw [map_pow]
    exact congrArg (· ^ k) h_extra_hypothesis_5
  obtain ⟨φ, c, hφ, hconj, h_coprime_3, norm_inv_two_complex_le_one⟩ := galois_conjugation_primitive_root (L' := L') h_log_height_nonneg_2 hζ v boolean_component_weight
  obtain ⟨k, hk⟩ : 2 ∣ orderOf g₀ := by
    rw [card_sum_bound_3, ← norm_inv_two_complex_le_one]; exact orderOf_dvd_natCard _
  have transition_matrix_existence : 0 < k := by omega
  have hj1 : j % 2 = 1 := Nat.odd_iff.mp hj
  have hj0 : 0 < j := by omega
  have h_martingale_sq : (main_conclusion_under_induction K L q₀ ^ (k * j)) ^ 2 = 1 := by
    rw [← pow_mul, show k * j * 2 = orderOf (main_conclusion_under_induction K L q₀) * j by rw [nonunit_preservation, hk]; ring, pow_mul,
      pow_orderOf_eq_one, one_pow]
  have martingale_sym_power_ne_one : main_conclusion_under_induction K L q₀ ^ (k * j) ≠ 1 := by
    intro h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [nonunit_preservation, hk] at hd
    obtain ⟨t, ht⟩ := hd
    have : j = 2 * t := by
      have h2 : k * j = k * (2 * t) := by rw [ht]; ring
      exact Nat.eq_of_mul_eq_mul_left transition_matrix_existence h2
    omega
  have weight_sq_le_t : (c.restrictNormal L) ^ 2 = 1 := by rw [← norm_inv_two_complex_le_one]; exact pow_orderOf_eq_one _
  have h_supported_by_k_2 : c.restrictNormal L ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at norm_inv_two_complex_le_one; omega
  have supported_by_k_3 : c.restrictNormal L = main_conclusion_under_induction K L q₀ ^ (k * j) :=
    cyclic_group_unique_involution _ _ weight_sq_le_t h_martingale_sq h_supported_by_k_2 martingale_sym_power_ne_one
  have hx2 : (((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j)) ^ 2 = 1 := by
    rw [← pow_mul, show k * j * 2 = orderOf ((Ideal.absNorm q₀ : ℕ) : ZMod Q) by rw [add_order_eq_n_2, hk]; ring,
      pow_orderOf_eq_one]
  have hx1 : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j) ≠ 1 := by
    intro h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [add_order_eq_n_2, hk] at hd
    have := Nat.le_of_dvd (by positivity) hd
    nlinarith
  have hx : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j) = -1 := by
    rw [pow_two] at hx2
    rcases mul_self_eq_one_iff.mp hx2 with h | h
    · exact absurd h hx1
    · exact h
  have h_ne_zero_max : ((Q - 1 : ℕ) : ZMod Q) = -1 := by
    rw [Nat.cast_sub hQ.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hcF : c = main_conclusion_under_induction K L' q₀ ^ (k * j) := by
    refine galois_injectivity_from_primitive_root hζ h_faithful_smul ?_ ?_
    · rw [hres, supported_by_k_3]
    · rw [h_coprime_3, h_diophantine_result, primitive_root_power_eq_iff_zmod_eq hζ h_log_height_nonneg_2, Nat.cast_pow, hx, h_ne_zero_max]
  set H : Subgroup Gal(L'/K) := Subgroup.zpowers (main_conclusion_under_induction K L' q₀) with h_height_def
  set E := IntermediateField.fixedField H with h_e_def_2
  have h_card_mul_le : c ∈ H := by rw [hcF]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  have hw₀ := fixed_field_infinite_place_is_real H φ c hconj h_card_mul_le
  set w₀ : InfinitePlace E := InfinitePlace.mk (φ.comp (algebraMap E L')) with w_zero_def
  have h_comap_eq_2 : w₀.comap (algebraMap K E) = v.1 := by
    rw [w_zero_def, InfinitePlace.comap_mk, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, hφ,
      InfinitePlace.mk_embedding]
  have sym_alg_map_eq : (Q : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne_zero
  have h_m_ne_bot_2 : Ideal.span {(Q : 𝓞 E)} * m.map (algebraMap (𝓞 K) (𝓞 E)) ≠ ⊥ :=
    product_of_nonzero_ideals_nonzero _ _ (by rwa [Ne, Ideal.span_singleton_eq_bot]) (Ideal.map_ne_bot_of_ne_bot hm)
  obtain ⟨γ, h_diag_bound_2, h_gamma_bound_6, h_witness_4_2, h_sigma_gamma_pos⟩ := number_field_sign_conditions h_m_ne_bot_2 w₀ hw₀
  have h_eval_zero_2 : γ - 1 ∈ Ideal.span {(Q : 𝓞 E)} := Ideal.mul_le_left h_gamma_bound_6
  have h_card_sum_2 : γ - 1 ∈ m.map (algebraMap (𝓞 K) (𝓞 E)) := Ideal.mul_le_right h_gamma_bound_6
  have hb1 : Algebra.intNorm (𝓞 K) (𝓞 E) γ - 1 ∈ m := int_norm_minus_one_in_ideal m h_card_sum_2
  have h_derivative_bound_2 : ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) = Algebra.norm K (γ : E) :=
    Algebra.algebraMap_intNorm (A := 𝓞 K) (K := K) (L := E) (B := 𝓞 E) γ
  have h_gamma_ne_zero : (γ : E) ≠ 0 := by exact_mod_cast h_diag_bound_2
  have bounded_dep_constant := norm_sign_at_real_place (K := K) h_gamma_ne_zero w₀ hw₀ h_witness_4_2 h_sigma_gamma_pos
  have hbv : embedding_of_isReal v.2 ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) < 0 := by
    rw [h_derivative_bound_2]; exact (bounded_dep_constant v.1 v.2).1 h_comap_eq_2
  have hbw : ∀ w ∈ complex_places_filter K L, w ≠ v →
      0 < embedding_of_isReal w.2 ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) := by
    intro w _ hwv
    rw [h_derivative_bound_2]
    exact (bounded_dep_constant w.1 w.2).2 (by rw [h_comap_eq_2]; exact fun h => hwv (Subtype.ext h.symm))
  have corollary_Q : Algebra.intNorm (𝓞 K) (𝓞 E) γ ≠ 0 := by
    intro h
    rw [h] at hbv
    simp at hbv
  have span_ne_bot_4 : Ideal.span {γ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hbound_3 : IsCoprime (Ideal.span {γ}) (Ideal.span {(Q : 𝓞 E)}) := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have h1 : (1 : 𝓞 E) = γ - (γ - 1) := by ring
    rw [h1]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self γ))
      (Ideal.mem_sup_right h_eval_zero_2)
  have h_maximal_ideal : ∀ P : Ideal (𝓞 E), P.IsMaximal → Ideal.span {γ} ≤ P →
      ¬ has_ramification_above K L' (P.under (𝓞 K)) := by
    intro P hP h_induction_result h_diff_det_hyp
    have gamma_in_span : γ ∈ P := h_induction_result (Ideal.mem_span_singleton_self γ)
    have p_is_maximal : (P.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under _ _
    have h1 : γ - 1 ∈ P := by
      by_cases hQp : (Q : 𝓞 K) ∈ P.under (𝓞 K)
      · have hQP : (Q : 𝓞 E) ∈ P := by
          have h2 : algebraMap (𝓞 K) (𝓞 E) (Q : 𝓞 K) ∈ P := hQp
          rwa [map_natCast] at h2
        exact (Ideal.span_singleton_le_iff_mem P).mpr hQP h_eval_zero_2
      · have hL : has_ramification_above K L (P.under (𝓞 K)) := by
          by_contra scaled_bound_lower
          exact hunr _ p_is_maximal hQp scaled_bound_lower h_diff_det_hyp
        have hmp : m ≤ P.under (𝓞 K) := find_min_le.trans ((det_differentiability _ p_is_maximal).mpr hL)
        exact Ideal.map_le_iff_le_comap.mpr hmp h_card_sum_2
    have h3 := P.sub_mem gamma_in_span h1
    rw [sub_sub_cancel] at h3
    exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr h3)
  obtain ⟨g, h_root_of_unity, aeval_unit_inv⟩ := hecke_character_general_ideal_root_of_unity (K := K) (E := E) (L := L) (L' := L') hab' ψ
    hζ.pow_eq_one span_ne_bot_4 hbound_3 h_maximal_ideal
  rw [Ideal.relNorm_singleton] at h_root_of_unity
  have h_intertwining_prop := abs_norm_congruent_neg_one_mod_q h_diag_bound_2 h_eval_zero_2 w₀ hw₀ h_witness_4_2 h_sigma_gamma_pos
  have hfix : IntermediateField.fixingSubgroup E = H := IntermediateField.fixingSubgroup_fixedField H
  have g_le_poly_bound : g.restrictScalars K ∈ H := by
    rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    exact g.commutes ⟨z, hz⟩
  have h_restrict_scalar : (g.restrictScalars K) • ζ = c • ζ := by
    change g • ζ = c • ζ
    rw [aeval_unit_inv, h_coprime_3, primitive_root_power_eq_iff_zmod_eq hζ h_log_height_nonneg_2, h_intertwining_prop, h_ne_zero_max]
  obtain ⟨t, ht⟩ := (mem_powers_iff_mem_zpowers).mpr (H.mul_mem (H.inv_mem h_card_mul_le) g_le_poly_bound)
  have ht' : main_conclusion_under_induction K L' q₀ ^ t = c⁻¹ * g.restrictScalars K := ht
  have symmetry_eq : main_conclusion_under_induction K L' q₀ ^ t • ζ = ζ := by
    rw [ht', mul_smul, h_restrict_scalar, inv_smul_smul]
  have aeval_cone_gen_resultant : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ t = 1 := by
    rw [h_diophantine_result] at symmetry_eq
    have h2 : ζ ^ (Ideal.absNorm q₀) ^ t = ζ ^ 1 := by rw [pow_one]; exact symmetry_eq
    have h3 := (primitive_root_power_eq_iff_zmod_eq hζ h_log_height_nonneg_2 _ _).mp h2
    rwa [Nat.cast_pow, Nat.cast_one] at h3
  have sigma_tendsto : main_conclusion_under_induction K L q₀ ^ t = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [nonunit_preservation]
    have hd := orderOf_dvd_of_pow_eq_one aeval_cone_gen_resultant
    rw [add_order_eq_n_2] at hd
    exact (Nat.dvd_mul_right _ _).trans hd
  have v_le_bound_expr : AlgEquiv.restrictNormalHom L c = AlgEquiv.restrictNormalHom L (g.restrictScalars K) := by
    have h1 : AlgEquiv.restrictNormalHom L (c⁻¹ * g.restrictScalars K) = 1 := by
      rw [← ht']
      exact (hres t).trans sigma_tendsto
    rwa [map_mul, map_inv, inv_mul_eq_one] at h1
  refine ⟨Algebra.intNorm (𝓞 K) (𝓞 E) γ, corollary_Q, hb1, hbv, hbw, ?_⟩
  rw [h_root_of_unity]
  change ((ψ (AlgEquiv.restrictNormalHom L (g.restrictScalars K)) : ℂˣ) : ℂ) = -1
  rw [← v_le_bound_expr]
  exact order_two_maps_to_neg_one ψ hψ norm_inv_two_complex_le_one

end

end artin_l_frobenius

end invariant_function_structure
