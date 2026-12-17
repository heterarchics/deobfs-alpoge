import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.coprime_ideal_quotient
import Proofs.prime_order_divisibility
import Proofs.primitive_root_galois_ext
import Proofs.galois_primitive_roots
import Proofs.primitive_root_ramification
import Proofs.prime_ideal_frobenius
import Proofs.galois_ideal_coprime_2

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma injective_char_implies_abelian_artin_l_frobenius_3 {G : Type} [Group G] [Finite G] (ψ : G →* ℂˣ)
    (hψ : Function.Injective ψ) (a b : G) : a * b = b * a := by
  have := injective_char_implies_cyclic ψ hψ
  let : CommGroup G := IsCyclic.commGroup
  exact mul_comm a b

private lemma gal_action_iterate_power {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {g : Gal(M/K)} {ζ : 𝓞 M} {e : ℕ} (h : g • ζ = ζ ^ e) (k : ℕ) :
    (g ^ k) • ζ = ζ ^ (e ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, h, smul_pow', ih, ← pow_mul, pow_succ]

private lemma primitive_root_pow_congruence {R : Type} [CommRing R] {ζ : R} {Q a b : ℕ}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (h : ζ ^ a = ζ ^ b) : a ≡ b [MOD Q] := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.2 ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq.1 h

private lemma monoid_pow_mod_congruence {G : Type} [Monoid G] {y : G} {n k l : ℕ} (hn : 0 < n)
    (h : y ^ n = 1) (exists_compatible_beta : k ≡ l [MOD n]) : y ^ k = y ^ l := by
  have hfin : IsOfFinOrder y := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, h⟩
  exact hfin.pow_eq_pow_iff_modEq.2 (exists_compatible_beta.of_dvd (orderOf_dvd_of_pow_eq_one h))

private lemma height_one_norm_bound {K : Type} [Field K] [NumberField K] {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) : 2 ≤ Ideal.absNorm p := by
  have hbot : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have h0 : Ideal.absNorm p ≠ 0 := fun h => hbot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm p ≠ 1 := fun h => hp.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

private lemma small_prime_not_in_maximal_ideal {K : Type} [Field K] [NumberField K] {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) {Q : ℕ} (hQ : Q.Prime) (hlt : Ideal.absNorm p < Q) : (Q : 𝓞 K) ∉ p := by
  intro h
  have h2 := height_one_norm_bound hp
  have hnd : ¬ Q ∣ Ideal.absNorm p := fun hd => by
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hc : Nat.Coprime Q (Ideal.absNorm p) := (Nat.Prime.coprime_iff_not_dvd hQ).2 hnd
  obtain ⟨x, y, hxy⟩ := (Nat.isCoprime_iff_coprime.2 hc).map (Int.castRingHom (𝓞 K))
  simp only [eq_intCast, Int.cast_natCast] at hxy
  apply hp.ne_top
  rw [Ideal.eq_top_iff_one, ← hxy]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ (Ideal.absNorm_mem p))

private lemma gal_action_on_primitive_root_exists_exponent {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {Q : ℕ} {ζ : 𝓞 M} (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (g : Gal(M/K)) :
    ∃ e : ℕ, g • ζ = ζ ^ e := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have h1 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
  exact ⟨i, hi.symm⟩

private lemma commutativity_lift_via_primitive_roots {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field M] [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] (hab : ∀ a b : Gal(L/K), a * b = b * a) {Q₁ Q₂ : ℕ}
    {ζ₁ ζ₂ : 𝓞 M} (hζ₁ : IsPrimitiveRoot ζ₁ Q₁) (hζ₂ : IsPrimitiveRoot ζ₂ Q₂) (hQ₁ : 0 < Q₁)
    (hQ₂ : 0 < Q₂)
    (h_faithful_smul : ∀ g : Gal(M/K), (∀ x : L, g (algebraMap L M x) = algebraMap L M x) → g • ζ₁ = ζ₁ →
      g • ζ₂ = ζ₂ → g = 1) (a b : Gal(M/K)) : a * b = b * a := by
  have hz : ∀ {Q : ℕ} {ζ : 𝓞 M}, IsPrimitiveRoot ζ Q → 0 < Q →
      ((b * a)⁻¹ * (a * b)) • ζ = ζ := by
    intro Q ζ hζ hQ
    obtain ⟨e, he⟩ := gal_action_on_primitive_root_exists_exponent (K := K) hζ hQ a
    obtain ⟨f, hf⟩ := gal_action_on_primitive_root_exists_exponent (K := K) hζ hQ b
    have hc : (a * b) • ζ = (b * a) • ζ := by
      rw [mul_smul, mul_smul, hf, he, smul_pow', smul_pow', he, hf, ← pow_mul, ← pow_mul, mul_comm e f]
    rw [mul_smul, hc, inv_smul_smul]
  have hr : AlgEquiv.restrictNormalHom L ((b * a)⁻¹ * (a * b)) = 1 := by
    rw [map_mul, map_inv, map_mul, map_mul, hab (AlgEquiv.restrictNormalHom L a), inv_mul_cancel]
  have hL : ∀ x : L, ((b * a)⁻¹ * (a * b)) (algebraMap L M x) = algebraMap L M x := by
    intro x
    rw [← AlgEquiv.restrictNormal_commutes]
    change algebraMap L M ((AlgEquiv.restrictNormalHom L ((b * a)⁻¹ * (a * b))) x) = _
    rw [hr, AlgEquiv.one_apply]
  exact (inv_mul_eq_one.1 (h_faithful_smul _ hL (hz hζ₁ hQ₁) (hz hζ₂ hQ₂))).symm

open sign_maps_zeta_bounds in
private lemma unitary_group_element_order {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (m : Ideal (𝓞 K)) {n : ℕ} (hcard : Nat.card (coprime_ideal_quotient_type K L m) = n)
    (hn : 0 < n) (x : coprime_ideal_quotient_type K L m) : x ^ n = 1 := by
  have : Finite (coprime_ideal_quotient_type K L m) := Nat.finite_of_card_ne_zero (by omega)
  have := coprime_ideal_quotient_cancel_mul K L m
  have hfin : ∀ y : coprime_ideal_quotient_type K L m, IsOfFinOrder y := by
    intro y
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (α := ℕ) (fun k => y ^ k)
    rw [isOfFinOrder_iff_pow_eq_one]
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · refine ⟨j - i, by omega, ?_⟩
      have h' : y ^ i * y ^ (j - i) = y ^ i * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
        exact h.symm
      exact mul_left_cancel h'
    · refine ⟨i - j, by omega, ?_⟩
      have h' : y ^ j * y ^ (i - j) = y ^ j * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
        exact h
      exact mul_left_cancel h'
  have hbij : Function.Bijective (fun u : (coprime_ideal_quotient_type K L m)ˣ => (u : coprime_ideal_quotient_type K L m)) :=
    ⟨fun u v h => Units.ext h, fun y => ⟨(hfin y).isUnit.unit, (hfin y).isUnit.unit_spec⟩⟩
  have hc := Nat.card_eq_of_bijective _ hbij
  have hu := pow_card_eq_one' (x := (hfin x).isUnit.unit)
  rw [hc, hcard] at hu
  have hu' := congrArg Units.val hu
  rwa [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at hu'

open sign_maps_zeta_bounds in
private lemma conjugacy_equiv_quotient_eq {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {m : Ideal (𝓞 K)} (x y : coprime_nonzero_ideal_submonoid K m) :
    equiv_ideal_relation K L m x.1 y.1 ↔ (x : coprime_ideal_quotient_type K L m) = y :=
  (Con.eq (coprime_ideal_congruence K L m)).symm

private lemma quotient_map_preserves_pow {M : Type} [Monoid M] (c : Con M) (x : M) (k : ℕ) :
    ((x ^ k : M) : c.Quotient) = (x : c.Quotient) ^ k :=
  map_pow c.mk' x k

theorem coprime_ideal_power_conjugacy (hH : Hecke_functional_equation_and_growth) (h₁ : conductor_degree_bound_exists) (h₂ : class_count_degree_bound)
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (h_max_ideal_bound : ∀ p : Ideal (𝓞 K), p.IsMaximal → has_ramification_above K L p → m ≤ p)
    (hidx : equiv_class_count K L m = Module.finrank K L) {p q₀ : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hq₀ : q₀.IsMaximal) (pm_intertwining : IsCoprime p m) (h_coprime : IsCoprime q₀ m)
    (hgen : orderOf (main_conclusion_under_induction K L q₀) = Module.finrank K L) (a : ℕ)
    (ha : main_conclusion_under_induction K L p = main_conclusion_under_induction K L q₀ ^ a) : equiv_ideal_relation K L m p (q₀ ^ a) := by
  classical
  have h_sum_squares_eq_p : ∀ a b : Gal(L/K), a * b = b * a := injective_char_implies_abelian_artin_l_frobenius_3 ψ hψ
  have hn : 0 < Module.finrank K L := Module.finrank_pos
  have hN₀ := height_one_norm_bound hq₀
  have h_intro_44 := height_one_norm_bound hp
  obtain ⟨Q₁, hQ₁, h_prime_order_div_2, h_divisibility_5, j₁, -, hj₁⟩ := prime_order_divisibility_existence hN₀ hn
    (max (max (NumberField.discr L).natAbs (Ideal.absNorm q₀)) (max (Ideal.absNorm p) 2))
  obtain ⟨Q₂, hQ₂, h_prime_order_div, prime_order_div, j₂, -, hj₂⟩ := prime_order_divisibility_existence h_intro_44 hn
    (max (max (max (NumberField.discr L).natAbs (Ideal.absNorm q₀)) (max (Ideal.absNorm p) 2)) Q₁)
  simp only [max_lt_iff] at h_prime_order_div_2 h_prime_order_div
  obtain ⟨⟨hd₁, hd_property⟩, hp₁, hp_one⟩ := h_prime_order_div_2
  obtain ⟨⟨⟨hd₂, h_consistency_2⟩, hp₂, h_deg_bound⟩, h12⟩ := h_prime_order_div
  have hdisc : ∀ {Q : ℕ}, (NumberField.discr L).natAbs < Q → ¬ (Q : ℤ) ∣ NumberField.discr L := by
    intro Q hQ hdvd
    have h1 : Q ∣ (NumberField.discr L).natAbs := by simpa using Int.natAbs_dvd_natAbs.2 hdvd
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 (NumberField.discr_ne_zero L)) h1
    omega
  have h_not_in_ideal_3 := small_prime_not_in_maximal_ideal hp hQ₁ hp₁
  have small_prime_not_in_ideal := small_prime_not_in_maximal_ideal hp hQ₂ hp₂
  have h_small_prime_not_in := small_prime_not_in_maximal_ideal hq₀ hQ₁ hd_property
  have h_prime_not_in := small_prime_not_in_maximal_ideal hq₀ hQ₂ h_consistency_2
  obtain ⟨M, _, _, _, _, _, _, ζ₁, ζ₂, hζ₁, hζ₂, h_faithful_smul, h_zeta_bound_3⟩ :=
    galois_extension_with_primitive_roots (K := K) (L := L) hQ₁ hQ₂
  have h_commutativity := commutativity_lift_via_primitive_roots h_sum_squares_eq_p hζ₁ hζ₂ hQ₁.pos hQ₂.pos h_faithful_smul
  obtain ⟨g, g_in_closure, hg₁, hg₂⟩ := galois_simultaneous_power_extension hζ₁ hζ₂ h_faithful_smul hQ₁ hQ₂ (by omega)
    (hdisc hd₁) (hdisc hd₂) (main_conclusion_under_induction K L q₀ ^ a) (Ideal.absNorm q₀ ^ a) (Ideal.absNorm p)
    (fun h => h_divisibility_5 (hQ₁.dvd_of_dvd_pow h)) prime_order_div
  have h_transpose_mul_inv : ((Q₁ * Q₂ : ℕ) : 𝓞 K) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact Nat.mul_ne_zero hQ₁.ne_zero hQ₂.ne_zero
  have depth_dist_bound : m * Ideal.span {((Q₁ * Q₂ : ℕ) : 𝓞 K)} ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.1 h with h | h
    · exact hm h
    · exact h_transpose_mul_inv (Ideal.span_singleton_eq_bot.1 h)
  obtain ⟨q, hq, coprime_ideal_witness, h_coprime_2, u, hu, hfq⟩ := existence_coprime_ideal_frobenius h_commutativity g depth_dist_bound
  rw [Ideal.isCoprime_iff_sup_eq] at coprime_ideal_witness
  have hqm : IsCoprime q m := by
    rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff, ← coprime_ideal_witness]
    exact sup_le_sup_left Ideal.mul_le_left _
  have h_mem_3 : ∀ {Q : ℕ}, Q ∣ Q₁ * Q₂ → (Q : 𝓞 K) ∉ q := by
    intro Q hQ h
    apply hq.ne_top
    rw [eq_top_iff, ← coprime_ideal_witness]
    refine sup_le le_rfl (le_trans Ideal.mul_le_right ?_)
    rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨c, hc⟩ := hQ
    rw [hc, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h
  have scaled_power_le_q : (Q₁ : 𝓞 K) ∉ q := h_mem_3 (dvd_mul_right _ _)
  have h_qt_pow_le_q : (Q₂ : 𝓞 K) ∉ q := h_mem_3 (dvd_mul_left _ _)
  have h_q_ne_zero : ¬ has_ramification_above K L q := by
    intro h
    apply hq.ne_top
    have h' := h_max_ideal_bound q hq h
    rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 h'] at hqm
    exact hqm
  obtain ⟨P, prime_annihilator_max, h_lies_over_2⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) q
  have h_pow_bound_3 : P.under (𝓞 K) = q := h_lies_over_2.over.symm
  have adjoin_le_sup : IsArithFrobAt (𝓞 K) (main_conclusion_under_induction K M q) P := unramified_frobenius_is_arith_frob h_commutativity hq h_coprime_2 P h_pow_bound_3
  have h_zeta : ∀ {Q : ℕ} {ζ : 𝓞 M}, IsPrimitiveRoot ζ Q → (Q : 𝓞 K) ∉ q →
      main_conclusion_under_induction K M q • ζ = ζ ^ Ideal.absNorm q := by
    intro Q ζ hζ hQ
    have hd : (Q : 𝓞 M) ∉ P := by
      intro h
      apply hQ
      rw [Ideal.mem_of_liesOver (P := P) (p := q)]
      simpa using h
    have := arith_frob_root_of_unity (main_conclusion_under_induction K M q) P adjoin_le_sup hζ.pow_eq_one hd
    rwa [h_pow_bound_3] at this
  have hres : ∀ (h : Gal(M/K)) (k : ℕ), (h ^ k).restrictNormal L = (h.restrictNormal L) ^ k :=
    fun h k => map_pow (AlgEquiv.restrictNormalHom L) h k
  have martingale_sym_eq_2 : main_conclusion_under_induction K L q = main_conclusion_under_induction K L q₀ ^ (a * u) := by
    have h1 := frob_restricts_to_frob (F := L) P (main_conclusion_under_induction K M q) adjoin_le_sup
    have under_eq_p'' : (P.under (𝓞 L)).under (𝓞 K) = q := by rw [Ideal.under_under, h_pow_bound_3]
    have h2 := arith_frob_eq_frobenius h_sum_squares_eq_p (P.under (𝓞 L))
      (inertia_trivial_unramified_artin_l_frobenius h_q_ne_zero _ under_eq_p'') _ h1
    rw [under_eq_p''] at h2
    rw [h2, hfq, hres, g_in_closure, ← pow_mul]
  have h_poly_growth : Ideal.absNorm q ≡ Ideal.absNorm q₀ ^ (a * u) [MOD Q₁] := by
    have e : ζ₁ ^ Ideal.absNorm q = ζ₁ ^ ((Ideal.absNorm q₀ ^ a) ^ u) := by
      rw [← h_zeta hζ₁ scaled_power_le_q, hfq, gal_action_iterate_power hg₁ u]
    rw [pow_mul]
    exact primitive_root_pow_congruence hζ₁ hQ₁.pos e
  have h_abs_norm_cong : Ideal.absNorm q ≡ Ideal.absNorm p ^ u [MOD Q₂] := by
    have e : ζ₂ ^ Ideal.absNorm q = ζ₂ ^ (Ideal.absNorm p ^ u) := by
      rw [← h_zeta hζ₂ h_qt_pow_le_q, hfq, gal_action_iterate_power hg₂ u]
    exact primitive_root_pow_congruence hζ₂ hQ₂.pos e
  have normalized_log_height : equiv_ideal_relation K L m q (q₀ ^ (a * u)) := by
    obtain ⟨L₁, _, _, _, _, _, _, ξ₁, h_sober_point, hf₁, hu₁⟩ :=
      primitive_root_galois_extension (K := K) (L := L) hQ₁
    refine galois_ideal_coprime_relation hH h₁ h₂ ψ hψ hQ₁ (by omega) h_sober_point hf₁ hu₁ m hm h_max_ideal_bound hq hq₀ hqm
      h_coprime scaled_power_le_q h_small_prime_not_in (a * u) martingale_sym_eq_2 ?_ ?_
    · rw [← Nat.cast_pow]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h_poly_growth
    · rw [hgen, hj₁]
      exact Dvd.intro _ rfl
  have hr : 0 < orderOf g := orderOf_pos g
  obtain ⟨u', hu'⟩ : ∃ u' : ℕ, u * u' ≡ 1 [MOD orderOf g] := by
    by_cases hr1 : 1 < orderOf g
    · obtain ⟨u', -, h⟩ := Nat.exists_mul_mod_eq_one_of_coprime hu hr1
      exact ⟨u', by rw [Nat.ModEq, h, Nat.mod_eq_of_lt hr1]⟩
    · have h1 : orderOf g = 1 := by omega
      exact ⟨0, by rw [h1]; exact Nat.modEq_one⟩
  have sigma_a_def : orderOf (main_conclusion_under_induction K L q₀ ^ a) ∣ orderOf g := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← g_in_closure, ← hres, pow_orderOf_eq_one]
    exact map_one (AlgEquiv.restrictNormalHom L)
  have key : (main_conclusion_under_induction K L q₀ ^ a) ^ (u * u') = main_conclusion_under_induction K L q₀ ^ a := by
    have e := pow_mod_orderOf (main_conclusion_under_induction K L q₀ ^ a) (u * u')
    rw [show u * u' % orderOf (main_conclusion_under_induction K L q₀ ^ a) = 1 % orderOf (main_conclusion_under_induction K L q₀ ^ a) from
      hu'.of_dvd sigma_a_def, pow_mod_orderOf, pow_one] at e
    exact e.symm
  have h_sigma_12 : main_conclusion_under_induction K L p = main_conclusion_under_induction K L q ^ u' := by
    rw [ha, martingale_sym_eq_2, ← pow_mul, mul_assoc, pow_mul, key]
  have hx : ((Ideal.absNorm p : ℕ) : ZMod Q₂) ^ orderOf g = 1 := by
    have e : ζ₂ ^ (Ideal.absNorm p ^ orderOf g) = ζ₂ ^ 1 := by
      rw [← gal_action_iterate_power hg₂, pow_orderOf_eq_one, one_smul, pow_one]
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (primitive_root_pow_congruence hζ₂ hQ₂.pos e)
    rwa [Nat.cast_pow, Nat.cast_one] at this
  have hypothesis_4 := orderOf_dvd_of_pow_eq_one hx
  have h_log_le_transfer : ((Ideal.absNorm q : ℕ) : ZMod Q₂) = ((Ideal.absNorm p : ℕ) : ZMod Q₂) ^ u := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h_abs_norm_cong
  have modular_metric_nonneg : equiv_ideal_relation K L m p (q ^ u') := by
    obtain ⟨L₂, _, _, _, _, _, _, ξ₂, term_tvettm, hf₂, hu₂⟩ :=
      primitive_root_galois_extension (K := K) (L := L) hQ₂
    refine galois_ideal_coprime_relation hH h₁ h₂ ψ hψ hQ₂ (by omega) term_tvettm hf₂ hu₂ m hm h_max_ideal_bound hp hq pm_intertwining hqm
      small_prime_not_in_ideal h_qt_pow_le_q u' h_sigma_12 ?_ ?_
    · rw [h_log_le_transfer, ← pow_mul]
      have e := pow_mod_orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) (u * u')
      rw [show u * u' % orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) =
        1 % orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) from hu'.of_dvd hypothesis_4, pow_mod_orderOf,
        pow_one] at e
      exact e
    · rw [h_log_le_transfer, martingale_sym_eq_2]
      refine (orderOf_pow_dvd _).trans ?_
      rw [hgen]
      refine (Dvd.intro _ hj₂.symm).trans ?_
      have co_intertwining : Nat.Coprime (orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂)) u :=
        Nat.Coprime.coprime_dvd_left hypothesis_4 hu.symm
      apply co_intertwining.dvd_of_dvd_mul_left
      apply orderOf_dvd_of_pow_eq_one
      rw [pow_mul, pow_orderOf_eq_one]
  have hcard : Nat.card (sign_maps_zeta_bounds.coprime_ideal_quotient_type K L m) = Module.finrank K L :=
    (sign_maps_zeta_bounds.card_coprime_ideal_quotient K L m).trans hidx
  have h_colon_char : ∀ {I : Ideal (𝓞 K)}, I.IsMaximal → IsCoprime I m →
      I ∈ sign_maps_zeta_bounds.coprime_nonzero_ideal_submonoid K m :=
    fun hI hIm => ⟨Ring.ne_bot_of_isMaximal_of_not_isField hI (RingOfIntegers.not_isField K), hIm⟩
  let X₀ : sign_maps_zeta_bounds.coprime_nonzero_ideal_submonoid K m := ⟨q₀, h_colon_char hq₀ h_coprime⟩
  let combine_zmod_values_via_crt : sign_maps_zeta_bounds.coprime_nonzero_ideal_submonoid K m := ⟨q, h_colon_char hq hqm⟩
  let exp_bound_exponential_bounds_separability_subfields : sign_maps_zeta_bounds.coprime_nonzero_ideal_submonoid K m := ⟨p, h_colon_char hp pm_intertwining⟩
  have e₁ : (combine_zmod_values_via_crt : sign_maps_zeta_bounds.coprime_ideal_quotient_type K L m) = (X₀ : sign_maps_zeta_bounds.coprime_ideal_quotient_type K L m) ^ (a * u) := by
    rw [← quotient_map_preserves_pow]
    exact (conjugacy_equiv_quotient_eq combine_zmod_values_via_crt (X₀ ^ (a * u))).1 normalized_log_height
  have e₂ : (exp_bound_exponential_bounds_separability_subfields : sign_maps_zeta_bounds.coprime_ideal_quotient_type K L m) = (combine_zmod_values_via_crt : sign_maps_zeta_bounds.coprime_ideal_quotient_type K L m) ^ u' := by
    rw [← quotient_map_preserves_pow]
    exact (conjugacy_equiv_quotient_eq exp_bound_exponential_bounds_separability_subfields (combine_zmod_values_via_crt ^ u')).1 modular_metric_nonneg
  have mod_finrank_cong : a * (u * u') ≡ a [MOD Module.finrank K L] := by
    rw [← hgen, ← pow_eq_pow_iff_modEq, pow_mul, key]
  have e₃ : (X₀ : sign_maps_zeta_bounds.coprime_ideal_quotient_type K L m) ^ (a * (u * u')) = (X₀ : sign_maps_zeta_bounds.coprime_ideal_quotient_type K L m) ^ a :=
    monoid_pow_mod_congruence hn (unitary_group_element_order m hcard hn _) mod_finrank_cong
  have e₄ : (exp_bound_exponential_bounds_separability_subfields : sign_maps_zeta_bounds.coprime_ideal_quotient_type K L m) =
      ((X₀ ^ a : sign_maps_zeta_bounds.coprime_nonzero_ideal_submonoid K m) : sign_maps_zeta_bounds.coprime_ideal_quotient_type K L m) := by
    rw [quotient_map_preserves_pow, e₂, e₁, ← pow_mul, mul_assoc, e₃]
  exact (conjugacy_equiv_quotient_eq exp_bound_exponential_bounds_separability_subfields (X₀ ^ a)).2 e₄

end

end artin_l_frobenius

end invariant_function_structure
