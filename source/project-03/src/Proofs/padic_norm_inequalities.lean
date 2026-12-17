import Proofs.fast_growing_functions

namespace number_field_discriminant_height_bounds

def euler_product_convergence (k : Type) [Field k] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (ι : k →+* PadicAlgCl p) (z : k), z ≠ 0 → ∃ m : ℤ, ‖ι z‖ = (p : ℝ) ^ m

end number_field_discriminant_height_bounds

namespace number_field_discriminant_height_bounds.padic_norm_roots_of_unity

open NumberField IsDedekindDomain WithZero

section Ultra
variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] {a b : Ω} {c : ℝ}

theorem norm_add_lt_of_lt_padic_norm_bounds_and_embeddings (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a + b‖ < c :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

theorem norm_add_le_of_le_padic_norm_bounds_and_embeddings (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a + b‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem norm_sub_lt_of_lt_padic_norm_bounds_and_embeddings (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a - b‖ < c := by
  rw [sub_eq_add_neg]; exact norm_add_lt_of_lt_padic_norm_bounds_and_embeddings ha (by rwa [norm_neg])

theorem norm_sub_le_of_le_padic_norm_bounds_and_embeddings (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a - b‖ ≤ c := by
  rw [sub_eq_add_neg]; exact norm_add_le_of_le_padic_norm_bounds_and_embeddings ha (by rwa [norm_neg])

theorem norm_eq_of_norm_sub_lt (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  refine le_antisymm ?_ (not_lt.1 fun h' => ?_)
  · simpa using norm_sub_le_of_le_padic_norm_bounds_and_embeddings (le_refl ‖a‖) h.le
  · simpa using norm_add_lt_of_lt_padic_norm_bounds_and_embeddings h h'

theorem norm_finset_sum_le_padic_norm_bounds_and_embeddings {ι : Type*} (s : Finset ι) {f : ι → Ω} (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) :
    ‖∑ i ∈ s, f i‖ ≤ c :=
  Finset.sum_induction f (fun x => ‖x‖ ≤ c) (fun _ _ => norm_add_le_of_le_padic_norm_bounds_and_embeddings) (by simpa using hc) h

theorem norm_finset_sum_lt_padic_norm_bounds_and_embeddings {ι : Type*} (s : Finset ι) {f : ι → Ω} (hc : 0 < c) (h : ∀ i ∈ s, ‖f i‖ < c) :
    ‖∑ i ∈ s, f i‖ < c :=
  Finset.sum_induction f (fun x => ‖x‖ < c) (fun _ _ => norm_add_lt_of_lt_padic_norm_bounds_and_embeddings) (by simpa using hc) h

theorem norm_of_integral_le_one (hx : IsIntegral ℤ a) : ‖a‖ ≤ 1 := by
  have := (Valuation.integer.integers (NormedField.valuation (K := Ω))).mem_of_integral
    (hx.tower_top)
  exact_mod_cast (Valuation.mem_integer_iff _ _).1 this

end Ultra

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_int_cast_eq_padic (n : ℤ) : ‖(n : PadicAlgCl p)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← PadicAlgCl.norm_extends]; simp

theorem norm_nat_cast_eq_padic (n : ℕ) : ‖(n : PadicAlgCl p)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← PadicAlgCl.norm_extends]; simp

theorem norm_p_eq_inv_p_padic_norm_bounds_and_embeddings : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by rw [norm_nat_cast_eq_padic, Padic.norm_p]

theorem base_greater_than_one : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

theorem norm_nat_lt_one_iff_dvd {n : ℕ} : ‖(n : PadicAlgCl p)‖ < 1 ↔ p ∣ n := by
  rw [norm_nat_cast_eq_padic, Padic.norm_natCast_lt_one_iff]

variable {k : Type} [Field k] [NumberField k] (ι : k →+* PadicAlgCl p)

omit [NumberField k] in
theorem norm_embedding_le_one (x : 𝓞 k) : ‖ι x‖ ≤ 1 := norm_of_integral_le_one (x.isIntegral_coe.map ι.toIntAlgHom)

def height_one_ideal : HeightOneSpectrum (𝓞 k) where
  asIdeal :=
    { carrier := {x | ‖ι x‖ < 1}
      add_mem' := fun {a b} ha hb => by
        change ‖ι ((a + b : 𝓞 k) : k)‖ < 1
        push_cast
        rw [map_add]
        exact norm_add_lt_of_lt_padic_norm_bounds_and_embeddings ha hb
      zero_mem' := by simp
      smul_mem' := fun a b hb => by
        change ‖ι ((a * b : 𝓞 k) : k)‖ < 1
        push_cast
        rw [map_mul, norm_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_right (norm_embedding_le_one ι a) (norm_nonneg _) hb }
  isPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun h => ?_, fun {a b} h => ?_⟩
    · have : ‖ι ((1 : 𝓞 k) : k)‖ < 1 := h
      simp at this
    · have h1 : ‖ι ((a * b : 𝓞 k) : k)‖ < 1 := h
      push_cast at h1
      rw [map_mul, norm_mul] at h1
      by_contra h2
      have ⟨h3, h4⟩ := not_or.1 h2
      exact absurd h1 (not_lt.2 (one_le_mul_of_one_le_of_one_le (not_lt.1 h3) (not_lt.1 h4)))
  ne_bot := by
    intro h
    have h1 : ‖ι ((p : 𝓞 k) : k)‖ < 1 := by
      rw [show ((p : 𝓞 k) : k) = p from map_natCast (algebraMap (𝓞 k) k) p, map_natCast,
        norm_nat_lt_one_iff_dvd]
    have h2 : (p : 𝓞 k) ∈ (⊥ : Ideal (𝓞 k)) := h ▸ h1
    exact hp.out.ne_zero (by exact_mod_cast Ideal.mem_bot.1 h2)

theorem mem_height_one_ideal_iff {x : 𝓞 k} : x ∈ (height_one_ideal ι).asIdeal ↔ ‖ι x‖ < 1 := Iff.rfl

theorem not_mem_height_one_ideal_iff {x : 𝓞 k} : x ∉ (height_one_ideal ι).asIdeal ↔ ‖ι x‖ = 1 := by
  rw [mem_height_one_ideal_iff, not_lt]
  exact ⟨fun h => le_antisymm (norm_embedding_le_one ι x) h, fun h => h.ge⟩

theorem nat_mem_height_one_ideal_iff_dvd {n : ℕ} : (n : 𝓞 k) ∈ (height_one_ideal ι).asIdeal ↔ p ∣ n := by
  rw [mem_height_one_ideal_iff, show ((n : 𝓞 k) : k) = n from map_natCast (algebraMap (𝓞 k) k) n, map_natCast,
    norm_nat_lt_one_iff_dvd]

theorem valuation_le_one_clears_denominator {z : k} (h : (height_one_ideal ι).valuation k z ≤ 1) :
    ∃ n d : 𝓞 k, ‖ι d‖ = 1 ∧ z * d = n := by
  obtain ⟨n, d, e⟩ := (height_one_ideal ι).exists_primeCompl_mul_eq_of_integer z h
  exact ⟨n, d, (not_mem_height_one_ideal_iff ι).1 d.2, e⟩

theorem valuation_le_one_iff_norm_le_one_padic_norm_bounds_and_embeddings {z : k} : (height_one_ideal ι).valuation k z ≤ 1 ↔ ‖ι z‖ ≤ 1 := by
  constructor
  · intro h
    obtain ⟨n, d, hd, e⟩ := valuation_le_one_clears_denominator ι h
    have := norm_embedding_le_one ι n
    rwa [← e, map_mul, norm_mul, hd, mul_one] at this
  · intro h
    by_contra h1
    have h2 : (height_one_ideal ι).valuation k z⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 h1)
    have hz : z ≠ 0 := by rintro rfl; simp at h1
    obtain ⟨n, d, hd, e⟩ := valuation_le_one_clears_denominator ι h2.le
    have h3 : (height_one_ideal ι).valuation k (n : k) < 1 := by
      rw [← e, map_mul]
      exact mul_lt_one_of_lt_of_le h2 ((height_one_ideal ι).valuation_le_one d)
    have h4 : ‖ι n‖ < 1 := ((height_one_ideal ι).valuation_lt_one_iff_mem n).1 h3
    rw [← e, map_mul, norm_mul, hd, mul_one, map_inv₀, norm_inv,
      inv_lt_one₀ (norm_pos_iff.2 ((map_ne_zero ι).2 hz))] at h4
    exact absurd h (not_le.2 h4)

theorem norm_le_one_clears_denominator {z : k} (h : ‖ι z‖ ≤ 1) : ∃ n d : 𝓞 k, ‖ι d‖ = 1 ∧ z * d = n :=
  valuation_le_one_clears_denominator ι ((valuation_le_one_iff_norm_le_one_padic_norm_bounds_and_embeddings ι).2 h)

theorem equal_valuation_implies_equal_norm_padic_norm_bounds_and_embeddings {z w : k} (hw : w ≠ 0) (hz : z ≠ 0)
    (h : (height_one_ideal ι).valuation k z = (height_one_ideal ι).valuation k w) : ‖ι z‖ = ‖ι w‖ := by
  have key : ∀ {z w : k}, w ≠ 0 → (height_one_ideal ι).valuation k z = (height_one_ideal ι).valuation k w →
      ‖ι z‖ ≤ ‖ι w‖ := fun {z w} hw h => by
    have : ‖ι (z / w)‖ ≤ 1 := (valuation_le_one_iff_norm_le_one_padic_norm_bounds_and_embeddings ι).1 (by
      rw [map_div₀, h, div_self ((map_ne_zero _).2 hw)])
    rwa [map_div₀, norm_div, div_le_one (norm_pos_iff.2 ((map_ne_zero ι).2 hw))] at this
  exact le_antisymm (key hw h) (key hz h.symm)

theorem norm_formula_via_valuation {z π : k} (hπ : (height_one_ideal ι).valuation k π = exp (-1 : ℤ)) (hz : z ≠ 0) :
    ‖ι z‖ = ‖ι π‖ ^ (-log ((height_one_ideal ι).valuation k z)) := by
  have h0 : π ≠ 0 := by rintro rfl; simp at hπ; exact exp_ne_zero hπ.symm
  rw [← norm_zpow, ← map_zpow₀]
  refine equal_valuation_implies_equal_norm_padic_norm_bounds_and_embeddings ι (zpow_ne_zero _ h0) hz ?_
  rw [map_zpow₀, hπ, ← exp_zsmul, smul_eq_mul, neg_mul_neg, mul_one,
    exp_log ((map_ne_zero _).2 hz)]

theorem uniformizer_valuation_is_exp_neg_one {v : HeightOneSpectrum (𝓞 k)} {x : 𝓞 k} (h1 : x ∈ v.asIdeal)
    (h2 : x ∉ v.asIdeal ^ 2) : v.valuation k (x : k) = exp (-1 : ℤ) := by
  have h0 : v.intValuation x ≠ 0 := v.intValuation_ne_zero x (by rintro rfl; simp at h2)
  rw [← pow_one v.asIdeal, ← v.intValuation_le_pow_iff_mem] at h1
  rw [← v.intValuation_le_pow_iff_mem] at h2
  rw [show v.valuation k (x : k) = v.intValuation x from v.valuation_of_algebraMap x]
  rw [← exp_log h0, exp_le_exp] at h1 h2
  rw [← exp_log h0]
  congr 1
  omega

theorem uniformizer_norm_eq_inv_p (h : euler_product_convergence k p) {π : k} (hπ : (height_one_ideal ι).valuation k π = exp (-1 : ℤ)) :
    ‖ι π‖ = (p : ℝ)⁻¹ := by
  have h0 : π ≠ 0 := by rintro rfl; simp at hπ; exact exp_ne_zero hπ.symm
  obtain ⟨a, ha⟩ := h ι π h0
  have h1 := norm_formula_via_valuation ι hπ (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : k) ≠ 0)
  rw [map_natCast, norm_p_eq_inv_p_padic_norm_bounds_and_embeddings, ha, ← zpow_mul, ← zpow_neg_one,
    zpow_right_inj₀ (zero_lt_one.trans base_greater_than_one) base_greater_than_one.ne'] at h1
  have h2 : ‖ι π‖ ≤ 1 := (valuation_le_one_iff_norm_le_one_padic_norm_bounds_and_embeddings ι).1 (by rw [hπ, ← exp_zero, exp_le_exp]; norm_num)
  rw [ha, zpow_le_one_iff_right₀ base_greater_than_one] at h2
  rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one h1.symm with rfl | rfl
  · omega
  · rw [ha, zpow_neg_one]

theorem p_not_div_discr_implies (h : ¬ (p : ℤ) ∣ discr k) : euler_product_convergence k p := by
  intro ι z hz
  have h1 : (p : 𝓞 k) ∉ (height_one_ideal ι).asIdeal ^ 2 := by
    intro h2
    have : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp.out).irreducible
    have h3 := pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(p : ℤ)}) (height_one_ideal ι).asIdeal 2
      (by simpa using hp.out.ne_zero) (by
        rw [Ideal.map_span, Set.image_singleton, Ideal.dvd_span_singleton, map_natCast]; exact h2)
    have h4 : (discr k : 𝓞 k) ∈ (height_one_ideal ι).asIdeal := by
      simpa using Ideal.le_of_dvd h3 (discr_mem_differentIdeal k (𝓞 k))
    rw [mem_height_one_ideal_iff, show ((discr k : 𝓞 k) : k) = discr k from map_intCast (algebraMap (𝓞 k) k) _,
      map_intCast, norm_int_cast_eq_padic, Padic.norm_intCast_lt_one_iff] at h4
    exact h h4
  have h2 := norm_formula_via_valuation ι (uniformizer_valuation_is_exp_neg_one ((nat_mem_height_one_ideal_iff_dvd ι).2 dvd_rfl) h1) hz
  rw [show ((p : 𝓞 k) : k) = p from map_natCast (algebraMap (𝓞 k) k) p, map_natCast, norm_p_eq_inv_p_padic_norm_bounds_and_embeddings,
    inv_zpow'] at h2
  exact ⟨_, h2⟩

theorem exists_N_with_torsion_property : ∃ N : ℕ, N ≠ 0 ∧ ¬ p ∣ N ∧ p ∣ N + 1 ∧
    ∀ z : k, ‖ι z‖ = 1 → ‖ι z ^ N - 1‖ < 1 := by
  have := (height_one_ideal ι).isMaximal
  let _ := Ideal.Quotient.field (height_one_ideal ι).asIdeal
  have : Finite (𝓞 k ⧸ (height_one_ideal ι).asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ (height_one_ideal ι).ne_bot
  let _ := Fintype.ofFinite (𝓞 k ⧸ (height_one_ideal ι).asIdeal)
  have h1 : 1 < Fintype.card (𝓞 k ⧸ (height_one_ideal ι).asIdeal) := Fintype.one_lt_card
  have h2 : p ∣ Fintype.card (𝓞 k ⧸ (height_one_ideal ι).asIdeal) := by
    rw [← nat_mem_height_one_ideal_iff_dvd ι, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact FiniteField.cast_card_eq_zero _
  set q := Fintype.card (𝓞 k ⧸ (height_one_ideal ι).asIdeal) with hq
  have h3 : ∀ x : 𝓞 k, ‖ι x‖ = 1 → ‖ι x ^ (q - 1) - 1‖ < 1 := by
    intro x hx
    have h4 := FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk (height_one_ideal ι).asIdeal x)
      fun h => (not_mem_height_one_ideal_iff ι).2 hx (Ideal.Quotient.eq_zero_iff_mem.1 h)
    rw [← map_pow, ← map_one (Ideal.Quotient.mk (height_one_ideal ι).asIdeal), Ideal.Quotient.eq,
      mem_height_one_ideal_iff] at h4
    simpa using h4
  refine ⟨q - 1, by omega, fun h => ?_, by rwa [Nat.sub_add_cancel h1.le], fun z hz => ?_⟩
  · have := Nat.dvd_sub h2 h
    rw [show q - (q - 1) = 1 by omega, Nat.dvd_one] at this
    exact hp.out.ne_one this
  · obtain ⟨n, d, hd, e⟩ := norm_le_one_clears_denominator ι hz.le
    have hn : ‖ι n‖ = 1 := by rw [← e, map_mul, norm_mul, hz, hd, mul_one]
    have h4 := norm_sub_lt_of_lt_padic_norm_bounds_and_embeddings (h3 n hn) (h3 d hd)
    rw [← e, map_mul, show (ι z * ι d) ^ (q - 1) - 1 - (ι d ^ (q - 1) - 1) =
      (ι z ^ (q - 1) - 1) * ι d ^ (q - 1) by ring, norm_mul, norm_pow, hd, one_pow, mul_one] at h4
    exact h4

end number_field_discriminant_height_bounds.padic_norm_roots_of_unity
