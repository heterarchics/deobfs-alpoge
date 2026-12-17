import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Proofs.galois_fixing_subgroups
import Proofs.padic_norm_bounds_2

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure.valuation_subring_data_reduced_basis_valuation

open NumberField IsDedekindDomain WithZero
section Ultra
variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] {a b : Ω} {c : ℝ}

theorem norm_add_strict_triangle (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a + b‖ < c :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

theorem norm_add_nonstrict_triangle (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a + b‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem norm_sub_strict_triangle (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a - b‖ < c := by
  rw [sub_eq_add_neg]; exact norm_add_strict_triangle ha (by rwa [norm_neg])

theorem norm_sub_nonstrict_triangle (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a - b‖ ≤ c := by
  rw [sub_eq_add_neg]; exact norm_add_nonstrict_triangle ha (by rwa [norm_neg])

theorem norm_eq_of_strict_sub_bound (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  refine le_antisymm ?_ (not_lt.1 fun h' => ?_)
  · simpa using norm_sub_nonstrict_triangle (le_refl ‖a‖) h.le
  · simpa using norm_add_strict_triangle h h'

theorem norm_finset_sum_le_padic_norm_valuation_ideals {ι : Type*} (s : Finset ι) {f : ι → Ω} (hc : 0 ≤ c) (h : ∀ i ∈ s,
    ‖f i‖ ≤ c) :
    ‖∑ i ∈ s, f i‖ ≤ c :=
  Finset.sum_induction f (fun x => ‖x‖ ≤ c) (fun _ _ => norm_add_nonstrict_triangle) (by simpa using hc) h

theorem norm_finset_sum_lt_padic_norm_valuation_ideals {ι : Type*} (s : Finset ι) {f : ι → Ω} (hc : 0 < c) (h : ∀ i ∈ s,
    ‖f i‖ < c) :
    ‖∑ i ∈ s, f i‖ < c :=
  Finset.sum_induction f (fun x => ‖x‖ < c) (fun _ _ => norm_add_strict_triangle) (by simpa using hc) h

theorem norm_integral_element_le_one (hx : IsIntegral ℤ a) : ‖a‖ ≤ 1 := by
  have := (Valuation.integer.integers (NormedField.valuation (K := Ω))).mem_of_integral
    (hx.tower_top)
  exact_mod_cast (Valuation.mem_integer_iff _ _).1 this

end Ultra

variable {p : ℕ} [hp : Fact p.Prime]

theorem padic_algcl_norm_eq_rat (n : ℤ) : ‖(n : PadicAlgCl p)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← PadicAlgCl.norm_extends]; simp

variable {k : Type} [Field k] [NumberField k] (ι : k →+* PadicAlgCl p)

omit [NumberField k] in
theorem norm_integer_embedding_le_one (x : 𝓞 k) : ‖ι x‖ ≤ 1 :=
  norm_integral_element_le_one (x.isIntegral_coe.map ι.toIntAlgHom)

def height_one_spectrum_ideal_padic_norm_valuation_ideals : HeightOneSpectrum (𝓞 k) where
  asIdeal :=
    { carrier := {x | ‖ι x‖ < 1}
      add_mem' := fun {a b} ha hb => by
        change ‖ι ((a + b : 𝓞 k) : k)‖ < 1
        push_cast
        rw [map_add]
        exact norm_add_strict_triangle ha hb
      zero_mem' := by simp
      smul_mem' := fun a b hb => by
        change ‖ι ((a * b : 𝓞 k) : k)‖ < 1
        push_cast
        rw [map_mul, norm_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_right (norm_integer_embedding_le_one ι a)
          (norm_nonneg _) hb }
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
        padic_norm_bounds.padic_algcl_nat_norm_lt_one_iff_dvd]
    have h2 : (p : 𝓞 k) ∈ (⊥ : Ideal (𝓞 k)) := h ▸ h1
    exact hp.out.ne_zero (by exact_mod_cast Ideal.mem_bot.1 h2)

theorem mem_height_one_ideal_iff_norm_lt_one {x : 𝓞 k} :
    x ∈ (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).asIdeal ↔ ‖ι x‖ < 1 := Iff.rfl

theorem not_mem_height_one_ideal_iff_norm_eq_one {x : 𝓞 k} :
    x ∉ (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).asIdeal ↔ ‖ι x‖ = 1 := by
  rw [mem_height_one_ideal_iff_norm_lt_one, not_lt]
  exact ⟨fun h => le_antisymm (norm_integer_embedding_le_one ι x) h, fun h => h.ge⟩

theorem natCast_mem_height_one_ideal_iff_dvd {n : ℕ} :
    (n : 𝓞 k) ∈ (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).asIdeal ↔ p ∣ n := by
  rw [mem_height_one_ideal_iff_norm_lt_one,
    show ((n : 𝓞 k) : k) = n from map_natCast (algebraMap (𝓞 k) k) n, map_natCast,
    padic_norm_bounds.padic_algcl_nat_norm_lt_one_iff_dvd]

theorem valuation_le_one_implies_integral_fraction {z : k}
    (h : (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).valuation k z ≤ 1) :
    ∃ n d : 𝓞 k, ‖ι d‖ = 1 ∧ z * d = n := by
  obtain ⟨n, d, e⟩ := (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).exists_primeCompl_mul_eq_of_integer z h
  exact ⟨n, d, (not_mem_height_one_ideal_iff_norm_eq_one ι).1 d.2, e⟩

theorem valuation_le_one_iff_norm_le_one_padic_norm_valuation_ideals {z : k} :
    (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).valuation k z ≤ 1 ↔ ‖ι z‖ ≤ 1 := by
  constructor
  · intro h
    obtain ⟨n, d, hd, e⟩ := valuation_le_one_implies_integral_fraction ι h
    have := norm_integer_embedding_le_one ι n
    rwa [← e, map_mul, norm_mul, hd, mul_one] at this
  · intro h
    by_contra h1
    have h2 : (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).valuation k z⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 h1)
    have hz : z ≠ 0 := by rintro rfl; simp at h1
    obtain ⟨n, d, hd, e⟩ := valuation_le_one_implies_integral_fraction ι h2.le
    have h3 : (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).valuation k (n : k) < 1 := by
      rw [← e, map_mul]
      exact mul_lt_one_of_lt_of_le h2 ((height_one_spectrum_ideal_padic_norm_valuation_ideals ι).valuation_le_one d)
    have h4 : ‖ι n‖ < 1 := ((height_one_spectrum_ideal_padic_norm_valuation_ideals ι).valuation_lt_one_iff_mem n).1 h3
    rw [← e, map_mul, norm_mul, hd, mul_one, map_inv₀, norm_inv,
      inv_lt_one₀ (norm_pos_iff.2 ((map_ne_zero ι).2 hz))] at h4
    exact absurd h (not_le.2 h4)

theorem norm_le_one_implies_integral_fraction {z : k} (h : ‖ι z‖ ≤ 1) :
    ∃ n d : 𝓞 k, ‖ι d‖ = 1 ∧ z * d = n :=
  valuation_le_one_implies_integral_fraction ι ((valuation_le_one_iff_norm_le_one_padic_norm_valuation_ideals ι).2 h)

theorem equal_valuation_implies_equal_norm_padic_norm_valuation_ideals {z w : k} (hw : w ≠ 0) (hz : z ≠ 0)
    (h : (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).valuation k z = (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).valuation k w) :
      ‖ι z‖ = ‖ι w‖ := by
  have key : ∀ {z w : k}, w ≠ 0 →
    (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).valuation k z = (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).valuation k w →
      ‖ι z‖ ≤ ‖ι w‖ := fun {z w} hw h => by
    have : ‖ι (z / w)‖ ≤ 1 := (valuation_le_one_iff_norm_le_one_padic_norm_valuation_ideals ι).1 (by
      rw [map_div₀, h, div_self ((map_ne_zero _).2 hw)])
    rwa [map_div₀, norm_div, div_le_one (norm_pos_iff.2 ((map_ne_zero ι).2 hw))] at this
  exact le_antisymm (key hw h) (key hz h.symm)

theorem norm_formula_from_valuation {z π : k} (hπ : (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).valuation k π = exp (-1 : ℤ))
    (hz : z ≠ 0) :
    ‖ι z‖ = ‖ι π‖ ^ (-log ((height_one_spectrum_ideal_padic_norm_valuation_ideals ι).valuation k z)) := by
  have h0 : π ≠ 0 := by rintro rfl; simp at hπ; exact exp_ne_zero hπ.symm
  rw [← norm_zpow, ← map_zpow₀]
  refine equal_valuation_implies_equal_norm_padic_norm_valuation_ideals ι (zpow_ne_zero _ h0) hz ?_
  rw [map_zpow₀, hπ, ← exp_zsmul, smul_eq_mul, neg_mul_neg, mul_one,
    exp_log ((map_ne_zero _).2 hz)]

theorem height_one_element_valuation_is_exp_neg_one {v : HeightOneSpectrum (𝓞 k)} {x : 𝓞 k}
    (h1 : x ∈ v.asIdeal)
    (h2 : x ∉ v.asIdeal ^ 2) : v.valuation k (x : k) = exp (-1 : ℤ) := by
  have h0 : v.intValuation x ≠ 0 := v.intValuation_ne_zero x (by rintro rfl; simp at h2)
  rw [← pow_one v.asIdeal, ← v.intValuation_le_pow_iff_mem] at h1
  rw [← v.intValuation_le_pow_iff_mem] at h2
  rw [show v.valuation k (x : k) = v.intValuation x from v.valuation_of_algebraMap x]
  rw [← exp_log h0, exp_le_exp] at h1 h2
  rw [← exp_log h0]
  congr 1
  omega

theorem unramified_case_padic_norm_valuation_ideals (h : ¬ (p : ℤ) ∣ discr k) : value_group_discrete k p := by
  intro ι z hz
  have h1 : (p : 𝓞 k) ∉ (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).asIdeal ^ 2 := by
    intro h2
    have : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp.out).irreducible
    have h3 := pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(p : ℤ)})
      (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).asIdeal 2
      (by simpa using hp.out.ne_zero) (by
        rw [Ideal.map_span, Set.image_singleton, Ideal.dvd_span_singleton, map_natCast]; exact h2)
    have h4 : (discr k : 𝓞 k) ∈ (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).asIdeal := by
      simpa using Ideal.le_of_dvd h3 (discr_mem_differentIdeal k (𝓞 k))
    rw [mem_height_one_ideal_iff_norm_lt_one, show ((discr k : 𝓞 k) : k) = discr k from map_intCast
      (algebraMap (𝓞 k) k) _,
      map_intCast, padic_algcl_norm_eq_rat, Padic.norm_intCast_lt_one_iff] at h4
    exact h h4
  have h2 := norm_formula_from_valuation ι (height_one_element_valuation_is_exp_neg_one
    ((natCast_mem_height_one_ideal_iff_dvd ι).2 dvd_rfl) h1) hz
  rw [show ((p : 𝓞 k) : k) = p from map_natCast (algebraMap (𝓞 k) k) p, map_natCast,
    padic_norm_bounds.padic_algcl_prime_norm_padic_norm_bounds,
    inv_zpow'] at h2
  exact ⟨_, h2⟩

theorem exists_N_with_frobenius_condition : ∃ N : ℕ, N ≠ 0 ∧ ¬ p ∣ N ∧ p ∣ N + 1 ∧
    ∀ z : k, ‖ι z‖ = 1 → ‖ι z ^ N - 1‖ < 1 := by
  have := (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).isMaximal
  let _ := Ideal.Quotient.field (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).asIdeal
  have : Finite (𝓞 k ⧸ (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).asIdeal) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).ne_bot
  let _ := Fintype.ofFinite (𝓞 k ⧸ (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).asIdeal)
  have h1 : 1 < Fintype.card (𝓞 k ⧸ (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).asIdeal) := Fintype.one_lt_card
  have h2 : p ∣ Fintype.card (𝓞 k ⧸ (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).asIdeal) := by
    rw [← natCast_mem_height_one_ideal_iff_dvd ι, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact FiniteField.cast_card_eq_zero _
  set q := Fintype.card (𝓞 k ⧸ (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).asIdeal) with hq
  have h3 : ∀ x : 𝓞 k, ‖ι x‖ = 1 → ‖ι x ^ (q - 1) - 1‖ < 1 := by
    intro x hx
    have h4 := FiniteField.pow_card_sub_one_eq_one
      (Ideal.Quotient.mk (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).asIdeal x)
      fun h => (not_mem_height_one_ideal_iff_norm_eq_one ι).2 hx (Ideal.Quotient.eq_zero_iff_mem.1 h)
    rw [← map_pow, ← map_one (Ideal.Quotient.mk (height_one_spectrum_ideal_padic_norm_valuation_ideals ι).asIdeal), Ideal.Quotient.eq,
      mem_height_one_ideal_iff_norm_lt_one] at h4
    simpa using h4
  refine ⟨q - 1, by omega, fun h => ?_, by rwa [Nat.sub_add_cancel h1.le], fun z hz => ?_⟩
  · have := Nat.dvd_sub h2 h
    rw [show q - (q - 1) = 1 by omega, Nat.dvd_one] at this
    exact hp.out.ne_one this
  · obtain ⟨n, d, hd, e⟩ := norm_le_one_implies_integral_fraction ι hz.le
    have hn : ‖ι n‖ = 1 := by rw [← e, map_mul, norm_mul, hz, hd, mul_one]
    have h4 := norm_sub_strict_triangle (h3 n hn) (h3 d hd)
    rw [← e, map_mul, show (ι z * ι d) ^ (q - 1) - 1 - (ι d ^ (q - 1) - 1) =
      (ι z ^ (q - 1) - 1) * ι d ^ (q - 1) by ring, norm_mul, norm_pow, hd, one_pow, mul_one] at h4
    exact h4

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure.valuation_subring_data_reduced_basis_valuation

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure.valuation_subring_data_reduced_basis_valuation

open NumberField Module
section Indep
variable {M Ω ι : Type*} [Monoid M] [NormedField Ω] [IsUltrametricDist Ω]

theorem character_sum_coefficient_bound_padic_norm_valuation_ideals (χ : ι → M →* Ω) {R : ℝ} (hR : 1 ≤ R) (hχ : ∀ i y, ‖χ i y‖ ≤ 1)
    (hs : ∀ i j, i ≠ j → ∃ y, 1 ≤ R * ‖χ i y - χ j y‖) (n : ℕ) :
    ∀ (s : Finset ι) (a : ι → Ω) (c : ℝ), s.card = n → (∀ y, ‖∑ i ∈ s, a i * χ i y‖ < c) →
      ∀ i ∈ s, ‖a i‖ < R ^ n * c := by
  classical
  induction n with
  | zero => intro s a c h _ i hi; simp [Finset.card_eq_zero.1 h] at hi
  | succ n ih =>
    intro s a c h ha i hi
    have hc : 0 < c := (norm_nonneg _).trans_lt (ha 1)
    by_cases hj : ∃ j ∈ s, j ≠ i
    · obtain ⟨j, hj, hji⟩ := hj
      obtain ⟨y₀, hy⟩ := hs i j hji.symm
      have h1 := ih (s.erase j) (fun l => a l * (χ l y₀ - χ j y₀)) c
        (by rw [Finset.card_erase_of_mem hj, h]; rfl) (fun y => by
          rw [Finset.sum_erase _ (by simp)]
          have e : ∑ l ∈ s, a l * (χ l y₀ - χ j y₀) * χ l y =
              ∑ l ∈ s, a l * χ l (y₀ * y) - χ j y₀ * ∑ l ∈ s, a l * χ l y := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
          rw [e]
          refine norm_sub_strict_triangle (ha _) ?_
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hχ j y₀)).trans_lt (ha y))
        i (Finset.mem_erase.2 ⟨hji.symm, hi⟩)
      rw [norm_mul] at h1
      calc ‖a i‖ ≤ ‖a i‖ * (R * ‖χ i y₀ - χ j y₀‖) := le_mul_of_one_le_right (norm_nonneg _) hy
        _ = R * (‖a i‖ * ‖χ i y₀ - χ j y₀‖) := by ring
        _ < R * (R ^ n * c) := by gcongr
        _ = _ := by ring
    · have e : s = {i} := Finset.eq_singleton_iff_unique_mem.2
        ⟨hi, fun j h => by_contra fun h' => hj ⟨j, h, h'⟩⟩
      have := ha 1
      simp only [e, Finset.sum_singleton, map_one, mul_one] at this
      exact this.trans_le (le_mul_of_one_le_left hc.le (one_le_pow₀ hR))

theorem character_sum_coefficient_bound_fintype_padic_norm_valuation_ideals [Fintype ι] (χ : ι → M →* Ω) {R : ℝ} (hR : 1 ≤ R) (hχ : ∀ i y,
    ‖χ i y‖ ≤ 1)
    (hs : ∀ i j, i ≠ j → ∃ y, 1 ≤ R * ‖χ i y - χ j y‖) (a : ι → Ω)
    (ha : ∀ y, ‖∑ i, a i * χ i y‖ ≤ 1) (i : ι) : ‖a i‖ ≤ R ^ Fintype.card ι := by
  by_contra h
  have h0 : 0 < R ^ Fintype.card ι := by positivity
  have := character_sum_coefficient_bound_padic_norm_valuation_ideals χ hR hχ hs _ Finset.univ a (‖a i‖ / R ^ Fintype.card ι) rfl
    (fun y => (ha y).trans_lt ((one_lt_div h0).2 (not_le.1 h))) i (Finset.mem_univ i)
  rw [Finset.card_univ, mul_div_cancel₀ _ h0.ne'] at this
  exact lt_irrefl _ this

theorem determinant_norm_bound_padic_norm_valuation_ideals [Fintype ι] [DecidableEq ι] (B : Matrix ι ι Ω) {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ i j, ‖B i j‖ ≤ c) : ‖B.det‖ ≤ c ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  refine norm_finset_sum_le_padic_norm_valuation_ideals _ (by positivity) fun σ _ => ?_
  have : ‖Equiv.Perm.sign σ • ∏ i, B (σ i) i‖ = ‖∏ i, B (σ i) i‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [this, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _

end Indep

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem ring_homomorphism_norm_bound_padic_norm_valuation_ideals (φ : 𝓞 K →+ PadicAlgCl p) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ‖φ (RingOfIntegers.basis K i)‖ ≤ c) (y : 𝓞 K) : ‖φ y‖ ≤ c := by
  rw [← (RingOfIntegers.basis K).sum_repr y, map_sum]
  refine norm_finset_sum_le_padic_norm_valuation_ideals _ hc fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_intCast_le_one _ _)).trans (h i)

theorem discriminant_bound_from_embedding_separation {R : ℝ} (hR : 1 ≤ R)
    (hs : ∀ ι τ : K →+* PadicAlgCl p, ι ≠ τ → ∃ y : 𝓞 K, 1 ≤ R * ‖ι y - τ y‖) :
    1 ≤ R ^ (2 * finrank ℚ K ^ 2) * ‖(discr K : PadicAlgCl p)‖ := by
  classical
  have hd : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) = finrank ℚ K :=
    (finrank_eq_card_basis (integralBasis K)).symm
  let e : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ (K →ₐ[ℚ] PadicAlgCl p) :=
    Fintype.equivOfCardEq (hd.trans (AlgHom.card ℚ K _).symm)
  have h1 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ (PadicAlgCl p)
    (integralBasis K) e
  rw [← coe_discr, map_intCast] at h1
  set A := Algebra.embeddingsMatrixReindex ℚ (PadicAlgCl p) (integralBasis K) e with hA
  have h0 : A.det ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero, Int.cast_eq_zero] at h1
    exact discr_ne_zero K h1
  have h2 := A.mul_nonsing_inv (Ne.isUnit h0)
  let χ : Free.ChooseBasisIndex ℤ (𝓞 K) → 𝓞 K →+* PadicAlgCl p := fun j =>
    (e j : K →+* PadicAlgCl p).comp (algebraMap (𝓞 K) K)
  have h3 : ∀ j l, ‖A⁻¹ j l‖ ≤ R ^ finrank ℚ K := by
    intro j l
    rw [← hd]
    refine character_sum_coefficient_bound_fintype_padic_norm_valuation_ideals (fun j => (χ j : 𝓞 K →* PadicAlgCl p)) hR (fun j y =>
      norm_integer_embedding_le_one _ y)
      (fun i j hij => hs _ _ fun h => hij (e.injective (AlgHom.coe_ringHom_injective h)))
      (fun j => A⁻¹ j l) (fun y => ?_) j
    have := ring_homomorphism_norm_bound_padic_norm_valuation_ideals
      (∑ j, (AddMonoidHom.mulLeft (A⁻¹ j l)).comp (χ j : 𝓞 K →+ PadicAlgCl p)) zero_le_one
      (fun i => ?_) y
    · simpa using this
    · have h4 : ∑ j, A⁻¹ j l * χ j (RingOfIntegers.basis K i) = (1 : Matrix _ _ _) i l := by
        rw [← h2, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm]
        congr 1
        simp [hA, χ, Algebra.embeddingsMatrixReindex]
      have h5 : ‖∑ j, A⁻¹ j l * χ j (RingOfIntegers.basis K i)‖ ≤ 1 := by
        rw [h4, Matrix.one_apply]
        split_ifs <;> simp
      simpa using h5
  have h4 := determinant_norm_bound_padic_norm_valuation_ideals A⁻¹ (by positivity) h3
  have h5 : ‖A.det‖ * ‖A⁻¹.det‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul, h2, Matrix.det_one, norm_one]
  rw [hd, ← pow_mul] at h4
  have reduction_coordinate_height_dichotomy : 1 ≤ R ^ (finrank ℚ K * finrank ℚ K) * ‖A.det‖ := by
    rw [← h5, mul_comm]; gcongr
  rw [h1, norm_pow, mul_comm 2, pow_mul, ← mul_pow, pow_two (finrank ℚ K)]
  exact one_le_pow₀ reduction_coordinate_height_dichotomy

theorem bounded_difference_on_unit_ball {ι τ : K →+* PadicAlgCl p} {δ : ℝ} (h1 : δ < 1)
    (h : ∀ x : 𝓞 K, ‖ι x - τ x‖ ≤ δ) {z : K} (hz : ‖ι z‖ ≤ 1) : ‖ι z - τ z‖ ≤ δ := by
  obtain ⟨n, d, hd, e⟩ := norm_le_one_implies_integral_fraction ι hz
  have h2 : ‖τ d‖ = 1 := (norm_eq_of_strict_sub_bound (hd ▸ (h d).trans_lt h1)).trans hd
  have h3 : ‖τ z‖ ≤ 1 := by
    have := norm_integer_embedding_le_one τ n
    rwa [← e, map_mul, norm_mul, h2, mul_one] at this
  have h4 : (ι z - τ z) * ι d = ι n - τ n - τ z * (ι d - τ d) := by
    rw [← e, map_mul, map_mul]; ring
  have h5 : ‖ι n - τ n - τ z * (ι d - τ d)‖ ≤ δ := norm_sub_nonstrict_triangle (h n) (by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h3).trans (h d))
  rwa [← h4, norm_mul, hd, mul_one] at h5

theorem embeddings_coincide_by_inductive_shrinking {ι τ : K →+* PadicAlgCl p} {c : ℝ} (hc : c ≤ 1)
    (h : ∀ x : 𝓞 K, ‖ι x - τ x‖ < c)
    (h' : ∀ δ, 0 ≤ δ → δ < c → (∀ z, ‖ι z‖ ≤ 1 → ‖ι z - τ z‖ ≤ δ) →
      ∀ z, ‖ι z‖ ≤ 1 → ‖ι z - τ z‖ ≤ (p : ℝ)⁻¹ * δ) : ι = τ := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i =>
    ‖ι (RingOfIntegers.basis K i) - τ (RingOfIntegers.basis K i)‖
  let φ : 𝓞 K →+ PadicAlgCl p :=
    { toFun := fun x => ι x - τ x
      map_zero' := by simp
      map_add' := fun x y => by push_cast; rw [map_add, map_add]; ring }
  have h1 : ∀ x : 𝓞 K, ‖ι x - τ x‖ ≤
      ‖ι (RingOfIntegers.basis K i) - τ (RingOfIntegers.basis K i)‖ :=
    fun x => ring_homomorphism_norm_bound_padic_norm_valuation_ideals φ (norm_nonneg _) hi x
  have h0 := h (RingOfIntegers.basis K i)
  have h3 := h' _ (norm_nonneg _) h0 (fun z hz => bounded_difference_on_unit_ball (h0.trans_le hc) h1 hz) _
    (norm_integer_embedding_le_one ι (RingOfIntegers.basis K i))
  have h4 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ padic_norm_bounds.padic_prime_gt_one
  have h5 : ∀ x : 𝓞 K, ι x = τ x := fun x => by
    refine sub_eq_zero.1 (norm_le_zero_iff.1 ((h1 x).trans ?_))
    nlinarith [norm_nonneg (ι (RingOfIntegers.basis K i) - τ (RingOfIntegers.basis K i))]
  exact IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 K)) (RingHom.ext h5)

theorem embedding_separation_under_hypothesis (hu : value_group_discrete K p)
    (ι τ : K →+* PadicAlgCl p) (kernel_nonzero : ι ≠ τ) :
    ∃ y : 𝓞 K, 1 ≤ 1 * ‖ι y - τ y‖ := by
  by_contra h
  simp only [one_mul, not_exists, not_le] at h
  refine kernel_nonzero (embeddings_coincide_by_inductive_shrinking le_rfl h fun δ h0 h1 h2 x hx => ?_)
  obtain ⟨N, -, -, hN, h3⟩ := exists_N_with_frobenius_condition ι
  have house_pow_le_pow_house : ∀ i : ℕ, ‖ι x ^ i‖ ≤ 1 :=
    fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  have h4 : ‖ι (x ^ (N + 1) - x)‖ < 1 := by
    rw [map_sub, map_pow, show ι x ^ (N + 1) - ι x = ι x * (ι x ^ N - 1) by ring, norm_mul]
    rcases hx.eq_or_lt with h5 | h5
    · rw [h5, one_mul]; exact h3 x h5
    · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h5
        (norm_sub_nonstrict_triangle (house_pow_le_pow_house N) norm_one.le)
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans padic_norm_bounds.padic_prime_gt_one
  have h5 : ‖ι ((x ^ (N + 1) - x) / p)‖ ≤ 1 := by
    rw [map_div₀, norm_div, map_natCast, padic_norm_bounds.padic_algcl_prime_norm_padic_norm_bounds, div_le_one (by
      positivity)]
    rcases eq_or_ne (x ^ (N + 1) - x) 0 with h5 | h5
    · simp [h5]
    obtain ⟨m, hm⟩ := hu ι _ h5
    rw [hm, zpow_lt_one_iff_right₀ padic_norm_bounds.padic_prime_gt_one] at h4
    rw [hm, ← zpow_neg_one, zpow_le_zpow_iff_right₀ padic_norm_bounds.padic_prime_gt_one]
    omega
  have reduction_coordinate_height_dichotomy := h2 _ h5
  rw [map_div₀, map_div₀, map_natCast, map_natCast, ← sub_div, norm_div,
    padic_norm_bounds.padic_algcl_prime_norm_padic_norm_bounds,
    div_le_iff₀ (by positivity), mul_comm] at reduction_coordinate_height_dichotomy
  set S := ∑ i ∈ Finset.range (N + 1), ι x ^ i * τ x ^ (N + 1 - 1 - i) with hS
  have h7 : ‖S‖ < 1 := by
    have e : S = ((N + 1 : ℕ) : PadicAlgCl p) * ι x ^ N - ∑ i ∈ Finset.range (N + 1),
        ι x ^ i * (ι (x ^ (N + 1 - 1 - i)) - τ (x ^ (N + 1 - 1 - i))) := by
      have := geom_sum₂_self (ι x) (N + 1)
      rw [Nat.add_sub_cancel] at this
      rw [← this, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [map_pow, Nat.add_sub_cancel]; ring
    rw [e]
    refine norm_sub_strict_triangle ?_ (norm_finset_sum_lt_padic_norm_valuation_ideals _ one_pos fun i _ => ?_)
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _)
        (padic_norm_bounds.padic_algcl_nat_norm_lt_one_iff_dvd.2 hN) (house_pow_le_pow_house N)
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (house_pow_le_pow_house i) (norm_nonneg _)
        ((h2 _ (by rw [map_pow]; exact house_pow_le_pow_house _)).trans_lt h1)
  have z_sub_x_ne_zero : ‖1 - S‖ = 1 := by simpa using norm_eq_of_strict_sub_bound (a := 1) (b := 1 - S) (by
    simpa using h7)
  have h_sub_ne_zero : ι (x ^ (N + 1) - x) - τ (x ^ (N + 1) - x) = -((1 - S) * (ι x - τ x)) := by
    rw [sub_mul, hS, geom_sum₂_mul, map_sub, map_sub, map_pow, map_pow]; ring
  rwa [h_sub_ne_zero, norm_neg, norm_mul, z_sub_x_ne_zero, one_mul] at reduction_coordinate_height_dichotomy

theorem galois_embedding_separation_bound [IsGalois ℚ K] (ι τ : K →+* PadicAlgCl p)
    (kernel_nonzero : ι ≠ τ) :
    ∃ y : 𝓞 K, 1 ≤ ((finrank ℚ K * p : ℕ) : ℝ) * ‖ι y - τ y‖ := by
  by_contra h
  set m := finrank ℚ K with hm
  have hm0 : m ≠ 0 := finrank_pos.ne'
  have hmp : m * p ≠ 0 := mul_ne_zero hm0 hp.out.ne_zero
  have h_prod_pos_3 : (1 : ℝ) ≤ (m * p : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hmp
  let _ : Algebra K (PadicAlgCl p) := ι.toAlgebra
  have : IsScalarTower ℚ K (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let σ : K ≃ₐ[ℚ] K := τ.toRatAlgHom.restrictNormal' K
  have hσ : ∀ z, ι (σ z) = τ z := fun z => τ.toRatAlgHom.restrictNormal_commutes K z
  have h_sigma_pow : σ ^ m = 1 := by rw [hm, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']
  refine kernel_nonzero (embeddings_coincide_by_inductive_shrinking (c := ((m * p : ℕ) : ℝ)⁻¹)
    (inv_le_one_of_one_le₀ h_prod_pos_3)
    (fun x => ?_) fun δ h0 h1 h2 x hx => ?_)
  · rw [← one_div, lt_div_iff₀' (by positivity)]
    exact not_le.1 fun h' => h ⟨x, h'⟩
  have hδ : δ ≤ 1 := h1.le.trans (inv_le_one_of_one_le₀ h_prod_pos_3)
  have h3 : ∀ i : ℕ, ‖ι ((σ ^ i) x) - ι x‖ ≤ δ := by
    intro i
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      have h4 : ‖ι ((σ ^ i) x)‖ ≤ 1 := by simpa using norm_add_nonstrict_triangle (ih.trans hδ) hx
      have h5 := norm_sub_nonstrict_triangle ih (h2 _ h4)
      rwa [sub_sub_sub_cancel_left, ← hσ, ← AlgEquiv.mul_apply, ← pow_succ'] at h5
  set T := ∑ i ∈ Finset.range m, (σ ^ i) x with hT
  have h4 : ι T - τ T = 0 := by
    rw [hT, map_sum, map_sum, ← Finset.sum_sub_distrib]
    have := Finset.sum_range_sub' (fun i => ι ((σ ^ i) x)) m
    simp only [h_sigma_pow, pow_zero, sub_self] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [← hσ, ← AlgEquiv.mul_apply, ← pow_succ']
  have h5 : ‖ι T - m * ι x‖ ≤ δ := by
    rw [hT, map_sum, ← nsmul_eq_mul, ← Finset.card_range m, ← Finset.sum_const,
      Finset.card_range, ← Finset.sum_sub_distrib]
    exact norm_finset_sum_le_padic_norm_valuation_ideals _ h0 fun i _ => h3 i
  have hn : 0 < ‖((m * p : ℕ) : PadicAlgCl p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hmp)
  have reduction_coordinate_height_dichotomy : ‖ι ((T - m * x) / (m * p : ℕ))‖ ≤ 1 := by
    rw [map_div₀, norm_div, map_natCast, div_le_one hn, map_sub, map_mul, map_natCast]
    refine h5.trans (h1.le.trans ?_)
    rw [← one_div, div_le_iff₀ (by positivity)]
    exact padic_norm_bounds.padic_norm_times_n_ge_one hmp
  have h7 := h2 _ reduction_coordinate_height_dichotomy
  have z_sub_x_ne_zero : ι x - τ x = -(p * (ι ((T - m * x) / (m * p : ℕ)) - τ ((T - m * x) / (m * p : ℕ)))) := by
    have : (m : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 hm0
    have : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    simp only [map_div₀, map_sub, map_mul, map_natCast, Nat.cast_mul]
    rw [sub_eq_zero.1 h4]
    field_simp
    ring
  rw [z_sub_x_ne_zero, norm_neg, norm_mul, padic_norm_bounds.padic_algcl_prime_norm_padic_norm_bounds]
  gcongr

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure.valuation_subring_data_reduced_basis_valuation

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure.valuation_subring_data_reduced_basis_valuation

open NumberField IntermediateField
variable {p : ℕ} [hp : Fact p.Prime] {e : alg_closure_Q →+* PadicAlgCl p}

variable (e) in
def valuation_ideal_padic_norm_valuation_ideals : Ideal (𝓞 alg_closure_Q) where
  carrier := {x | ‖e x‖ < 1}
  add_mem' := fun {a b} ha hb => by
    change ‖e ((a + b : 𝓞 alg_closure_Q) : alg_closure_Q)‖ < 1
    push_cast
    rw [map_add]
    exact norm_add_strict_triangle ha hb
  zero_mem' := by simp
  smul_mem' := fun a b hb => by
    change ‖e ((a * b : 𝓞 alg_closure_Q) : alg_closure_Q)‖ < 1
    push_cast
    rw [map_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (norm_integer_embedding_le_one e a)
      (norm_nonneg _) hb

instance : (valuation_ideal_padic_norm_valuation_ideals e).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun h => ?_, fun {a b} h => ?_⟩
  · have : ‖e ((1 : 𝓞 alg_closure_Q) : alg_closure_Q)‖ < 1 := h
    simp at this
  · have h1 : ‖e ((a * b : 𝓞 alg_closure_Q) : alg_closure_Q)‖ < 1 := h
    push_cast at h1
    rw [map_mul, norm_mul] at h1
    by_contra h2
    have ⟨h3, h4⟩ := not_or.1 h2
    exact absurd h1 (not_lt.2 (one_le_mul_of_one_le_of_one_le (not_lt.1 h3) (not_lt.1 h4)))

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure.valuation_subring_data_reduced_basis_valuation
