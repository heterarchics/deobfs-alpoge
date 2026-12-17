module
public import Proofs.squarefree_sieve_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

namespace primorial_totient_bound

def coprime_nonvanishing_set (f : ℤ[X]) (l : ℕ) : Finset ℕ :=
  {c ∈ Finset.range (l ^ 2) | c.Coprime (l ^ 2) ∧ ¬ (l : ℤ) ^ 2 ∣ f.eval ((c : ℕ) : ℤ)}

theorem primorial_succ_x (z : ℕ) :
    primorial (z + 1) = primorial z * if (z + 1).Prime then z + 1 else 1 := by
  show ∏ p ∈ Finset.range (z + 1 + 1) with p.Prime, p = (∏ p ∈ Finset.range (z + 1) with p.Prime, p) * _
  rw [Finset.prod_filter, Finset.prod_range_succ, ← Finset.prod_filter]

theorem poly_eval_mod_congruence (f : ℤ[X]) {n k a : ℕ} (h : k ≡ a [MOD n]) {d : ℤ} (hd : d ∣ (n : ℤ)) :
    d ∣ f.eval (k : ℤ) ↔ d ∣ f.eval (a : ℤ) := by
  have h1 : d ∣ (a : ℤ) - k := hd.trans (Nat.modEq_iff_dvd.1 h)
  have h2 : d ∣ f.eval (a : ℤ) - f.eval (k : ℤ) := h1.trans (sub_dvd_eval_sub _ _ f)
  constructor
  · intro hk
    simpa using dvd_add hk h2
  · intro ha
    simpa using dvd_sub ha h2

theorem primorial_coprime_to_large_prime {z l : ℕ} (hl : l.Prime) (hz : z < l) : (primorial z).Coprime l := by
  refine ((Nat.Prime.coprime_iff_not_dvd hl).2 ?_).symm
  intro h
  change l ∣ ∏ p ∈ Finset.range (z + 1) with p.Prime, p at h
  obtain ⟨p, hp, ring_equiv_mul_div_identity⟩ := (Prime.dvd_finsetProd_iff hl.prime (fun p => p)).1 h
  rw [Finset.mem_filter, Finset.mem_range] at hp
  have := Nat.le_of_dvd hp.2.pos ring_equiv_mul_div_identity
  omega

theorem nonprime_step_primorial_totient_bound_2 {z : ℕ} (hz : ¬ (z + 1).Prime) : primorial_squared (z + 1) = primorial_squared z := by
  simp [primorial_squared, primorial_succ_x, hz]

theorem prime_step {z : ℕ} (hz : (z + 1).Prime) :
    primorial_squared (z + 1) = primorial_squared z * (z + 1) ^ 2 := by
  simp [primorial_squared, primorial_succ_x, hz, mul_pow]

theorem succ_nonprime_eq (f : ℤ[X]) {z : ℕ} (hz : ¬ (z + 1).Prime) :
    good_residue_set f (z + 1) = good_residue_set f z := by
  ext a
  simp only [good_residue_set, nonprime_step_primorial_totient_bound_2 hz, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨ha, hc, hl⟩
    exact ⟨ha, hc, fun l hl' hp => hl l (by omega) hp⟩
  · rintro ⟨ha, hc, hl⟩
    refine ⟨ha, hc, fun l hl' hp => hl l ?_ hp⟩
    by_contra hlt
    have h_l_zero : l = z + 1 := by omega
    exact hz (h_l_zero ▸ hp)

theorem prime_step_bound (f : ℤ[X]) {z : ℕ} (hz : (z + 1).Prime) :
    (good_residue_set f z).card * (coprime_nonvanishing_set f (z + 1)).card ≤ (good_residue_set f (z + 1)).card := by
  have co : (primorial_squared z).Coprime ((z + 1) ^ 2) :=
    Nat.Coprime.pow 2 2 (primorial_coprime_to_large_prime hz (Nat.lt_succ_self z))
  have hQ : primorial_squared z ≠ 0 := pow_ne_zero _ (primorial_pos z).ne'
  have hm : (z + 1) ^ 2 ≠ 0 := by positivity
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => (Nat.chineseRemainder co p.1 p.2 : ℕ)) ?_ ?_
  · rintro ⟨a, b⟩ hab
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hab
    obtain ⟨ha, hb⟩ := hab
    simp only [good_residue_set, coprime_nonvanishing_set, Finset.mem_filter, Finset.mem_range] at ha hb
    have hka := (Nat.chineseRemainder co a b).2.1
    have diophantine_approximation_property_holds_integral_extension_auto := (Nat.chineseRemainder co a b).2.2
    simp only [Finset.mem_coe, good_residue_set, Finset.mem_filter, Finset.mem_range, prime_step hz]
    refine ⟨Nat.chineseRemainder_lt_mul co a b hQ hm, ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · exact (Nat.ModEq.gcd_eq hka).trans ha.2.1
      · exact (Nat.ModEq.gcd_eq diophantine_approximation_property_holds_integral_extension_auto).trans hb.2.1
    · intro l hl hp
      rcases (show l < z + 1 ∨ l = z + 1 by omega) with hlt | rfl
      · have hdvd : (l : ℤ) ^ 2 ∣ ((primorial_squared z : ℕ) : ℤ) := by
          have hl' : l ∣ primorial z :=
            Finset.dvd_prod_of_mem (fun p => p) (Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hp⟩)
          exact_mod_cast pow_dvd_pow_of_dvd hl' 2
        rw [poly_eval_mod_congruence f hka hdvd]
        exact ha.2.2 l hlt hp
      · rw [poly_eval_mod_congruence f diophantine_approximation_property_holds_integral_extension_auto (by push_cast; rfl)]
        exact hb.2.2
  · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, good_residue_set, coprime_nonvanishing_set,
      Finset.mem_filter, Finset.mem_range] at hab hab' h
    have e1 : a ≡ a' [MOD primorial_squared z] :=
      (Nat.chineseRemainder co a b).2.1.symm.trans (by rw [h]; exact (Nat.chineseRemainder co a' b').2.1)
    have e2 : b ≡ b' [MOD (z + 1) ^ 2] :=
      (Nat.chineseRemainder co a b).2.2.symm.trans (by rw [h]; exact (Nat.chineseRemainder co a' b').2.2)
    rw [e1.eq_of_lt_of_lt hab.1.1 hab'.1.1, e2.eq_of_lt_of_lt hab.2.1 hab'.2.1]

theorem coprime_nonvanishing_set_nonempty {f : ℤ[X]} (hf : locally_squarefree_mod_primes f) {l : ℕ} (hl : l.Prime) :
    1 ≤ (coprime_nonvanishing_set f l).card := by
  obtain ⟨a, hla, bilinear_form_add_left_pointwise_product_bilinear_shift⟩ := hf l hl
  have hpos : (0 : ℤ) < (l : ℤ) ^ 2 := by have := hl.pos; positivity
  have hc : (((a % ((l : ℤ) ^ 2)).toNat : ℕ) : ℤ) = a % ((l : ℤ) ^ 2) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have infimum_related_value : (l : ℤ) ^ 2 ∣ a - (((a % ((l : ℤ) ^ 2)).toNat : ℕ) : ℤ) := by
    rw [hc]; exact (Int.mod_modEq a _).dvd
  refine Finset.card_pos.2 ⟨(a % ((l : ℤ) ^ 2)).toNat, ?_⟩
  simp only [coprime_nonvanishing_set, Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, ?_, ?_⟩
  · have : (((a % ((l : ℤ) ^ 2)).toNat : ℕ) : ℤ) < (l : ℤ) ^ 2 := by
      rw [hc]; exact Int.emod_lt_of_pos _ hpos
    exact_mod_cast this
  · refine Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd hl).2 ?_).symm
    intro hdvd
    apply hla
    have h1 : (l : ℤ) ∣ (((a % ((l : ℤ) ^ 2)).toNat : ℕ) : ℤ) := by exact_mod_cast hdvd
    have h2 : (l : ℤ) ∣ a - (((a % ((l : ℤ) ^ 2)).toNat : ℕ) : ℤ) := (dvd_pow_self _ two_ne_zero).trans infimum_related_value
    simpa using dvd_add h1 h2
  · intro hdvd
    apply bilinear_form_add_left_pointwise_product_bilinear_shift
    have h2 := infimum_related_value.trans (sub_dvd_eval_sub a _ f)
    simpa using dvd_add hdvd h2

theorem totient_bound_by_nonvanishing (f : ℤ[X]) (l : ℕ) :
    (l ^ 2).totient ≤ (coprime_nonvanishing_set f l).card + count_roots_mod_n f (l ^ 2) := by
  rw [Nat.totient_eq_card_coprime,
    ← Finset.card_filter_add_card_filter_not (s := {a ∈ Finset.range (l ^ 2) | (l ^ 2).Coprime a})
      (fun c => ¬ (l : ℤ) ^ 2 ∣ f.eval ((c : ℕ) : ℤ))]
  refine Nat.add_le_add (Finset.card_le_card ?_) ?_
  · intro c
    simp only [coprime_nonvanishing_set, Finset.mem_filter]
    rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2.symm, h3⟩
  · unfold count_roots_mod_n
    refine Finset.card_le_card ?_
    intro c
    simp only [Finset.mem_filter, not_not]
    rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, by push_cast; exact h3⟩

theorem prime_square_count_bound {f : ℤ[X]} {C : ℕ}
    (hC : ∀ d : ℕ, Squarefree d → count_roots_mod_n f (d ^ 2) ≤ C * f.natDegree ^ d.primeFactors.card) {l : ℕ}
    (hl : l.Prime) : count_roots_mod_n f (l ^ 2) ≤ C * f.natDegree := by
  simpa [hl.primeFactors] using hC l hl.prime.squarefree

theorem chain_inequality_real_primorial_totient_bound {Φ φ g A A' K h h' : ℝ} (hΦ : 0 ≤ Φ) (hg : 0 ≤ g) (hK : 0 ≤ K) (ih : Φ * h ≤ K * A)
    (hcard : A * g ≤ A') (reduce_polynomial_identity_to_S : φ * h' ≤ h * g) : Φ * φ * h' ≤ K * A' :=
  calc Φ * φ * h' = Φ * (φ * h') := by ring
    _ ≤ Φ * (h * g) := mul_le_mul_of_nonneg_left reduce_polynomial_identity_to_S hΦ
    _ = (Φ * h) * g := by ring
    _ ≤ (K * A) * g := mul_le_mul_of_nonneg_right ih hg
    _ = K * (A * g) := by ring
    _ ≤ K * A' := mul_le_mul_of_nonneg_left hcard hK

theorem totient_card_bound (f : ℤ[X]) (hf : locally_squarefree_mod_primes f) (L : ℕ) :
    ∀ z, z ≤ L → (primorial_squared z).totient ≤ L ^ (2 * z) * (good_residue_set f z).card := by
  intro z
  induction z with
  | zero =>
    intro _
    have h0 : primorial_squared 0 = 1 := rfl
    have : 1 ≤ (good_residue_set f 0).card := Finset.card_pos.2 ⟨0, by simp [good_residue_set, h0, Nat.not_prime_zero]⟩
    simpa [h0] using this
  | succ z ih =>
    intro hz
    have ih := ih (by omega)
    by_cases hp : (z + 1).Prime
    · have co : (primorial_squared z).Coprime ((z + 1) ^ 2) :=
        Nat.Coprime.pow 2 2 (primorial_coprime_to_large_prime hp (Nat.lt_succ_self z))
      have hcard := prime_step_bound f hp
      have hg := coprime_nonvanishing_set_nonempty hf hp
      have h_sum_bound_8 : ((z + 1) ^ 2).totient ≤ L ^ 2 := (Nat.totient_le _).trans (Nat.pow_le_pow_left hz 2)
      rw [prime_step hp, Nat.totient_mul co]
      calc (primorial_squared z).totient * ((z + 1) ^ 2).totient
          ≤ (L ^ (2 * z) * (good_residue_set f z).card) * L ^ 2 := Nat.mul_le_mul ih h_sum_bound_8
        _ = L ^ (2 * (z + 1)) * ((good_residue_set f z).card * 1) := by ring
        _ ≤ L ^ (2 * (z + 1)) * ((good_residue_set f z).card * (coprime_nonvanishing_set f (z + 1)).card) := by gcongr
        _ ≤ L ^ (2 * (z + 1)) * (good_residue_set f (z + 1)).card := by gcongr
    · rw [nonprime_step_primorial_totient_bound_2 hp, succ_nonprime_eq f hp]
      exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem totient_inductive_bound (f : ℤ[X]) (B L : ℕ) (h_alg_indep_basis : B ≤ L) (hL : 1 ≤ L)
    (hgB : ∀ l, l.Prime → (l ^ 2).totient ≤ (coprime_nonvanishing_set f l).card + B)
    (hbase : (primorial_squared L).totient ≤ L ^ (2 * L) * (good_residue_set f L).card) :
    ∀ z, L ≤ z → ((primorial_squared z).totient : ℝ) * (1 - B / L + B / z) ≤
      (L : ℝ) ^ (2 * L) * (good_residue_set f z).card := by
  intro z hz
  induction z, hz using Nat.le_induction with
  | base =>
    have : (1 - (B : ℝ) / L + B / L) = 1 := by ring
    rw [this, mul_one]
    exact_mod_cast hbase
  | succ z hz ih =>
    have h_pow_pos_5 : (0 : ℝ) < L := by exact_mod_cast hL
    have hzpos : (0 : ℝ) < z := by
      have : (1 : ℝ) ≤ z := by exact_mod_cast hL.trans hz
      linarith
    have hB0 : (0 : ℝ) ≤ B := B.cast_nonneg
    have h_fiber_eq : (B : ℝ) / z ≤ B / L := div_le_div_of_nonneg_left hB0 h_pow_pos_5 (by exact_mod_cast hz)
    have h_mul_eq_one : (B : ℝ) / L ≤ 1 := (div_le_one h_pow_pos_5).2 (by exact_mod_cast h_alg_indep_basis)
    have b_div_z_nonneg : 0 ≤ (B : ℝ) / z := div_nonneg hB0 hzpos.le
    have hK : (0 : ℝ) ≤ (L : ℝ) ^ (2 * L) := by positivity
    by_cases hp : (z + 1).Prime
    · have co : (primorial_squared z).Coprime ((z + 1) ^ 2) :=
        Nat.Coprime.pow 2 2 (primorial_coprime_to_large_prime hp (Nat.lt_succ_self z))
      have hcard : ((good_residue_set f z).card : ℝ) * (coprime_nonvanishing_set f (z + 1)).card ≤ (good_residue_set f (z + 1)).card := by
        exact_mod_cast prime_step_bound f hp
      have h_sum_bound_8 : ((((z + 1) ^ 2).totient : ℕ) : ℝ) = ((z : ℝ) + 1) * z := by
        rw [Nat.totient_prime_pow_succ hp 1]
        simp
      have hg : ((z : ℝ) + 1) * z ≤ (coprime_nonvanishing_set f (z + 1)).card + B := by
        rw [← h_sum_bound_8]; exact_mod_cast hgB _ hp
      have key : ((z : ℝ) + 1) * z * (1 - B / L + B / ((z + 1 : ℕ) : ℝ)) =
          ((z : ℝ) + 1) * z * (1 - B / L + B / z) - B := by
        push_cast
        field_simp
        ring
      have hΦ : (0 : ℝ) ≤ (primorial_squared z).totient := Nat.cast_nonneg _
      have alg_elem_in_bot_over_alg_closed : (0 : ℝ) ≤ (coprime_nonvanishing_set f (z + 1)).card := Nat.cast_nonneg _
      have reduce_polynomial_identity_to_S : ((z : ℝ) + 1) * z * (1 - B / L + B / z) - B ≤
          (1 - B / L + B / z) * (coprime_nonvanishing_set f (z + 1)).card := by
        nlinarith [mul_le_mul_of_nonneg_left hg (show (0 : ℝ) ≤ 1 - B / L + B / z by linarith)]
      have h_phi_eq_4 : ((((z + 1) ^ 2).totient : ℕ) : ℝ) * (1 - B / L + B / ((z + 1 : ℕ) : ℝ)) ≤
          (1 - B / L + B / z) * (coprime_nonvanishing_set f (z + 1)).card := by
        rw [h_sum_bound_8, key]; exact reduce_polynomial_identity_to_S
      rw [prime_step hp, Nat.totient_mul co, Nat.cast_mul]
      exact chain_inequality_real_primorial_totient_bound hΦ alg_elem_in_bot_over_alg_closed hK ih hcard h_phi_eq_4
    · rw [nonprime_step_primorial_totient_bound_2 hp, succ_nonprime_eq f hp]
      refine le_trans ?_ ih
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have : (B : ℝ) / ((z + 1 : ℕ) : ℝ) ≤ B / z :=
        div_le_div_of_nonneg_left hB0 hzpos (by push_cast; linarith)
      linarith

end primorial_totient_bound

open primorial_totient_bound in
theorem main_result_107 (hR : squarefree_power_growth_bound) : primorial_totient_bound := by
  intro f hsep total_coeff_degree hf
  obtain ⟨C, hC⟩ := hR f 2 hsep total_coeff_degree (by norm_num)
  have hgB : ∀ l, l.Prime → (l ^ 2).totient ≤ (coprime_nonvanishing_set f l).card + C * f.natDegree := fun l hl =>
    (totient_bound_by_nonvanishing f l).trans (Nat.add_le_add_left (prime_square_count_bound hC hl) _)
  have hL : 1 ≤ 2 * (C * f.natDegree) + 1 := by omega
  have h1 := totient_card_bound f hf (2 * (C * f.natDegree) + 1)
  have h2 := totient_inductive_bound f (C * f.natDegree) (2 * (C * f.natDegree) + 1) (by omega) hL hgB
    (h1 _ le_rfl)
  set B := C * f.natDegree with hB
  set L := 2 * B + 1 with hessian_def
  have hK : (0 : ℝ) < (L : ℝ) ^ (2 * L) := by positivity
  refine ⟨1 / (2 * (L : ℝ) ^ (2 * L)), by positivity, fun z => ?_⟩
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  have hA : (0 : ℝ) ≤ (good_residue_set f z).card := Nat.cast_nonneg _
  rcases le_total z L with hz | hz
  · have h4 : ((primorial_squared z).totient : ℝ) ≤ (L : ℝ) ^ (2 * z) * (good_residue_set f z).card := by
      exact_mod_cast h1 z hz
    have h3 : (L : ℝ) ^ (2 * z) ≤ (L : ℝ) ^ (2 * L) :=
      pow_le_pow_right₀ (by exact_mod_cast hL) (by omega)
    nlinarith [mul_le_mul_of_nonneg_right h3 hA]
  · have h5 := h2 z hz
    have h_pow_pos_5 : (0 : ℝ) < L := by exact_mod_cast hL
    have h_alg_indep_basis : (B : ℝ) / L ≤ 1 / 2 := by
      rw [div_le_iff₀ h_pow_pos_5]
      have : (L : ℝ) = 2 * B + 1 := by rw [hessian_def]; push_cast; ring
      linarith
    have h_fiber_eq : 0 ≤ (B : ℝ) / z := by positivity
    have hφ : (0 : ℝ) ≤ (primorial_squared z).totient := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - B / L + B / z by linarith) hφ]

end bounded_height_framework.squarefree_value_density_3
