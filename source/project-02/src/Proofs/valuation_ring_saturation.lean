import Proofs.homogenize_trivariate_poly
import Proofs.submodule_endomorphism
import Proofs.aeval_integrality
import Proofs.hahn_series_aeval
import Proofs.homogeneous_decomposition_split

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.saturation_subalgebra_valuation

open bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.homogenization_and_approximation

variable {K : Type} [Field K]

attribute [local instance 2000] Algebra.toModule

def saturation_subalgebra_homogeneous (X : Fin 3 → K⸨X⸩) : Subalgebra K K⸨X⸩ where
  carrier := {y | ∃ (n : ℕ) (H : quotient_etale_pderiv_vanishing K), H.IsHomogeneous n ∧ y * X 0 ^ n = aeval X H}
  mul_mem' := by
    rintro a b ⟨n, H, hH, ha⟩ ⟨m, H', h_apply_27, hb⟩
    refine ⟨n + m, H * H', hH.mul h_apply_27, ?_⟩
    rw [map_mul, ← ha, ← hb]; ring
  one_mem' := ⟨0, 1, isHomogeneous_one _ _, by simp⟩
  add_mem' := by
    rintro a b ⟨n, H, hH, ha⟩ ⟨m, H', h_apply_27, hb⟩
    refine ⟨n + m, H * MvPolynomial.X 0 ^ m + H' * MvPolynomial.X 0 ^ n, ?_, ?_⟩
    · exact (hH.mul (isHomogeneous_X_pow _ _)).add (by
        simpa [add_comm] using h_apply_27.mul (isHomogeneous_X_pow 0 n))
    · simp only [map_add, map_mul, map_pow, aeval_X, ← ha, ← hb]; ring
  zero_mem' := ⟨0, 0, isHomogeneous_zero _ _ _, by simp⟩
  algebraMap_mem' c := ⟨0, C c, isHomogeneous_C _ c, by simp⟩

def saturation_subalgebra_range (X : Fin 3 → K⸨X⸩) : Subalgebra K K⸨X⸩ where
  carrier := {q | ∃ N : ℕ, q * X 0 ^ N ∈ (aeval X : quotient_etale_pderiv_vanishing K →ₐ[K] K⸨X⸩).range}
  mul_mem' := by
    rintro a b ⟨n, ha⟩ ⟨m, hb⟩
    refine ⟨n + m, ?_⟩
    rw [pow_add, show a * b * (X 0 ^ n * X 0 ^ m) = (a * X 0 ^ n) * (b * X 0 ^ m) by ring]
    exact Subalgebra.mul_mem _ ha hb
  one_mem' := ⟨0, by simpa using Subalgebra.one_mem _⟩
  add_mem' := by
    rintro a b ⟨n, ha⟩ ⟨m, hb⟩
    have hX : X 0 ∈ (aeval X : quotient_etale_pderiv_vanishing K →ₐ[K] K⸨X⸩).range := ⟨MvPolynomial.X 0, aeval_X _ _⟩
    refine ⟨n + m, ?_⟩
    rw [show (a + b) * X 0 ^ (n + m) = (a * X 0 ^ n) * X 0 ^ m + (b * X 0 ^ m) * X 0 ^ n by ring]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha (Subalgebra.pow_mem _ hX _))
      (Subalgebra.mul_mem _ hb (Subalgebra.pow_mem _ hX _))
  zero_mem' := ⟨0, by simpa using Subalgebra.zero_mem _⟩
  algebraMap_mem' c := ⟨0, by simpa using Subalgebra.algebraMap_mem _ c⟩

def hahn_series_shifted_eval (X : Fin 3 → K⸨X⸩) (E : ℕ → quotient_etale_pderiv_vanishing K) (n : ℕ) : K⸨X⸩ :=
  HahnSeries.single (-(n + 1 : ℕ) : ℤ) 1 * aeval X (E n)

def hahn_series_power_term (δ : ℕ) (X : Fin 3 → K⸨X⸩) (ι : Fin (genus_2 δ)) : K⸨X⸩ :=
  HahnSeries.single (-((grid_pairs δ ι).1.2 : ℤ)) 1 * X 2 ^ (grid_pairs δ ι).1.1

def valuation_ring_submodule (X : Fin 3 → K⸨X⸩) (E : ℕ → quotient_etale_pderiv_vanishing K) : Submodule K K⸨X⸩ :=
  Subalgebra.toSubmodule (aeval X : quotient_etale_pderiv_vanishing K →ₐ[K] K⸨X⸩).range ⊔ Subalgebra.toSubmodule (saturation_subalgebra_homogeneous X) ⊔
    Submodule.span K (Set.range (hahn_series_shifted_eval X E))

variable {δ : ℕ} {G : quotient_etale_pderiv_vanishing K} {X : Fin 3 → K⸨X⸩} {E : ℕ → quotient_etale_pderiv_vanishing K}

lemma single_neg_j_mul_X0_pow_j_eq_one (hP : normalized_hensel_setup δ G X) (j : ℕ) :
    HahnSeries.single (-(j : ℤ)) (1 : K) * X 0 ^ j = 1 := by
  rw [hP.2.2.2.1, HahnSeries.single_pow, HahnSeries.single_mul_single]
  simp

lemma mul_by_X0_or_X2_gives_aeval (hB : hensel_laurent_derivatives) (hP : normalized_hensel_setup δ G X) {f : K⸨X⸩} (hf : f ∈ special_subalgebra X) :
    (∃ (n : ℕ) (H : quotient_etale_pderiv_vanishing K), H.IsHomogeneous n ∧ f * X 0 ^ n = aeval X H) ∧
      ∃ (n : ℕ) (H : quotient_etale_pderiv_vanishing K), H.IsHomogeneous n ∧ f * X 2 ^ n = aeval X H := by
  obtain ⟨hG, -, -, h_log_height_nonneg_4, hX1, ρ, hρ⟩ := hP
  rw [((hB δ K G hG).2 _ _ _ hρ).1 f] at hf
  refine (homogeneous_decomposition_membership.iff_two_sided (by simp [h_log_height_nonneg_4]) (by simp [hX1]) ?_ f).mp hf
  simpa using (hρ.2.1 2).1

lemma le_saturation_subalgebra_valuation_2 (hB : hensel_laurent_derivatives) (hP : normalized_hensel_setup δ G X) : special_subalgebra X ≤ saturation_subalgebra_homogeneous X :=
  fun _ hf => (mul_by_X0_or_X2_gives_aeval hB hP hf).1

lemma aeval_range_le : (aeval X : quotient_etale_pderiv_vanishing K →ₐ[K] K⸨X⸩).range ≤ saturation_subalgebra_range X :=
  fun q hq => ⟨0, by simpa using hq⟩

lemma le_saturation_subalgebra_valuation_3 : saturation_subalgebra_homogeneous X ≤ saturation_subalgebra_range X := by
  rintro q ⟨n, H, -, h⟩
  exact ⟨n, H, h.symm⟩

private lemma hahn_algebra_map_single_zero (c : K) : algebraMap K K⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma hahn_order_power_lower_bound {x : K⸨X⸩} {a : ℤ} (h : (a : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
    ((n * a : ℤ) : WithTop ℤ) ≤ (x ^ n).orderTop := by
  induction n with
  | zero =>
    rw [pow_zero, ← HahnSeries.single_zero_one]
    simpa using HahnSeries.orderTop_single_le (a := (0 : ℤ)) (r := (1 : K))
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have := add_le_add ih h
    rw [← WithTop.coe_add] at this
    simpa [add_mul] using this

private lemma coeff_vanish_implies_order_bound {x : K⸨X⸩} {a : ℤ} (h : ∀ i < a, x.coeff i = 0) :
    (a : WithTop ℤ) ≤ x.orderTop := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  exact HahnSeries.coeff_orderTop_ne hg.symm (h g (by rw [← hg] at hlt; exact_mod_cast hlt))

private lemma Xi_orderTop_nonneg (hP : normalized_hensel_setup δ G X) : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop := by
  obtain ⟨-, -, -, h_log_height_nonneg_4, hX1, ρ, hρ⟩ := hP
  intro i
  apply coeff_vanish_implies_order_bound
  intro m hm
  fin_cases i
  · simp [h_log_height_nonneg_4, HahnSeries.coeff_single, show m ≠ 1 by omega]
  · simp [hX1, HahnSeries.coeff_one, show m ≠ 0 by omega]
  · exact (hρ.2.1 2).2 m hm

private lemma hahn_aeval_nonneg_order (hP : normalized_hensel_setup δ G X) (F : quotient_etale_pderiv_vanishing K) :
    ((0 : ℤ) : WithTop ℤ) ≤ (aeval X F).orderTop := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, hahn_algebra_map_single_zero]
    exact HahnSeries.orderTop_single_le
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hp (Xi_orderTop_nonneg hP i)

lemma aeval_coeff_neg_zero (hP : normalized_hensel_setup δ G X) (F : quotient_etale_pderiv_vanishing K) {m : ℤ} (hm : m < 0) : (aeval X F).coeff m = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hm) (hahn_aeval_nonneg_order hP F))

lemma coeff_of_one_minus_e (hP : normalized_hensel_setup δ G X) (hE : good_sequence_def_homogenization_and_approximation δ X E) (n : ℕ) {i : ℤ} (hi : i ≤ n) :
    (aeval X (E n)).coeff i = if i = 0 then 1 else 0 := by
  obtain ⟨-, ⟨u, ⟨U, rfl⟩, hu⟩, -, -⟩ := hE n
  have h2 : (((n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (X 2 ^ (n + 1) * aeval X U).orderTop := by
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have h1 : ((1 : ℤ) : WithTop ℤ) ≤ (X 2).orderTop := by
      obtain ⟨-, -, -, -, -, ρ, hρ⟩ := hP
      apply coeff_vanish_implies_order_bound
      intro m hm
      rcases lt_or_eq_of_le (show m ≤ 0 by omega) with h | h
      · exact (hρ.2.1 2).2 m h
      · subst h; simpa using (hρ.2.1 2).1
    have := add_le_add (hahn_order_power_lower_bound h1 (n + 1)) (hahn_aeval_nonneg_order hP U)
    rw [← WithTop.coe_add] at this
    simpa using this
  have hz : (X 2 ^ (n + 1) * aeval X U).coeff i = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by push_cast; exact_mod_cast (by omega : i < n + 1)) h2)
  have := congrArg (fun x : K⸨X⸩ => x.coeff i) hu
  simp only [HahnSeries.coeff_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [hz, sub_eq_zero] at this
  rw [← this, HahnSeries.coeff_one]
  split_ifs <;> rfl

lemma mem_saturation_subalgebra_valuation (hP : normalized_hensel_setup δ G X) (ι : Fin (genus_2 δ)) : hahn_series_power_term δ X ι ∈ saturation_subalgebra_range X := by
  refine ⟨(grid_pairs δ ι).1.2, MvPolynomial.X 2 ^ (grid_pairs δ ι).1.1, ?_⟩
  rw [hahn_series_power_term, mul_comm (HahnSeries.single _ _), mul_assoc, single_neg_j_mul_X0_pow_j_eq_one hP, mul_one]
  simp

lemma mul_X0_pow_succ_eq_aeval (hP : normalized_hensel_setup δ G X) (n : ℕ) :
    hahn_series_shifted_eval X E n * X 0 ^ (n + 1) = aeval X (E n) := by
  rw [hahn_series_shifted_eval, mul_comm (HahnSeries.single _ _), mul_assoc, single_neg_j_mul_X0_pow_j_eq_one hP, mul_one]

lemma valuation_ring_submodule_le (hP : normalized_hensel_setup δ G X) : valuation_ring_submodule X E ≤ Subalgebra.toSubmodule (saturation_subalgebra_range X) := by
  refine sup_le (sup_le ?_ ?_) ?_
  · exact fun q hq => aeval_range_le hq
  · exact fun q hq => le_saturation_subalgebra_valuation_3 hq
  · rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, E n, (mul_X0_pow_succ_eq_aeval hP n).symm⟩

lemma q_in_range_or_span_of_power_multiple (hP : normalized_hensel_setup δ G X) (hE : good_sequence_def_homogenization_and_approximation δ X E) {q : K⸨X⸩} (hq : q ∈ saturation_subalgebra_range X)
    {N : ℕ} (hz : q * X 2 ^ N ∈ (aeval X : quotient_etale_pderiv_vanishing K →ₐ[K] K⸨X⸩).range) :
    q ∈ Subalgebra.toSubmodule (aeval X : quotient_etale_pderiv_vanishing K →ₐ[K] K⸨X⸩).range ⊔
      Submodule.span K (Set.range (hahn_series_shifted_eval X E)) := by
  obtain ⟨valuation_bound_submodule, zero_character_bounded_denominator⟩ := hq
  set S := (aeval X : quotient_etale_pderiv_vanishing K →ₐ[K] K⸨X⸩).range
  have hX : ∀ i, X i ∈ S := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have x_zero_pow : ∀ k : ℕ, X 0 ^ k = HahnSeries.single (k : ℤ) 1 := fun k => by
    rw [hP.2.2.2.1, HahnSeries.single_pow, one_pow]; simp
  set L := max valuation_bound_submodule N
  set v := q - ∑ n ∈ Finset.range valuation_bound_submodule, algebraMap K K⸨X⸩ (q.coeff (-(n + 1 : ℕ) : ℤ)) * hahn_series_shifted_eval X E n with v_def_3
  have hz2 : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    obtain ⟨-, -, -, -, -, ρ, hρ⟩ := hP
    intro n hn
    rcases lt_or_eq_of_le hn with h | h
    · exact (hρ.2.1 2).2 n h
    · subst h; simpa using (hρ.2.1 2).1
  have hqc : ∀ m : ℤ, m < -(valuation_bound_submodule : ℤ) → q.coeff m = 0 := by
    intro m hm
    obtain ⟨F, hF⟩ := zero_character_bounded_denominator
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hF
    have h := aeval_coeff_neg_zero hP F (m := m + valuation_bound_submodule) (by omega)
    rw [hF, x_zero_pow, HahnSeries.coeff_mul_single_add, mul_one] at h
    exact h
  have hpc : ∀ (n : ℕ) (m : ℤ), m < 0 → (hahn_series_shifted_eval X E n).coeff m = if m = -(n + 1 : ℕ) then 1 else 0 := by
    intro n m hm
    rw [hahn_series_shifted_eval, HahnSeries.coeff_single_mul, one_mul, coeff_of_one_minus_e hP hE n (by push_cast; omega)]
    push_cast
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  have frame_derivative_formula : v ∈ S := by
    obtain ⟨-, hu, hw, ht⟩ := hE L
    refine aeval_range_basic_properties.range_membership_criterion hP.2.2.2.1 hP.2.2.2.2.1 hz2 (N := valuation_bound_submodule) (M := L + 1)
      (by omega) (AlgHom.mem_range_self _ _) hu hw ht ?_ ?_ ?_
    · intro m hm
      rw [v_def_3, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
      simp only [hahn_algebra_map_single_zero, HahnSeries.coeff_single_mul, sub_zero, hpc _ m hm, mul_ite, mul_one,
        mul_zero]
      by_cases hmN : -(valuation_bound_submodule : ℤ) ≤ m
      · rw [Finset.sum_eq_single_of_mem (-m - 1).toNat (by simp; omega)]
        · rw [if_pos (by omega), show (-(((-m - 1).toNat + 1 : ℕ) : ℤ)) = m by omega, sub_self]
        · intro b _ hb
          rw [if_neg (by omega)]
      · rw [hqc m (by omega), Finset.sum_eq_zero (fun b hb => by
          rw [if_neg (by simp at hb; omega)]), sub_zero]
    · rw [v_def_3, sub_mul, Finset.sum_mul]
      refine Subalgebra.sub_mem _ zero_character_bounded_denominator (Subalgebra.sum_mem _ fun n hn => ?_)
      have hn' : n + 1 ≤ valuation_bound_submodule := by simp at hn; omega
      rw [mul_assoc, show X 0 ^ valuation_bound_submodule = X 0 ^ (n + 1) * X 0 ^ (valuation_bound_submodule - (n + 1)) by
        rw [← pow_add]; congr 1; omega, ← mul_assoc (hahn_series_shifted_eval X E n), mul_X0_pow_succ_eq_aeval hP]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.mul_mem _ (AlgHom.mem_range_self _ _) (Subalgebra.pow_mem _ (hX 0) _))
    · rw [v_def_3, sub_mul, Finset.sum_mul]
      refine Subalgebra.sub_mem _ ?_ (Subalgebra.sum_mem _ fun n hn => ?_)
      · rw [show X 2 ^ (L + 1) = X 2 ^ N * X 2 ^ (L + 1 - N) by
          rw [← pow_add]; congr 1; omega, ← mul_assoc]
        exact Subalgebra.mul_mem _ hz (Subalgebra.pow_mem _ (hX 2) _)
      · have scaled_bound_lower : n ≤ L := by simp at hn; omega
        obtain ⟨-, -, ⟨w, w_in_s, hw⟩, -⟩ := hE n
        have h_submodule_pow_le : hahn_series_shifted_eval X    E n * X 2 ^ (n + 1) = w := by
          rw [hahn_series_shifted_eval, mul_assoc,   mul_comm (aeval X (E n)), hw, ← mul_assoc,
            single_neg_j_mul_X0_pow_j_eq_one hP,             one_mul]
        rw [mul_assoc, show X 2     ^ (L + 1) = X 2 ^ (n + 1) * X 2 ^ (L - n) by
          rw [← pow_add]; congr     1; omega, ← mul_assoc (hahn_series_shifted_eval X E n), h_submodule_pow_le]
        exact Subalgebra.mul_mem    _ (Subalgebra.algebraMap_mem _ _)
          (Subalgebra.mul_mem _     w_in_s (Subalgebra.pow_mem _ (hX 2) _))
  have hqv : q = v + ∑ n ∈ Finset.range valuation_bound_submodule, algebraMap K K⸨X⸩ (q.coeff (-(n + 1 : ℕ) : ℤ)) * hahn_series_shifted_eval X E n := by
    rw [v_def_3]; ring
  rw [hqv]
  refine Submodule.add_mem _ (Submodule.mem_sup_left frame_derivative_formula) (Submodule.mem_sup_right ?_)
  exact Submodule.sum_mem _ fun n _ => by
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n))

lemma mul_mem_ideal_of_special_mul (hB : hensel_laurent_derivatives) (hP : normalized_hensel_setup δ G X) {f : K⸨X⸩} (hf : f ∈ special_subalgebra X)
    {q : K⸨X⸩} (hq : q ∈ saturation_subalgebra_range X) : f * q ∈ saturation_subalgebra_range X :=
  Subalgebra.mul_mem _ (le_saturation_subalgebra_valuation_3 (le_saturation_subalgebra_valuation_2 hB hP hf)) hq

lemma poly_times_power_in_aeval_range (hP : normalized_hensel_setup δ G X) (hE : good_sequence_def_homogenization_and_approximation δ X E) (n : ℕ) :
    hahn_series_shifted_eval X E n * X 2 ^ (n + 1) ∈ (aeval X : quotient_etale_pderiv_vanishing K →ₐ[K] K⸨X⸩).range := by
  obtain ⟨-, -, ⟨w, w_in_s, hw⟩, -⟩ := hE n
  rw [hahn_series_shifted_eval, mul_assoc, mul_comm (aeval X (E n)), hw, ← mul_assoc, single_neg_j_mul_X0_pow_j_eq_one hP, one_mul]
  exact w_in_s

lemma mul_mem_subideal_of_special_mul (hB : hensel_laurent_derivatives) (hP : normalized_hensel_setup δ G X) (hE : good_sequence_def_homogenization_and_approximation δ X E)
    {f : K⸨X⸩} (hf : f ∈ special_subalgebra X) {q : K⸨X⸩} (hq : q ∈ valuation_ring_submodule X E) : f * q ∈ valuation_ring_submodule X E := by
  obtain ⟨-, finset_nontrivial, bounded_integral_element_conjecture_hypothesis_coercions, -, hfz⟩ := mul_by_X0_or_X2_gives_aeval hB hP hf
  have key : ∀ x ∈ saturation_subalgebra_range X, ∀ M : ℕ, x * X 2 ^ M ∈ (aeval X : quotient_etale_pderiv_vanishing K →ₐ[K] K⸨X⸩).range →
      f * x ∈ valuation_ring_submodule X E := by
    intro x hx M h_extra_71
    have h := q_in_range_or_span_of_power_multiple hP hE (mul_mem_ideal_of_special_mul hB hP hf hx) (N := finset_nontrivial + M) (by
      rw [pow_add, show f * x * (X 2 ^ finset_nontrivial * X 2 ^ M) = (f * X 2 ^ finset_nontrivial) * (x * X 2 ^ M) by ring, hfz]
      exact Subalgebra.mul_mem _ (AlgHom.mem_range_self _ _) h_extra_71)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h
    rw [← hab]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left ha)) (Submodule.mem_sup_right hb)
  suffices h : valuation_ring_submodule X E ≤ (valuation_ring_submodule X E).comap (LinearMap.mulLeft K f) from h hq
  refine sup_le (sup_le ?_ ?_) ?_
  · intro a ha
    exact key a (aeval_range_le ha) 0 (by simpa using ha)
  · intro b hb
    exact Submodule.mem_sup_left (Submodule.mem_sup_right
      (Subalgebra.mul_mem _ (le_saturation_subalgebra_valuation_2 hB hP hf) hb))
  · rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact key _ (valuation_ring_submodule_le hP (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self n))))
      (n + 1)
      (poly_times_power_in_aeval_range hP hE n)

private lemma poly_factor_X_pow_const (N : Polynomial K) (hN : N ≠ 0) :
    ∃ (m : ℕ) (c : K) (h : Polynomial K), c ≠ 0 ∧ N = Polynomial.X ^ m * (Polynomial.C c + Polynomial.X * h) := by
  induction hd : N.natDegree using Nat.strong_induction_on generalizing N with
  | _ d ih =>
    by_cases h0 : N.coeff 0 = 0
    · have hN' : N = Polynomial.X * N.divX := by
        have := Polynomial.X_mul_divX_add N
        rw [h0, map_zero, add_zero] at this
        exact this.symm
      have gauss_valuation_on_polynomials : N.divX ≠ 0 := fun h => hN (by rw [hN', h, mul_zero])
      have hlt : N.divX.natDegree < d := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, ← hd]
        have : N.natDegree ≠ 0 := by
          intro hz
          rw [Polynomial.natDegree_eq_zero] at hz
          obtain ⟨a, ha⟩ := hz
          rw [← ha, Polynomial.coeff_C_zero] at h0
          exact hN (by rw [← ha, h0, map_zero])
        omega
      obtain ⟨m, c, h, hc, he⟩ := ih _ hlt N.divX gauss_valuation_on_polynomials rfl
      exact ⟨m + 1, c, h, hc, by rw [hN', he, pow_succ]; ring⟩
    · exact ⟨0, N.coeff 0, N.divX, h0, by rw [pow_zero, one_mul, add_comm, Polynomial.X_mul_divX_add]⟩

lemma exists_approx_modulo_subideal (hB : hensel_laurent_derivatives) (hP : normalized_hensel_setup δ G X) {f : K⸨X⸩} (hf : f ∈ special_subalgebra X)
    (rational_in_zmultiples_implies_zero : f ≠ 0) {q : K⸨X⸩} (hq : q ∈ saturation_subalgebra_range X) :
    ∃ q' ∈ saturation_subalgebra_range X, f * q' - q ∈ valuation_ring_submodule X E := by
  obtain ⟨⟨n, F, -, in_tsch_eval⟩, -⟩ := mul_by_X0_or_X2_gives_aeval hB hP hf
  obtain ⟨L, h_q_ne_zero⟩ := hq
  have h_log_height_nonneg_4 : X 0 ≠ 0 := by
    rw [hP.2.2.2.1]; exact HahnSeries.single_ne_zero one_ne_zero
  have hF0 : aeval X F ≠ 0 := by rw [← in_tsch_eval]; exact mul_ne_zero rational_in_zmultiples_implies_zero (pow_ne_zero _ h_log_height_nonneg_4)
  obtain ⟨f', h_denom_clearing_2, N, hN, h_rank_function⟩ := integrality_and_aeval_range.range_element_has_nonzero_product hP (AlgHom.mem_range_self _ F) hF0
  obtain ⟨m, c, h, hc, rfl⟩ := poly_factor_X_pow_const N hN
  set S := (aeval X : quotient_etale_pderiv_vanishing K →ₐ[K] K⸨X⸩).range
  have hX : ∀ i, X i ∈ S := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have h_aeval_in_set : Polynomial.aeval (X 0) h ∈ S := by
    have : Algebra.adjoin K {X 0} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.mpr (hX 0))
    exact this (Polynomial.aeval_mem_adjoin_singleton K (X 0))
  set t : K⸨X⸩ := -(X 0 * Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹ with t_def
  have htS : t ∈ S := Subalgebra.mul_mem _ (Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (hX 0) h_aeval_in_set))
    (Subalgebra.algebraMap_mem _ _)
  have hct : algebraMap K K⸨X⸩ c * (1 - t) = algebraMap K K⸨X⸩ c + X 0 * Polynomial.aeval (X 0) h := by
    have hcc : algebraMap K K⸨X⸩ c * algebraMap K K⸨X⸩ c⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    rw [t_def]
    linear_combination (X 0 * Polynomial.aeval (X 0) h) * hcc
  have h_single_mul : HahnSeries.single (-(m : ℤ)) (1 : K) * X 0 ^ m = 1 := single_neg_j_mul_X0_pow_j_eq_one hP m
  set P : K⸨X⸩ := ∑ i ∈ Finset.range L, t ^ i
  have h_weighted_homog_sum : P ∈ S := Subalgebra.sum_mem _ fun i _ => Subalgebra.pow_mem _ htS _
  refine ⟨f' * X 0 ^ n * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1, ?_, ?_⟩
  · refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ⟨L, h_q_ne_zero⟩) ⟨m, by rw [h_single_mul]; exact Subalgebra.one_mem _⟩
    exact aeval_range_le (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ h_denom_clearing_2
      (Subalgebra.pow_mem _ (hX 0) _)) (Subalgebra.algebraMap_mem _ _)) h_weighted_homog_sum)
  · have log_bound_2 : f * (f' * X 0 ^ n * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1) - q =
        -(t ^ L * q) := by
      have h1 : f * (f' * X 0 ^ n * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1) =
          (aeval X F * f') * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1 := by
        rw [← in_tsch_eval]; ring
      rw [h1, h_rank_function]
      simp only [map_mul, map_pow, Polynomial.aeval_X, map_add, Polynomial.aeval_C]
      rw [← hct]
      have h_geom_sum : (1 - t) * P = 1 - t ^ L := by
        rw [show (1 - t) * P = -((∑ i ∈ Finset.range L, t ^ i) * (t - 1)) by simp only [P]; ring, geom_sum_mul]
        ring
      calc X 0 ^ m * (algebraMap K K⸨X⸩ c * (1 - t)) * algebraMap K K⸨X⸩ c⁻¹ * P * q *
            HahnSeries.single (-(m : ℤ)) 1 - q
          = (HahnSeries.single (-(m : ℤ)) (1 : K) * X 0 ^ m) *
              (algebraMap K K⸨X⸩ c * algebraMap K K⸨X⸩ c⁻¹) * ((1 - t) * P) * q - q := by ring
        _ = -(t ^ L * q) := by
          rw [h_single_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, h_geom_sum]; ring
    rw [log_bound_2]
    refine Submodule.neg_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left ?_))
    obtain ⟨F', hF'⟩ := h_q_ne_zero
    have h_intro_45 : t ^ L = X 0 ^ L * (-(Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹) ^ L := by
      rw [← mul_pow]; congr 1; rw [t_def]; ring
    show t ^ L * q ∈ S
    rw [h_intro_45, show X 0 ^ L * (-(Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹) ^ L * q =
      (q * X 0 ^ L) * (-(Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹) ^ L by ring]
    exact Subalgebra.mul_mem _ ⟨F', hF'⟩ (Subalgebra.pow_mem _ (Subalgebra.mul_mem _
      (Subalgebra.neg_mem _ h_aeval_in_set) (Subalgebra.algebraMap_mem _ _)) _)

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.saturation_subalgebra_valuation
