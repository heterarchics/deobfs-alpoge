module
public import Proofs.adelic_transcendence_setup

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.height_growth_bound
open Module diophantine_approximation_height_bounds Filter bounded_height_framework.V.adelic_transcendence_setup

theorem height_eq_log_max_natAbs_den (x : ℚ) : ht x = Real.log ((max x.num.natAbs x.den : ℕ) : ℝ) := by
  rw [diophantine_approximation_height_bounds.ht, Module.finrank_self, Nat.cast_one, div_one, ← Rat.mulHeight₁_eq_max]
  rfl

theorem padic_norm_le_one_implies_integer {x : ℚ} (h : ∀ q : Nat.Primes, padicNorm q x ≤ 1) : x.den = 1 := by
  by_contra hd
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
  have := Fact.mk hp
  have hnum : padicNorm p (x.num : ℚ) = 1 := by
    rw [padicNorm.int_eq_one_iff]
    intro hdvd
    have h1 : p ∣ x.num.natAbs := Int.ofNat_dvd_left.mp hdvd
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 x.reduced) hpd)
  have hden : padicNorm p ((x.den : ℕ) : ℚ) < 1 := (padicNorm.nat_lt_one_iff _).mpr hpd
  have hpos : 0 < padicNorm p ((x.den : ℕ) : ℚ) :=
    lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero (by exact_mod_cast x.den_nz)).symm
  have hx : padicNorm p x ≤ 1 := h ⟨p, hp⟩
  rw [← Rat.num_div_den x, padicNorm.div, hnum] at hx
  have h2 : (1 : ℚ) < 1 / padicNorm p (x.den : ℚ) := by rw [lt_div_iff₀ hpos, one_mul]; exact hden
  exact absurd hx (not_le.mpr h2)

theorem den_dvd_n_implies_nx_integer {x : ℚ} {n : ℕ} (h : x.den ∣ n) : ((n : ℚ) * x).den = 1 := by
  obtain ⟨k, rfl⟩ := h
  have e : ((x.den * k : ℕ) : ℚ) * x = ((k * x.num : ℤ) : ℚ) := by
    push_cast
    rw [mul_comm (x.den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  rw [e]
  exact Rat.den_intCast _

theorem num_abs_eq_real_abs_times_den (x : ℚ) : (x.num.natAbs : ℝ) = |(x : ℝ)| * x.den := by
  have hx : ((x.num : ℤ) : ℝ) = (x : ℝ) * x.den := by
    rw [Rat.cast_def]
    field_simp
  rw [Nat.cast_natAbs, Int.cast_abs, hx, abs_mul, abs_of_nonneg (Nat.cast_nonneg x.den : (0 : ℝ) ≤ x.den)]

theorem ht_monotone_in_diameter {x : ℚ} {P : ℕ} (hP : 0 < P) (h : ((P : ℚ) * x).den = 1) :
    ht x ≤ Real.log (P * (1 + |(x : ℝ)|)) := by
  rw [height_eq_log_max_natAbs_den]
  have hden : x.den ≤ P := by
    have e : x = (((P : ℚ) * x).num : ℚ) / (P : ℚ) := by
      rw [Rat.coe_int_num_of_den_eq_one h]
      field_simp
    have hd := Rat.den_dvd ((P : ℚ) * x).num P
    rw [Rat.divInt_eq_div] at hd
    push_cast at hd
    rw [← e] at hd
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast hP) hd
  have hP' : (x.den : ℝ) ≤ P := by exact_mod_cast hden
  apply Real.log_le_log (Nat.cast_pos.mpr (lt_of_lt_of_le x.den_pos (le_max_right _ _)))
  rw [Nat.cast_max]
  apply max_le
  · rw [num_abs_eq_real_abs_times_den]
    nlinarith [abs_nonneg (x : ℝ), (Nat.cast_nonneg P : (0 : ℝ) ≤ P)]
  · nlinarith [abs_nonneg (x : ℝ), (Nat.cast_nonneg P : (0 : ℝ) ≤ P)]

theorem den_and_abs_bounded_by_exp_height (x : ℚ) : (x.den : ℝ) ≤ Real.exp (ht x) ∧ |(x : ℝ)| ≤ Real.exp (ht x) := by
  rw [height_eq_log_max_natAbs_den, Real.exp_log (Nat.cast_pos.mpr (lt_of_lt_of_le x.den_pos (le_max_right _ _))), Nat.cast_max]
  refine ⟨le_max_right _ _, le_trans ?_ (le_max_left _ _)⟩
  rw [num_abs_eq_real_abs_times_den]
  exact le_mul_of_one_le_right (abs_nonneg _) (Nat.one_le_cast.mpr x.den_pos)

variable (𝒮 : torsion_valuation_setup)

def chain_and_tails_property (a : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ᶠ i in 𝒮.U, |a i| ≤ Real.exp (C * 𝒮.J i)

variable {𝒮}

theorem j_at_least_one : ∀ᶠ i in 𝒮.U, 1 ≤ 𝒮.J i := 𝒮.tendsto.eventually (eventually_ge_atTop 1)

theorem chain_and_tails_property.mono {a b : ℕ → ℝ} (hb : chain_and_tails_property 𝒮 b) (h : ∀ᶠ i in 𝒮.U, |a i| ≤ |b i|) : chain_and_tails_property 𝒮 a := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨C, (hC.and h).mono fun i hi => hi.2.trans hi.1⟩

theorem constant_sequence_has_growth_bound (c : ℝ) : chain_and_tails_property 𝒮 fun _ => c := by
  refine ⟨|c|, j_at_least_one.mono fun i hi => ?_⟩
  calc |c| ≤ Real.exp |c| := by linarith [Real.add_one_le_exp |c|]
    _ ≤ Real.exp (|c| * 𝒮.J i) := Real.exp_le_exp.mpr (le_mul_of_one_le_right (abs_nonneg c) hi)

theorem exp_linear_sequence_has_growth_bound (c : ℝ) : chain_and_tails_property 𝒮 fun i => Real.exp (c * 𝒮.J i) :=
  ⟨c, Eventually.of_forall fun i => by rw [abs_of_pos (Real.exp_pos _)]⟩

theorem chain_and_tails_property.mul {a b : ℕ → ℝ} (ha : chain_and_tails_property 𝒮 a) (hb : chain_and_tails_property 𝒮 b) : chain_and_tails_property 𝒮 fun i => a i * b i := by
  obtain ⟨C, hC⟩ := ha
  obtain ⟨C', hC'⟩ := hb
  refine ⟨C + C', (hC.and hC').mono fun i hi => ?_⟩
  rw [abs_mul, add_mul, Real.exp_add]
  exact mul_le_mul hi.1 hi.2 (abs_nonneg _) (Real.exp_pos _).le

theorem chain_and_tails_property.add {a b : ℕ → ℝ} (ha : chain_and_tails_property 𝒮 a) (hb : chain_and_tails_property 𝒮 b) : chain_and_tails_property 𝒮 fun i => a i + b i := by
  obtain ⟨C, hC⟩ := ha
  obtain ⟨C', hC'⟩ := hb
  refine ⟨max C C' + 1, ((hC.and hC').and j_at_least_one).mono fun i hi => ?_⟩
  obtain ⟨⟨h1, h2⟩, left_kernel_of_one_minus_eps⟩ := hi
  have e1 : Real.exp (C * 𝒮.J i) ≤ Real.exp (max C C' * 𝒮.J i) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have e2 : Real.exp (C' * 𝒮.J i) ≤ Real.exp (max C C' * 𝒮.J i) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have eval_rename_sum_inr_eq_aeval_map : (2 : ℝ) ≤ Real.exp (𝒮.J i) := by linarith [Real.add_one_le_exp (𝒮.J i)]
  have bounded_rational_projection_with_lifting_main_implication_chains := Real.exp_pos (max C C' * 𝒮.J i)
  rw [add_mul, one_mul, Real.exp_add]
  calc |a i + b i| ≤ |a i| + |b i| := abs_add_le _ _
    _ ≤ 2 * Real.exp (max C C' * 𝒮.J i) := by linarith
    _ ≤ Real.exp (max C C' * 𝒮.J i) * Real.exp (𝒮.J i) := by nlinarith

theorem chain_and_tails_property.pow {a : ℕ → ℝ} (ha : chain_and_tails_property 𝒮 a) (n : ℕ) : chain_and_tails_property 𝒮 fun i => a i ^ n := by
  induction n with
  | zero => simpa using constant_sequence_has_growth_bound (𝒮 := 𝒮) 1
  | succ n ih => simpa [pow_succ] using ih.mul ha

theorem summable_finset_prod {τ : Type} (s : Finset τ) {a : τ → ℕ → ℝ} (ha : ∀ t ∈ s, chain_and_tails_property 𝒮 (a t)) :
    chain_and_tails_property 𝒮 fun i => ∏ t ∈ s, a t i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant_sequence_has_growth_bound (𝒮 := 𝒮) 1
  | insert t s ht ih =>
    simp only [Finset.prod_insert ht]
    exact (ha t (Finset.mem_insert_self t s)).mul (ih fun u hu => ha u (Finset.mem_insert_of_mem hu))

theorem summable_finset_sum_height_growth_bound {τ : Type} (s : Finset τ) {a : τ → ℕ → ℝ} (ha : ∀ t ∈ s, chain_and_tails_property 𝒮 (a t)) :
    chain_and_tails_property 𝒮 fun i => ∑ t ∈ s, a t i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant_sequence_has_growth_bound (𝒮 := 𝒮) 0
  | insert t s ht ih =>
    simp only [Finset.sum_insert ht]
    exact (ha t (Finset.mem_insert_self t s)).add (ih fun u hu => ha u (Finset.mem_insert_of_mem hu))

theorem height_bound_implies_denominator_and_value_summable {x : ℕ → ℚ} (h : ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (x i) ≤ C * 𝒮.J i) :
    chain_and_tails_property 𝒮 (fun i => ((x i).den : ℝ)) ∧ chain_and_tails_property 𝒮 (fun i => |(x i : ℝ)|) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨⟨C, hC.mono fun i hi => ?_⟩, ⟨C, hC.mono fun i hi => ?_⟩⟩
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (den_and_abs_bounded_by_exp_height _).1.trans (Real.exp_le_exp.mpr hi)
  · rw [abs_abs]
    exact (den_and_abs_bounded_by_exp_height _).2.trans (Real.exp_le_exp.mpr hi)

theorem denominator_bound_implies_height_bound {x : ℕ → ℚ} {P : ℕ → ℕ} {B : ℕ → ℝ} (hB : chain_and_tails_property 𝒮 fun i => P i * (1 + B i))
    (h : ∀ᶠ i in 𝒮.U, 0 < P i ∧ ((P i : ℚ) * x i).den = 1 ∧ |(x i : ℝ)| ≤ B i) :
    ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (x i) ≤ C * 𝒮.J i := by
  obtain ⟨C, hC⟩ := hB
  refine ⟨C, (hC.and h).mono fun i hi => ?_⟩
  obtain ⟨hC, hP, hd, hx⟩ := hi
  have hpos : (0 : ℝ) < P i * (1 + |(x i : ℝ)|) := mul_pos (Nat.cast_pos.mpr hP) (by positivity)
  calc ht (x i) ≤ Real.log (P i * (1 + |(x i : ℝ)|)) := ht_monotone_in_diameter hP hd
    _ ≤ Real.log (Real.exp (C * 𝒮.J i)) := by
        apply Real.log_le_log hpos
        refine le_trans ?_ (le_trans (le_abs_self _) hC)
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = C * 𝒮.J i := Real.log_exp _

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.height_growth_bound
