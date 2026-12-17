module

public import Proofs.group_indexed_integral_sum
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace spectral_character_approximation.prime_sum_bounded_measurable

open Real MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

noncomputable def explicit_prime_sum (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f g : G → ℝ → ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊rexp T⌋₊ with p.Prime ∧ K0 < p,
    ∑ j ∈ Finset.Icc 1 ⌊T / Real.log p⌋₊,
      Real.log p * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T, f τ (u - j * Real.log p) * g (c ^ j * τ) u * rexp (-u)

theorem prime_sum_self_eq (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f : G → ℝ → ℝ) :
    spectral_character_approximation.prime_expansion_integral sh K0 T f = explicit_prime_sum sh K0 T f f := rfl

def chain_and_tails_property (f : G → ℝ → ℝ) : Prop :=
  ∀ τ, Measurable (f τ) ∧ ∃ C : ℝ, ∀ u, |f τ u| ≤ C

theorem bounded_measurable_zero : chain_and_tails_property (0 : G → ℝ → ℝ) :=
  fun _ => ⟨measurable_const, 0, fun _ => by simp⟩

theorem chain_and_tails_property.add {f g : G → ℝ → ℝ} (hf : chain_and_tails_property f) (hg : chain_and_tails_property g) : chain_and_tails_property (f + g) := by
  intro τ
  obtain ⟨hf1, C, hC⟩ := hf τ
  obtain ⟨hg1, D, hD⟩ := hg τ
  refine ⟨hf1.add hg1, C + D, fun u => ?_⟩
  simp only [Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (hC u) (hD u))

theorem chain_and_tails_property.smul {f : G → ℝ → ℝ} (c : ℝ) (hf : chain_and_tails_property f) : chain_and_tails_property (c • f) := by
  intro τ
  obtain ⟨hf1, C, hC⟩ := hf τ
  refine ⟨hf1.const_mul c, |c| * C, fun u => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC u) (abs_nonneg c)

theorem bounded_measurable_finsum {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ) (hf : ∀ i ∈ s, chain_and_tails_property (f i)) :
    chain_and_tails_property (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (bounded_measurable_zero : chain_and_tails_property (0 : G → ℝ → ℝ))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem interval_integrable_bounded {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ}
    (hC : ∀ u, |h u| ≤ C) (a b : ℝ) : IntervalIntegrable h volume a b := by
  have hi : IntegrableOn h (Set.uIoc a b) volume := by
    refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne
      hm.aestronglyMeasurable ?_
    exact ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using hC u
  exact (intervalIntegrable_iff).2 hi

theorem interval_integrable_shifted_product_exp_prime_sum_bounded_measurable {f g : G → ℝ → ℝ} (hf : chain_and_tails_property f) (hg : chain_and_tails_property g) (τ τ' : G)
    (a T : ℝ) : IntervalIntegrable (fun u => f τ (u - a) * g τ' u * rexp (-u)) volume 0 T := by
  obtain ⟨hf1, C, hC⟩ := hf τ
  obtain ⟨hg1, D, hD⟩ := hg τ'
  have hm : Measurable (fun u => f τ (u - a) * g τ' u) := by fun_prop
  have h1 : IntervalIntegrable (fun u => f τ (u - a) * g τ' u) volume 0 T :=
    interval_integrable_bounded hm (C := C * D) (fun u => by
      rw [abs_mul]
      exact mul_le_mul (hC _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0))) 0 T
  exact h1.mul_continuousOn (Real.continuous_exp.comp continuous_neg).continuousOn

theorem interval_integrable_mul_exp {f : G → ℝ → ℝ} (hf : chain_and_tails_property f) (τ : G) (T : ℝ) :
    IntervalIntegrable (fun u => f τ u * rexp (-u)) volume 0 T := by
  obtain ⟨hf1, C, hC⟩ := hf τ
  exact (interval_integrable_bounded hf1 hC 0 T).mul_continuousOn
    (Real.continuous_exp.comp continuous_neg).continuousOn

theorem pairing_zero_second_arg (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (g : G → ℝ → ℝ) :
    explicit_prime_sum sh K0 T 0 g = 0 := by
  simp [explicit_prime_sum]

theorem pairing_zero_first_arg (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f : G → ℝ → ℝ) :
    explicit_prime_sum sh K0 T f 0 = 0 := by
  simp [explicit_prime_sum]

theorem pairing_add_first_arg (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {f f' g : G → ℝ → ℝ}
    (hf : chain_and_tails_property f) (hf' : chain_and_tails_property f') (hg : chain_and_tails_property g) :
    explicit_prime_sum sh K0 T (f + f') g = explicit_prime_sum sh K0 T f g + explicit_prime_sum sh K0 T f' g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, (f + f') τ (u - a) * g τ' u * rexp (-u)) =
        (∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u)) +
          ∫ u in (0 : ℝ)..T, f' τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_add (interval_integrable_shifted_product_exp_prime_sum_bounded_measurable hf hg τ τ' a T)
      (interval_integrable_shifted_product_exp_prime_sum_bounded_measurable hf' hg τ τ' a T)]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  simp only [explicit_prime_sum, key, mul_add, Finset.sum_add_distrib]

theorem pairing_add_second_arg (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {f g g' : G → ℝ → ℝ}
    (hf : chain_and_tails_property f) (hg : chain_and_tails_property g) (hg' : chain_and_tails_property g') :
    explicit_prime_sum sh K0 T f (g + g') = explicit_prime_sum sh K0 T f g + explicit_prime_sum sh K0 T f g' := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, f τ (u - a) * (g + g') τ' u * rexp (-u)) =
        (∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u)) +
          ∫ u in (0 : ℝ)..T, f τ (u - a) * g' τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_add (interval_integrable_shifted_product_exp_prime_sum_bounded_measurable hf hg τ τ' a T)
      (interval_integrable_shifted_product_exp_prime_sum_bounded_measurable hf hg' τ τ' a T)]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  simp only [explicit_prime_sum, key, mul_add, Finset.sum_add_distrib]

theorem pairing_finset_sum_first_arg (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {ι : Type*} (s : Finset ι)
    (f : ι → G → ℝ → ℝ) (hf : ∀ i ∈ s, chain_and_tails_property (f i)) {g : G → ℝ → ℝ} (hg : chain_and_tails_property g) :
    explicit_prime_sum sh K0 T (∑ i ∈ s, f i) g = ∑ i ∈ s, explicit_prime_sum sh K0 T (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairing_zero_second_arg]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, chain_and_tails_property (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      pairing_add_first_arg sh K0 T (hf a (Finset.mem_insert_self a s)) (bounded_measurable_finsum s f hs) hg, ih hs]

theorem pairing_finset_sum_second_arg (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {ι : Type*} (s : Finset ι)
    {f : G → ℝ → ℝ} (hf : chain_and_tails_property f) (g : ι → G → ℝ → ℝ) (hg : ∀ i ∈ s, chain_and_tails_property (g i)) :
    explicit_prime_sum sh K0 T f (∑ i ∈ s, g i) = ∑ i ∈ s, explicit_prime_sum sh K0 T f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairing_zero_first_arg]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, chain_and_tails_property (g i) := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      pairing_add_second_arg sh K0 T hf (hg a (Finset.mem_insert_self a s)) (bounded_measurable_finsum s g hs), ih hs]

theorem pairing_smul_first_arg (sh : G → ℕ → ℝ) (K0 : ℕ) (T c : ℝ) (f g : G → ℝ → ℝ) :
    explicit_prime_sum sh K0 T (c • f) g = c * explicit_prime_sum sh K0 T f g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, (c • f) τ (u - a) * g τ' u * rexp (-u)) =
        c * ∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [explicit_prime_sum, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun τ _ => by ring

theorem pairing_smul_second_arg (sh : G → ℕ → ℝ) (K0 : ℕ) (T c : ℝ) (f g : G → ℝ → ℝ) :
    explicit_prime_sum sh K0 T f (c • g) = c * explicit_prime_sum sh K0 T f g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, f τ (u - a) * (c • g) τ' u * rexp (-u)) =
        c * ∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [explicit_prime_sum, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun τ _ => by ring

theorem transform_additive_finset (T : ℝ) {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ)
    (hf : ∀ i ∈ s, chain_and_tails_property (f i)) : weighted_integral_sum_spectral_character_approximation T (∑ i ∈ s, f i) = ∑ i ∈ s, weighted_integral_sum_spectral_character_approximation T (f i) := by
  unfold weighted_integral_sum_spectral_character_approximation
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_finset_sum fun i hi => interval_integrable_mul_exp (hf i hi) τ T]
  congr 1
  funext u
  simp only [Finset.sum_apply, Finset.sum_mul]

theorem transform2_additive_finset (T : ℝ) {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ)
    (hf : ∀ i ∈ s, chain_and_tails_property (f i)) : top_val T (∑ i ∈ s, f i) = ∑ i ∈ s, top_val T (f i) := by
  unfold top_val
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_finset_sum fun i hi =>
    (let h := hf i hi τ; interval_integrable_bounded h.1 h.2.choose_spec 0 T)]
  congr 1
  funext u
  simp only [Finset.sum_apply]

theorem transform_smul_prime_sum_bounded_measurable (T c : ℝ) (f : G → ℝ → ℝ) : weighted_integral_sum_spectral_character_approximation T (c • f) = c * weighted_integral_sum_spectral_character_approximation T f := by
  simp only [weighted_integral_sum_spectral_character_approximation, Pi.smul_apply, smul_eq_mul, mul_assoc, intervalIntegral.integral_const_mul,
    Finset.mul_sum]

theorem transform2_smul (T c : ℝ) (f : G → ℝ → ℝ) : top_val T (c • f) = c * top_val T f := by
  simp only [top_val, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul,
    Finset.mul_sum]

open scoped Classical in
noncomputable def basis_polynomial {ι : Type*} (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (approximation_step_frobenius_approximation_convergence : ι → G)
    (num start : ι → ℕ) (i : ι) : G → ℝ → ℝ :=
  fun τ u => if approximation_step_frobenius_approximation_convergence i = τ then stepped_function_value η (φ τ ⌊(start i : ℝ) * η⌋₊ (num i)) (start i) u else 0

theorem decomposition_equals_sum_components {ι : Type*} [Fintype ι] (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ)
    (approximation_step_frobenius_approximation_convergence : ι → G) (num start : ι → ℕ) :
    group_indexed_step_sum η φ approximation_step_frobenius_approximation_convergence num start = ∑ i, basis_polynomial η φ approximation_step_frobenius_approximation_convergence num start i := by
  classical
  funext τ u
  simp only [group_indexed_step_sum, basis_polynomial, Finset.sum_apply, Finset.sum_filter]

theorem measurable_partial_sum (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (stepped_function_value η ψ s) := by
  unfold stepped_function_value
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact (measurable_from_nat (f := ψ)).comp
    (Nat.measurable_floor.comp ((measurable_id.sub_const _).div_const _))

theorem partial_sum_bounded {η : ℝ} {ψ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hψ : ∀ k, |ψ k| ≤ C) (s : ℕ)
    (u : ℝ) : |stepped_function_value η ψ s u| ≤ C := by
  unfold stepped_function_value
  split_ifs
  · exact hψ _
  · simpa using hC

theorem of_composed_function_prime_sum_bounded_measurable {ι : Type*} (η : ℝ) {φ : G → ℕ → ℕ → ℕ → ℝ}
    (hφ : ∀ τ b n k, |φ τ b n k| ≤ n) (approximation_step_frobenius_approximation_convergence : ι → G) (num start : ι → ℕ) (i : ι) :
    chain_and_tails_property (basis_polynomial η φ approximation_step_frobenius_approximation_convergence num start i) := by
  classical
  intro τ
  refine ⟨?_, num i, fun u => ?_⟩
  · unfold basis_polynomial
    split_ifs
    · exact measurable_partial_sum _ _ _
    · exact measurable_const
  · unfold basis_polynomial
    split_ifs
    · exact partial_sum_bounded (Nat.cast_nonneg _) (hφ _ _ _) _ _
    · simp

end spectral_character_approximation.prime_sum_bounded_measurable
