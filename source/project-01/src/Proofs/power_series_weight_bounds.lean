import Mathlib
import Proofs.weighted_norm_convergence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.B.convergent_series_prime_factorization

open scoped NNReal ENNReal Topology
open Filter ideal_geometry_conjectures.B

noncomputable section

section Norms

variable {σ : Type} [Fintype σ]

theorem mvps_coeff_coeq (F : (σ →₀ ℕ) → ℂ) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (F : MvPowerSeries σ ℂ) = F n := rfl

theorem wt_zero_eq_one_convergent_series_prime_factorization (ρ : σ → ℝ≥0) : wt ρ 0 = 1 := by simp [wt]

theorem wt_add_mul_convergent_series_prime_factorization (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) : wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp [wt, pow_add, Finset.prod_mul_distrib]

theorem wt_ne_zero_convergent_series_prime_factorization {ρ : σ → ℝ≥0} (hρ : positive_weight ρ) (a : σ →₀ ℕ) : wt ρ a ≠ 0 := by
  unfold wt
  refine Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ?_
  exact_mod_cast (hρ i).ne'

theorem wt_ne_top_convergent_series_prime_factorization (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) : wt ρ a ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem wt_eq_prod (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) :
    wt ρ a = ((∏ i, ρ i ^ a i : ℝ≥0) : ℝ≥0∞) := by
  simp [wt]

theorem coeff_weight_le_norm_weighted (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α ≤ weighted_norm_sum ρ f :=
  ENNReal.le_tsum (f := fun α => (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α) α

theorem lt_top_of_mul_le {x w y : ℝ≥0∞} (hw : w ≠ 0) (h : x * w ≤ y) (hy : y < ⊤) : x < ⊤ := by
  by_contra hx
  rw [not_lt, top_le_iff] at hx
  rw [hx, ENNReal.top_mul hw] at h
  exact hy.ne (top_le_iff.1 h)

theorem norm_neg_eq_norm_convergent_series_prime_factorization (ha : norm_is_seminorm) (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) :
    weighted_norm_sum ρ (-f) = weighted_norm_sum ρ f := by
  have := (ha σ ρ f 0 (-1)).2.1
  rw [neg_one_smul] at this
  simpa using this

theorem norm_sub_le_add_convergent_series_prime_factorization (ha : norm_is_seminorm) (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ) :
    weighted_norm_sum ρ (f - g) ≤ weighted_norm_sum ρ f + weighted_norm_sum ρ g := by
  rw [sub_eq_add_neg, ← norm_neg_eq_norm_convergent_series_prime_factorization ha ρ g]
  exact (ha σ ρ f (-g) 0).1

theorem norm_finset_sum_le_convergent_series_prime_factorization (ha : norm_is_seminorm) {ι : Type} (ρ : σ → ℝ≥0) (s : Finset ι)
    (F : ι → MvPowerSeries σ ℂ) : weighted_norm_sum ρ (∑ i ∈ s, F i) ≤ ∑ i ∈ s, weighted_norm_sum ρ (F i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [ideal_geometry_conjectures.B.weighted_norm_zero_power_series_weighted_norm_framework]
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    calc weighted_norm_sum ρ (F i + ∑ j ∈ s, F j) ≤ weighted_norm_sum ρ (F i) + weighted_norm_sum ρ (∑ j ∈ s, F j) :=
          (ha σ ρ _ _ 0).1
      _ ≤ _ := by gcongr

theorem norm_monomial_eq (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) (c : ℂ) :
    weighted_norm_sum ρ (MvPowerSeries.monomial α c) = (‖c‖₊ : ℝ≥0∞) * wt ρ α := by
  classical
  unfold weighted_norm_sum
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro β hβ
    simp [MvPowerSeries.coeff_monomial, hβ]

theorem finite_norm_implies_convergent {ρ : σ → ℝ≥0} (hρ : positive_weight ρ) {f : MvPowerSeries σ ℂ} (hf : weighted_norm_sum ρ f < ⊤) :
    f ∈ everywhere_convergent σ := ⟨ρ, hρ, hf⟩

theorem constant_one_is_admissible : positive_weight (fun _ : σ => (1 : ℝ≥0)) := fun _ => one_pos

theorem monomial_is_convergent (α : σ →₀ ℕ) (c : ℂ) : MvPowerSeries.monomial α c ∈ everywhere_convergent σ :=
  finite_norm_implies_convergent constant_one_is_admissible (by
    rw [norm_monomial_eq]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.2 (wt_ne_top_convergent_series_prime_factorization _ _)))

theorem zero_is_convergent : (0 : MvPowerSeries σ ℂ) ∈ everywhere_convergent σ :=
  finite_norm_implies_convergent constant_one_is_admissible (by simp [ideal_geometry_conjectures.B.weighted_norm_zero_power_series_weighted_norm_framework])

theorem one_is_convergent : (1 : MvPowerSeries σ ℂ) ∈ everywhere_convergent σ := by
  rw [← MvPowerSeries.monomial_zero_one]
  exact monomial_is_convergent 0 1

theorem min_admissible {ρ ρ' : σ → ℝ≥0} (h : positive_weight ρ) (h' : positive_weight ρ') :
    positive_weight (fun i => min (ρ i) (ρ' i)) := fun i => lt_min (h i) (h' i)

theorem convergent_add (ha : norm_is_seminorm) (hc : span_membership_from_ode) {f g : MvPowerSeries σ ℂ} (hf : f ∈ everywhere_convergent σ)
    (hg : g ∈ everywhere_convergent σ) : f + g ∈ everywhere_convergent σ := by
  obtain ⟨ρ, hρ, h_third_component_7⟩ := hf
  obtain ⟨ρ', h_one_le_rho, w_rho_exists⟩ := hg
  refine finite_norm_implies_convergent (min_admissible hρ h_one_le_rho)
    (lt_of_le_of_lt (ha σ _ f g 0).1 (ENNReal.add_lt_top.2 ⟨?_, ?_⟩))
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ (fun i => min_le_left _ _) f) h_third_component_7
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ' (fun i => min_le_right _ _) g) w_rho_exists

theorem convergent_mul (hb : norm_is_submultiplicative) (hc : span_membership_from_ode) {f g : MvPowerSeries σ ℂ} (hf : f ∈ everywhere_convergent σ)
    (hg : g ∈ everywhere_convergent σ) : f * g ∈ everywhere_convergent σ := by
  obtain ⟨ρ, hρ, h_third_component_7⟩ := hf
  obtain ⟨ρ', h_one_le_rho, w_rho_exists⟩ := hg
  refine finite_norm_implies_convergent (min_admissible hρ h_one_le_rho)
    (lt_of_le_of_lt (hb σ _ f g) (ENNReal.mul_lt_top ?_ ?_))
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ (fun i => min_le_left _ _) f) h_third_component_7
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ' (fun i => min_le_right _ _) g) w_rho_exists

theorem convergent_neg (ha : norm_is_seminorm) {f : MvPowerSeries σ ℂ} (hf : f ∈ everywhere_convergent σ) : -f ∈ everywhere_convergent σ := by
  obtain ⟨ρ, hρ, h_third_component_7⟩ := hf
  exact finite_norm_implies_convergent hρ (by rwa [norm_neg_eq_norm_convergent_series_prime_factorization ha])

theorem convergent_sub (ha : norm_is_seminorm) (hc : span_membership_from_ode) {f g : MvPowerSeries σ ℂ} (hf : f ∈ everywhere_convergent σ)
    (hg : g ∈ everywhere_convergent σ) : f - g ∈ everywhere_convergent σ := by
  rw [sub_eq_add_neg]
  exact convergent_add ha hc hf (convergent_neg ha hg)

def convergent_subring (ha : norm_is_seminorm) (hb : norm_is_submultiplicative) (hc : span_membership_from_ode) (σ : Type) [Fintype σ] :
    Subring (MvPowerSeries σ ℂ) where
  carrier := everywhere_convergent σ
  mul_mem' := convergent_mul hb hc
  one_mem' := one_is_convergent
  add_mem' := convergent_add ha hc
  zero_mem' := zero_is_convergent
  neg_mem' := convergent_neg ha

theorem convergent_subring_mem_iff (ha : norm_is_seminorm) (hb : norm_is_submultiplicative) (hc : span_membership_from_ode) {x : MvPowerSeries σ ℂ} :
    x ∈ convergent_subring ha hb hc σ ↔ x ∈ everywhere_convergent σ := Iff.rfl

end Norms

section Order

variable {σ : Type} [Fintype σ]

def homogeneous_prime_annihilator (σ : Type) [Fintype σ] (i : σ) : ℕ := Nat.nth Nat.Prime (Fintype.equivFin σ i)

theorem prime_at_index_is_prime (i : σ) : (homogeneous_prime_annihilator σ i).Prime := Nat.prime_nth_prime _

theorem prime_at_index_injective : Function.Injective (homogeneous_prime_annihilator σ) := by
  intro i j h
  have := Nat.nth_injective (by exact Nat.infinite_setOfPred_prime) h
  exact (Fintype.equivFin σ).injective (Fin.ext this)

def ceiling_of_N (α : σ →₀ ℕ) : ℕ := ∏ i, homogeneous_prime_annihilator σ i ^ α i

theorem prod_prime_pow_pos (α : σ →₀ ℕ) : 0 < ceiling_of_N α :=
  Finset.prod_pos fun i _ => pow_pos (prime_at_index_is_prime i).pos _

theorem factorization_of_prod_prime_pow (α : σ →₀ ℕ) (i : σ) : (ceiling_of_N α).factorization (homogeneous_prime_annihilator σ i) = α i := by
  classical
  unfold ceiling_of_N
  rw [Nat.factorization_prod fun j _ => pow_ne_zero _ (prime_at_index_is_prime j).ne_zero,
    Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [Nat.factorization_pow, (prime_at_index_is_prime i).factorization]
    simp
  · intro j _ hj
    rw [Nat.factorization_pow, (prime_at_index_is_prime j).factorization]
    simp [Finsupp.single_apply, prime_at_index_injective.ne hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem prod_prime_pow_injective : Function.Injective (ceiling_of_N (σ := σ)) := fun a b h =>
  Finsupp.ext fun i => by rw [← factorization_of_prod_prime_pow a i, ← factorization_of_prod_prime_pow b i, h]

open Classical in
def leading_exponent (f : MvPowerSeries σ ℂ) : σ →₀ ℕ :=
  if h : ∃ α, MvPowerSeries.coeff α f ≠ 0 then
    Function.argminOn ceiling_of_N {α | MvPowerSeries.coeff α f ≠ 0} h else 0

theorem nonzero_series_has_nonzero_coeff {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) :
    ∃ α, MvPowerSeries.coeff α f ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (MvPowerSeries.ext fun n => by simp [h n])

theorem leading_exponent_has_nonzero_coeff {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) : MvPowerSeries.coeff (leading_exponent f) f ≠ 0 := by
  have h := nonzero_series_has_nonzero_coeff hf
  unfold leading_exponent
  rw [dif_pos h]
  exact Function.argminOn_mem ceiling_of_N {α | MvPowerSeries.coeff α f ≠ 0} h

theorem leading_exponent_minimizes_weight {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) {α : σ →₀ ℕ}
    (hα : MvPowerSeries.coeff α f ≠ 0) (kernel_nonzero : α ≠ leading_exponent f) : ceiling_of_N (leading_exponent f) < ceiling_of_N α := by
  have h := nonzero_series_has_nonzero_coeff hf
  have hle : ceiling_of_N (leading_exponent f) ≤ ceiling_of_N α := by
    unfold leading_exponent
    rw [dif_pos h]
    exact not_lt.1 (Function.not_lt_argminOn ceiling_of_N {α | MvPowerSeries.coeff α f ≠ 0} hα)
  exact lt_of_le_of_ne hle fun e => kernel_nonzero (prod_prime_pow_injective e).symm

end Order

section Weights

variable {σ : Type} [Fintype σ]

def real_span_lie (σ : Type) [Fintype σ] (s : ℕ) : σ → ℝ≥0 := fun i => ((homogeneous_prime_annihilator σ i : ℝ≥0) ^ s)⁻¹

theorem weight_vector_positive_weight (s : ℕ) : positive_weight (real_span_lie σ s) := fun i => by
  unfold real_span_lie
  have : (0 : ℝ≥0) < (homogeneous_prime_annihilator σ i : ℝ≥0) := by exact_mod_cast (prime_at_index_is_prime i).pos
  positivity

theorem weight_of_monomial_convergent_series_prime_factorization (s : ℕ) (α : σ →₀ ℕ) :
    wt (real_span_lie σ s) α = ((((ceiling_of_N α : ℕ) : ℝ≥0) ^ s)⁻¹ : ℝ≥0) := by
  rw [wt_eq_prod]
  congr 1
  unfold real_span_lie ceiling_of_N
  rw [Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]

theorem weight_vector_bounded_by_half_pow (s : ℕ) (i : σ) : real_span_lie σ s i ≤ (2⁻¹ : ℝ≥0) ^ s := by
  unfold real_span_lie
  rw [inv_pow]
  have h2 : (2 : ℝ≥0) ≤ (homogeneous_prime_annihilator σ i : ℝ≥0) := by exact_mod_cast (prime_at_index_is_prime i).two_le
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h2 s)

theorem weight_vector_tends_to_zero (ε : ℝ≥0) (hε : 0 < ε) : ∀ᶠ s in atTop, ∀ i, real_span_lie σ s i < ε := by
  have ht : Tendsto (fun s : ℕ => (2⁻¹ : ℝ≥0) ^ s) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with s hs i
  exact lt_of_le_of_lt (weight_vector_bounded_by_half_pow s i) hs

theorem norm_of_unit_power_series_is_finite (hc : span_membership_from_ode) (t : MvPowerSeries σ ℂ) (ht : t ∈ everywhere_convergent σ) :
    ∀ᶠ s in atTop, weighted_norm_sum (real_span_lie σ s) t < ⊤ := by
  obtain ⟨ρ, hρ, hfin⟩ := ht
  have : ∀ᶠ s in atTop, ∀ i, real_span_lie σ s i ≤ ρ i :=
    Filter.eventually_all.2 fun i => (weight_vector_tends_to_zero (ρ i) (hρ i)).mono fun s hs => (hs i).le
  filter_upwards [this] with s hs
  exact lt_of_le_of_lt (hc σ _ _ hs t) hfin

end Weights

section is_leading_term_filtered_submodule_leading_term_transcendence

variable {σ : Type} [Fintype σ]

theorem norm_of_unit_minus_monomial_bound (ha : norm_is_seminorm) (hc : span_membership_from_ode) (g : MvPowerSeries σ ℂ) (hg : g ∈ everywhere_convergent σ)
    (a : σ →₀ ℕ) (h1 : MvPowerSeries.coeff a g = 1)
    (hlt : ∀ α, α ≠ a → MvPowerSeries.coeff α g ≠ 0 → ceiling_of_N a < ceiling_of_N α) :
    ∀ᶠ s in atTop, weighted_norm_sum (real_span_lie σ s) (g - MvPowerSeries.monomial a 1) ≤ wt (real_span_lie σ s) a / 2 := by
  classical
  set u := g - MvPowerSeries.monomial a (1 : ℂ) with h_u_exists_2
  have hu : ∀ α, MvPowerSeries.coeff α u ≠ 0 → ceiling_of_N a + 1 ≤ ceiling_of_N α := by
    intro α hα
    by_cases hαa : α = a
    · subst hαa
      simp [u, h1, MvPowerSeries.coeff_monomial] at hα
    · have : MvPowerSeries.coeff α g ≠ 0 := by
        simpa [u, MvPowerSeries.coeff_monomial, hαa] using hα
      exact hlt α hαa this
  obtain ⟨s₀, hs₀⟩ := (norm_of_unit_power_series_is_finite hc u (convergent_sub ha hc hg (monomial_is_convergent a 1))).exists
  set M : ℝ≥0 := (weighted_norm_sum (real_span_lie σ s₀) u).toNNReal with hM
  have scaled_torsion_identity : weighted_norm_sum (real_span_lie σ s₀) u = (M : ℝ≥0∞) := (ENNReal.coe_toNNReal hs₀.ne).symm
  set c : ℝ≥0 := ((ceiling_of_N a : ℕ) : ℝ≥0) with h_c_def
  have hc0 : 0 < c := by
    simp only [c]
    exact_mod_cast prod_prime_pow_pos a
  set d : ℝ≥0 := c + 1 with d_finrank
  have hbound : ∀ t : ℕ, weighted_norm_sum (real_span_lie σ (s₀ + t)) u ≤
      (M : ℝ≥0∞) * (((d ^ t)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    intro t
    rw [← scaled_torsion_identity]
    unfold weighted_norm_sum
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun α => ?_
    by_cases hα : MvPowerSeries.coeff α u = 0
    · simp [hα]
    · rw [mul_assoc]
      gcongr
      rw [weight_of_monomial_convergent_series_prime_factorization, weight_of_monomial_convergent_series_prime_factorization, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      have hN : d ≤ ((ceiling_of_N α : ℕ) : ℝ≥0) := by
        have := hu α hα
        simp only [d, c]
        exact_mod_cast this
      rw [pow_add, mul_inv]
      gcongr
  have hr : 1 < d / c := by
    rw [one_lt_div hc0]
    exact lt_add_one c
  have hT : ∀ᶠ t in atTop, 2 * M * c ^ s₀ ≤ (d / c) ^ t :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).eventually_ge_atTop _
  have hT' : ∀ᶠ s in atTop, 2 * M * c ^ s₀ ≤ (d / c) ^ (s - s₀) :=
    (tendsto_sub_atTop_nat s₀).eventually hT
  filter_upwards [hT', eventually_ge_atTop s₀] with s hs1 pfaffian_as_determinant_of_submatrix
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le pfaffian_as_determinant_of_submatrix
  rw [Nat.add_sub_cancel_left] at hs1
  refine (hbound t).trans ?_
  rw [weight_of_monomial_convergent_series_prime_factorization, ← ENNReal.coe_mul, show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
    ← ENNReal.coe_div two_ne_zero, ENNReal.coe_le_coe]
  rw [div_pow, le_div_iff₀ (pow_pos hc0 t)] at hs1
  have hdt : 0 < d ^ t := by positivity
  have hc' : c ≠ 0 := hc0.ne'
  rw [← div_eq_mul_inv, div_le_iff₀ hdt]
  calc M = 2 * M * c ^ (s₀ + t) * ((c ^ (s₀ + t))⁻¹ / 2) := by field_simp
    _ ≤ d ^ t * ((c ^ (s₀ + t))⁻¹ / 2) := by
        gcongr
        rw [pow_add, ← mul_assoc]
        exact hs1
    _ = (c ^ (s₀ + t))⁻¹ / 2 * d ^ t := mul_comm _ _

end is_leading_term_filtered_submodule_leading_term_transcendence

section Basis

variable {σ : Type} [Fintype σ]

theorem coeff_monomial_zero_mul_x (c : ℂ) (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    MvPowerSeries.coeff α (MvPowerSeries.monomial 0 c * f) = c * MvPowerSeries.coeff α f := by
  rw [MvPowerSeries.coeff_monomial_mul]
  simp

theorem ideal_finite_generator_extraction (ha : norm_is_seminorm) (hb : norm_is_submultiplicative) (hc : span_membership_from_ode) (I : Ideal (convergent_subring ha hb hc σ)) :
    ∃ (A : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → MvPowerSeries σ ℂ),
      (∀ a ∈ A, ∃ hg : g a ∈ everywhere_convergent σ, (⟨g a, hg⟩ : convergent_subring ha hb hc σ) ∈ I) ∧
      (∀ a ∈ A, MvPowerSeries.coeff a (g a) = 1 ∧
        ∀ α, α ≠ a → MvPowerSeries.coeff α (g a) ≠ 0 → ceiling_of_N a < ceiling_of_N α) ∧
      ∀ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 → ∃ a ∈ A, a ≤ leading_exponent (f : MvPowerSeries σ ℂ) := by
  classical
  let E : Set (σ →₀ ℕ) :=
    {e | ∃ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 ∧ leading_exponent (f : MvPowerSeries σ ℂ) = e}
  let Mi : Set (σ →₀ ℕ) := {e | Minimal (· ∈ E) e}
  have h_is_pwo : E.IsPWO := Set.isPWO_of_wellQuasiOrderedLE E
  have h_finite : Mi.Finite := by
    have hanti : IsAntichain (· ≤ ·) Mi := by
      intro x hx y hy kernel_nonzero hle
      exact kernel_nonzero (le_antisymm hle (hy.2 hx.1 hle))
    exact WellQuasiOrderedLE.finite_of_isAntichain hanti
  let pick : (σ →₀ ℕ) → convergent_subring ha hb hc σ := fun e => if he : e ∈ E then Classical.choose he else 0
  have approx_z_exists : ∀ e ∈ E, pick e ∈ I ∧ (pick e : MvPowerSeries σ ℂ) ≠ 0 ∧
      leading_exponent (pick e : MvPowerSeries σ ℂ) = e := by
    intro e he
    simp only [pick, dif_pos he]
    exact Classical.choose_spec he
  let g : (σ →₀ ℕ) → MvPowerSeries σ ℂ := fun e =>
    MvPowerSeries.monomial 0 ((MvPowerSeries.coeff e (pick e : MvPowerSeries σ ℂ))⁻¹) *
      (pick e : MvPowerSeries σ ℂ)
  refine ⟨h_finite.toFinset, g, ?_, ?_, ?_⟩
  · intro a h_succ_le_pow_two
    have h_root_set : a ∈ E := ((Set.Finite.mem_toFinset h_finite).1 h_succ_le_pow_two).1
    refine ⟨convergent_mul hb hc (monomial_is_convergent _ _) (pick a).2, ?_⟩
    have : (⟨g a, convergent_mul hb hc (monomial_is_convergent _ _) (pick a).2⟩ : convergent_subring ha hb hc σ) =
        ⟨MvPowerSeries.monomial 0 ((MvPowerSeries.coeff a (pick a : MvPowerSeries σ ℂ))⁻¹),
          monomial_is_convergent _ _⟩ * pick a := rfl
    rw [this]
    exact I.mul_mem_left _ (approx_z_exists a h_root_set).1
  · intro a h_succ_le_pow_two
    have h_root_set : a ∈ E := ((Set.Finite.mem_toFinset h_finite).1 h_succ_le_pow_two).1
    obtain ⟨-, kernel_nonzero, h_kernel_nonzero_5⟩ := approx_z_exists a h_root_set
    have hmem := leading_exponent_has_nonzero_coeff kernel_nonzero
    rw [h_kernel_nonzero_5] at hmem
    refine ⟨?_, ?_⟩
    · simp only [g]
      rw [coeff_monomial_zero_mul_x, inv_mul_cancel₀ hmem]
    · intro α hαa hα
      simp only [g] at hα
      rw [coeff_monomial_zero_mul_x] at hα
      have hα' : MvPowerSeries.coeff α (pick a : MvPowerSeries σ ℂ) ≠ 0 := right_ne_zero_of_mul hα
      have := leading_exponent_minimizes_weight kernel_nonzero hα' (by rw [h_kernel_nonzero_5]; exact hαa)
      rwa [h_kernel_nonzero_5] at this
  · intro f hf rational_in_zmultiples_implies_zero
    have hE : leading_exponent (f : MvPowerSeries σ ℂ) ∈ E := ⟨f, hf, rational_in_zmultiples_implies_zero, rfl⟩
    obtain ⟨m, hm, exists_orthogonal_nilpotent_element⟩ := h_is_pwo.exists_le_minimal hE
    exact ⟨m, (Set.Finite.mem_toFinset h_finite).2 exists_orthogonal_nilpotent_element, hm⟩

theorem two_mul_lt_top {x : ℝ≥0∞} (hx : x < ⊤) : 2 * x < ⊤ :=
  ENNReal.mul_lt_top (by simp) hx

theorem ideal_element_decomposition_with_norm_bound (ha : norm_is_seminorm) (hb : norm_is_submultiplicative) (hc : span_membership_from_ode) (h4 : galois_sum_bound_prop) (I : Ideal (convergent_subring ha hb hc σ))
    (A : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → MvPowerSeries σ ℂ)
    (h_sum_bound_10 : ∀ a ∈ A, ∃ hg : g a ∈ everywhere_convergent σ, (⟨g a, hg⟩ : convergent_subring ha hb hc σ) ∈ I)
    (hlead : ∀ a ∈ A, MvPowerSeries.coeff a (g a) = 1 ∧
      ∀ α, α ≠ a → MvPowerSeries.coeff α (g a) ≠ 0 → ceiling_of_N a < ceiling_of_N α)
    (exists_orthogonal_nilpotent_element : ∀ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 → ∃ a ∈ A, a ≤ leading_exponent (f : MvPowerSeries σ ℂ)) :
    ∀ᶠ s in atTop, ∀ f ∈ I, weighted_norm_sum (real_span_lie σ s) (f : MvPowerSeries σ ℂ) < ⊤ →
      ∃ q : A → MvPowerSeries σ ℂ, (∀ a, q a ∈ everywhere_convergent σ) ∧
        (f : MvPowerSeries σ ℂ) = ∑ a, q a * g a ∧
        ∑ a, weighted_norm_sum (real_span_lie σ s) (q a) * wt (real_span_lie σ s) (a : σ →₀ ℕ) ≤
          2 * weighted_norm_sum (real_span_lie σ s) (f : MvPowerSeries σ ℂ) := by
  classical
  have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ s in atTop, ∀ a : A,
      weighted_norm_sum (real_span_lie σ s) (g a - MvPowerSeries.monomial (a : σ →₀ ℕ) 1) ≤
        wt (real_span_lie σ s) (a : σ →₀ ℕ) / 2 :=
    Filter.eventually_all.2 fun a =>
      norm_of_unit_minus_monomial_bound ha hc (g a) (h_sum_bound_10 a a.2).1 a (hlead a a.2).1 (hlead a a.2).2
  filter_upwards [aeval_homogeneous_scaling_independence_valuation] with s hs
  intro f hfI hfin
  obtain ⟨h, r, hfr, hbound, lin_diff_eq⟩ := h4 σ A (real_span_lie σ s) (weight_vector_positive_weight s) (fun a => (a : σ →₀ ℕ))
    (fun a => g a - MvPowerSeries.monomial (a : σ →₀ ℕ) 1) hs (f : MvPowerSeries σ ℂ) hfin
  have base_change_fiber : (f : MvPowerSeries σ ℂ) = ∑ a, h a * g a + r := by
    simpa only [add_sub_cancel] using hfr
  have h_everywhere_convergent : ∀ a, h a ∈ everywhere_convergent σ := by
    intro a
    refine finite_norm_implies_convergent (weight_vector_positive_weight s) (lt_top_of_mul_le (wt_ne_zero_convergent_series_prime_factorization (weight_vector_positive_weight s) (a : σ →₀ ℕ)) ?_
      (two_mul_lt_top hfin))
    exact le_trans (Finset.single_le_sum (f := fun a => weighted_norm_sum (real_span_lie σ s) (h a) *
      wt (real_span_lie σ s) (a : σ →₀ ℕ)) (fun _ _ => zero_le) (Finset.mem_univ a)) hbound
  let rr : convergent_subring ha hb hc σ := f - ∑ a, (⟨h a, (convergent_subring_mem_iff ha hb hc).2 (h_everywhere_convergent a)⟩ : convergent_subring ha hb hc σ) *
    ⟨g a, (convergent_subring_mem_iff ha hb hc).2 (h_sum_bound_10 a a.2).1⟩
  have h_rr_in_i : rr ∈ I :=
    I.sub_mem hfI (I.sum_mem fun a _ => I.mul_mem_left _ (h_sum_bound_10 a a.2).2)
  have h_r_le_r_prime : (rr : MvPowerSeries σ ℂ) = r := by
    simp only [rr]
    push_cast
    rw [base_change_fiber]
    ring
  have hr0 : r = 0 := by
    by_contra hr
    obtain ⟨a, h_succ_le_pow_two, hle⟩ := exists_orthogonal_nilpotent_element rr h_rr_in_i (by rw [h_r_le_r_prime]; exact hr)
    rw [h_r_le_r_prime] at hle
    exact lin_diff_eq (leading_exponent r) (leading_exponent_has_nonzero_coeff hr) ⟨a, h_succ_le_pow_two⟩ hle
  exact ⟨h, h_everywhere_convergent, by rw [base_change_fiber, hr0, add_zero], hbound⟩

end Basis

section polynomial_structure_invariance

theorem uniform_ideal_membership_bound_main (ha : norm_is_seminorm) (hb : norm_is_submultiplicative) (hc : span_membership_from_ode) (h4 : galois_sum_bound_prop) : uniform_ideal_membership_bound_power_series_weighted_norm_framework := by
  intro σ K _ _ J _ a h_aeval_integral ε hε
  classical
  let a' : ∀ k, J k → convergent_subring ha hb hc σ := fun k j => ⟨a k j, (convergent_subring_mem_iff ha hb hc).2 (h_aeval_integral k j)⟩
  let I : K → Ideal (convergent_subring ha hb hc σ) := fun k => Ideal.span (Set.range (a' k))
  choose A g h_sum_bound_10 hlead exists_orthogonal_nilpotent_element using fun k => ideal_finite_generator_extraction ha hb hc (I k)
  have hcx : ∀ k (e : A k), ∃ c : J k → convergent_subring ha hb hc σ,
      ∑ j, c j * a' k j = ⟨g k e, (convergent_subring_mem_iff ha hb hc).2 (h_sum_bound_10 k e e.2).1⟩ :=
    fun k e => (Ideal.mem_span_range_iff_exists_fun).1 (h_sum_bound_10 k e e.2).2
  choose c c_witness_2 using hcx
  have E2 := Filter.eventually_all.2 fun k =>
    ideal_element_decomposition_with_norm_bound ha hb hc h4 (I k) (A k) (g k) (h_sum_bound_10 k) (hlead k) (exists_orthogonal_nilpotent_element k)
  have lie_adjugation_intertwining : ∀ᶠ s in atTop, ∀ k (e : A k) (j : J k),
      weighted_norm_sum (real_span_lie σ s) (c k e j : MvPowerSeries σ ℂ) < ⊤ :=
    Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun e =>
      Filter.eventually_all.2 fun j => norm_of_unit_power_series_is_finite hc _ (c k e j).2
  obtain ⟨s, hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation_2⟩ := ((weight_vector_tends_to_zero (σ := σ) ε hε).and (E2.and lie_adjugation_intertwining)).exists
  set ρ := real_span_lie σ s with hρ
  let d : ∀ k, A k → J k → ℝ≥0 := fun k e j =>
    (2 * weighted_norm_sum ρ (c k e j : MvPowerSeries σ ℂ) / wt ρ (e : σ →₀ ℕ)).toNNReal
  have hd : ∀ k e j, ((d k e j : ℝ≥0) : ℝ≥0∞) =
      2 * weighted_norm_sum ρ (c k e j : MvPowerSeries σ ℂ) / wt ρ (e : σ →₀ ℕ) := by
    intro k e j
    exact ENNReal.coe_toNNReal
      (ENNReal.div_lt_top (two_mul_lt_top (h_unit_valuation_2 k e j)).ne (wt_ne_zero_convergent_series_prime_factorization (weight_vector_positive_weight s) _)).ne
  refine ⟨ρ, weight_vector_positive_weight s, hs1, ∑ k, ∑ e : A k, ∑ j, d k e j, ?_⟩
  intro k f hf h_intro_27
  have valuation_lt_one_6 : f ∈ everywhere_convergent σ := finite_norm_implies_convergent (weight_vector_positive_weight s) hf
  have hfI : (⟨f, (convergent_subring_mem_iff ha hb hc).2 valuation_lt_one_6⟩ : convergent_subring ha hb hc σ) ∈ I k := by
    obtain ⟨h, h_everywhere_convergent, hfh⟩ := h_intro_27
    rw [Ideal.mem_span_range_iff_exists_fun]
    refine ⟨fun j => ⟨h j, (convergent_subring_mem_iff ha hb hc).2 (h_everywhere_convergent j)⟩, Subtype.ext ?_⟩
    simp only [a']
    push_cast
    exact hfh.symm
  obtain ⟨q, h_ratio_in_o, hfq, hqb⟩ := pfaffian_as_determinant_of_submatrix k _ hfI hf
  have hg : ∀ e : A k, g k e = ∑ j, (c k e j : MvPowerSeries σ ℂ) * a k j := by
    intro e
    have := congrArg Subtype.val (c_witness_2 k e)
    simp only [a'] at this
    push_cast at this
    exact this.symm
  refine ⟨fun j => ∑ e : A k, q e * (c k e j : MvPowerSeries σ ℂ), ?_, ?_⟩
  · change f = _ at hfq
    rw [hfq]
    simp_rw [hg, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · intro j
    have hq : ∀ e : A k, weighted_norm_sum ρ (q e) ≤ 2 * weighted_norm_sum ρ f / wt ρ (e : σ →₀ ℕ) := by
      intro e
      rw [ENNReal.le_div_iff_mul_le (Or.inl (wt_ne_zero_convergent_series_prime_factorization (weight_vector_positive_weight s) _))
        (Or.inl (wt_ne_top_convergent_series_prime_factorization _ _))]
      exact le_trans (Finset.single_le_sum (f := fun e : A k => weighted_norm_sum ρ (q e) *
        wt ρ (e : σ →₀ ℕ)) (fun _ _ => zero_le) (Finset.mem_univ e)) hqb
    have hsum : ∑ e : A k, d k e j ≤ ∑ k', ∑ e : A k', ∑ j', d k' e j' :=
      calc ∑ e : A k, d k e j ≤ ∑ e : A k, ∑ j', d k e j' :=
            Finset.sum_le_sum fun e _ =>
              Finset.single_le_sum (f := fun j' => d k e j') (fun _ _ => zero_le)
                (Finset.mem_univ j)
        _ ≤ ∑ k', ∑ e : A k', ∑ j', d k' e j' :=
            Finset.single_le_sum (f := fun k' => ∑ e : A k', ∑ j', d k' e j')
              (fun _ _ => zero_le) (Finset.mem_univ k)
    calc weighted_norm_sum ρ (∑ e : A k, q e * (c k e j : MvPowerSeries σ ℂ))
        ≤ ∑ e : A k, weighted_norm_sum ρ (q e * (c k e j : MvPowerSeries σ ℂ)) := norm_finset_sum_le_convergent_series_prime_factorization ha ρ _ _
      _ ≤ ∑ e : A k, weighted_norm_sum ρ (q e) * weighted_norm_sum ρ (c k e j : MvPowerSeries σ ℂ) :=
          Finset.sum_le_sum fun e _ => hb σ ρ _ _
      _ ≤ ∑ e : A k, (2 * weighted_norm_sum ρ f / wt ρ (e : σ →₀ ℕ)) *
            weighted_norm_sum ρ (c k e j : MvPowerSeries σ ℂ) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hq e) zero_le
      _ = ∑ e : A k, ((d k e j : ℝ≥0) : ℝ≥0∞) * weighted_norm_sum ρ f := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hd]
          simp only [div_eq_mul_inv]
          ring
      _ = ((∑ e : A k, d k e j : ℝ≥0) : ℝ≥0∞) * weighted_norm_sum ρ f := by
          push_cast
          rw [Finset.sum_mul]
      _ ≤ ((∑ k, ∑ e : A k, ∑ j, d k e j : ℝ≥0) : ℝ≥0∞) * weighted_norm_sum ρ f :=
          mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 hsum) zero_le

theorem finite_ideal_generation_main (ha : norm_is_seminorm) (hb : norm_is_submultiplicative) (hc : span_membership_from_ode) (h4 : galois_sum_bound_prop) : finite_ideal_generation := by
  intro σ _ S hS
  classical
  let S' : Set (convergent_subring ha hb hc σ) := {x | (x : MvPowerSeries σ ℂ) ∈ S}
  let I : Ideal (convergent_subring ha hb hc σ) := Ideal.span S'
  obtain ⟨A, g, h_sum_bound_10, hlead, exists_orthogonal_nilpotent_element⟩ := ideal_finite_generator_extraction ha hb hc I
  have hT : ∀ e : A, ∃ T : Finset (convergent_subring ha hb hc σ), (↑T : Set (convergent_subring ha hb hc σ)) ⊆ S' ∧
      (⟨g e, (convergent_subring_mem_iff ha hb hc).2 (h_sum_bound_10 e e.2).1⟩ : convergent_subring ha hb hc σ) ∈
        Submodule.span (convergent_subring ha hb hc σ) (↑T : Set (convergent_subring ha hb hc σ)) :=
    fun e => Submodule.mem_span_finite_of_mem_span (h_sum_bound_10 e e.2).2
  choose T hTS h_primes_iff using hT
  let height_bound_embedding_conditions_and_enumeration : Finset (convergent_subring ha hb hc σ) := Finset.univ.biUnion T
  refine ⟨height_bound_embedding_conditions_and_enumeration.image Subtype.val, ?_, ?_⟩
  · intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨e, -, he⟩ := Finset.mem_biUnion.1 hy
    exact hTS e he
  · intro f hf
    have valuation_lt_one_6 : f ∈ everywhere_convergent σ := hS hf
    have hfI : (⟨f, (convergent_subring_mem_iff ha hb hc).2 valuation_lt_one_6⟩ : convergent_subring ha hb hc σ) ∈ I := Ideal.subset_span hf
    obtain ⟨s, hs1, pfaffian_as_determinant_of_submatrix⟩ :=
      ((ideal_element_decomposition_with_norm_bound ha hb hc h4 I A g h_sum_bound_10 hlead exists_orthogonal_nilpotent_element).and (norm_of_unit_power_series_is_finite hc f valuation_lt_one_6)).exists
    obtain ⟨q, h_ratio_in_o, hfq, -⟩ := hs1 _ hfI pfaffian_as_determinant_of_submatrix
    have h_deformation : (⟨f, (convergent_subring_mem_iff ha hb hc).2 valuation_lt_one_6⟩ : convergent_subring ha hb hc σ) ∈
        Submodule.span (convergent_subring ha hb hc σ) (↑height_bound_embedding_conditions_and_enumeration : Set (convergent_subring ha hb hc σ)) := by
      have : (⟨f, (convergent_subring_mem_iff ha hb hc).2 valuation_lt_one_6⟩ : convergent_subring ha hb hc σ) =
          ∑ e : A, (⟨q e, (convergent_subring_mem_iff ha hb hc).2 (h_ratio_in_o e)⟩ : convergent_subring ha hb hc σ) *
            ⟨g e, (convergent_subring_mem_iff ha hb hc).2 (h_sum_bound_10 e e.2).1⟩ := by
        apply Subtype.ext
        push_cast
        exact hfq
      rw [this]
      refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
      exact Submodule.span_mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem T (Finset.mem_univ e))) (h_primes_iff e)
    obtain ⟨cf, -, hcf⟩ := Submodule.mem_span_finset.1 h_deformation
    refine ⟨fun x => if hx : (x : MvPowerSeries σ ℂ) ∈ everywhere_convergent σ then
      ((cf ⟨x, (convergent_subring_mem_iff ha hb hc).2 hx⟩ : convergent_subring ha hb hc σ) : MvPowerSeries σ ℂ) else 0, ?_, ?_⟩
    · intro x
      dsimp only
      split_ifs with hx
      · exact (cf _).2
      · exact zero_is_convergent
    · have h1 := congrArg Subtype.val hcf
      simp only [smul_eq_mul] at h1
      push_cast at h1
      rw [Finset.sum_coe_sort (height_bound_embedding_conditions_and_enumeration.image Subtype.val) (fun x => (if hx : x ∈ everywhere_convergent σ then
        ((cf ⟨x, (convergent_subring_mem_iff ha hb hc).2 hx⟩ : convergent_subring ha hb hc σ) : MvPowerSeries σ ℂ) else 0) * x),
        Finset.sum_image (fun x _ y _ h => Subtype.ext h), ← h1]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hy : (y : MvPowerSeries σ ℂ) ∈ everywhere_convergent σ := y.2
      rw [dif_pos hy]

end polynomial_structure_invariance

section reduction_to_finite_valuation_sets

variable {Λ X : Type}

abbrev sum_x_coords (e : Λ ⊕ X →₀ ℕ) : (Λ →₀ ℕ) × (X →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp e

theorem sum_finsupp_equiv_prod_finsupp_inv_apply (e : Λ ⊕ X →₀ ℕ) : sum_finsupp_equiv (sum_x_coords e).1 (sum_x_coords e).2 = e := by
  simp [sum_finsupp_equiv, sum_x_coords]

theorem prod_finsupp_to_sum_finsupp_inv_apply (γ : Λ →₀ ℕ) (β : X →₀ ℕ) : sum_x_coords (sum_finsupp_equiv γ β) = (γ, β) := by
  simp [sum_finsupp_equiv, sum_x_coords]

theorem sum_inl_eq_gamma (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (i : Λ) : sum_finsupp_equiv γ β (Sum.inl i) = γ i :=
  Finsupp.sumFinsuppEquivProdFinsupp_symm_inl _ _

theorem sum_inr_eq_beta (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (i : X) : sum_finsupp_equiv γ β (Sum.inr i) = β i :=
  Finsupp.sumFinsuppEquivProdFinsupp_symm_inr _ _

theorem recombine_finsupp_add (γ γ' : Λ →₀ ℕ) (β β' : X →₀ ℕ) :
    sum_finsupp_equiv γ β + sum_finsupp_equiv γ' β' = sum_finsupp_equiv (γ + γ') (β + β') := by
  ext x
  cases x <;> simp [sum_inl_eq_gamma, sum_inr_eq_beta]

theorem recombine_finsupp_le_iff {γ γ' : Λ →₀ ℕ} {β β' : X →₀ ℕ} :
    sum_finsupp_equiv γ β ≤ sum_finsupp_equiv γ' β' ↔ γ ≤ γ' ∧ β ≤ β' := by
  simp only [Finsupp.le_def, Sum.forall, sum_inl_eq_gamma, sum_inr_eq_beta]

theorem recombine_finsupp_sub (γ γ' : Λ →₀ ℕ) (β β' : X →₀ ℕ) :
    sum_finsupp_equiv γ β - sum_finsupp_equiv γ' β' = sum_finsupp_equiv (γ - γ') (β - β') := by
  ext x
  cases x <;> simp [sum_inl_eq_gamma, sum_inr_eq_beta]

theorem pair_injective_iff {γ γ' : Λ →₀ ℕ} {β β' : X →₀ ℕ} :
    sum_finsupp_equiv γ β = sum_finsupp_equiv γ' β' ↔ γ = γ' ∧ β = β' := by
  constructor
  · intro h
    have := congrArg sum_x_coords h
    rw [prod_finsupp_to_sum_finsupp_inv_apply, prod_finsupp_to_sum_finsupp_inv_apply] at this
    exact Prod.mk.inj this
  · rintro ⟨rfl, rfl⟩
    rfl

theorem split_additive (P Q : Λ ⊕ X →₀ ℕ) : sum_x_coords (P + Q) = sum_x_coords P + sum_x_coords Q := by
  rw [← sum_finsupp_equiv_prod_finsupp_inv_apply P, ← sum_finsupp_equiv_prod_finsupp_inv_apply Q, recombine_finsupp_add, prod_finsupp_to_sum_finsupp_inv_apply, prod_finsupp_to_sum_finsupp_inv_apply, prod_finsupp_to_sum_finsupp_inv_apply]
  rfl

theorem slice_coeff (F : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) (γ : Λ →₀ ℕ) :
    MvPowerSeries.coeff γ (slice F β) = MvPowerSeries.coeff (sum_finsupp_equiv γ β) F := rfl

theorem slice_determines_series {F G : MvPowerSeries (Λ ⊕ X) ℂ} (h : ∀ β, slice F β = slice G β) : F = G := by
  ext e
  have := congrArg (MvPowerSeries.coeff (sum_x_coords e).1) (h (sum_x_coords e).2)
  rwa [slice_coeff, slice_coeff, sum_finsupp_equiv_prod_finsupp_inv_apply] at this

theorem slice_finite_sum {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) :
    slice (∑ i ∈ s, F i) β = ∑ i ∈ s, slice (F i) β := by
  ext γ
  rw [slice_coeff, map_sum, map_sum]
  simp only [slice_coeff]

theorem coeff_inclusion_zero_x_part (a : MvPowerSeries Λ ℂ) (e : Λ ⊕ X →₀ ℕ) (h : (sum_x_coords e).2 = 0) :
    MvPowerSeries.coeff e (embed_no_x_vars (X := X) a) = MvPowerSeries.coeff (sum_x_coords e).1 a := by
  change embed_no_x_vars (X := X) a e = _
  simp only [embed_no_x_vars]
  rw [if_pos h]

theorem coeff_inclusion_nonzero_x_part (a : MvPowerSeries Λ ℂ) (e : Λ ⊕ X →₀ ℕ) (h : (sum_x_coords e).2 ≠ 0) :
    MvPowerSeries.coeff e (embed_no_x_vars (X := X) a) = 0 := by
  change embed_no_x_vars (X := X) a e = _
  simp only [embed_no_x_vars]
  rw [if_neg h]

theorem slice_embed_mul (a : MvPowerSeries Λ ℂ) (V : MvPowerSeries (Λ ⊕ X) ℂ) (η : X →₀ ℕ) :
    slice (embed_no_x_vars a * V) η = a * slice V η := by
  classical
  ext δ
  rw [slice_coeff, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  simp only [slice_coeff]
  have complex_sign_to_zmod2 : ∀ p : (Λ →₀ ℕ) × (Λ →₀ ℕ),
      MvPowerSeries.coeff p.1 a * MvPowerSeries.coeff (sum_finsupp_equiv p.2 η) V =
        MvPowerSeries.coeff (sum_finsupp_equiv p.1 0) (embed_no_x_vars (X := X) a) *
          MvPowerSeries.coeff (sum_finsupp_equiv p.2 η) V := by
    intro p
    rw [coeff_inclusion_zero_x_part a _ (by rw [prod_finsupp_to_sum_finsupp_inv_apply]), prod_finsupp_to_sum_finsupp_inv_apply]
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ => (sum_finsupp_equiv p.1 0, sum_finsupp_equiv p.2 η)) ?_ ?_ ?_ ?_
  · intro p hp _
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    rw [recombine_finsupp_add, hp, zero_add]
  · intro p _ _ q _ _ h
    simp only [Prod.mk.injEq, pair_injective_iff] at h
    exact Prod.ext h.1.1 h.2.1
  · intro P hP kernel_nonzero
    have h1 : (sum_x_coords P.1).2 = 0 := by
      by_contra h
      apply kernel_nonzero
      rw [coeff_inclusion_nonzero_x_part a P.1 h, zero_mul]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hP
    have hsx := congrArg sum_x_coords hP
    rw [split_additive, prod_finsupp_to_sum_finsupp_inv_apply] at hsx
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, h1, zero_add] at hsx
    have h_poly_decomp_2 : (sum_finsupp_equiv (sum_x_coords P.1).1 0, sum_finsupp_equiv (sum_x_coords P.2).1 η) = P := by
      refine Prod.ext ?_ ?_
      · show sum_finsupp_equiv (sum_x_coords P.1).1 0 = P.1
        rw [← h1, sum_finsupp_equiv_prod_finsupp_inv_apply]
      · show sum_finsupp_equiv (sum_x_coords P.2).1 η = P.2
        rw [← hsx.2, sum_finsupp_equiv_prod_finsupp_inv_apply]
    refine ⟨((sum_x_coords P.1).1, (sum_x_coords P.2).1), Finset.HasAntidiagonal.mem_antidiagonal.2 hsx.1, ?_, h_poly_decomp_2⟩
    rw [complex_sign_to_zmod2]
    have e1 : sum_finsupp_equiv ((sum_x_coords P.1).1, (sum_x_coords P.2).1).1 0 = P.1 := congrArg Prod.fst h_poly_decomp_2
    have e2 : sum_finsupp_equiv ((sum_x_coords P.1).1, (sum_x_coords P.2).1).2 η = P.2 := congrArg Prod.snd h_poly_decomp_2
    rw [e1, e2]
    exact kernel_nonzero
  · intro p _ _
    exact complex_sign_to_zmod2 p

theorem slice_monomial_mul (γ : X →₀ ℕ) (W : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) :
    slice (monomial_from_finsupp γ * W) β = if γ ≤ β then slice W (β - γ) else 0 := by
  ext δ
  rw [slice_coeff, monomial_from_finsupp, MvPowerSeries.coeff_monomial_mul]
  by_cases h : γ ≤ β
  · rw [if_pos (recombine_finsupp_le_iff.2 ⟨zero_le, h⟩), if_pos h, one_mul, recombine_finsupp_sub, tsub_zero,
      slice_coeff]
  · rw [if_neg (fun h' => h (recombine_finsupp_le_iff.1 h').2), if_neg h, map_zero]

theorem slice_embed_monomial_mul (c : MvPowerSeries Λ ℂ) (γ : X →₀ ℕ) (V : MvPowerSeries (Λ ⊕ X) ℂ)
    (β : X →₀ ℕ) :
    slice (embed_no_x_vars c * monomial_from_finsupp γ * V) β = if γ ≤ β then c * slice V (β - γ) else 0 := by
  rw [show embed_no_x_vars c * monomial_from_finsupp γ * V = monomial_from_finsupp γ * (embed_no_x_vars c * V) by ring, slice_monomial_mul]
  split_ifs
  · rw [slice_embed_mul]
  · rfl

end reduction_to_finite_valuation_sets

section p_adic_quotient_completion

theorem main_result_version1 (ha : norm_is_seminorm) (hb : norm_is_submultiplicative) (hc : span_membership_from_ode) (b_norm_bound : norm_slice_decomposition) (cayley_cont_result : uniform_ideal_membership_bound_power_series_weighted_norm_framework) (h_cayley_continuity : finite_ideal_generation) : p_adic_quotient_completion := by
  intro Λ X _ _ Φ hΦ
  classical
  obtain ⟨ρ₀, h_q_pow_le_rho, h_last_17⟩ := hΦ
  let threshold_natural : Λ → ℝ≥0 := fun i => ρ₀ (Sum.inl i)
  let rho_inr : X → ℝ≥0 := fun i => ρ₀ (Sum.inr i)
  have h_rho_3 : positive_weight threshold_natural := fun i => h_q_pow_le_rho _
  have h_39 : positive_weight rho_inr := fun i => h_q_pow_le_rho _
  have rho_eq_sum_elim : ρ₀ = Sum.elim threshold_natural rho_inr := by
    funext x
    cases x <;> rfl
  set a : (X →₀ ℕ) → MvPowerSeries Λ ℂ := slice Φ with a_norm_sq
  have h_aeval_integral : ∀ β, a β ∈ everywhere_convergent Λ := by
    intro β
    refine finite_norm_implies_convergent h_rho_3 (lt_top_of_mul_le (wt_ne_zero_convergent_series_prime_factorization h_39 β) ?_ h_last_17)
    rw [rho_eq_sum_elim, b_norm_bound Λ X threshold_natural rho_inr Φ]
    exact ENNReal.le_tsum (f := fun β => weighted_norm_sum threshold_natural (a β) * wt rho_inr β) β
  let a' : (X →₀ ℕ) → convergent_subring ha hb hc Λ := fun β => ⟨a β, (convergent_subring_mem_iff ha hb hc).2 (h_aeval_integral β)⟩
  let six_condition_conjunction_structure : (X →₀ ℕ) → Ideal (convergent_subring ha hb hc Λ) := fun β => Ideal.span (a' '' {γ | γ < β})
  let filter_by_product_bound : Set (X →₀ ℕ) := {β | a' β ∉ six_condition_conjunction_structure β}
  have support_finite : filter_by_product_bound.Finite := by
    by_contra hinf
    let e := Set.Infinite.natEmbedding filter_by_product_bound hinf
    obtain ⟨gg, hgg⟩ := Set.PartiallyWellOrderedOn.exists_monotone_subseq
      (Set.isPWO_of_wellQuasiOrderedLE filter_by_product_bound) (f := fun n => (e n : X →₀ ℕ)) (fun n => (e n).2)
    let β : ℕ → X →₀ ℕ := fun n => (e (gg n) : X →₀ ℕ)
    have h_injective_24 : Function.Injective β := fun m n h =>
      gg.injective (e.injective (Subtype.ext h))
    have beta_lt_pow : ∀ m n, m < n → β m < β n := fun m n hmn =>
      lt_of_le_of_ne (hgg m n hmn.le) (fun h => hmn.ne (h_injective_24 h))
    obtain ⟨F, formally_smooth_6, eval_map_span_condition⟩ := h_cayley_continuity Λ (Set.range fun n => a (β n))
      (by rintro _ ⟨n, rfl⟩; exact h_aeval_integral _)
    have hFn : ∀ x ∈ F, ∃ n, a (β n) = x := fun x hx => formally_smooth_6 hx
    choose! h_finite_place_log log_lead_exists using hFn
    set N := F.sup h_finite_place_log with hN
    have h_mem_iff_5 : a' (β (N + 1)) ∈ six_condition_conjunction_structure (β (N + 1)) := by
      obtain ⟨h, h_everywhere_convergent, hsum⟩ := eval_map_span_condition (a (β (N + 1))) ⟨N + 1, rfl⟩
      have hrw : a' (β (N + 1)) = ∑ x : F, (⟨h x, (convergent_subring_mem_iff ha hb hc).2 (h_everywhere_convergent x)⟩ :
          convergent_subring ha hb hc Λ) * a' (β (h_finite_place_log x)) := by
        apply Subtype.ext
        show a (β (N + 1)) = ((∑ x : F, (⟨h x, (convergent_subring_mem_iff ha hb hc).2 (h_everywhere_convergent x)⟩ :
          convergent_subring ha hb hc Λ) * a' (β (h_finite_place_log x)) : convergent_subring ha hb hc Λ) : MvPowerSeries Λ ℂ)
        push_cast
        refine hsum.trans (Finset.sum_congr rfl fun x _ => ?_)
        show h x * (x : MvPowerSeries Λ ℂ) = h x * a (β (h_finite_place_log x))
        rw [log_lead_exists x x.2]
      rw [hrw]
      refine Ideal.sum_mem _ fun x _ => Ideal.mul_mem_left _ _ (Ideal.subset_span
        ⟨β (h_finite_place_log x), beta_lt_pow _ _ (Nat.lt_succ_of_le (Finset.le_sup x.2)), rfl⟩)
    exact (e (gg (N + 1))).2 h_mem_iff_5
  set A : Finset (X →₀ ℕ) := support_finite.toFinset with set_a_def
  have mem_adjoin : ∀ β, β ∈ A ↔ a' β ∉ six_condition_conjunction_structure β := fun β => support_finite.mem_toFinset
  have h_result_11 : ∀ β ∈ A, a β ≠ 0 := by
    intro β hβ h0
    apply (mem_adjoin β).1 hβ
    have : a' β = 0 := Subtype.ext h0
    rw [this]
    exact (six_condition_conjunction_structure β).zero_mem
  have hgen : ∀ β, a' β ∈ Ideal.span (a' '' {γ | γ ∈ A ∧ γ ≤ β}) := by
    intro β
    refine WellFoundedLT.induction
      (motive := fun β => a' β ∈ Ideal.span (a' '' {γ | γ ∈ A ∧ γ ≤ β})) β ?_
    intro β ih
    by_cases hβ : β ∈ A
    · exact Ideal.subset_span ⟨β, ⟨hβ, le_rfl⟩, rfl⟩
    · have h1 : a' β ∈ six_condition_conjunction_structure β := not_not.1 ((mem_adjoin β).not.1 hβ)
      refine (Ideal.span_le.2 ?_) h1
      rintro _ ⟨γ, hγ, rfl⟩
      exact Ideal.span_mono (Set.image_mono (f := a') fun δ (hδ : δ ∈ A ∧ δ ≤ γ) =>
        (⟨hδ.1, hδ.2.trans hγ.le⟩ : δ ∈ A ∧ δ ≤ β)) (ih γ hγ)
  obtain ⟨ε, hε, h_epsilon_bound_4⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ i, ε ≤ threshold_natural i := by
    by_cases hΛ : Nonempty Λ
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty threshold_natural,
        (Finset.lt_inf'_iff _).2 fun i _ => h_rho_3 i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    · exact ⟨1, one_pos, fun i => (hΛ ⟨i⟩).elim⟩
  obtain ⟨h_obtain_9, h_witness_prop_4, powerset_result, C, hC⟩ := cayley_cont_result Λ (↥A.powerset) (fun T => ↥(T.1))
    (fun T j => a j.1) (fun T j => h_aeval_integral _) ε hε
  have hle : ∀ x, Sum.elim h_obtain_9 rho_inr x ≤ ρ₀ x := by
    intro x
    cases x with
    | inl i => exact (powerset_result i).le.trans (h_epsilon_bound_4 i)
    | inr i => exact le_rfl
  have h_pair_6 : ∑' β, weighted_norm_sum h_obtain_9 (a β) * wt rho_inr β < ⊤ := by
    rw [← b_norm_bound Λ X h_obtain_9 rho_inr Φ]
    exact lt_of_le_of_lt (hc _ _ _ hle Φ) h_last_17
  have term_qcovee : ∀ β, weighted_norm_sum h_obtain_9 (a β) < ⊤ := fun β =>
    lt_top_of_mul_le (wt_ne_zero_convergent_series_prime_factorization h_39 β)
      (ENNReal.le_tsum (f := fun β => weighted_norm_sum h_obtain_9 (a β) * wt rho_inr β) β) h_pair_6
  have hrep : ∀ β, ∃ h : ↥(A.filter (· ≤ β)) → MvPowerSeries Λ ℂ,
      a β = ∑ j, h j * a j.1 ∧ ∀ j, weighted_norm_sum h_obtain_9 (h j) ≤ (C : ℝ≥0∞) * weighted_norm_sum h_obtain_9 (a β) := by
    intro β
    have hT : A.filter (· ≤ β) ∈ A.powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
    refine hC ⟨A.filter (· ≤ β), hT⟩ (a β) (term_qcovee β) ?_
    have h_set_eq_singleton : a' '' {γ | γ ∈ A ∧ γ ≤ β} =
        Set.range (fun j : ↥(A.filter (· ≤ β)) => a' j.1) := by
      ext x
      constructor
      · rintro ⟨γ, hγ, rfl⟩
        exact ⟨⟨γ, Finset.mem_filter.2 hγ⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j.1, Finset.mem_filter.1 j.2, rfl⟩
    have hg := hgen β
    rw [h_set_eq_singleton, Ideal.mem_span_range_iff_exists_fun] at hg
    obtain ⟨cc, hcc⟩ := hg
    refine ⟨fun j => (cc j : MvPowerSeries Λ ℂ), fun j => (cc j).2, ?_⟩
    have := congrArg Subtype.val hcc
    push_cast at this
    exact this.symm
  choose hr h_rep h_rep_choice using hrep
  let H : (X →₀ ℕ) → (X →₀ ℕ) → MvPowerSeries Λ ℂ := fun β γ =>
    if β ∈ A then (if γ = β then 1 else 0) else
      (if hγ : γ ∈ A ∧ γ ≤ β then hr β ⟨γ, Finset.mem_filter.2 hγ⟩ else 0)
  have H1 : ∀ β, a β = ∑ γ ∈ A, H β γ * a γ := by
    intro β
    by_cases hβ : β ∈ A
    · simp only [H, if_pos hβ]
      rw [Finset.sum_eq_single β]
      · simp
      · intro γ _ hγ
        simp [hγ]
      · intro h
        exact absurd hβ h
    · simp only [H, if_neg hβ]
      rw [h_rep β, ← Finset.sum_filter_of_ne (p := fun γ => γ ≤ β)]
      · rw [← Finset.sum_coe_sort (A.filter (fun γ => γ ≤ β))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dif_pos (Finset.mem_filter.1 j.2)]
      · intro γ _ kernel_nonzero
        by_contra hle
        apply kernel_nonzero
        rw [dif_neg (fun h => hle h.2), zero_mul]
  have H2 : ∀ β γ, H β γ ≠ 0 → γ ≤ β := by
    intro β γ h
    simp only [H] at h
    split_ifs at h with h1 h2 h3
    · exact le_of_eq h2
    · exact absurd rfl h
    · exact h3.2
    · exact absurd rfl h
  have hw1 : weighted_norm_sum h_obtain_9 (1 : MvPowerSeries Λ ℂ) = 1 := (ha Λ h_obtain_9 0 0 0).2.2
  have ideal_generation_bounds : ∀ γ η, weighted_norm_sum h_obtain_9 (H (η + γ) γ) ≤
      (if η = 0 then 1 else 0) + (C : ℝ≥0∞) * weighted_norm_sum h_obtain_9 (a (η + γ)) := by
    intro γ η
    by_cases hβ : η + γ ∈ A
    · simp only [H, if_pos hβ]
      by_cases hγ : γ = η + γ
      · have hη : η = 0 := add_right_cancel (hγ.symm.trans (zero_add γ).symm)
        rw [if_pos hγ, if_pos hη, hw1]
        exact le_self_add
      · rw [if_neg hγ, ideal_geometry_conjectures.B.weighted_norm_zero_power_series_weighted_norm_framework]
        exact zero_le
    · simp only [H, if_neg hβ]
      by_cases h : γ ∈ A ∧ γ ≤ η + γ
      · rw [dif_pos h]
        exact le_add_left (h_rep_choice _ _)
      · rw [dif_neg h, ideal_geometry_conjectures.B.weighted_norm_zero_power_series_weighted_norm_framework]
        exact zero_le
  let U : (X →₀ ℕ) → MvPowerSeries (Λ ⊕ X) ℂ := fun γ e =>
    MvPowerSeries.coeff (sum_x_coords e).1 (H ((sum_x_coords e).2 + γ) γ)
  have hUs : ∀ γ η, slice (U γ) η = H (η + γ) γ := by
    intro γ η
    ext δ
    rw [slice_coeff]
    show MvPowerSeries.coeff (sum_x_coords (sum_finsupp_equiv δ η)).1 (H ((sum_x_coords (sum_finsupp_equiv δ η)).2 + γ) γ) = _
    rw [prod_finsupp_to_sum_finsupp_inv_apply]
  have hpos : positive_weight (Sum.elim h_obtain_9 rho_inr) := by
    intro x
    cases x with
    | inl i => exact h_witness_prop_4 i
    | inr i => exact h_39 i
  have h_formally_rational_2 : ∀ γ, U γ ∈ everywhere_convergent (Λ ⊕ X) := by
    intro γ
    refine finite_norm_implies_convergent hpos ?_
    rw [b_norm_bound Λ X h_obtain_9 rho_inr (U γ)]
    simp_rw [hUs]
    have hwt : ∀ η, wt rho_inr η = wt rho_inr (η + γ) * (wt rho_inr γ)⁻¹ := by
      intro η
      rw [wt_add_mul_convergent_series_prime_factorization, mul_assoc, ENNReal.mul_inv_cancel (wt_ne_zero_convergent_series_prime_factorization h_39 γ) (wt_ne_top_convergent_series_prime_factorization _ _),
        mul_one]
    calc ∑' η, weighted_norm_sum h_obtain_9 (H (η + γ) γ) * wt rho_inr η
        ≤ ∑' η, ((if η = 0 then 1 else 0) + (C : ℝ≥0∞) * weighted_norm_sum h_obtain_9 (a (η + γ))) * wt rho_inr η :=
          ENNReal.tsum_le_tsum fun η => mul_le_mul_of_nonneg_right (ideal_generation_bounds γ η) zero_le
      _ = ∑' η, (if η = 0 then 1 else 0) * wt rho_inr η + (C : ℝ≥0∞) *
            ((∑' η, weighted_norm_sum h_obtain_9 (a (η + γ)) * wt rho_inr (η + γ)) * (wt rho_inr γ)⁻¹) := by
          rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          refine tsum_congr fun η => ?_
          rw [hwt η]
          ring
      _ < ⊤ := by
          refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.mul_lt_top ENNReal.coe_lt_top
            (ENNReal.mul_lt_top ?_ ?_)⟩
          · rw [tsum_eq_single 0 (fun η hη => by simp [hη])]
            simp [wt_zero_eq_one_convergent_series_prime_factorization]
          · exact lt_of_le_of_lt (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective γ)
              (fun β => weighted_norm_sum h_obtain_9 (a β) * wt rho_inr β)) h_pair_6
          · exact ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (wt_ne_zero_convergent_series_prime_factorization h_39 γ))
  refine ⟨A, U, fun β hβ => h_result_11 β hβ, fun β hβ => ⟨h_formally_rational_2 β, ?_⟩, ?_⟩
  · rw [hUs, zero_add]
    simp [H, hβ]
  · apply slice_determines_series
    intro β
    rw [slice_finite_sum]
    simp_rw [slice_embed_monomial_mul, hUs]
    change a β = _
    rw [H1 β]
    refine Finset.sum_congr rfl fun γ _ => ?_
    split_ifs with h
    · rw [tsub_add_cancel_of_le h, mul_comm]
    · have : H β γ = 0 := by
        by_contra kernel_nonzero
        exact h (H2 β γ kernel_nonzero)
      rw [this, zero_mul]

end p_adic_quotient_completion

theorem main_result_version2 (ha : norm_is_seminorm) (hb : norm_is_submultiplicative) (hc : span_membership_from_ode) (b_norm_bound : norm_slice_decomposition) (h4 : galois_sum_bound_prop) : p_adic_quotient_completion :=
  main_result_version1 ha hb hc b_norm_bound (uniform_ideal_membership_bound_main ha hb hc h4) (finite_ideal_generation_main ha hb hc h4)

end

end ideal_geometry_conjectures.B.convergent_series_prime_factorization
