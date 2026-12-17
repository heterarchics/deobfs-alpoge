import Mathlib
import Proofs.weighted_norm_convergence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.B.weighted_norm_multilinear_series

open scoped NNReal ENNReal Topology
open Filter ideal_geometry_conjectures.B

noncomputable section

theorem wt_ne_top_weighted_norm_multilinear_series {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) : wt ρ α ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem wt_const_ne_zero {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (hρ : positive_weight ρ) (α : σ →₀ ℕ) :
    wt ρ α ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (hρ i).ne')

theorem linear_form_eval_zero {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : wt ρ 0 = 1 := by
  simp [wt]

theorem weight_mult_additive {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) :
    wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp [wt, pow_add, Finset.prod_mul_distrib]

theorem wt_monotone {σ : Type} [Fintype σ] (ρ ρ' : σ → ℝ≥0) (h : ∀ i, ρ i ≤ ρ' i) (α : σ →₀ ℕ) :
    wt ρ α ≤ wt ρ' α :=
  Finset.prod_le_prod' fun i _ => pow_le_pow_left' (ENNReal.coe_le_coe.mpr (h i)) _

theorem nndm_norm_tsum_le_tsum_nndm {ι : Type} (g : ι → ℂ) :
    (‖∑' i, g i‖₊ : ℝ≥0∞) ≤ ∑' i, (‖g i‖₊ : ℝ≥0∞) := by
  by_cases h : Summable (fun i => ‖g i‖₊)
  · rw [← ENNReal.coe_tsum h]
    exact ENNReal.coe_le_coe.mpr (nnnorm_tsum_le h)
  · have h2 : ∑' i, (‖g i‖₊ : ℝ≥0∞) = ⊤ := by
      by_contra h'
      exact h (ENNReal.tsum_coe_ne_top_iff_summable.mp h')
    rw [h2]
    exact le_top

theorem tsum_mul_tsum_eq_antidiagonal_tsum {A : Type} [AddCommMonoid A] [Finset.HasAntidiagonal A] (F G : A → ℝ≥0∞) :
    (∑' a, F a) * (∑' b, G b) = ∑' n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F p.1 * G p.2 := by
  calc (∑' a, F a) * (∑' b, G b) = ∑' a, ∑' b, F a * G b := by
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun a => ENNReal.tsum_mul_left.symm
    _ = ∑' p : A × A, F p.1 * G p.2 := (ENNReal.tsum_prod (f := fun a b => F a * G b)).symm
    _ = ∑' x : (Σ n : A, Finset.HasAntidiagonal.antidiagonal n), F (x.2 : A × A).1 * G (x.2 : A × A).2 :=
        (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
          (fun p : A × A => F p.1 * G p.2)).symm
    _ = ∑' n, ∑' p : Finset.HasAntidiagonal.antidiagonal n, F (p : A × A).1 * G (p : A × A).2 :=
        ENNReal.tsum_sigma'
          (fun x : (Σ n : A, Finset.HasAntidiagonal.antidiagonal n) => F (x.2 : A × A).1 * G (x.2 : A × A).2)
    _ = _ := tsum_congr fun n =>
        Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal n) (fun p : A × A => F p.1 * G p.2)

theorem weighted_norm_is_seminorm : ideal_geometry_conjectures.B.norm_is_seminorm := by
  intro σ _ ρ f g c
  refine ⟨?_, ?_, ?_⟩
  · unfold weighted_norm_sum
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun α => ?_
    rw [← add_mul, map_add]
    gcongr
    rw [← ENNReal.coe_add]
    exact ENNReal.coe_le_coe.mpr (nnnorm_add_le _ _)
  · unfold weighted_norm_sum
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun α => ?_
    rw [MvPowerSeries.coeff_smul, nnnorm_mul, ENNReal.coe_mul, mul_assoc]
  · classical
    unfold weighted_norm_sum
    rw [tsum_eq_single 0]
    · simp [MvPowerSeries.coeff_one, linear_form_eval_zero]
    · intro α hα
      simp [MvPowerSeries.coeff_one, hα]

theorem weighted_norm_is_submultiplicative : ideal_geometry_conjectures.B.norm_is_submultiplicative := by
  intro σ _ ρ f g
  classical
  unfold weighted_norm_sum
  rw [tsum_mul_tsum_eq_antidiagonal_tsum]
  refine ENNReal.tsum_le_tsum fun α => ?_
  rw [MvPowerSeries.coeff_mul]
  calc (‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g‖₊ :
          ℝ≥0∞) * wt ρ α
      ≤ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
          (‖MvPowerSeries.coeff p.1 f‖₊ : ℝ≥0∞) * ‖MvPowerSeries.coeff p.2 g‖₊) * wt ρ α := by
        gcongr
        refine le_trans (ENNReal.coe_le_coe.mpr (nnnorm_sum_le _ _)) ?_
        rw [ENNReal.ofNNReal_finsetSum]
        refine Finset.sum_le_sum fun p _ => ?_
        rw [nnnorm_mul, ENNReal.coe_mul]
    _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [← hp, weight_mult_additive]
        ring

theorem weighted_norm_monotone_in_weights : ideal_geometry_conjectures.B.span_membership_from_ode := by
  intro σ _ ρ ρ' h f
  refine ENNReal.tsum_le_tsum fun α => ?_
  gcongr
  exact wt_monotone ρ ρ' h α

theorem weighted_norm_completeness_condition : ideal_geometry_conjectures.B.norm_completeness_condition := by
  intro σ _ ρ hρ F hF
  have hα : ∀ α, Summable (fun k => ‖MvPowerSeries.coeff α (F k)‖₊) := by
    intro α
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    intro htop
    have h1 : ∑' k, (‖MvPowerSeries.coeff α (F k)‖₊ : ℝ≥0∞) * wt ρ α ≤ ∑' k, weighted_norm_sum ρ (F k) :=
      ENNReal.tsum_le_tsum fun k =>
        ENNReal.le_tsum (f := fun β => (‖MvPowerSeries.coeff β (F k)‖₊ : ℝ≥0∞) * wt ρ β) α
    rw [ENNReal.tsum_mul_right, htop, ENNReal.top_mul (wt_const_ne_zero ρ hρ α)] at h1
    exact absurd (lt_of_le_of_lt h1 hF) (lt_irrefl _)
  refine ⟨fun α => ∑' k, MvPowerSeries.coeff α (F k), fun α => ?_, ?_⟩
  · exact (Summable.of_nnnorm (hα α)).hasSum
  · unfold weighted_norm_sum
    calc _ ≤ ∑' α, ∑' k, (‖MvPowerSeries.coeff α (F k)‖₊ : ℝ≥0∞) * wt ρ α := by
          refine ENNReal.tsum_le_tsum fun α => ?_
          rw [ENNReal.tsum_mul_right]
          gcongr
          exact nndm_norm_tsum_le_tsum_nndm (fun k => MvPowerSeries.coeff α (F k))
      _ = _ := ENNReal.tsum_comm

theorem norm_pow_le_pow_norm_weighted_norm_multilinear_series {A : Type} [NormedRing A] (h1 : ‖(1 : A)‖ ≤ 1) (a : A) (n : ℕ) :
    ‖a ^ n‖ ≤ ‖a‖ ^ n := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

theorem norm_finset_prod_le_prod_norm_weighted_norm_multilinear_series {A : Type} [NormedCommRing A] (h1 : ‖(1 : A)‖ ≤ 1) {ι : Type}
    (s : Finset ι) (a : ι → A) : ‖∏ i ∈ s, a i‖ ≤ ∏ i ∈ s, ‖a i‖ := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using h1
  · intro i s hi ih
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

theorem monomial_map_additive {σ : Type} [Fintype σ] {A : Type} [CommMonoid A] (x : σ → A) (a b : σ →₀ ℕ) :
    monomial_product_monomial_span_quadratic_relation x (a + b) = monomial_product_monomial_span_quadratic_relation x a * monomial_product_monomial_span_quadratic_relation x b := by
  simp [monomial_product_monomial_span_quadratic_relation, pow_add, Finset.prod_mul_distrib]

theorem monomial_map_norm_bound {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A] (h1 : ‖(1 : A)‖ ≤ 1)
    (ρ : σ → ℝ≥0) (y : σ → A) (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) (α : σ →₀ ℕ) :
    ‖monomial_product_monomial_span_quadratic_relation y α‖ ≤ (wt ρ α).toReal := by
  unfold monomial_product_monomial_span_quadratic_relation wt
  rw [ENNReal.toReal_prod]
  refine le_trans (norm_finset_prod_le_prod_norm_weighted_norm_multilinear_series h1 _ _)
    (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_)
  rw [ENNReal.toReal_pow, ENNReal.coe_toReal]
  exact le_trans (norm_pow_le_pow_norm_weighted_norm_multilinear_series h1 _ _) (pow_le_pow_left₀ (norm_nonneg _) (hy i) _)

theorem coeff_smul_monomial_norm_bound {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A]
    (h1 : ‖(1 : A)‖ ≤ 1) (ρ : σ → ℝ≥0) (y : σ → A) (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ))
    (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    ‖MvPowerSeries.coeff α f • monomial_product_monomial_span_quadratic_relation y α‖ ≤
      ((‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm]
  exact le_trans (norm_smul_le _ _)
    (mul_le_mul_of_nonneg_left (monomial_map_norm_bound h1 ρ y hy α) (norm_nonneg _))

theorem summable_coeff_smul_monomial {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A]
    [NormedAlgebra ℂ A] (h1 : ‖(1 : A)‖ ≤ 1) (ρ : σ → ℝ≥0) (y : σ → A)
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) (f : MvPowerSeries σ ℂ) (hf : f ∈ convergent_at_weight ρ) :
    Summable (fun α => ‖MvPowerSeries.coeff α f • monomial_product_monomial_span_quadratic_relation y α‖) := by
  have hf' : weighted_norm_sum ρ f < ⊤ := hf
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (coeff_smul_monomial_norm_bound h1 ρ y hy f)
    (ENNReal.summable_toReal (ne_of_lt hf'))

theorem monomial_map_is_monoid_hom : ideal_geometry_conjectures.B.evaluation_is_algebra_homomorphism := by
  intro σ _ A _ _ _ h1 ρ y hy f hf g hg
  classical
  have hf' : weighted_norm_sum ρ f < ⊤ := hf
  have submodule_bounded_integer_generator := summable_coeff_smul_monomial h1 ρ y hy f hf
  have hng := summable_coeff_smul_monomial h1 ρ y hy g hg
  have approximation_bound_transfer := submodule_bounded_integer_generator.of_norm
  have hsg := hng.of_norm
  refine ⟨approximation_bound_transfer.hasSum, ?_, ?_, ?_, ?_, ?_⟩
  · refine tsum_of_norm_bounded ?_ (coeff_smul_monomial_norm_bound h1 ρ y hy f)
    unfold weighted_norm_sum
    rw [ENNReal.tsum_toReal_eq (fun α => ENNReal.mul_ne_top ENNReal.coe_ne_top (wt_ne_top_weighted_norm_multilinear_series ρ α))]
    exact (ENNReal.summable_toReal (ne_of_lt hf')).hasSum
  · unfold eval_general
    rw [← approximation_bound_transfer.tsum_add hsg]
    exact tsum_congr fun α => by rw [map_add, add_smul]
  · have hfg := summable_mul_of_summable_norm submodule_bounded_integer_generator hng
    unfold eval_general
    rw [approximation_bound_transfer.tsum_mul_tsum_eq_tsum_sum_antidiagonal hsg hfg]
    refine tsum_congr fun α => ?_
    rw [MvPowerSeries.coeff_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [smul_mul_smul_comm, ← monomial_map_additive, hp]
  · unfold eval_general
    rw [tsum_eq_single 0]
    · simp [MvPowerSeries.coeff_one, monomial_product_monomial_span_quadratic_relation]
    · intro α hα
      simp [MvPowerSeries.coeff_one, hα]
  · intro c
    unfold eval_general
    rw [← approximation_bound_transfer.tsum_const_smul c]
    exact tsum_congr fun α => by rw [MvPowerSeries.coeff_smul, mul_smul]


def homogeneous_independent_count_bound {σ : Type} (z : Σ n : ℕ, (Fin n → σ)) : σ →₀ ℕ := ∑ k, Finsupp.single (z.2 k) 1

theorem monomial_map_of_tuple {σ : Type} [Fintype σ] {A : Type} [CommMonoid A] (x : σ → A)
    (z : Σ n : ℕ, (Fin n → σ)) : monomial_product_monomial_span_quadratic_relation x (homogeneous_independent_count_bound z) = ∏ k, x (z.2 k) := by
  classical
  unfold monomial_product_monomial_span_quadratic_relation homogeneous_independent_count_bound
  have h : ∀ i, x i ^ (∑ k, Finsupp.single (z.2 k) 1) i =
      ∏ k, x i ^ (Finsupp.single (z.2 k) 1 i) := by
    intro i
    rw [Finsupp.finsetSum_apply, Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [Finsupp.single_apply, pow_ite]

theorem weight_of_tuple_const {σ : Type} [Fintype σ] (s : ℝ≥0) (z : Σ n : ℕ, (Fin n → σ)) :
    wt (fun _ => s) (homogeneous_independent_count_bound z) = (s : ℝ≥0∞) ^ z.1 := by
  have h : wt (fun _ => s) (homogeneous_independent_count_bound z) = monomial_product_monomial_span_quadratic_relation (fun _ : σ => (s : ℝ≥0∞)) (homogeneous_independent_count_bound z) := rfl
  rw [h, monomial_map_of_tuple, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem finsupp_of_tuple_append {σ : Type} {n m : ℕ} (u : Fin n → σ) (v : Fin m → σ) :
    homogeneous_independent_count_bound ⟨n + m, Fin.append u v⟩ = homogeneous_independent_count_bound ⟨n, u⟩ + homogeneous_independent_count_bound ⟨m, v⟩ := by
  simp [homogeneous_independent_count_bound, Fin.sum_univ_add]

theorem preimage_of_generated_element {σ : Type} (α : σ →₀ ℕ) : ∃ z : (Σ n : ℕ, (Fin n → σ)), homogeneous_independent_count_bound z = α := by
  refine Finsupp.induction α ⟨⟨0, Fin.elim0⟩, by simp [homogeneous_independent_count_bound]⟩ ?_
  intro a b f _ _ ih
  obtain ⟨⟨m, v⟩, ratio_le_sum_cross⟩ := ih
  refine ⟨⟨b + m, Fin.append (fun _ : Fin b => a) v⟩, ?_⟩
  rw [finsupp_of_tuple_append, ratio_le_sum_cross]
  congr 1
  simp [homogeneous_independent_count_bound]

def tuple_of_finsupp {σ : Type} (α : σ →₀ ℕ) : Σ n : ℕ, (Fin n → σ) := Classical.choose (preimage_of_generated_element α)

theorem finsupp_of_tuple_of_finsupp {σ : Type} (α : σ →₀ ℕ) : homogeneous_independent_count_bound (tuple_of_finsupp α) = α :=
  Classical.choose_spec (preimage_of_generated_element α)

open Classical in
def coeff_on_tuple {σ : Type} (f : MvPowerSeries σ ℂ) (z : Σ n : ℕ, (Fin n → σ)) : ℂ :=
  if z = tuple_of_finsupp (homogeneous_independent_count_bound z) then MvPowerSeries.coeff (homogeneous_independent_count_bound z) f else 0

theorem coeff_on_tuple_noncanonical_zero {σ : Type} (f : MvPowerSeries σ ℂ) (z : Σ n : ℕ, (Fin n → σ))
    (hz : z ≠ tuple_of_finsupp (homogeneous_independent_count_bound z)) : coeff_on_tuple f z = 0 := by
  unfold coeff_on_tuple
  exact if_neg hz

theorem coeff_on_tuple_canonical {σ : Type} (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    coeff_on_tuple f (tuple_of_finsupp α) = MvPowerSeries.coeff α f := by
  unfold coeff_on_tuple
  rw [finsupp_of_tuple_of_finsupp, if_pos rfl]

theorem tsum_fiber_eq_canonical {σ : Type} {M : Type} [AddCommMonoid M] [TopologicalSpace M]
    (G : (Σ n : ℕ, (Fin n → σ)) → M) (r : (σ →₀ ℕ) → (Σ n : ℕ, (Fin n → σ)))
    (hr : ∀ α, homogeneous_independent_count_bound (r α) = α) (hG : ∀ z, z ≠ r (homogeneous_independent_count_bound z) → G z = 0) (α : σ →₀ ℕ) :
    ∑' b : ↥(homogeneous_independent_count_bound ⁻¹' ({α} : Set (σ →₀ ℕ))), G b = G (r α) := by
  rw [tsum_eq_single (⟨r α, hr α⟩ : ↥(homogeneous_independent_count_bound ⁻¹' ({α} : Set (σ →₀ ℕ))))]
  intro b hb
  apply hG
  intro h
  apply hb
  have hb' : homogeneous_independent_count_bound (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
  apply Subtype.ext
  rw [h, hb']

theorem tsum_finsupp_fiber_decomposition {σ : Type} (G : (Σ n : ℕ, (Fin n → σ)) → ℝ≥0∞) :
    ∑' z, G z = ∑' α : σ →₀ ℕ, ∑' b : ↥(homogeneous_independent_count_bound ⁻¹' ({α} : Set (σ →₀ ℕ))), G b := by
  calc ∑' z, G z = ∑' y : (Σ α : σ →₀ ℕ, ↥(homogeneous_independent_count_bound ⁻¹' ({α} : Set (σ →₀ ℕ)))),
        G (Equiv.sigmaPreimageEquiv homogeneous_independent_count_bound y) := ((Equiv.sigmaPreimageEquiv homogeneous_independent_count_bound).tsum_eq G).symm
    _ = _ := ENNReal.tsum_sigma' _

theorem summable_iff_enorm_tsum_ne_top {ι : Type} (g : ι → ℂ) (s : ℝ≥0) (d : ι → ℕ) :
    ∑' i, (‖g i‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ d i ≠ ⊤ ↔ Summable (fun i => ‖g i‖ * (s : ℝ) ^ d i) := by
  have h1 : (fun i => (‖g i‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ d i) =
      fun i => ((‖g i‖₊ * s ^ d i : ℝ≥0) : ℝ≥0∞) := by
    funext i
    simp
  have h2 : (fun i => ‖g i‖ * (s : ℝ) ^ d i) = fun i => ((‖g i‖₊ * s ^ d i : ℝ≥0) : ℝ) := by
    funext i
    simp
  rw [h1, h2, ENNReal.tsum_coe_ne_top_iff_summable, NNReal.summable_coe]

theorem parametrized_family_existence {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (s : ℝ≥0)
    (hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖c z‖ * (s : ℝ) ^ z.1))
    (x : σ → ℂ) (hx : ∀ i, ‖x i‖ ≤ (s : ℝ)) :
    ∑' α : σ →₀ ℕ, (∑' b : ↥(homogeneous_independent_count_bound ⁻¹' ({α} : Set (σ →₀ ℕ))), c b) • monomial_product_monomial_span_quadratic_relation x α
      = ∑' n : ℕ, ∑ w : Fin n → σ, c ⟨n, w⟩ * ∏ k, x (w k) := by
  have hF : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => c z * ∏ k, x (z.2 k)) := by
    refine Summable.of_norm_bounded hc fun z => ?_
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ∏ k, ‖x (z.2 k)‖ ≤ ∏ _k : Fin z.1, (s : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => hx _
      _ = (s : ℝ) ^ z.1 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ∑' α : σ →₀ ℕ, (∑' b : ↥(homogeneous_independent_count_bound ⁻¹' ({α} : Set (σ →₀ ℕ))), c b) • monomial_product_monomial_span_quadratic_relation x α
      = ∑' α : σ →₀ ℕ, ∑' b : ↥(homogeneous_independent_count_bound ⁻¹' ({α} : Set (σ →₀ ℕ))),
          c b * ∏ k, x ((b : Σ n : ℕ, (Fin n → σ)).2 k) := by
    refine tsum_congr fun α => ?_
    rw [smul_eq_mul, ← tsum_mul_right]
    refine tsum_congr fun b => ?_
    have hb : homogeneous_independent_count_bound (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
    rw [← monomial_map_of_tuple x (b : Σ n : ℕ, (Fin n → σ)), hb]
  rw [h1]
  calc _ = ∑' z : (Σ n : ℕ, (Fin n → σ)), c z * ∏ k, x (z.2 k) :=
        (hF.hasSum.tsum_fiberwise homogeneous_independent_count_bound).tsum_eq
    _ = _ := by
        rw [hF.tsum_sigma]
        exact tsum_congr fun n => tsum_fintype _

theorem dehomogenization {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ) (x : σ → ℂ) :
    q (fun _ => x) = ∑ w : Fin n → σ, q (fun k => Pi.single (w k) 1) * ∏ k, x (w k) := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : σ → ℂ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]

def period_matrix {σ : Type} [Fintype σ] {n : ℕ} (w : Fin n → σ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    (fun k => ContinuousLinearMap.proj (w k))

theorem coordinate_product_cmm_eval {σ : Type} [Fintype σ] {n : ℕ} (w : Fin n → σ) (m : Fin n → σ → ℂ) :
    period_matrix w m = ∏ k, m k (w k) := by
  simp [period_matrix, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]

theorem coordinate_product_cmm_norm_le_one {σ : Type} [Fintype σ] {n : ℕ} (w : Fin n → σ) : ‖period_matrix w‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => ?_
  rw [coordinate_product_cmm_eval, norm_prod, one_mul]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => norm_le_pi_norm (m k) (w k)

def formal_multilinear_series_from_coeff {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) :
    FormalMultilinearSeries ℂ (σ → ℂ) ℂ :=
  fun n => ∑ w : Fin n → σ, c ⟨n, w⟩ • period_matrix w

theorem formal_multilinear_series_eval_constant {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (n : ℕ)
    (x : σ → ℂ) : formal_multilinear_series_from_coeff c n (fun _ => x) = ∑ w : Fin n → σ, c ⟨n, w⟩ * ∏ k, x (w k) := by
  simp [formal_multilinear_series_from_coeff, coordinate_product_cmm_eval]

theorem formal_multilinear_series_norm_bound {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (n : ℕ) :
    ‖formal_multilinear_series_from_coeff c n‖ ≤ ∑ w : Fin n → σ, ‖c ⟨n, w⟩‖ := by
  unfold formal_multilinear_series_from_coeff
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun w _ => ?_)
  refine le_trans (norm_smul_le _ _) ?_
  simpa using mul_le_mul_of_nonneg_left (coordinate_product_cmm_norm_le_one w) (norm_nonneg (c ⟨n, w⟩))

theorem formal_multilinear_series_radius_lower_bound {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (s : ℝ≥0)
    (hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖c z‖ * (s : ℝ) ^ z.1)) :
    (s : ℝ≥0∞) ≤ (formal_multilinear_series_from_coeff c).radius := by
  refine (formal_multilinear_series_from_coeff c).le_radius_of_summable ?_
  have h2 : Summable (fun n : ℕ => ∑ w : Fin n → σ, ‖c ⟨n, w⟩‖ * (s : ℝ) ^ n) :=
    hc.sigma.congr fun n => tsum_fintype _
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg s) _)) (fun n => ?_) h2
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (formal_multilinear_series_norm_bound c n) (pow_nonneg (NNReal.coe_nonneg s) _)

theorem cmm_single_basis_norm_le_norm {σ : Type} [Fintype σ] [DecidableEq σ]
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (z : Σ n : ℕ, (Fin n → σ)) :
    ‖p z.1 (fun k => Pi.single (z.2 k) 1)‖ ≤ ‖p z.1‖ := by
  refine le_trans ((p z.1).le_opNorm _) ?_
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => ?_) (norm_nonneg _)) (mul_one _)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  by_cases h : j = z.2 k <;> simp [h]

theorem exists_nnreal_scaled_below {r : ℝ≥0∞} (hr : 0 < r) (N : ℕ) :
    ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ≥0∞) < r ∧ (((N : ℝ≥0) * s : ℝ≥0) : ℝ≥0∞) < r := by
  have hpos : 0 < r / ((N : ℝ≥0∞) + 1) := ENNReal.div_pos_iff.mpr ⟨hr.ne', by simp⟩
  obtain ⟨s, hs0, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  have hs' : (s : ℝ≥0∞) * ((N : ℝ≥0∞) + 1) < r := by
    rwa [ENNReal.lt_div_iff_mul_lt (by simp) (by simp)] at hs
  refine ⟨s, by exact_mod_cast hs0, lt_of_le_of_lt ?_ hs', lt_of_le_of_lt ?_ hs'⟩
  · exact le_mul_of_one_le_right zero_le le_add_self
  · push_cast
    rw [mul_comm]
    gcongr
    exact le_self_add

theorem analytic_at_zero_iff_power_series_weighted_norm_multilinear_series : ideal_geometry_conjectures.B.analytic_at_zero_iff_power_series_power_series_weighted_norm_framework := by
  intro σ _ Φ
  classical
  constructor
  · rintro ⟨p, r, hp⟩
    obtain ⟨s, hs0, hsr, h_family_bound_2⟩ := exists_nnreal_scaled_below hp.r_pos (Fintype.card σ)
    let c : (Σ n : ℕ, (Fin n → σ)) → ℂ := fun z => p z.1 (fun k => Pi.single (z.2 k) 1)
    have h_extra_32 := p.summable_norm_mul_pow (lt_of_lt_of_le h_family_bound_2 hp.r_le)
    have hP : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖p z.1‖ * (s : ℝ) ^ z.1) := by
      refine (summable_sigma_of_nonneg
        (fun z => mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg s) _))).2
        ⟨fun n => Summable.of_finite, ?_⟩
      refine h_extra_32.congr fun n => ?_
      rw [tsum_fintype]
      show ‖p n‖ * (((Fintype.card σ : ℝ≥0) * s : ℝ≥0) : ℝ) ^ n =
        ∑ _w : Fin n → σ, ‖p n‖ * (s : ℝ) ^ n
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖c z‖ * (s : ℝ) ^ z.1) :=
      Summable.of_nonneg_of_le
        (fun z => mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg s) _))
        (fun z => mul_le_mul_of_nonneg_right (cmm_single_basis_norm_le_norm p z)
          (pow_nonneg (NNReal.coe_nonneg s) _)) hP
    refine ⟨fun α => ∑' b : ↥(homogeneous_independent_count_bound ⁻¹' ({α} : Set (σ →₀ ℕ))), c b,
      ⟨fun _ => s, fun _ => hs0, ?_⟩, ?_⟩
    · refine lt_of_le_of_lt ?_
        (lt_top_iff_ne_top.2 ((summable_iff_enorm_tsum_ne_top c s (fun z => z.1)).2 hc))
      rw [tsum_finsupp_fiber_decomposition]
      unfold weighted_norm_sum
      refine ENNReal.tsum_le_tsum fun α => ?_
      calc (‖MvPowerSeries.coeff α
              (fun α => ∑' b : ↥(homogeneous_independent_count_bound ⁻¹' ({α} : Set (σ →₀ ℕ))), c b : MvPowerSeries σ ℂ)‖₊ :
              ℝ≥0∞) * wt (fun _ => s) α
          ≤ (∑' b : ↥(homogeneous_independent_count_bound ⁻¹' ({α} : Set (σ →₀ ℕ))), (‖c b‖₊ : ℝ≥0∞)) * wt (fun _ => s) α := by
            gcongr
            exact nndm_norm_tsum_le_tsum_nndm (fun b : ↥(homogeneous_independent_count_bound ⁻¹' ({α} : Set (σ →₀ ℕ))) => c b)
        _ = _ := by
            rw [← ENNReal.tsum_mul_right]
            refine tsum_congr fun b => ?_
            have hb : homogeneous_independent_count_bound (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
            have h2 := weight_of_tuple_const (σ := σ) s (b : Σ n : ℕ, (Fin n → σ))
            rw [hb] at h2
            rw [h2]
    · filter_upwards [Metric.ball_mem_nhds (0 : σ → ℂ) (NNReal.coe_pos.2 hs0)] with x hx
      have hx' : ‖x‖ < (s : ℝ) := mem_ball_zero_iff.mp hx
      have hxi : ∀ i, ‖x i‖ ≤ (s : ℝ) := fun i => le_trans (norm_le_pi_norm x i) hx'.le
      have hxn : (‖x‖₊ : ℝ≥0∞) < r := by
        refine lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) hsr
        rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact hx'.le
      have hxr := (mem_eball_zero_iff (a := x) (r := r)).2 hxn
      have h := (hp.hasSum hxr).tsum_eq
      rw [zero_add] at h
      rw [← h]
      symm
      refine (parametrized_family_existence c s hc x hxi).trans ?_
      exact tsum_congr fun n => (dehomogenization (p n) x).symm
  · rintro ⟨f, ⟨ρ, hρ, hfin⟩, hΦ⟩
    obtain ⟨s, hs0, h_lt_rho⟩ : ∃ s : ℝ≥0, 0 < s ∧ ∀ i, s ≤ ρ i := by
      rcases isEmpty_or_nonempty σ with hσ | hσ
      · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
      · exact ⟨Finset.univ.inf' Finset.univ_nonempty ρ,
          (Finset.lt_inf'_iff _).2 fun i _ => hρ i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    have hE : ∑' z, (‖coeff_on_tuple f z‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ z.1 ≤ weighted_norm_sum ρ f := by
      rw [tsum_finsupp_fiber_decomposition]
      unfold weighted_norm_sum
      refine ENNReal.tsum_le_tsum fun α => ?_
      calc ∑' b : ↥(homogeneous_independent_count_bound ⁻¹' ({α} : Set (σ →₀ ℕ))),
            (‖coeff_on_tuple f b‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ (b : Σ n : ℕ, (Fin n → σ)).1
          = ∑' b : ↥(homogeneous_independent_count_bound ⁻¹' ({α} : Set (σ →₀ ℕ))),
              (‖coeff_on_tuple f b‖₊ : ℝ≥0∞) * wt (fun _ => s) α := by
            refine tsum_congr fun b => ?_
            have hb : homogeneous_independent_count_bound (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
            have h2 := weight_of_tuple_const (σ := σ) s (b : Σ n : ℕ, (Fin n → σ))
            rw [hb] at h2
            rw [h2]
        _ = (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt (fun _ => s) α := by
            rw [ENNReal.tsum_mul_right,
              tsum_fiber_eq_canonical (fun z => (‖coeff_on_tuple f z‖₊ : ℝ≥0∞)) tuple_of_finsupp finsupp_of_tuple_of_finsupp
                (fun z hz => by simp [coeff_on_tuple_noncanonical_zero f z hz]) α]
            simp only [coeff_on_tuple_canonical]
        _ ≤ _ := by
            gcongr
            exact wt_monotone _ _ h_lt_rho α
    have hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖coeff_on_tuple f z‖ * (s : ℝ) ^ z.1) :=
      (summable_iff_enorm_tsum_ne_top (coeff_on_tuple f) s (fun z => z.1)).1 (ne_top_of_le_ne_top hfin.ne hE)
    have hpos : 0 < (formal_multilinear_series_from_coeff (coeff_on_tuple f)).radius :=
      lt_of_lt_of_le (ENNReal.coe_pos.2 hs0) (formal_multilinear_series_radius_lower_bound (coeff_on_tuple f) s hc)
    have han := ((formal_multilinear_series_from_coeff (coeff_on_tuple f)).hasFPowerSeriesOnBall hpos).analyticAt
    refine han.congr ?_
    refine EventuallyEq.trans ?_ hΦ.symm
    filter_upwards [Metric.ball_mem_nhds (0 : σ → ℂ) (NNReal.coe_pos.2 hs0)] with x hx
    have hxi : ∀ i, ‖x i‖ ≤ (s : ℝ) := fun i =>
      le_trans (norm_le_pi_norm x i) (mem_ball_zero_iff.mp hx).le
    symm
    have h_deg : ∀ α, MvPowerSeries.coeff α f =
        ∑' b : ↥(homogeneous_independent_count_bound ⁻¹' ({α} : Set (σ →₀ ℕ))), coeff_on_tuple f b := fun α => by
      rw [tsum_fiber_eq_canonical (coeff_on_tuple f) tuple_of_finsupp finsupp_of_tuple_of_finsupp (coeff_on_tuple_noncanonical_zero f) α, coeff_on_tuple_canonical]
    calc ev f x = ∑' α : σ →₀ ℕ,
          (∑' b : ↥(homogeneous_independent_count_bound ⁻¹' ({α} : Set (σ →₀ ℕ))), coeff_on_tuple f b) • monomial_product_monomial_span_quadratic_relation x α := by
          unfold ev eval_general
          exact tsum_congr fun α => by rw [h_deg α]
      _ = _ := parametrized_family_existence (coeff_on_tuple f) s hc x hxi
      _ = (formal_multilinear_series_from_coeff (coeff_on_tuple f)).sum x := tsum_congr fun n => (formal_multilinear_series_eval_constant (coeff_on_tuple f) n x).symm

def nat_equiv_unit_finsupp : ℕ ≃ (Unit →₀ ℕ) where
  toFun n := Finsupp.single () n
  invFun α := α ()
  left_inv n := by simp
  right_inv α := Finsupp.ext fun u => by
    cases u
    simp

theorem mv_power_series_eval_unit (f : MvPowerSeries Unit ℂ) (t : ℂ) :
    ev f (fun _ => t) = ∑' n : ℕ, MvPowerSeries.coeff (Finsupp.single () n) f * t ^ n := by
  unfold ev eval_general
  rw [← nat_equiv_unit_finsupp.tsum_eq]
  refine tsum_congr fun n => ?_
  show MvPowerSeries.coeff (Finsupp.single () n) f • monomial_product_monomial_span_quadratic_relation (fun _ => t) (Finsupp.single () n) = _
  simp [monomial_product_monomial_span_quadratic_relation]

theorem mvps_eval_has_formal_power_series (f : MvPowerSeries Unit ℂ) (hf : f ∈ everywhere_convergent Unit) :
    HasFPowerSeriesAt (fun t : ℂ => ev f (fun _ => t))
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)) 0 := by
  obtain ⟨ρ, hρ, hfin⟩ := hf
  have hsum : Summable (fun n : ℕ =>
      ‖MvPowerSeries.coeff (Finsupp.single () n) f‖ * ((ρ ()) : ℝ) ^ n) := by
    refine (summable_iff_enorm_tsum_ne_top (fun n : ℕ => MvPowerSeries.coeff (Finsupp.single () n) f) (ρ ())
      (fun n => n)).mp ?_
    refine ne_of_eq_of_ne ?_ hfin.ne
    unfold weighted_norm_sum
    rw [← nat_equiv_unit_finsupp.tsum_eq]
    refine tsum_congr fun n => ?_
    show _ = (‖MvPowerSeries.coeff (Finsupp.single () n) f‖₊ : ℝ≥0∞) * wt ρ (Finsupp.single () n)
    simp [wt]
  have delta_bound_hypothesis : ((ρ ()) : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ
      (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).radius := by
    refine FormalMultilinearSeries.le_radius_of_summable _ ?_
    simpa [FormalMultilinearSeries.ofScalars_norm] using hsum
  have hpos : 0 < (FormalMultilinearSeries.ofScalars ℂ
      (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.2 (hρ ())) delta_bound_hypothesis
  have h := ((FormalMultilinearSeries.ofScalars ℂ
    (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).hasFPowerSeriesOnBall
      hpos).hasFPowerSeriesAt
  refine h.congr (Eventually.of_forall fun t => ?_)
  show (FormalMultilinearSeries.ofScalars ℂ
    (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).sum t = ev f (fun _ => t)
  rw [mv_power_series_eval_unit]
  unfold FormalMultilinearSeries.sum
  refine tsum_congr fun n => ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

theorem evaluation_injective_on_unit_from_namespace_B : ideal_geometry_conjectures.B.evaluation_injective_on_unit := by
  intro f hf g hg hfg
  have hL : Tendsto (fun t : ℂ => (fun _ : Unit => t)) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℂ => (fun _ : Unit => t)) :=
      continuous_pi fun _ => continuous_id
    exact hcont.tendsto 0
  have h1 := mvps_eval_has_formal_power_series f hf
  have h2 := mvps_eval_has_formal_power_series g hg
  have h_coeff_eq_13 := h1.congr (hfg.comp_tendsto hL)
  have heq := h_coeff_eq_13.eq_formalMultilinearSeries h2
  refine MvPowerSeries.ext fun α => ?_
  have hα : α = Finsupp.single () (α ()) := Finsupp.ext fun u => by
    cases u
    simp
  have h3 := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p (α ()) (fun _ => 1)) heq
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at h3
  rw [hα]
  exact h3

end

end ideal_geometry_conjectures.B.weighted_norm_multilinear_series
