module
public import Proofs.iterated_derivation_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds Finset

namespace nonarchimedean_height_estimates
variable {F : Type} [Field F]

lemma condition_monotone_in_parameters {K : Type} [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ} {H H' : ℝ} (hf : homogeneous_eval_membership_relation F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    homogeneous_eval_membership_relation F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, he⟩ := hf
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_l1_norm_height.trans hg,
    fun i j => (h_remaining_5 i j).trans hH, fun j => (h_m_bound j).trans hH, he⟩

lemma sat_mono_in_g {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : witt_polynomial_data F K} {P : F[X][X]} {y : K} {g : ℕ} {H H' : ℝ} (hS : basis_structure 𝓑 P y g H)
    (hH : H ≤ H') : basis_structure 𝓑 P y g H' where
  to_multilinear_map := hS.to_multilinear_map
  model := hS.model
  degree := hS.degree
  height_le := hS.height_le.trans hH
  smooth := hS.smooth
  integral := hS.integral
  integral_inv := hS.integral_inv
  card_le := hS.card_le
  degree_index_bound := hS.degree_index_bound
  basis := fun l => ⟨condition_monotone_in_parameters (hS.basis l).1 le_rfl hH, condition_monotone_in_parameters (hS.basis l).2 le_rfl hH⟩
  table := fun l l' a j => (hS.table l l' a j).trans hH

lemma absval_nat_inv_product_ge_one (w : AbsoluteValue F ℝ) (N : ℕ) : 1 ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) :=
  one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)

lemma valuation_preserves_multiplication_valuation_ring_hom_and_derivations {L : Type} [Field L] (z : valuation_data_diophantine_approximation_framework_2 L F) {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  have hab : a * b ∈ z.A := z.A.mul_mem ha hb
  simp only [valuation_data_diophantine_approximation_framework_2.val, ha, hb, hab, ↓reduceDIte]
  rw [← map_mul]; rfl

lemma valuation_map_div {L : Type} [Field L] (z : valuation_data_diophantine_approximation_framework_2 L F) (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {a b : L}
    (ha : a ∈ z.A) (hb : b ∈ z.A) (corollary_Q : z.val b ≠ 0) : z.val (a / b) = z.val a / z.val b := by
  have main_hypothesis_chain_two_unconditional : b⁻¹ ∈ z.A := hinv b hb corollary_Q
  have hb1 : z.val b * z.val b⁻¹ = 1 := by
    have kernel_nonzero : b ≠ 0 := by
      rintro rfl; apply corollary_Q; simp only [valuation_data_diophantine_approximation_framework_2.val, z.A.zero_mem, ↓reduceDIte]; exact map_zero z.φ
    rw [← valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hb main_hypothesis_chain_two_unconditional, mul_inv_cancel₀ kernel_nonzero]
    simp only [valuation_data_diophantine_approximation_framework_2.val, z.A.one_mem, ↓reduceDIte]
    exact map_one z.φ
  rw [div_eq_mul_inv, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z ha main_hypothesis_chain_two_unconditional, div_eq_mul_inv, eq_inv_of_mul_eq_one_right hb1]

lemma prod_exp_linear_combination {M A : Type} [Fintype M] [DecidableEq M] [Fintype A] (μ : M → ℝ)
    (j : A → M) (e : A → ℕ) (m : ℕ) (i₀ : M) :
    ∏ i, μ i ^ ((∑ b, e b • Pi.single (j b) (1 : ℤ) + m • Pi.single i₀ 1 : M → ℤ) i) =
      (∏ b, μ (j b) ^ e b) * μ i₀ ^ m := by
  have key : ∀ i, ((∑ b, e b • Pi.single (j b) (1 : ℤ) + m • Pi.single i₀ 1 : M → ℤ) i) =
      (((∑ b, if i = j b then e b else 0) + (if i = i₀ then m else 0) : ℕ) : ℤ) := by
    intro i; simp [Pi.single_apply, Finset.sum_apply]
  simp_rw [key, zpow_natCast, pow_add, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  simp [pow_ite]

lemma prod_single_exponent {M : Type} [Fintype M] [DecidableEq M] (μ : M → ℝ) (i : M) :
    ∏ x, μ x ^ ((Pi.single i 1 : M → ℤ) x) = μ i := by
  rw [Fintype.prod_eq_single i fun x hx => by simp [hx]]
  simp

lemma nonarch_divisor_absval_one (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w) {d N : ℕ} (hd : d ∣ N)
    (hN : w (N : F) = 1) : w (d : F) = 1 := by
  obtain ⟨r, rfl⟩ := hd
  have h1 : w (d : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h2 : w (r : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h3 : w (d : F) * w (r : F) = 1 := by rw [← map_mul, ← Nat.cast_mul, hN]
  nlinarith [w.nonneg (d : F), w.nonneg (r : F)]

lemma pow_monotone_base_ge_one {ν a b : ℝ} (hν : 1 ≤ ν) (hab : a ≤ b) : ν ^ a ≤ ν ^ b :=
  Real.rpow_le_rpow_of_exponent_le hν hab

lemma nonarch_aeval_bound {A : Type} (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w)
    {partial_sum_of_derivative_norms : MvPolynomial A F} {d : ℕ} (hH : partial_sum_of_derivative_norms.IsHomogeneous d) (hc : ∀ β, w (partial_sum_of_derivative_norms.coeff β) ≤ 1)
    {v : A → F} {μ : ℝ} (hμ : 0 ≤ μ) (boolean_component_weight : ∀ a, w (v a) ≤ μ) : w (MvPolynomial.aeval v partial_sum_of_derivative_norms) ≤ μ ^ d := by
  have he : MvPolynomial.aeval v partial_sum_of_derivative_norms = MvPolynomial.eval v partial_sum_of_derivative_norms := rfl
  rw [he, MvPolynomial.eval_eq]
  rcases partial_sum_of_derivative_norms.support.eq_empty_or_nonempty with h0 | kernel_nonzero
  · rw [h0, Finset.sum_empty, map_zero]; positivity
  refine (hna.apply_sum_le_sup kernel_nonzero).trans (Finset.sup'_le _ _ fun β hβ => ?_)
  have total_coeff_degree : ∑ i ∈ β.support, β i = d := by
    have := hH (MvPolynomial.mem_support_iff.1 hβ)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [map_mul, map_prod]
  calc w (partial_sum_of_derivative_norms.coeff β) * ∏ i ∈ β.support, w (v i ^ β i)
      ≤ 1 * ∏ i ∈ β.support, μ ^ β i := by
        refine mul_le_mul (hc β) ?_ (Finset.prod_nonneg fun i _ => w.nonneg _) zero_le_one
        gcongr with i hi
        rw [map_pow]; exact pow_le_pow_left₀ (w.nonneg _) (boolean_component_weight i) _
    _ = μ ^ d := by rw [one_mul, Finset.prod_pow_eq_pow_sum, total_coeff_degree]

lemma homogeneous_support_card_bound_nonarchimedean_height_estimates_2 {R A J : Type} [CommRing R] [Fintype J] [DecidableEq J] (u : J → A → R)
    (H : MvPolynomial A R) {d : ℕ} (hH : H.IsHomogeneous d) :
    (edge_point u H).support.card ≤ (d + 1) ^ Fintype.card J := by
  classical
  have hh : (edge_point u H).IsHomogeneous (1 * d) :=
    hH.aeval _ fun a =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun x _ => MvPolynomial.isHomogeneous_C_mul_X _ _
  rw [one_mul] at hh
  have hle : ∀ β ∈ (edge_point u H).support, ∀ j, β j ≤ d := by
    intro β hβ j
    have total_coeff_degree : ∑ i ∈ β.support, β i = d := by
      have := hh (MvPolynomial.mem_support_iff.1 hβ)
      simpa [Finsupp.weight_apply, Finsupp.sum] using this
    by_cases hj : j ∈ β.support
    · rw [← total_coeff_degree]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) hj
    · rw [Finsupp.notMem_support_iff.1 hj]; exact Nat.zero_le _
  let f : (J →₀ ℕ) → J → Fin (d + 1) := fun β j => ⟨min (β j) d, by omega⟩
  have hinj : Set.InjOn f (edge_point u H).support := by
    intro β hβ β' hβ' he
    ext j
    have := congr_arg (fun g => (g j : ℕ)) he
    simp only [f] at this
    rwa [min_eq_left (hle β hβ j), min_eq_left (hle β' hβ' j)] at this
  calc (edge_point u H).support.card ≤ (Finset.univ : Finset (J → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = (d + 1) ^ Fintype.card J := by simp
namespace coeff_wise_weighted_bounds
variable {F J : Type} [Field F] [Fintype J] (w : AbsoluteValue F ℝ) (ψ : J → ℝ)

def coeff_wise_bound (p : MvPolynomial J F) : Prop := ∀ β : J →₀ ℕ, w (p.coeff β) ≤ ∏ j, ψ j ^ β j

variable {w ψ}

lemma coeff_wise_bound_zero (hψ : ∀ j, 0 ≤ ψ j) : coeff_wise_bound w ψ 0 := fun β => by
  have h0 : (0 : MvPolynomial J F).coeff β = 0 := by simp
  rw [h0, map_zero]; exact Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _

lemma coeff_wise_bound_const (hψ : ∀ j, 0 ≤ ψ j) {c : F} (hc : w c ≤ 1) : coeff_wise_bound w ψ (MvPolynomial.C c) := fun β => by
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h; simpa using hc
  · rw [map_zero]; exact Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _

lemma coeff_wise_bound_add (hna : IsNonarchimedean w) {p q : MvPolynomial J F} (hp : coeff_wise_bound w ψ p) (hq : coeff_wise_bound w ψ q) :
    coeff_wise_bound w ψ (p + q) := fun β => by
  have hs : (p + q).coeff β = p.coeff β + q.coeff β := by simp
  rw [hs]
  exact (hna _ _).trans (max_le (hp β) (hq β))

lemma coeff_wise_bound_mul (hna : IsNonarchimedean w) (hψ : ∀ j, 0 ≤ ψ j) {p q : MvPolynomial J F} (hp : coeff_wise_bound w ψ p)
    (hq : coeff_wise_bound w ψ q) : coeff_wise_bound w ψ (p * q) := fun β => by
  classical
  rw [MvPolynomial.coeff_mul]
  have kernel_nonzero : (Finset.HasAntidiagonal.antidiagonal β).Nonempty := ⟨(0, β), by simp⟩
  refine (hna.apply_sum_le_sup kernel_nonzero).trans (Finset.sup'_le _ _ fun x hx => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [map_mul]
  calc w (p.coeff x.1) * w (q.coeff x.2) ≤ (∏ j, ψ j ^ x.1 j) * ∏ j, ψ j ^ x.2 j :=
        mul_le_mul (hp _) (hq _) (w.nonneg _) (Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _)
    _ = ∏ j, ψ j ^ β j := by
        rw [← Finset.prod_mul_distrib, ← hx]
        exact Finset.prod_congr rfl fun j _ => by rw [Finsupp.add_apply, pow_add]

lemma total_step_bound (hna : IsNonarchimedean w) (hψ : ∀ j, 0 ≤ ψ j) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial J F) (hf : ∀ i ∈ s, coeff_wise_bound w ψ (f i)) : coeff_wise_bound w ψ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact coeff_wise_bound_zero hψ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact coeff_wise_bound_add hna (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma weighted_norm_pow_closed (hna : IsNonarchimedean w) (hψ : ∀ j, 0 ≤ ψ j) {p : MvPolynomial J F} (hp : coeff_wise_bound w ψ p)
    (n : ℕ) : coeff_wise_bound w ψ (p ^ n) := by
  induction n with
  | zero => rw [pow_zero, ← MvPolynomial.C_1]; exact coeff_wise_bound_const hψ (by simp)
  | succ n ih => rw [pow_succ]; exact coeff_wise_bound_mul hna hψ ih hp

lemma weighted_norm_finset_prod_closed (hna : IsNonarchimedean w) (hψ : ∀ j, 0 ≤ ψ j) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial J F) (hf : ∀ i ∈ s, coeff_wise_bound w ψ (f i)) : coeff_wise_bound w ψ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, ← MvPolynomial.C_1]; exact coeff_wise_bound_const hψ (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeff_wise_bound_mul hna hψ (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma weighted_norm_const_times_var [DecidableEq J] (hψ : ∀ j, 0 ≤ ψ j) {c : F} (j : J) (hc : w c ≤ ψ j) :
    coeff_wise_bound w ψ (MvPolynomial.C c * MvPolynomial.X j) := fun β => by
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  split_ifs with h
  · subst h
    rw [mul_one, Fintype.prod_eq_single j fun i hi => by simp [Ne.symm hi]]
    simpa using hc
  · rw [mul_zero, map_zero]; exact Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _

end coeff_wise_weighted_bounds

open coeff_wise_weighted_bounds in
lemma substitution_coefficient_bound {F A J : Type} [Field F] [Fintype J] (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w)
    (H : MvPolynomial A F) (hc : ∀ β, w (H.coeff β) ≤ 1) (u : J → A → F) (ψ : J → ℝ) (hψ : ∀ j, 0 ≤ ψ j)
    (hu : ∀ j a, w (u j a) ≤ ψ j) : ∀ β : J →₀ ℕ, w ((edge_point u H).coeff β) ≤ ∏ j, ψ j ^ β j := by
  classical
  have hf : ∀ a, coeff_wise_bound w ψ (∑ j, MvPolynomial.C (u j a) * MvPolynomial.X j) := fun a =>
    total_step_bound hna hψ _ _ fun j _ => weighted_norm_const_times_var hψ j (hu j a)
  have key : coeff_wise_bound w ψ (edge_point u H) := by
    unfold edge_point
    rw [MvPolynomial.as_sum H, map_sum]
    refine total_step_bound hna hψ _ _ fun β _ => ?_
    rw [MvPolynomial.aeval_monomial]
    refine coeff_wise_bound_mul hna hψ ?_ (weighted_norm_finset_prod_closed hna hψ _ _ fun a _ => weighted_norm_pow_closed hna hψ (hf a) _)
    rw [MvPolynomial.algebraMap_eq]
    exact coeff_wise_bound_const hψ (hc β)
  exact key


lemma valuation_preserves_homogeneity {L A : Type} [Field L] (z : valuation_data_diophantine_approximation_framework_2 L F) {H : MvPolynomial A L} {d : ℕ}
    (hH : H.IsHomogeneous d) : (one_point_to_dual z H).IsHomogeneous d := by
  classical
  unfold one_point_to_dual
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun β hβ => ?_
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_weight_one]
  exact hH (MvPolynomial.mem_support_iff.1 hβ)

lemma finsupp_sum_single_eq_cast {M : Type} [DecidableEq M] (β : M →₀ ℕ) :
    (β.sum fun i k => k • (Pi.single i (1 : ℤ) : M → ℤ)) = fun i => (β i : ℤ) := by
  funext i
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq]
  split_ifs with h
  · simp
  · simp [Finsupp.notMem_support_iff.1 h]

lemma main_auxiliary_existence_nonarchimedean_height_estimates_2 (hPG : valuation_bound_existence_heights_valuations_kahler_2) (h_pow_bound_8 : auxiliary_valuation_bound_under_separation) (auxiliary_inequality_main_result : ultrafilter_limit_field_axioms)
    (hPow : valuation_coefficient_bound_heights_valuations_kahler_2) (h_log_height_5 : valuation_sum_and_det_property) (galois_equivariance : valuation_polynomial_extension_property) (h_tl_upper_bound : coefficientwise_derivations) (G : ℕ → ℕ)
    (hG : Monotone G) {K : Type} [NumberField F] [Field K] [Algebra F K] (𝓑 : witt_polynomial_data F K)
    (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (fixed_point_automorphism : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) (integer_matrix_norm_bound : valuation_data_diophantine_approximation_framework_2 fixed_point_automorphism.L F) (Γ : Finset K)
    (g k' D₀ D₁ : ℕ)
    (hΓ : ∀ (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (x : M → upper_range_set F K) (k D L : ℕ)
        (S : subadditive_monotone_functional F M L), Fintype.card M ≤ g → (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → G (g + k) ≤ D →
          4 * D ≤ L → derivation_bound_structure_heights_valuations_kahler 𝓑 q x Γ S → ∀ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, ∀ β : M →₀ ℕ,
            (edge_point (fun i a => valuation_apply_x (x i) (𝓑.s a)) (one_point_to_dual integer_matrix_norm_bound (normalized_derivation_polynomial fixed_point_automorphism e D))).coeff β ∈
              S.V (fun i => β i) (D ^ 2 / (k + 1)) (G (g + D)))
    (h_eventually_2 : G (g + k') ≤ D₀) (finite_place_div : 1 ≤ D₀)
    (M' : Type) [Fintype M'] [DecidableEq M'] [Nonempty M'] (x' : M' → upper_range_set F K)
    (hM' : Fintype.card M' ≤ g) (hst : ∀ i, ∀ f ∈ (x' i).1, 𝓑.D f ∈ (x' i).1) (w : AbsoluteValue F ℝ)
    (μ : M' → ℝ) (ν θ : ℝ) (hμ : ∀ i, 0 < μ i) (hν : 1 ≤ ν) (hθ : 1 ≤ θ)
    (h_theta_bound : IsNonarchimedean w ∨ 2 ≤ θ) (h_coeff_eq_neg : ∀ j : ℕ, j ≤ 4 * D₁ → w (j : F)⁻¹ ≤ θ)
    (h_tensor_bound : ∀ i, ∀ f ∈ Γ, f ∈ (x' i).1 ∧ w (valuation_apply_x (x' i) f) ≤ ν ∧ ∀ m < 4 * D₁, 𝓑.D^[m] f ≠ 0 →
      valuation_apply_x (x' i) (𝓑.D^[m] f) ≠ 0 ∧
        w (valuation_apply_x (x' i) (𝓑.D^[m + 1] f) / valuation_apply_x (x' i) (𝓑.D^[m] f)) ≤ μ i)
    (hdiff : ∀ i (c : F), (∃ l ≠ i, c = valuation_apply_x (x' l) 𝓑.t) ∨ (∃ j, c = valuation_apply_x (q j) 𝓑.t) ∨
      (∃ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, c = (e : ℕ)) → valuation_apply_x (x' i) 𝓑.t ≠ c ∧ w (valuation_apply_x (x' i) 𝓑.t - c)⁻¹ ≤ μ i) :
    ∃ S : subadditive_monotone_functional F M' (4 * D₁), (∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ) ∧
      ∀ H ∈ auxiliary_polynomial_finset fixed_point_automorphism integer_matrix_norm_bound D₀ D₁, ∀ β : M' →₀ ℕ,
        (edge_point (fun i a => valuation_apply_x (x' i) (𝓑.s a)) H).coeff β ∈ S.V (β.sum fun i k => k • Pi.single i 1)
          ((D₁.factorial ^ 2 : ℕ) / (k' + 1)) (D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)) := by
  classical
  obtain ⟨S, hS⟩ := hPG F M' (4 * D₁) w μ ν θ hμ hν hθ h_theta_bound h_coeff_eq_neg
  have hT : derivation_bound_structure_heights_valuations_kahler 𝓑 q x' Γ S :=
    h_pow_bound_8 auxiliary_inequality_main_result F K 𝓑 q M' x' Γ (4 * D₁) S w μ ν θ hμ hν hθ hS hst h_tensor_bound hdiff
  refine ⟨S, hS, fun H hH β => ?_⟩
  obtain ⟨⟨e, D⟩, hp, rfl⟩ := Finset.mem_image.1 hH
  obtain ⟨he, hD⟩ := Finset.mem_product.1 hp
  have coroot_commutes_with_other_e : e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type := Nat.lt_succ_iff.1 (Finset.mem_range.1 he)
  obtain ⟨hD0, hD1⟩ := Finset.mem_Icc.1 hD
  have discriminant_pos : 1 ≤ D := finite_place_div.trans hD0
  have h_homogeneous_in_ideal : (one_point_to_dual integer_matrix_norm_bound (normalized_derivation_polynomial fixed_point_automorphism e D)).IsHomogeneous (D ^ 2) :=
    valuation_preserves_homogeneity integer_matrix_norm_bound ((h_tl_upper_bound F K 𝓑 Empty fixed_point_automorphism).2 e D).1
  have hc := hΓ M' x' k' D (4 * D₁) S hM' hst (h_eventually_2.trans hD0) (by omega) hT e coroot_commutes_with_other_e
  have hsupp : (edge_point (fun i a => valuation_apply_x (x' i) (𝓑.s a)) (one_point_to_dual integer_matrix_norm_bound (normalized_derivation_polynomial fixed_point_automorphism e D))).support.card ≤
      2 ^ ((D ^ 2 + 1) * Fintype.card M') := by
    calc _ ≤ (D ^ 2 + 1) ^ Fintype.card M' := homogeneous_support_card_bound_nonarchimedean_height_estimates_2 _ _ h_homogeneous_in_ideal
      _ ≤ (2 ^ (D ^ 2 + 1)) ^ Fintype.card M' := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = _ := by rw [← pow_mul]
  have hmem := hPow h_log_height_5 galois_equivariance F M' M' 𝓑.witt_polynomial_data_index_type (4 * D₁) S (fun i => Pi.single i 1)
    (fun i a => valuation_apply_x (x' i) (𝓑.s a)) (one_point_to_dual integer_matrix_norm_bound (normalized_derivation_polynomial fixed_point_automorphism e D)) ((D : ℝ) ^ 2 / (k' + 1)) (G (g + D))
    ((D ^ 2 + 1) * Fintype.card M') (D₁.factorial ^ 2 / D ^ 2) hsupp
    (fun β => by simpa only [finsupp_sum_single_eq_cast] using hc β) β
  have hdvd : D ^ 2 ∣ D₁.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial discriminant_pos hD1) 2
  refine S.mono _ _ _ _ _ (le_of_eq ?_) ?_ hmem
  · have e1 : ((D₁.factorial ^ 2 / D ^ 2 : ℕ) : ℝ) * (D : ℝ) ^ 2 = ((D₁.factorial ^ 2 : ℕ) : ℝ) := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
    rw [← e1]; ring
  · refine Nat.mul_le_mul (Nat.div_le_self _ _) (add_le_add (hG (by omega)) (Nat.mul_le_mul ?_ hM'))
    exact Nat.add_le_add_right (Nat.pow_le_pow_left hD1 2) 1

lemma finsupp_sum_inl_component {M B : Type} [DecidableEq M] (β : M ⊕ B →₀ ℕ) (i : M) :
    (β.sum fun j k => k • (Sum.elim (fun i => (Pi.single i (1 : ℤ) : M → ℤ)) (fun _ => 0) j)) i =
      (β (Sum.inl i) : ℤ) := by
  classical
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single (Sum.inl i)]
  · simp
  · rintro (i' | b) _ kernel_nonzero
    · have : i ≠ i' := fun h => kernel_nonzero (by rw [h])
      simp [Pi.single_apply, this]
    · simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

lemma main_existence_with_valuation_bounds_nonarchimedean_height_estimates_2 (hPG : valuation_bound_existence_heights_valuations_kahler_2) (h_intro_17 : theta_bound_existence_heights_valuations_kahler) (h_pow_bound_8 : auxiliary_valuation_bound_under_separation)
    (auxiliary_inequality_main_result : ultrafilter_limit_field_axioms) (hPow : valuation_coefficient_bound_heights_valuations_kahler_2) (h_log_height_5 : valuation_sum_and_det_property) (galois_equivariance : valuation_polynomial_extension_property) (h_tl_upper_bound : coefficientwise_derivations)
    (h_dual_derivations : basis_representation_type) (G : ℕ → ℕ) (hG : Monotone G) (h_e_three : valuation_ax_schanuel_property G)
    {K : Type} [NumberField F] [Field K] [Algebra F K] (𝓑 : witt_polynomial_data F K) (y : K) (H : ℝ)
    (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (fixed_point_automorphism : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) (integer_matrix_norm_bound : valuation_data_diophantine_approximation_framework_2 fixed_point_automorphism.L F) (Γ : Finset K)
    (g k k' D₀ D₁ g'' s_eq_lam : ℕ)
    (hΓ : ∀ (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (x : M → upper_range_set F K) (k D L : ℕ)
        (S : subadditive_monotone_functional F M L), Fintype.card M ≤ g → (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → G (g + k) ≤ D →
          4 * D ≤ L → derivation_bound_structure_heights_valuations_kahler 𝓑 q x Γ S → ∀ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, ∀ β : M →₀ ℕ,
            (edge_point (fun i a => valuation_apply_x (x i) (𝓑.s a)) (one_point_to_dual integer_matrix_norm_bound (normalized_derivation_polynomial fixed_point_automorphism e D))).coeff β ∈
              S.V (fun i => β i) (D ^ 2 / (k + 1)) (G (g + D)))
    (h_eventually_2 : G (g + k') ≤ D₀) (finite_place_div : 1 ≤ D₀) (hk' : (k' : ℝ) + 1 = 2 ^ Fintype.card 𝓑.witt_polynomial_data_index_type * ((k : ℝ) + 1))
    (h_intro_36 : invariant_ideal_zeros_condition ⊥ (D₁.factorial ^ 2) (auxiliary_polynomial_finset fixed_point_automorphism integer_matrix_norm_bound D₀ D₁))
    (hg1 : D₁.factorial ^ 2 + (auxiliary_polynomial_finset fixed_point_automorphism integer_matrix_norm_bound D₀ D₁).card + Fintype.card 𝓑.witt_polynomial_data_index_type ≤ g'')
    (hg2 : D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) ≤ g'') (h_mem_cast : G g'' ≤ s_eq_lam)
    (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (j : 𝓑.witt_polynomial_data_index_type ↪ M)
    (hM : Fintype.card M ≤ g) (hMg : Fintype.card M + Fintype.card 𝓑.witt_polynomial_data_index_type ≤ g'')
    (x : M → upper_range_set F K) (z : valuation_data_diophantine_approximation_framework_2 P.L F) (hx : ∀ i, witt_vector_construction 𝓑 y H (x i)) (hz : derivation_valuation_ring P z (Sum.elim q x))
    (hsx : ∀ i a, 𝓑.s a ∈ (x i).1) (det_bound_divisibility : (Matrix.of fun b c => valuation_apply_x (x (j c)) (𝓑.s b)).det ≠ 0) :
    ∃ (c : 𝓑.witt_polynomial_data_index_type → F) (m : 𝓑.witt_polynomial_data_index_type → ℕ) (e : 𝓑.witt_polynomial_data_index_type → 𝓑.witt_polynomial_data_index_type → ℕ),
      (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.witt_polynomial_data_index_type * m a) ∧
      ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ), (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) → (∀ i, 0 < μ i) →
        (∀ ν : ℝ, 1 ≤ ν →
          (∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ w (valuation_apply_x (x i) f) ≤ ν ∧ ∀ m < 4 * D₁, 𝓑.D^[m] f ≠ 0 →
            valuation_apply_x (x i) (𝓑.D^[m] f) ≠ 0 ∧
              w (valuation_apply_x (x i) (𝓑.D^[m + 1] f) / valuation_apply_x (x i) (𝓑.D^[m] f)) ≤ μ i) →
          (∀ i (c : F), (∃ l ≠ i, c = valuation_apply_x (x l) 𝓑.t) ∨ (∃ j, c = valuation_apply_x (q j) 𝓑.t) ∨
            (∃ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, c = (e : ℕ)) →
              valuation_apply_x (x i) 𝓑.t ≠ c ∧ w (valuation_apply_x (x i) 𝓑.t - c)⁻¹ ≤ μ i) →
          ∀ a i, w (c a * z.val (matrix_vector_product_heights_valuations_kahler P j a i) ^ m a) ≤
            max 1 (w ((2 ^ s_eq_lam * (4 * D₁).factorial ^ s_eq_lam : ℕ) : F)) *
              max 1 (w ((2 ^ s_eq_lam * (4 * D₁).factorial ^ s_eq_lam : ℕ) : F)⁻¹) *
              ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1)))) ∧
        (IsNonarchimedean w →
          (∀ e' ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, ∀ D β, D ≤ D₁ → w ((one_point_to_dual integer_matrix_norm_bound (normalized_derivation_polynomial fixed_point_automorphism e' D)).coeff β) ≤ 1) →
          (∀ i a, w (z.val (one_point_coords P (.inr i) a)) ≤ μ i) →
          ∀ a b, w (c a * z.val (matrix_entry_inverse P j a b) ^ m a) ≤ ∏ b', μ (j b') ^ e a b') := by
  classical
  obtain ⟨v, boolean_component_weight, hvc, h_mul_self_sqrt⟩ := h_dual_derivations auxiliary_inequality_main_result F K 𝓑 y H q M P j x z hx hz det_bound_divisibility
  have hn : 0 < D₁.factorial ^ 2 := by positivity
  choose c m e hc hm he hE using fun a =>
    h_e_three F 𝓑.witt_polynomial_data_index_type (D₁.factorial ^ 2) g'' (auxiliary_polynomial_finset fixed_point_automorphism integer_matrix_norm_bound D₀ D₁) v a hn h_intro_36 hg1
  refine ⟨c, m, e, fun a => ⟨hc a, hm a, he a⟩, fun w μ hw hμ => ⟨fun ν hν h_tensor_bound hdiff a i => ?_,
    fun hna hint discrete_gaussian_lattice a b => ?_⟩⟩
  · obtain ⟨θ, h_theta_le_bound, h_theta_bound, h_coeff_eq_neg, theta_sum_eq_c_times_x⟩ := h_intro_17 F w (4 * D₁) s_eq_lam hw
    obtain ⟨S, hS, hSc⟩ := main_auxiliary_existence_nonarchimedean_height_estimates_2 hPG h_pow_bound_8 auxiliary_inequality_main_result hPow h_log_height_5 galois_equivariance h_tl_upper_bound G hG 𝓑 q fixed_point_automorphism integer_matrix_norm_bound Γ g k' D₀ D₁ hΓ
      h_eventually_2 finite_place_div M x hM (fun i => (hx i).1) w μ ν θ hμ hν h_theta_le_bound h_theta_bound h_coeff_eq_neg h_tensor_bound hdiff
    have height_bound_2 : ((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1) =
        1 / ((k' : ℝ) + 1) * ((D₁.factorial ^ 2 : ℕ) : ℝ) := by ring
    have h := hE a M M (4 * D₁) S (fun i => Pi.single i 1) (fun i a => valuation_apply_x (x i) (𝓑.s a)) j
      (1 / ((k' : ℝ) + 1)) (by positivity) (by omega) (fun b => (boolean_component_weight b).symm)
      (fun partial_sum_of_derivative_norms h_def_x β => S.mono _ _ _ _ _ (le_of_eq height_bound_2) hg2 (hSc partial_sum_of_derivative_norms h_def_x β)) i
    rw [hS, prod_exp_linear_combination] at h
    have hν' : (2 : ℝ) ^ Fintype.card 𝓑.witt_polynomial_data_index_type * (1 / ((k' : ℝ) + 1)) * (m a : ℝ) =
        (m a : ℝ) / (k + 1) := by
      rw [hk']; field_simp
    rw [hν'] at h
    rw [(h_mul_self_sqrt a i).2]
    have h_theta_3 : θ ^ G g'' ≤ max 1 (w ((2 ^ s_eq_lam * (4 * D₁).factorial ^ s_eq_lam : ℕ) : F)) *
        max 1 (w ((2 ^ s_eq_lam * (4 * D₁).factorial ^ s_eq_lam : ℕ) : F)⁻¹) :=
      (pow_le_pow_right₀ h_theta_le_bound h_mem_cast).trans theta_sum_eq_c_times_x
    have hX : 0 ≤ (∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1)) := by
      exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun b _ => pow_nonneg (hμ _).le _)
        (pow_nonneg (hμ i).le _)) (Real.rpow_nonneg (by linarith) _)
    refine h.trans ?_
    rw [mul_assoc (θ ^ G g'')]
    exact mul_le_mul_of_nonneg_right h_theta_3 hX
  · obtain ⟨S₀, h_regulator_bound⟩ := hPG F M 0 w μ 1 1 hμ le_rfl le_rfl (Or.inl hna) (fun j hj => by
      rw [Nat.le_zero.1 hj]; simp)
    let wt : M ⊕ 𝓑.witt_polynomial_data_index_type → M → ℤ := Sum.elim (fun i => Pi.single i 1) (fun _ => 0)
    let u : M ⊕ 𝓑.witt_polynomial_data_index_type → 𝓑.witt_polynomial_data_index_type → F := Sum.elim (fun i a => valuation_apply_x (x i) (𝓑.s a)) (fun b => Pi.single b 1)
    have tensor_table_bound : ∀ i a, w (valuation_apply_x (x i) (𝓑.s a)) ≤ μ i := fun i a => by
      have h2 : z.val (one_point_coords P (.inr i) a) = valuation_apply_x (x i) (𝓑.s a) := (hz.mem (.inr i) _ (hsx i a)).2
      rw [← h2]; exact discrete_gaussian_lattice i a
    have h_obtained_result : ∀ partial_sum_of_derivative_norms ∈ auxiliary_polynomial_finset fixed_point_automorphism integer_matrix_norm_bound D₀ D₁, ∀ β, w (partial_sum_of_derivative_norms.coeff β) ≤ 1 := by
      intro partial_sum_of_derivative_norms h_def_x β
      obtain ⟨⟨e', D⟩, hp, rfl⟩ := Finset.mem_image.1 h_def_x
      obtain ⟨coroot_commutes_with_other_e, hD⟩ := Finset.mem_product.1 hp
      have hb : coeff_wise_weighted_bounds.coeff_wise_bound w (fun _ : 𝓑.witt_polynomial_data_index_type => (1 : ℝ)) (one_point_to_dual integer_matrix_norm_bound (normalized_derivation_polynomial fixed_point_automorphism e' D)) := fun β => by
        simpa using hint e' (Nat.lt_succ_iff.1 (Finset.mem_range.1 coroot_commutes_with_other_e)) D β (Finset.mem_Icc.1 hD).2
      simpa using coeff_wise_weighted_bounds.weighted_norm_pow_closed hna (fun _ => zero_le_one) hb _ β
    have hψ : ∀ j : M ⊕ 𝓑.witt_polynomial_data_index_type, 0 ≤ Sum.elim μ (fun _ => (1 : ℝ)) j := by
      rintro (i | b)
      · exact (hμ i).le
      · exact zero_le_one
    have hu : ∀ j a, w (u j a) ≤ Sum.elim μ (fun _ => (1 : ℝ)) j := by
      rintro (i | b) a'
      · exact tensor_table_bound i a'
      · simp only [u, Sum.elim_inr, Pi.single_apply]
        split_ifs <;> simp
    have h := hE a M (M ⊕ 𝓑.witt_polynomial_data_index_type) 0 S₀ wt u (Sum.inl ∘ j) 0 le_rfl
      (by rw [Fintype.card_sum]; exact hMg) (fun b => by simp [u, boolean_component_weight b])
      (fun partial_sum_of_derivative_norms h_def_x β => by
        rw [h_regulator_bound]
        have hb := substitution_coefficient_bound w hna partial_sum_of_derivative_norms (h_obtained_result partial_sum_of_derivative_norms h_def_x) u _ hψ hu β
        rw [Fintype.prod_sum_type] at hb
        simp only [Sum.elim_inl, Sum.elim_inr, one_pow, Finset.prod_const_one, mul_one] at hb
        simp only [one_pow, one_mul, Real.one_rpow, mul_one]
        refine hb.trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
        rw [finsupp_sum_inl_component, zpow_natCast])
      (Sum.inr b)
    rw [h_regulator_bound] at h
    have hw : (∑ b', e a b' • wt ((Sum.inl ∘ j) b') + m a • wt (Sum.inr b)) =
        ∑ b', e a b' • Pi.single (j b') (1 : ℤ) + 0 • Pi.single (j b) (1 : ℤ) := by
      simp [wt]
    have select_local_pick_structure : u (Sum.inr b) = Pi.single b 1 := rfl
    rw [hw, prod_exp_linear_combination, select_local_pick_structure] at h
    rw [(hvc a b).2]
    simpa using h

end nonarchimedean_height_estimates
end valuation_height_bounds_4.heights_valuations_kahler
