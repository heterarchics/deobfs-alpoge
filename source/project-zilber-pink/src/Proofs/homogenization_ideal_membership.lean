import Mathlib
import Proofs.irreducible_component_dimension
set_option autoImplicit false

noncomputable section

namespace matrix_quadratic_form_bounds.F

open MvPolynomial Finset

section subalgebra_extension_existence

variable {κ : Type}

private theorem homogeneous_eval_scaling_group_action_height_bounds {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k)
    (s : ℂ) (x : κ → ℂ) : eval (s • x) Q = s ^ k * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i ∈ d.support, d i = k := by
    have := hQ (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    total_coeff_degree]
  ring

private def weighted_homogenize (c₀ : κ) (F : MvPolynomial κ ℂ) : MvPolynomial κ ℂ :=
  ∑ i ∈ range (F.totalDegree + 1), MvPolynomial.X c₀ ^ (F.totalDegree - i) * homogeneousComponent i F

private theorem homogenization_is_homogeneous_irreducible_component_dimension_3 (c₀ : κ) (F : MvPolynomial κ ℂ) :
    (weighted_homogenize c₀ F).IsHomogeneous F.totalDegree := by
  apply IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ F.totalDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have := (isHomogeneous_X_pow (R := ℂ) c₀ (F.totalDegree - i)).mul
    (homogeneousComponent_isHomogeneous i F)
  rwa [Nat.sub_add_cancel hi'] at this

private theorem eval_homogenization_irreducible_component_dimension_3 (c₀ : κ) (F : MvPolynomial κ ℂ) (s : ℂ) {y : κ → ℂ} (hy : y c₀ = 1) :
    eval (s • y) (weighted_homogenize c₀ F) = s ^ F.totalDegree * eval y F := by
  have hF : eval y F = ∑ i ∈ range (F.totalDegree + 1), eval y (homogeneousComponent i F) := by
    conv_lhs => rw [← sum_homogeneousComponent F]
    rw [map_sum]
  rw [hF]
  simp only [weighted_homogenize, map_sum, map_mul, map_pow, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ F.totalDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [homogeneous_eval_scaling_group_action_height_bounds (homogeneousComponent_isHomogeneous i F), Pi.smul_apply, hy,
    smul_eq_mul, mul_one, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi']

private theorem homogenization_in_ideal {c₀ : κ} {P : Ideal (MvPolynomial κ ℂ)}
    (h1 : MvPolynomial.X c₀ - 1 ∈ P) {F : MvPolynomial κ ℂ} (hF : F ∈ P) : weighted_homogenize c₀ F ∈ P := by
  have hdiff : weighted_homogenize c₀ F - F = ∑ i ∈ range (F.totalDegree + 1),
      (MvPolynomial.X c₀ ^ (F.totalDegree - i) - 1) * homogeneousComponent i F := by
    simp only [weighted_homogenize, sub_mul, one_mul, Finset.sum_sub_distrib, sum_homogeneousComponent]
  have : weighted_homogenize c₀ F - F ∈ P := by
    rw [hdiff]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ ?_
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (MvPolynomial.X c₀ : MvPolynomial κ ℂ) 1 (F.totalDegree - i)
    rw [one_pow] at hq
    rw [hq]
    exact Ideal.mul_mem_right _ _ h1
  simpa using P.add_mem this hF

end subalgebra_extension_existence

section refined_local_solution_data

variable {A κ : Type} {θ : A → κ → ℂ}

private theorem mem_approximation_algebra_char {f : A → ℂ} : f ∈ theta_specialization θ ↔ ∃ (k : ℕ) (P : MvPolynomial κ ℂ),
    P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ (Set.univ : Set ℂ)) ∧ f = fun τ => eval (θ τ) P :=
  Iff.rfl

private theorem eval_homogeneous_in_function_family {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k) :
    (fun τ => eval (θ τ) Q) ∈ theta_specialization θ :=
  mem_approximation_algebra_char.mpr ⟨k, Q, hQ, fun _ => Set.mem_univ _, rfl⟩

private theorem mem_vanishing_set_iff {X : Set A} {P : Ideal (MvPolynomial κ ℂ)} {τ : A} :
    τ ∈ integer_bounded_by_99 X θ P ↔ τ ∈ X ∧ ∀ Q ∈ P, ∀ k, Q.IsHomogeneous k → eval (θ τ) Q = 0 :=
  Iff.rfl

private theorem zero_set_is_constructible (X : Set A) {f : A → ℂ} (hf : f ∈ theta_specialization θ) :
    ring_like_structure_on_relation X (theta_specialization θ) {τ ∈ X | f τ = 0} :=
  ⟨{f}, Set.singleton_subset_iff.mpr hf, by ext τ; simp⟩

private theorem zero_set_subset_of_domain {X W : Set A} {𝓕 : Set (A → ℂ)} (hW : ring_like_structure_on_relation X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private theorem theta_scaling_decomposition {τ : A} {c₀ : κ} (h : θ τ c₀ ≠ 0) :
    θ τ = θ τ c₀ • proportional_entries_from θ c₀ τ := by
  funext c
  simp only [proportional_entries_from, Pi.smul_apply, smul_eq_mul]
  field_simp

private theorem normalized_map_c0_is_one {τ : A} {c₀ : κ} (h : θ τ c₀ ≠ 0) : proportional_entries_from θ c₀ τ c₀ = 1 :=
  div_self h

private theorem mem_ideal_iff_eval_normalized {c₀ : κ} {W : Set A} {F : MvPolynomial κ ℂ} :
    F ∈ affine_substitution θ c₀ W ↔ ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (proportional_entries_from θ c₀ τ) F = 0 := by
  simp only [affine_substitution, mem_vanishingIdeal_iff, Set.mem_image, Set.mem_ofPred_eq, aeval_eq_eval]
  constructor
  · intro h τ hτ h0
    exact h _ ⟨τ, ⟨hτ, h0⟩, rfl⟩
  · rintro h _ ⟨τ, ⟨hτ, h0⟩, rfl⟩
    exact h τ hτ h0

private theorem mem_ideal_iff_eval_homogeneous {c₀ : κ} {W : Set A} {Q : MvPolynomial κ ℂ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) : Q ∈ affine_substitution θ c₀ W ↔ ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (θ τ) Q = 0 := by
  rw [mem_ideal_iff_eval_normalized]
  refine forall₂_congr fun τ _ => imp_congr_right fun h0 => ?_
  rw [theta_scaling_decomposition h0, homogeneous_eval_scaling_group_action_height_bounds hQ, mul_eq_zero,
    or_iff_right (pow_ne_zero _ h0)]

private theorem mem_ideal_from_dehomogenized_vanishing {c₀ : κ} {W : Set A} {F : MvPolynomial κ ℂ}
    (h : ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (θ τ) (weighted_homogenize c₀ F) = 0) : F ∈ affine_substitution θ c₀ W := by
  rw [mem_ideal_iff_eval_normalized]
  intro τ hτ h0
  have := h τ hτ h0
  rw [theta_scaling_decomposition h0, eval_homogenization_irreducible_component_dimension_3 _ _ _ (normalized_map_c0_is_one h0)] at this
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ h0)

private theorem X_minus_one_in_ideal_irreducible_component_dimension_3 (c₀ : κ) (W : Set A) :
    (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) ∈ affine_substitution θ c₀ W := by
  rw [mem_ideal_iff_eval_normalized]
  intro τ _ h0
  simp [normalized_map_c0_is_one h0]

private theorem vanishing_on_constructible_extends {X W : Set A} {c₀ : κ} (hW : is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W)
    (hc : ∃ τ ∈ W, θ τ c₀ ≠ 0) {f : A → ℂ} (hf : f ∈ theta_specialization θ)
    (h : ∀ τ ∈ W, θ τ c₀ ≠ 0 → f τ = 0) : ∀ τ ∈ W, f τ = 0 := by
  have hX := zero_set_subset_of_domain hW.1
  have hc0 : (fun τ => θ τ c₀) ∈ theta_specialization θ := by
    simpa using eval_homogeneous_in_function_family (θ := θ) (isHomogeneous_X ℂ c₀)
  have hcov : W ⊆ {τ ∈ X | θ τ c₀ = 0} ∪ {τ ∈ X | f τ = 0} := by
    intro τ hτ
    by_cases h0 : θ τ c₀ = 0
    · exact Or.inl ⟨hX hτ, h0⟩
    · exact Or.inr ⟨hX hτ, h τ hτ h0⟩
  rcases hW.2.2 _ _ (zero_set_is_constructible X hc0) (zero_set_is_constructible X hf) hcov with h1 | h1
  · obtain ⟨τ, hτ, h0⟩ := hc
    exact absurd (h1 hτ).2 h0
  · exact fun τ hτ => (h1 hτ).2

end refined_local_solution_data

section Closure

variable {A κ : Type} {θ : A → κ → ℂ}

private theorem irreducible_subset_is_constructible (X Y : Set A) (hYX : Y ⊆ X) (hY : Y.Nonempty)
    (hirr : ∀ f ∈ theta_specialization θ, ∀ f' ∈ theta_specialization θ, (∀ τ ∈ Y, f τ * f' τ = 0) →
      (∀ τ ∈ Y, f τ = 0) ∨ ∀ τ ∈ Y, f' τ = 0) :
    is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) {τ ∈ X | ∀ f ∈ theta_specialization θ, (∀ y ∈ Y, f y = 0) → f τ = 0} := by
  refine ⟨⟨{f | f ∈ theta_specialization θ ∧ ∀ y ∈ Y, f y = 0}, fun f hf => hf.1, ?_⟩, ?_, ?_⟩
  · ext τ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hτ, h⟩
      exact ⟨hτ, fun f hf => h f hf.1 hf.2⟩
    · rintro ⟨hτ, h⟩
      exact ⟨hτ, fun f hf h_witness_84 => h f ⟨hf, h_witness_84⟩⟩
  · obtain ⟨y, hy⟩ := hY
    exact ⟨y, hYX hy, fun f _ h => h y hy⟩
  · rintro _ _ ⟨T₁, hT₁, rfl⟩ ⟨T₂, hT₂, rfl⟩ hsub
    by_contra kernel_nonzero
    simp only [not_or, Set.not_subset] at kernel_nonzero
    obtain ⟨⟨τ₁, hτ₁, hn₁⟩, ⟨τ₂, hτ₂, hn₂⟩⟩ := kernel_nonzero
    simp only [Set.mem_ofPred_eq, not_and, not_forall] at hn₁ hn₂
    obtain ⟨f, h_exists_28, hf⟩ := hn₁ hτ₁.1
    obtain ⟨f', h_f_exists_3, hf'⟩ := hn₂ hτ₂.1
    have h_witness_84 : ¬ ∀ y ∈ Y, f y = 0 := fun h => hf (hτ₁.2 f (hT₁ h_exists_28) h)
    have h_f_not_vanish : ¬ ∀ y ∈ Y, f' y = 0 := fun h => hf' (hτ₂.2 f' (hT₂ h_f_exists_3) h)
    refine (hirr f (hT₁ h_exists_28) f' (hT₂ h_f_exists_3) fun y hy => ?_).elim h_witness_84 h_f_not_vanish
    have hy' : y ∈ {τ ∈ X | ∀ f ∈ theta_specialization θ, (∀ y ∈ Y, f y = 0) → f τ = 0} :=
      ⟨hYX hy, fun g _ hg => hg y hy⟩
    rcases hsub hy' with h | h
    · rw [h.2 f h_exists_28, zero_mul]
    · rw [h.2 f' h_f_exists_3, mul_zero]

private theorem constructible_set_is_self_closure {X W : Set A} (hW : ring_like_structure_on_relation X (theta_specialization θ) W) :
    {τ ∈ X | ∀ f ∈ theta_specialization θ, (∀ y ∈ W, f y = 0) → f τ = 0} = W := by
  obtain ⟨T, hT, rfl⟩ := hW
  ext τ
  constructor
  · rintro ⟨hτ, h⟩
    exact ⟨hτ, fun f hf => h f (hT hf) fun y hy => hy.2 f hf⟩
  · rintro ⟨hτ, h⟩
    exact ⟨hτ, fun f _ hf => hf τ ⟨hτ, h⟩⟩

end Closure

section Model

variable {A κ : Type} {θ : A → κ → ℂ}

private theorem prime_ideal_from_constructible_set {X : Set A} {𝒯 : Finset (Finset κ)} (hM : presentation_data_descent_data_frobenius_lifting X θ 𝒯) (c₀ : κ)
    {W : Set A} (hW : is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W) (hc : ∃ τ ∈ W, θ τ c₀ ≠ 0) :
    (affine_substitution θ c₀ W).IsPrime ∧ integer_bounded_by_99 X θ (affine_substitution θ c₀ W) = W ∧
      ∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ affine_substitution θ c₀ W := by
  have hX := zero_set_subset_of_domain hW.1
  have h_homogeneous_in_set : ∀ (Q : MvPolynomial κ ℂ) (k : ℕ), Q.IsHomogeneous k → Q ∈ affine_substitution θ c₀ W →
      ∀ τ ∈ W, eval (θ τ) Q = 0 := fun Q k hQ hQa =>
    vanishing_on_constructible_extends hW hc (eval_homogeneous_in_function_family hQ) ((mem_ideal_iff_eval_homogeneous hQ).mp hQa)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, mem_ideal_iff_eval_normalized]
    obtain ⟨τ, hτ, h0⟩ := hc
    intro h
    simpa using h τ hτ h0
  · intro F G hFG
    have in_tsch_eval : (fun τ => θ τ c₀ * eval (θ τ) (weighted_homogenize c₀ F)) ∈ theta_specialization θ := by
      simpa using eval_homogeneous_in_function_family (θ := θ) ((isHomogeneous_X ℂ c₀).mul (homogenization_is_homogeneous_irreducible_component_dimension_3 c₀ F))
    have hcov : W ⊆ {τ ∈ X | θ τ c₀ * eval (θ τ) (weighted_homogenize c₀ F) = 0} ∪
        {τ ∈ X | eval (θ τ) (weighted_homogenize c₀ G) = 0} := by
      intro τ hτ
      by_cases h0 : θ τ c₀ = 0
      · exact Or.inl ⟨hX hτ, by rw [h0, zero_mul]⟩
      · have h := (mem_ideal_iff_eval_normalized.mp hFG) τ hτ h0
        rw [map_mul] at h
        rcases mul_eq_zero.mp h with h | h
        · refine Or.inl ⟨hX hτ, ?_⟩
          rw [theta_scaling_decomposition h0, eval_homogenization_irreducible_component_dimension_3 _ _ _ (normalized_map_c0_is_one h0), h, mul_zero, mul_zero]
        · refine Or.inr ⟨hX hτ, ?_⟩
          rw [theta_scaling_decomposition h0, eval_homogenization_irreducible_component_dimension_3 _ _ _ (normalized_map_c0_is_one h0), h, mul_zero]
    rcases hW.2.2 _ _ (zero_set_is_constructible X in_tsch_eval) (zero_set_is_constructible X (eval_homogeneous_in_function_family (homogenization_is_homogeneous_irreducible_component_dimension_3 c₀ G)))
      hcov with h1 | h1
    · exact Or.inl (mem_ideal_from_dehomogenized_vanishing fun τ hτ h0 => (mul_eq_zero.mp (h1 hτ).2).resolve_left h0)
    · exact Or.inr (mem_ideal_from_dehomogenized_vanishing fun τ hτ _ => (h1 hτ).2)
  · obtain ⟨T, hT, h_witness_103⟩ := hW.1
    ext τ
    rw [mem_vanishing_set_iff]
    constructor
    · rintro ⟨h_mem_pair_2, hτ⟩
      rw [h_witness_103]
      refine ⟨h_mem_pair_2, fun f hf => ?_⟩
      obtain ⟨k, Q, hQ, -, rfl⟩ := mem_approximation_algebra_char.mp (hT hf)
      refine hτ Q ((mem_ideal_iff_eval_homogeneous hQ).mpr fun τ' hτ' _ => ?_) k hQ
      rw [h_witness_103] at hτ'
      exact hτ'.2 _ hf
    · intro hτ
      exact ⟨hX hτ, fun Q hQa k hQ => h_homogeneous_in_set Q k hQ hQa τ hτ⟩
  · obtain ⟨τ, hτ, h0⟩ := hc
    obtain ⟨T, hT, hχ⟩ := hM.Z_F_family τ (hX hτ)
    refine ⟨T, hT, fun h => hχ ?_⟩
    have := (mem_ideal_iff_eval_normalized.mp h) τ hτ h0
    simp only [map_prod, eval_X, proportional_entries_from, Finset.prod_div_distrib, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h (by simp [h0])

private theorem zero_locus_correspondence_irreducible_component_dimension_3 [Fintype κ] {X : Set A} {𝒯 : Finset (Finset κ)} (hM : presentation_data_descent_data_frobenius_lifting X θ 𝒯) (c₀ : κ)
    (P : Ideal (MvPolynomial κ ℂ)) (hP : affine_substitution θ c₀ X ≤ P) :
    (∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
      ∃ τ ∈ integer_bounded_by_99 X θ P, θ τ c₀ ≠ 0 ∧ proportional_entries_from θ c₀ τ = x) ∧
    (P.IsPrime → (∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ P) →
      is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) (integer_bounded_by_99 X θ P) ∧ affine_substitution θ c₀ (integer_bounded_by_99 X θ P) = P) := by
  have h1 : MvPolynomial.X c₀ - 1 ∈ P := hP (X_minus_one_in_ideal_irreducible_component_dimension_3 c₀ X)
  have h_zero_locus_prop : ∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
      ∃ τ ∈ integer_bounded_by_99 X θ P, θ τ c₀ ≠ 0 ∧ proportional_entries_from θ c₀ τ = x := by
    intro x hx hT
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ F ∈ P, eval x F = 0 := fun F hF => by
      simpa [aeval_eq_eval] using hx F hF
    have hxc : x c₀ = 1 := by
      have := house_zero_eq_zero_house_function_and_theta_polynomials _ h1
      simp only [map_sub, eval_X, map_one] at this
      exact sub_eq_zero.mp this
    have hx0 : x ≠ 0 := fun h => by simp [h] at hxc
    obtain ⟨τ, hτ, s, hs, hxs⟩ := hM.image x hx0 hT fun k Q hQ image_bound =>
      house_zero_eq_zero_house_function_and_theta_polynomials Q (hP ((mem_ideal_iff_eval_homogeneous hQ).mpr fun τ hτ _ => image_bound τ hτ))
    have eval2_homogeneous_scaling_compatible_embedding_lifting : s * θ τ c₀ = 1 := by
      rw [hxs] at hxc
      simpa using hxc
    have h0 : θ τ c₀ ≠ 0 := right_ne_zero_of_mul_eq_one eval2_homogeneous_scaling_compatible_embedding_lifting
    refine ⟨τ, mem_vanishing_set_iff.mpr ⟨hτ, fun Q hQ k hk => ?_⟩, h0, ?_⟩
    · have := house_zero_eq_zero_house_function_and_theta_polynomials Q hQ
      rw [hxs, homogeneous_eval_scaling_group_action_height_bounds hk] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hs)
    · funext c
      simp only [proportional_entries_from, hxs, Pi.smul_apply, smul_eq_mul]
      rw [div_eq_iff h0]
      linear_combination (-θ τ c) * eval2_homogeneous_scaling_compatible_embedding_lifting
  refine ⟨h_zero_locus_prop, fun h_t_2 ⟨T, hT, hχ⟩ => ?_⟩
  have h_eval_vanishes : ∀ τ ∈ integer_bounded_by_99 X θ P, θ τ c₀ ≠ 0 → ∀ F ∈ P, eval (proportional_entries_from θ c₀ τ) F = 0 := by
    intro τ hτ h0 F hF
    have := (mem_vanishing_set_iff.mp hτ).2 _ (homogenization_in_ideal h1 hF) _ (homogenization_is_homogeneous_irreducible_component_dimension_3 c₀ F)
    rw [theta_scaling_decomposition h0, eval_homogenization_irreducible_component_dimension_3 _ _ _ (normalized_map_c0_is_one h0)] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ h0)
  have delta_bound_hypothesis : vanishingIdeal ℂ (zeroLocus ℂ P) = P := by
    have := h_t_2
    exact IsPrime.vanishingIdeal_zeroLocus P
  have normalized_ratio_eq_p : affine_substitution θ c₀ (integer_bounded_by_99 X θ P) = P := by
    refine le_antisymm (fun F hF => ?_) fun F hF => mem_ideal_iff_eval_normalized.mpr fun τ hτ h0 => h_eval_vanishes τ hτ h0 F hF
    have hmem : F * ∏ i ∈ T, MvPolynomial.X i ∈ vanishingIdeal ℂ (zeroLocus ℂ P) := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [aeval_eq_eval, map_mul]
      by_cases hx0 : ∏ i ∈ T, x i = 0
      · simp [map_prod, hx0]
      · obtain ⟨τ, hτ, h0, rfl⟩ := h_zero_locus_prop x hx ⟨T, hT, hx0⟩
        rw [mem_ideal_iff_eval_normalized.mp hF τ hτ h0, zero_mul]
    rw [delta_bound_hypothesis] at hmem
    exact (h_t_2.mem_or_mem hmem).resolve_right hχ
  refine ⟨?_, normalized_ratio_eq_p⟩
  have hclosed : ring_like_structure_on_relation X (theta_specialization θ) (integer_bounded_by_99 X θ P) := by
    refine ⟨{f | ∃ Q ∈ P, ∃ k, Q.IsHomogeneous k ∧ f = fun τ => eval (θ τ) Q}, ?_, ?_⟩
    · rintro f ⟨Q, -, k, hk, rfl⟩
      exact eval_homogeneous_in_function_family hk
    · ext τ
      rw [mem_vanishing_set_iff]
      constructor
      · rintro ⟨hτ, h⟩
        refine ⟨hτ, ?_⟩
        rintro f ⟨Q, hQ, k, hk, rfl⟩
        exact h Q hQ k hk
      · rintro ⟨hτ, h⟩
        exact ⟨hτ, fun Q hQ k hk => h _ ⟨Q, hQ, k, hk, rfl⟩⟩
  have kernel_nonzero : (integer_bounded_by_99 X θ P).Nonempty := by
    have : ∏ i ∈ T, MvPolynomial.X i ∉ vanishingIdeal ℂ (zeroLocus ℂ P) := by rwa [delta_bound_hypothesis]
    simp only [mem_vanishingIdeal_iff, not_forall] at this
    obtain ⟨x, hx, h_witness_102⟩ := this
    rw [aeval_eq_eval] at h_witness_102
    simp only [map_prod, eval_X] at h_witness_102
    obtain ⟨τ, hτ, -⟩ := h_zero_locus_prop x hx ⟨T, hT, h_witness_102⟩
    exact ⟨τ, hτ⟩
  rw [← constructible_set_is_self_closure hclosed]
  refine irreducible_subset_is_constructible X _ (zero_set_subset_of_domain hclosed) kernel_nonzero ?_
  intro f hf f' hf' hff'
  obtain ⟨k, F, hF, -, rfl⟩ := mem_approximation_algebra_char.mp hf
  obtain ⟨k', G, hG, -, rfl⟩ := mem_approximation_algebra_char.mp hf'
  have hFG : F * G ∈ P := by
    rw [← normalized_ratio_eq_p, mem_ideal_iff_eval_homogeneous (hF.mul hG)]
    intro τ hτ _
    simpa using hff' τ hτ
  rcases h_t_2.mem_or_mem hFG with h | h
  · exact Or.inl fun τ hτ => (mem_vanishing_set_iff.mp hτ).2 F h k hF
  · exact Or.inr fun τ hτ => (mem_vanishing_set_iff.mp hτ).2 G h k' hG

end Model

end matrix_quadratic_form_bounds.F

theorem matrix_quadratic_form_bounds.F.z_component_vanishes : matrix_quadratic_form_bounds.F.subharmonic_constancy := by
  intro A κ _ X θ 𝒯 hM
  exact ⟨fun Y hYX hY hirr => matrix_quadratic_form_bounds.F.irreducible_subset_is_constructible X Y hYX hY hirr, fun c₀ =>
    ⟨fun W hW hc => matrix_quadratic_form_bounds.F.prime_ideal_from_constructible_set hM c₀ hW hc, fun P hP => matrix_quadratic_form_bounds.F.zero_locus_correspondence_irreducible_component_dimension_3 hM c₀ P hP⟩⟩
