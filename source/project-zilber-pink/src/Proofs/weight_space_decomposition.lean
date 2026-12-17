import Mathlib
import Proofs.diophantine_lie_approximation
import Proofs.group_action_exponent
set_option autoImplicit false

open Matrix Complex MvPolynomial

namespace matrix_quadratic_form_bounds
variable {g : ℕ}

private lemma action_preserves_set_membership (hL : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance γ.1 τ ∈ symm_implies g := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private lemma group_action_identity_matrix_quadratic_form_bounds (hL : symplectic_action_axiom) (τ : triplet_structure g) : multiplicative_action_instance (1 : multiplicative_submultiplicative g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL g
  rw [h1]
  have h : omega_is_good (1 : multiplicative_submultiplicative g).1 = 1 := by simp [omega_is_good]
  rw [h]
  exact (h3 τ).1

private lemma group_action_mul_compat_matrix_quadratic_form_bounds (hL : symplectic_action_axiom) (a b : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance (a * b).1 τ = multiplicative_action_instance a.1 (multiplicative_action_instance b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  rw [h1, h1, h1]
  have hm : omega_is_good (a * b).1 = omega_is_good a.1 * omega_is_good b.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [hm]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1

private lemma filter_inter_mem {ι : Type*} {𝓕 : Set (triplet_structure g → ℂ)} (T : Set ι)
    (Z : ι → Set (triplet_structure g)) (h : ∀ i ∈ T, ring_like_structure_on_relation 𝓕 (Z i)) :
    ring_like_structure_on_relation 𝓕 {τ ∈ symm_implies g | ∀ i ∈ T, τ ∈ Z i} := by
  choose S hS one_point_weighted_sum_probabilistic_independence_bounds using h
  refine ⟨⋃ i, ⋃ hi : i ∈ T, S i hi, ?_, ?_⟩
  · simp only [Set.iUnion_subset_iff]
    exact hS
  · ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hτ, h_tau_2⟩
      refine ⟨hτ, ?_⟩
      rintro f ⟨i, hi, hf⟩
      have h' := h_tau_2 i hi
      rw [one_point_weighted_sum_probabilistic_independence_bounds i hi] at h'
      exact h'.2 f hf
    · rintro ⟨hτ, hf⟩
      refine ⟨hτ, fun i hi => ?_⟩
      rw [one_point_weighted_sum_probabilistic_independence_bounds i hi]
      exact ⟨hτ, fun f hf' => hf f ⟨i, hi, hf'⟩⟩

private lemma finite_range_finset_surjection {α β : Type*} [Nonempty α] (f : α → β)
    (h : (Set.range f).Finite) : ∃ s : Finset α, ∀ a, ∃ b ∈ s, f b = f a := by
  classical
  exact ⟨h.toFinset.image (Function.invFun f),
    fun a => ⟨Function.invFun f (f a), by simp, Function.invFun_eq ⟨a, rfl⟩⟩⟩

end matrix_quadratic_form_bounds

theorem matrix_quadratic_form_bounds.group_action_height_bounds.weight_space_decomposition : matrix_quadratic_form_bounds.symplectic_action_axiom → matrix_quadratic_form_bounds.differential_order → matrix_quadratic_form_bounds.F.base_case_prop → matrix_quadratic_form_bounds.integral_closure_valuation_2 → matrix_quadratic_form_bounds.quadratic_form_norm_bound_matrix_quadratic_form_bounds → matrix_quadratic_form_bounds.zero_locus_analyticity → matrix_quadratic_form_bounds.finite_index_zero_locus_transfer → ∀ g M 𝒯, filtration_pair g M 𝒯 →
    ∀ Γ : Subgroup (multiplicative_submultiplicative g), lift_matrix_invariance g M ≤ Γ → ∀ W, ring_like_structure_on_relation (eval_family_on_support Γ) W ↔ ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) W ∧ jet_universe_contains_special_set Γ W = W := by
  intro hL2 hA2 h_one_le_pow h_pair_data mult_eval_graded_ideal h_galois_element h_intro_18 g M 𝒯 h_intro_var_3 Γ hΓ W
  obtain ⟨e, he, bilinear_form_add_left_pointwise_product_bilinear_shift, hfb⟩ := uniform_exponent_existence hL2 h_pair_data hA2 mult_eval_graded_ideal g M 𝒯 h_intro_var_3
  obtain ⟨hstab, -, hfin, -, -, -, -, stability_result⟩ := hA2 g M 𝒯 h_intro_var_3
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨?_, ?_⟩
    · have h_set_eq_singleton : {τ ∈ matrix_quadratic_form_bounds.symm_implies g | ∀ f ∈ T, f τ = 0} =
          {τ ∈ matrix_quadratic_form_bounds.symm_implies g | ∀ f ∈ T, τ ∈ {τ ∈ matrix_quadratic_form_bounds.symm_implies g | f τ ^ e = 0}} := by
        ext τ
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hτ, h⟩
          exact ⟨hτ, fun f hf => ⟨hτ, by rw [h f hf]; exact zero_pow he.ne'⟩⟩
        · rintro ⟨hτ, h⟩
          exact ⟨hτ, fun f hf => (pow_eq_zero_iff he.ne').mp (h f hf).2⟩
      rw [h_set_eq_singleton]
      refine matrix_quadratic_form_bounds.filter_inter_mem T _ fun f hf => ?_
      obtain ⟨k, hk⟩ := hT hf
      exact h_galois_element g M 𝒯 h_intro_var_3 (2 * e * k) (fun τ => f τ ^ e) (bilinear_form_add_left_pointwise_product_bilinear_shift Γ k f hΓ hk)
    · ext τ
      constructor
      · rintro ⟨γ, hγ, τ', ⟨hτ', h0⟩, rfl⟩
        refine ⟨matrix_quadratic_form_bounds.action_preserves_set_membership hL2 γ hτ', fun f hf => ?_⟩
        obtain ⟨k, hk⟩ := hT hf
        rw [hk.inv γ hγ τ' hτ', h0 f hf, mul_zero]
      · intro hτ
        exact ⟨1, Γ.one_mem, τ, hτ, (matrix_quadratic_form_bounds.group_action_identity_matrix_quadratic_form_bounds hL2 τ).symm⟩
  · rintro ⟨hW, h_mem_9⟩
    have hWs : W ⊆ matrix_quadratic_form_bounds.symm_implies g := by
      obtain ⟨T, -, rfl⟩ := hW
      exact fun τ hτ => hτ.1
    have := hfin
    obtain ⟨s, hs⟩ := matrix_quadratic_form_bounds.finite_range_finset_surjection
      (fun γ : Γ => (QuotientGroup.mk ((γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g)⁻¹) : matrix_quadratic_form_bounds.multiplicative_submultiplicative g ⧸ matrix_quadratic_form_bounds.lift_matrix_invariance g M)) (Set.toFinite _)
    refine ⟨{f ∈ matrix_quadratic_form_bounds.eval_family_on_support Γ | ∀ τ ∈ W, f τ = 0}, fun f hf => hf.1, ?_⟩
    ext τ₀
    refine ⟨fun h => ⟨hWs h, fun f hf => hf.2 τ₀ h⟩, ?_⟩
    rintro ⟨h_tau0_nonneg, cubic_diophantine_bound_for_helper_fn⟩
    by_contra tau_le_bound
    obtain ⟨-, -, hav⟩ := (h_one_le_pow (matrix_quadratic_form_bounds.triplet_structure g) (matrix_quadratic_form_bounds.separating_model_data g M) (matrix_quadratic_form_bounds.symm_implies g) (matrix_quadratic_form_bounds.rational_theta_series M)).1 W hW
    obtain ⟨f, ⟨k, P, hP, -, rfl⟩, h_orthogonal_5, hfE⟩ :=
      hav (s.image fun γ : Γ => matrix_quadratic_form_bounds.multiplicative_action_instance (γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g).1 τ₀) (by
        intro τ hτ
        obtain ⟨γ, -, rfl⟩ := Finset.mem_image.mp hτ
        refine ⟨matrix_quadratic_form_bounds.action_preserves_set_membership hL2 _ h_tau0_nonneg, fun eventually_in_w => tau_le_bound ?_⟩
        rw [← h_mem_9]
        exact ⟨(γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g)⁻¹, Γ.inv_mem γ.2, _, eventually_in_w, by
          rw [← matrix_quadratic_form_bounds.group_action_mul_compat_matrix_quadratic_form_bounds hL2 _ _ h_tau0_nonneg, inv_mul_cancel, matrix_quadratic_form_bounds.group_action_identity_matrix_quadratic_form_bounds hL2]⟩)
    obtain ⟨F, hF, h_normalized_ratio⟩ := h_intro_18 g Γ (matrix_quadratic_form_bounds.lift_matrix_invariance g M) (e * k) _ hfin (hfb k P hP)
    have h_remaining_2 : ∀ τ ∈ W, F τ = 0 := fun τ hτ => (h_normalized_ratio τ (hWs hτ)).mpr ⟨1, Γ.one_mem, by
      rw [matrix_quadratic_form_bounds.group_action_identity_matrix_quadratic_form_bounds hL2]
      exact (pow_eq_zero_iff (by omega)).mpr (h_orthogonal_5 τ hτ)⟩
    obtain ⟨γ, hγ, h0⟩ := (h_normalized_ratio τ₀ h_tau0_nonneg).mp (cubic_diophantine_bound_for_helper_fn F ⟨hF, h_remaining_2⟩)
    have k_nonneg := (pow_eq_zero_iff (by omega)).mp h0
    obtain ⟨γ', h_mem_20, hq⟩ := hs ⟨γ, hγ⟩
    have ht : γ * (γ' : matrix_quadratic_form_bounds.multiplicative_submultiplicative g)⁻¹ ∈ matrix_quadratic_form_bounds.lift_matrix_invariance g M := by
      have h' := QuotientGroup.eq.mp hq
      simpa using (matrix_quadratic_form_bounds.lift_matrix_invariance g M).inv_mem h'
    have hx := matrix_quadratic_form_bounds.action_preserves_set_membership hL2 γ' h_tau0_nonneg
    have gamma_factorization : matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 τ₀ = matrix_quadratic_form_bounds.multiplicative_action_instance (γ * (γ' : matrix_quadratic_form_bounds.multiplicative_submultiplicative g)⁻¹).1 (matrix_quadratic_form_bounds.multiplicative_action_instance (γ' : matrix_quadratic_form_bounds.multiplicative_submultiplicative g).1 τ₀) := by
      rw [← matrix_quadratic_form_bounds.group_action_mul_compat_matrix_quadratic_form_bounds hL2 _ _ h_tau0_nonneg, inv_mul_cancel_right]
    obtain ⟨c, hc0, hc⟩ := (hstab _).mp ht _ hx
    have hinv := (stability_result k P hP).inv _ hx _ (matrix_quadratic_form_bounds.action_preserves_set_membership hL2 _ hx) c hc
    have kernel_nonzero := hfE _ (Finset.mem_image_of_mem _ h_mem_20)
    beta_reduce at hinv kernel_nonzero
    rw [gamma_factorization, hinv] at k_nonneg
    exact kernel_nonzero ((mul_eq_zero.mp k_nonneg).resolve_left (pow_ne_zero k hc0))

