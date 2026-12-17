module
public import Proofs.gaussian_sum_mod_projection
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

def parity_preserving_map {M : ℕ} (σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) : Prop :=
  ∀ s j, ((σ s).1 j : ℕ) % 2 = s.1 j ∧ ((σ s).2 j : ℕ) % 2 = s.2 j

def product_over_parity_maps (M : ℕ) (σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) : generated_subalgebra_closure g M :=
  ∏ s, ⟨theta_series_with_characteristic M (σ s), eisenstein_series_in_lattice M (σ s)⟩

private theorem parity_iff_identity {M : ℕ} (σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) :
    parity_preserving_map σ ↔ ∀ s, mod_two_projection (σ s) = s := by
  simp [parity_preserving_map, mod_two_projection, Prod.ext_iff, funext_iff, Fin.ext_iff, forall_and]

theorem automorphism_data_structure.perm_parity_equivalence {M : ℕ} (h2 : 2 ∣ M) (Γ : automorphism_data_structure g M) :
    ∃ e : Equiv.Perm (derivation_rank_kernel_structure g 2), ∀ σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M,
      (parity_preserving_map σ ↔ parity_preserving_map (Γ.perm ∘ σ ∘ e)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨1, fun σ => ⟨fun _ s j => ((σ s).1 j).elim0, fun _ s j => ((σ s).1 j).elim0⟩⟩
  have two_dvd_m : 2 ≤ M := Nat.le_of_dvd hM h2
  set p : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g 2 := fun t => mod_two_projection (Γ.perm (embed_mod_two_into_mod_M two_dvd_m t)) with hp
  have hcomm : ∀ a, mod_two_projection (Γ.perm a) = p (mod_two_projection a) := fun a => by
    have h : same_parity_mod_two a (embed_mod_two_into_mod_M two_dvd_m (mod_two_projection a)) :=
      (equiv_iff_mod_two_eq _ _).2 (mod_two_projection_is_left_inverse two_dvd_m _).symm
    exact (equiv_iff_mod_two_eq _ _).1 (Γ.perm_preserves_parity _ _ h)
  have hsurj : Function.Surjective p := fun t => ⟨mod_two_projection (Γ.perm.symm (embed_mod_two_into_mod_M two_dvd_m t)), by
    rw [← hcomm, Equiv.apply_symm_apply, mod_two_projection_is_left_inverse]⟩
  have hinj : Function.Injective p := Finite.injective_iff_surjective.2 hsurj
  refine ⟨(Equiv.ofBijective p ⟨hinj, hsurj⟩).symm, fun σ => ?_⟩
  have hpe : ∀ s, p ((Equiv.ofBijective p ⟨hinj, hsurj⟩).symm s) = s :=
    (Equiv.ofBijective p ⟨hinj, hsurj⟩).apply_symm_apply
  simp only [parity_iff_identity, Function.comp_apply, hcomm]
  constructor
  · intro h s
    rw [h, hpe]
  · intro h s
    obtain ⟨t, rfl⟩ := (Equiv.ofBijective p ⟨hinj, hsurj⟩).symm.surjective s
    exact hinj ((h t).trans (hpe t).symm)
theorem norm_exponential_decay (g : ℕ) {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {c : ℝ}
    (hc : 0 < c) : ∃ C c' : ℝ, 0 < c' ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ →
      ∀ σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M, parity_preserving_map σ →
        ‖product_theta_series_over_sigma M τ σ‖ ≤ C * Real.exp (-c' * trace_imaginary τ) := by
  obtain ⟨C₀, hC₀⟩ := uniform_boundedness_of_discrete_sum g hc
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set K := max C₀ 1
  set B : derivation_rank_kernel_structure g M → ℝ := fun x => ∑' n : Fin g → ℤ,
    Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ j, ((n j : ℝ) + ((x.1 j : ℕ) : ℝ) / M) ^ 2) with hB
  have hB0 : ∀ x, 0 ≤ B x := fun x => tsum_nonneg fun n => (Real.exp_pos _).le
  refine ⟨(∑ x, B x) * K ^ Fintype.card (derivation_rank_kernel_structure g 2), Real.pi * c * (1 / M) ^ 2 / 2, by positivity,
    fun τ hτ σ hσ => ?_⟩
  set s₀ : derivation_rank_kernel_structure g 2 := (fun _ => 1, fun _ => 0)
  have h₀ : ‖theta_series_zero_linear_term M τ (σ s₀)‖ ≤ Real.exp (-(Real.pi * c * (1 / M) ^ 2 / 2) * trace_imaginary τ) * ∑ x, B x := by
    have hθ : theta_series_zero_linear_term M τ (σ s₀) = shifted_lattice_sum 0 τ (fun j => (((σ s₀).1 j : ℕ) : ℝ) / M)
        fun j => ((((((σ s₀).2 j : ℕ) : ℝ) / M : ℝ)) : ℂ) := by
      rw [theta_series_zero_linear_term, eq_zero_gaussian_theta_transformations, rational_point_lattice_term]
      congr 1
      funext j
      simp
    rw [hθ]
    refine (gaussian_sum_bound_gaussian_theta_transformations hc (by positivity) hτ _ _ fun j n =>
      diophantine_lower_bound_gaussian_theta_transformations hM h2 (hσ s₀ j).1 n).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun x _ => hB0 x) (Finset.mem_univ (σ s₀)))
      (Real.exp_pos _).le
  have h₁ : ∀ s, ‖theta_series_zero_linear_term M τ (σ s)‖ ≤ K := fun s =>
    ((norm_le_pi_norm (theta_series_zero_linear_term M τ) (σ s)).trans (hC₀ _ τ hτ)).trans (le_max_left _ _)
  have h_prod_bound : ∏ s ∈ Finset.univ.erase s₀, ‖theta_series_zero_linear_term M τ (σ s)‖ ≤
      K ^ Fintype.card (derivation_rank_kernel_structure g 2) :=
    calc _ ≤ ∏ _s ∈ Finset.univ.erase s₀, K :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ => h₁ s
      _ = K ^ (Finset.univ.erase s₀).card := Finset.prod_const K
      _ ≤ K ^ Fintype.card (derivation_rank_kernel_structure g 2) :=
          pow_le_pow_right₀ (le_max_right _ _) (Finset.card_erase_le.trans_eq Finset.card_univ)
  rw [product_theta_series_over_sigma, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
  calc _ ≤ Real.exp (-(Real.pi * c * (1 / M) ^ 2 / 2) * trace_imaginary τ) * (∑ x, B x) *
        K ^ Fintype.card (derivation_rank_kernel_structure g 2) :=
        mul_le_mul h₀ h_prod_bound (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans h₀)
    _ = _ := by ring

def ideal_radical_nonvanishing (g M : ℕ) : Prop :=
  (∀ σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M, parity_preserving_map σ →
    product_over_parity_maps M σ ∈ (Ideal.span (Set.range fun f : Frame g M =>
      (⟨frame_polynomial_gaussian_theta_transformations M f, frame_product_in_lattice M f⟩ : generated_subalgebra_closure g M))).radical ∧
    product_over_parity_maps M σ ∈ (Ideal.span (Set.range fun E : Fin g → derivation_rank_kernel_structure g M =>
      (⟨frame_determinant_element M E, multi_eisenstein_in_lattice M E⟩ : generated_subalgebra_closure g M))).radical) ∧
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∃ σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M, parity_preserving_map σ ∧ product_theta_series_over_sigma M τ σ ≠ 0

private theorem product_component_formula (M : ℕ) (σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M)
    (x : invertible_matrix_opens g) :
    (product_over_parity_maps M σ).1.1 x = x.1 none ^ 4 ^ g * product_theta_series_over_sigma M (matrix_from_extended_function x.1) σ := by
  have h : (product_over_parity_maps M σ).1 = ∏ s, theta_series_with_characteristic M (σ s) := by
    simp [product_over_parity_maps]
  change smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (product_over_parity_maps M σ).1 = _
  rw [h, map_prod]
  change ∏ s, (theta_series_with_characteristic M (σ s)).1 x = _
  simp only [eval_of_single_coefficient, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    card_eq_four_pow_g, product_theta_series_over_sigma]

private theorem radical_membership_from_norm_bound {M : ℕ} (hB : integral_dependence_property_gaussian_theta_transformations g M) {ι : Type}
    [Fintype ι] {N : ℕ} (hN : 0 < N) (G : ι → localized_ring_gaussian_theta_transformations g) (hG : ∀ i, G i ∈ generated_subalgebra_closure g M)
    (f : Matrix (Fin g) (Fin g) ℂ → ι → ℂ)
    (hGf : ∀ i (x : invertible_matrix_opens g), (G i).1 x = x.1 none ^ (N * 4 ^ g) * f (matrix_from_extended_function x.1) i)
    (σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) {C : ℝ}
    (hC : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ‖product_theta_series_over_sigma M τ σ‖ ^ N ≤ C * ‖f τ‖) :
    product_over_parity_maps M σ ∈ (Ideal.span (Set.range fun i => (⟨G i, hG i⟩ : generated_subalgebra_closure g M))).radical := by
  have hχ : ∀ x : invertible_matrix_opens g, ((product_over_parity_maps M σ).1 ^ N).1 x =
      x.1 none ^ (N * 4 ^ g * 1) * product_theta_series_over_sigma M (matrix_from_extended_function x.1) σ ^ N := fun x => by
    change smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x ((product_over_parity_maps M σ).1 ^ N) = _
    rw [map_pow]
    change ((product_over_parity_maps M σ).1.1 x) ^ N = _
    rw [product_component_formula, mul_pow, ← pow_mul, mul_one, mul_comm (4 ^ g) N]
  have hbound : ∀ x : invertible_matrix_opens g, ‖((product_over_parity_maps M σ).1 ^ N).1 x‖ ≤
      C * ‖fun i => (G i).1 x‖ ^ 1 := fun x => by
    have ratio_le_sum_cross : (fun i => (G i).1 x) = x.1 none ^ (N * 4 ^ g) • f (matrix_from_extended_function x.1) :=
      funext fun i => by rw [hGf, Pi.smul_apply, smul_eq_mul]
    rw [hχ, ratio_le_sum_cross, pow_one]
    simp only [norm_smul, norm_mul, norm_pow, mul_one]
    calc ‖x.1 none‖ ^ (N * 4 ^ g) * ‖product_theta_series_over_sigma M (matrix_from_extended_function x.1) σ‖ ^ N
        ≤ ‖x.1 none‖ ^ (N * 4 ^ g) * (C * ‖f (matrix_from_extended_function x.1)‖) :=
          mul_le_mul_of_nonneg_left (hC _ x.2) (by positivity)
      _ = C * (‖x.1 none‖ ^ (N * 4 ^ g) * ‖f (matrix_from_extended_function x.1)‖) := by ring
  obtain ⟨m, Q, hQ, heq⟩ := hB ι (N * 4 ^ g) 1 G ((product_over_parity_maps M σ).1 ^ N)
    (fun i => ⟨hG i, fun τ => f τ i, hGf i⟩) (by positivity)
    ((generated_subalgebra_closure g M).pow_mem (product_over_parity_maps M σ).2 N)
    ⟨fun τ => product_theta_series_over_sigma M τ σ ^ N, hχ⟩ ⟨C, hbound⟩
  set G' : ι → generated_subalgebra_closure g M := fun i => ⟨G i, hG i⟩ with hG'
  have complex_sign_to_zmod2 : ∀ R : MvPolynomial ι ℚ, (generated_subalgebra_closure g M).val (MvPolynomial.aeval G' R) =
      MvPolynomial.aeval G R := fun R =>
    AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℚ) (f := G') (generated_subalgebra_closure g M).val) R
  have heq' : (product_over_parity_maps M σ ^ N) ^ m + ∑ j ∈ Finset.range m,
      MvPolynomial.aeval G' (Q (m - j)) * (product_over_parity_maps M σ ^ N) ^ j = 0 := by
    have hc : ∀ R : MvPolynomial ι ℚ, ((MvPolynomial.aeval G' R : generated_subalgebra_closure g M) : localized_ring_gaussian_theta_transformations g) =
        MvPolynomial.aeval G R := complex_sign_to_zmod2
    have key : (((product_over_parity_maps M σ ^ N) ^ m + ∑ j ∈ Finset.range m,
        MvPolynomial.aeval G' (Q (m - j)) * (product_over_parity_maps M σ ^ N) ^ j : generated_subalgebra_closure g M) : localized_ring_gaussian_theta_transformations g) =
          ((0 : generated_subalgebra_closure g M) : localized_ring_gaussian_theta_transformations g) := by
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_zero,
        AddSubmonoidClass.coe_finsetSum, hc]
      exact heq
    exact Subtype.val_injective key
  have hmem : ∀ j ∈ Finset.range m, MvPolynomial.aeval G' (Q (m - j)) * (product_over_parity_maps M σ ^ N) ^ j ∈
      Ideal.span (Set.range G') := fun j hj =>
    Ideal.mul_mem_right _ _ (homogeneous_poly_in_ideal_span G' (hQ (m - j))
      (by have := Finset.mem_range.1 hj; rw [mul_one]; omega))
  refine ⟨N * m, ?_⟩
  rw [pow_mul, eq_neg_of_add_eq_zero_left heq']
  exact neg_mem (Ideal.sum_mem _ hmem)

private theorem radical_membership_main {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (hB : integral_dependence_property_gaussian_theta_transformations g M)
    {c : ℝ} (hc : 0 < c) (h_main_bound_3 : uniform_density_condition g M c) {ι : Type} [Fintype ι] [Nonempty ι] {k : ℕ} (hk : 0 < k)
    (F : ι → localized_ring_gaussian_theta_transformations g) (hF : ∀ i, F i ∈ generated_subalgebra_closure g M) (f : Matrix (Fin g) (Fin g) ℂ → ι → ℂ)
    (hFf : ∀ i (x : invertible_matrix_opens g), (F i).1 x = x.1 none ^ k * f (matrix_from_extended_function x.1) i)
    (hf : ∀ (Γ : automorphism_data_structure g M) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ → ∀ i', ∃ i,
      ‖f τ i‖ = ‖Γ.factor τ‖ ^ k * ‖f (Γ.act τ) i'‖)
    {C₃ K : ℝ} (nd_coeff_result : 0 < C₃)
    (ideal_restriction_norm_bound : ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ → C₃ * Real.exp (-K * trace_imaginary τ / M ^ 2) ≤ ‖f τ‖)
    (hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ → 1 / 2 ≤ ‖theta_series_zero_linear_term M τ‖)
    {σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M} (hσ : parity_preserving_map σ) :
    product_over_parity_maps M σ ∈ (Ideal.span (Set.range fun i => (⟨F i, hF i⟩ : generated_subalgebra_closure g M))).radical := by
  have : Nonempty (derivation_rank_kernel_structure g M) := ⟨(fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)⟩
  obtain ⟨C₁, c', hc', hχ₁⟩ := norm_exponential_decay g hM h2 hc
  obtain ⟨D, hD0, hχ⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ → ∀ σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M,
      parity_preserving_map σ → ‖product_theta_series_over_sigma M τ σ‖ ≤ D * Real.exp (-c' * trace_imaginary τ) :=
    ⟨max C₁ 0, le_max_right _ _, fun τ hτ σ hσ =>
      (hχ₁ τ hτ σ hσ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
  obtain ⟨N, transition_bound, h_n_ne_zero⟩ : ∃ N : ℕ, k ≤ N * 4 ^ g ∧ K / M ^ 2 ≤ N * c' := by
    refine ⟨k + ⌈K / M ^ 2 / c'⌉₊, (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity)), ?_⟩
    have h1 := Nat.le_ceil (K / M ^ 2 / c')
    rw [div_le_iff₀ hc'] at h1
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hc'.le]
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at transition_bound
      omega
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, k + r = N * 4 ^ g := ⟨N * 4 ^ g - k, by omega⟩
  let G : ι × derivation_rank_kernel_structure g M → localized_ring_gaussian_theta_transformations g := fun p => F p.1 * theta_series_with_characteristic M p.2 ^ r
  have hG : ∀ p, G p ∈ generated_subalgebra_closure g M := fun p =>
    (generated_subalgebra_closure g M).mul_mem (hF p.1) ((generated_subalgebra_closure g M).pow_mem (eisenstein_series_in_lattice M p.2) r)
  let product_at_index_definition : Matrix (Fin g) (Fin g) ℂ → ι × derivation_rank_kernel_structure g M → ℂ := fun τ p =>
    f τ p.1 * theta_series_zero_linear_term M τ p.2 ^ r
  have hGf : ∀ p (x : invertible_matrix_opens g), (G p).1 x = x.1 none ^ (N * 4 ^ g) * product_at_index_definition (matrix_from_extended_function x.1) p := by
    intro p x
    change smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (F p.1 * theta_series_with_characteristic M p.2 ^ r) = _
    rw [map_mul, map_pow]
    change (F p.1).1 x * ((theta_series_with_characteristic M p.2).1 x) ^ r = _
    rw [hFf, eval_of_single_coefficient, ← hr]
    ring
  have hbound : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ‖product_theta_series_over_sigma M τ σ‖ ^ N ≤ D ^ N / C₃ * 2 ^ r * ‖product_at_index_definition τ‖ := by
    intro τ hτ
    obtain ⟨Γ, hΓ⟩ := h_main_bound_3 τ hτ
    obtain ⟨e, he⟩ := Γ.perm_parity_equivalence h2
    have hμ : 0 < ‖Γ.factor τ‖ := norm_pos_iff.2 (Γ.scalar_nonzero_from_nonzero_component τ hτ)
    have h_theta_mem : ∀ a, ‖theta_series_zero_linear_term M τ a‖ = ‖Γ.factor τ‖ * ‖theta_series_zero_linear_term M (Γ.act τ) (Γ.perm a)‖ := fun a => by
      rw [Γ.gaussian_sum_scaling τ hτ a, norm_mul, norm_mul, norm_pow, unit_norm_eq_one_x, one_pow, one_mul]
    have h_apply_13 := norm_scaling_under_permutation Γ.perm e.symm h_theta_mem σ
    rw [Equiv.symm_symm] at h_apply_13
    have hσ' : parity_preserving_map fun s => Γ.perm (σ (e s)) := (he σ).1 hσ
    have ht : 0 ≤ trace_imaginary (Γ.act τ) := Finset.sum_nonneg fun j _ => hc.le.trans (hΓ.2.2.1 j)
    have h1 : ‖product_theta_series_over_sigma M (Γ.act τ) fun s => Γ.perm (σ (e s))‖ ^ N ≤
        D ^ N * Real.exp (-K * trace_imaginary (Γ.act τ) / M ^ 2) := by
      calc _ ≤ (D * Real.exp (-c' * trace_imaginary (Γ.act τ))) ^ N :=
            pow_le_pow_left₀ (norm_nonneg _) (hχ _ hΓ _ hσ') N
        _ = D ^ N * Real.exp (-c' * trace_imaginary (Γ.act τ)) ^ N := mul_pow _ _ _
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hD0 _)
          rw [← Real.exp_nat_mul, Real.exp_le_exp]
          have : -K * trace_imaginary (Γ.act τ) / M ^ 2 = -(K / M ^ 2) * trace_imaginary (Γ.act τ) := by ring
          rw [this]
          linarith [mul_le_mul_of_nonneg_right h_n_ne_zero ht]
    have h2' : C₃ * Real.exp (-K * trace_imaginary (Γ.act τ) / M ^ 2) ≤ ‖f (Γ.act τ)‖ := ideal_restriction_norm_bound _ hΓ
    have h3 : 1 ≤ (2 * ‖theta_series_zero_linear_term M (Γ.act τ)‖) ^ r := one_le_pow₀ (by linarith [hθ _ hΓ])
    obtain ⟨i', hi'⟩ := sup_norm_attained_gaussian_theta_transformations (f (Γ.act τ))
    obtain ⟨a', ha'⟩ := sup_norm_attained_gaussian_theta_transformations (theta_series_zero_linear_term M (Γ.act τ))
    obtain ⟨i, hi⟩ := hf Γ τ hτ i'
    have hg : ‖product_at_index_definition τ (i, Γ.perm.symm a')‖ ≤ ‖product_at_index_definition τ‖ := norm_le_pi_norm _ _
    have h_estimate : ‖product_at_index_definition τ (i, Γ.perm.symm a')‖ = ‖Γ.factor τ‖ ^ (N * 4 ^ g) *
        (‖f (Γ.act τ) i'‖ * ‖theta_series_zero_linear_term M (Γ.act τ) a'‖ ^ r) := by
      change ‖f τ i * theta_series_zero_linear_term M τ (Γ.perm.symm a') ^ r‖ = _
      rw [norm_mul, norm_pow, hi, h_theta_mem, Equiv.apply_symm_apply, ← hr]
      ring
    have hE : Real.exp (-K * trace_imaginary (Γ.act τ) / M ^ 2) ≤ ‖f (Γ.act τ)‖ / C₃ := by
      rw [le_div_iff₀ nd_coeff_result]
      linarith
    rw [h_apply_13, mul_pow, ← pow_mul]
    calc ‖Γ.factor τ‖ ^ (4 ^ g * N) * ‖product_theta_series_over_sigma M (Γ.act τ) fun s => Γ.perm (σ (e s))‖ ^ N
        ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * Real.exp (-K * trace_imaginary (Γ.act τ) / M ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ)‖ / C₃)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (pow_nonneg hD0 _)) (by positivity)
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ)‖ / C₃)) *
            (2 * ‖theta_series_zero_linear_term M (Γ.act τ)‖) ^ r :=
          le_mul_of_one_le_right (mul_nonneg (by positivity)
            (mul_nonneg (pow_nonneg hD0 _) (div_nonneg (norm_nonneg _) nd_coeff_result.le))) h3
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ) i'‖ / C₃)) *
            (2 * ‖theta_series_zero_linear_term M (Γ.act τ) a'‖) ^ r := by
          gcongr
      _ = D ^ N / C₃ * 2 ^ r * (‖Γ.factor τ‖ ^ (N * 4 ^ g) *
            (‖f (Γ.act τ) i'‖ * ‖theta_series_zero_linear_term M (Γ.act τ) a'‖ ^ r)) := by
          rw [mul_comm (4 ^ g) N]
          ring
      _ ≤ D ^ N / C₃ * 2 ^ r * ‖product_at_index_definition τ‖ := by
          rw [← h_estimate]
          exact mul_le_mul_of_nonneg_left hg
            (mul_nonneg (div_nonneg (pow_nonneg hD0 _) nd_coeff_result.le) (by positivity))
  refine Ideal.radical_mono ?_ (radical_membership_from_norm_bound hB hN G hG product_at_index_definition hGf σ hbound)
  rw [Ideal.span_le]
  rintro _ ⟨p, rfl⟩
  have hp : (⟨G p, hG p⟩ : generated_subalgebra_closure g M) =
      ⟨F p.1, hF p.1⟩ * ⟨theta_series_with_characteristic M p.2, eisenstein_series_in_lattice M p.2⟩ ^ r :=
    Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_pow])
  exact Set.mem_of_eq_of_mem hp (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨p.1, rfl⟩))

theorem ideal_radical_nonvanishing_from_hypothesis {g M : ℕ} {c : ℝ} (hL : good_pair_condition_gaussian_theta_transformations_3 g c M)
    (hF : ∀ g' ≤ g, all_properties_at_M g' M) : ideal_radical_nonvanishing g M := by
  have hc := hL.good_pair_c_positive
  have hM := hL.to_nat_primrec
  have h4 := hL.four_divides_M
  have hA := hL.prop_gives_prop_M
  have h_uniform_density : uniform_density_condition g M c := hL.good_pair_subproperty le_rfl
  obtain ⟨K₁, -, hW⟩ := theta_lower_bound_all_m g hc
  obtain ⟨K₂, -, hD⟩ := theta_series_lower_bound g hc
  obtain ⟨K₃, -, hP⟩ := theta_series_even_lower_bound g hc
  have h_span_insert : approximation_error_bound_gaussian_theta_transformations_4 g c (1 / 2) M :=
    (hA g le_rfl).1.mono (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast factorial_bound_at_least_two g))
  have h2 : 2 ∣ M := (by norm_num : 2 ∣ 4).trans h4
  have two_dvd_m : 2 ≤ M := Nat.le_of_dvd hM h2
  have hB := (hF g le_rfl).2.2.2.1
  have : Nonempty (derivation_rank_kernel_structure g M) := ⟨(fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)⟩
  have hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ → 1 / 2 ≤ ‖theta_series_zero_linear_term M τ‖ := fun τ hτ => by
    obtain ⟨l, l_ne_one, hl⟩ := existence_bounded_coefficient_decomposition_gaussian_theta_transformations (g := g) hM 0
    have h := h_span_insert τ hτ 0 (fun j => by simp) 0 (by simp)
    rw [hl 0 τ hτ.1 0] at h
    have ht : theta_function_kernel τ 0 (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by simp [theta_function_kernel]
    have hw : multiset_product_of_reals (0 : Multiset (Fin g)) (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by
      simp [multiset_product_of_reals]
    rw [ht, hw, norm_one] at h
    simp only [mul_one] at h
    have h_pos_zero_two : ∀ a, rational_point_lattice_term 0 M τ 0 a = theta_series_zero_linear_term M τ a := fun a => by
      rw [theta_series_zero_linear_term, eq_zero_gaussian_theta_transformations]
    simp only [h_pos_zero_two] at h
    have hS : ‖∑ a, l a * theta_series_zero_linear_term M τ a‖ ≤ ‖theta_series_zero_linear_term M τ‖ :=
      calc ‖∑ a, l a * theta_series_zero_linear_term M τ a‖ ≤ ∑ a, ‖l a * theta_series_zero_linear_term M τ a‖ := norm_sum_le _ _
        _ ≤ ∑ a, ‖l a‖ * ‖theta_series_zero_linear_term M τ‖ := Finset.sum_le_sum fun a _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
        _ = (∑ a, ‖l a‖) * ‖theta_series_zero_linear_term M τ‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ‖theta_series_zero_linear_term M τ‖ := mul_le_mul_of_nonneg_right l_ne_one (norm_nonneg _)
        _ = ‖theta_series_zero_linear_term M τ‖ := one_mul _
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hsq : 1 / 2 / (M : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h1 := norm_sub_norm_le (1 : ℂ) (∑ a, l a * theta_series_zero_linear_term M τ a)
    rw [norm_sub_rev, norm_one] at h1
    linarith
  obtain ⟨C₃, nd_coeff_result, h_w_plus_one⟩ := hW M hM hA
  obtain ⟨C₄, h_transfer_bound, h_proximity_bound⟩ := hD M hM hA
  refine ⟨fun σ hσ => ⟨?_, ?_⟩, fun τ hτ => ?_⟩
  · exact radical_membership_main hM h2 hB hc (h_uniform_density) (k := dimension_formula_g g)
      (by unfold dimension_formula_g; positivity) (frame_polynomial_gaussian_theta_transformations M) (frame_product_in_lattice M) (extended_frame_determinant M)
      (eval_of_frame_construction M) (fun Γ τ hτ f' => ⟨Γ.perm.symm ∘ f', by
        rw [Γ.frame_measure_product_factorization hτ, norm_mul, norm_mul, norm_pow, norm_pow, unit_norm_eq_one_x, one_pow, one_mul,
          show Γ.perm ∘ (Γ.perm.symm ∘ f') = f' from funext fun x => Γ.perm.apply_symm_apply (f' x)]⟩)
      nd_coeff_result h_w_plus_one hθ hσ
  · exact radical_membership_main hM h2 hB hc (h_uniform_density) (k := g + 2) (by omega) (frame_determinant_element M)
      (multi_eisenstein_in_lattice M) (determinant_of_column_matrix M) (eval_of_family_construction_gaussian_theta_transformations M) (fun Γ τ hτ E => ⟨Γ.perm.symm ∘ E, by
        rw [Γ.determinant_factorization_via_embedding τ hτ, norm_mul, norm_mul, norm_pow, norm_pow, unit_norm_eq_one_x, one_pow,
          one_mul, show Γ.perm ∘ (Γ.perm.symm ∘ E) = E from funext fun x => Γ.perm.apply_symm_apply (E x)]⟩)
      h_transfer_bound h_proximity_bound hθ hσ
  · obtain ⟨Γ, hΓ⟩ := h_uniform_density τ hτ
    obtain ⟨e, he⟩ := Γ.perm_parity_equivalence h2
    obtain ⟨C₅, obtain_cover, lam_pow_bound⟩ := hP M hM hL.prop_gives_prop_half_M h2
    choose σ' h_sigma_prop_3 h_sigma_exists using fun t : derivation_rank_kernel_structure g 2 => lam_pow_bound (Γ.act τ) hΓ (embed_mod_two_into_mod_M two_dvd_m t)
    have hσ' : parity_preserving_map σ' := (parity_iff_identity σ').2 fun t =>
      ((equiv_iff_mod_two_eq _ _).1 (h_sigma_prop_3 t)).trans (mod_two_projection_is_left_inverse two_dvd_m t)
    refine ⟨fun s => Γ.perm.symm (σ' (e.symm s)), (he _).2 ?_, ?_⟩
    · have hcomp : (Γ.perm ∘ (fun s => Γ.perm.symm (σ' (e.symm s))) ∘ e) = σ' := funext fun s => by simp
      rw [hcomp]
      exact hσ'
    · rw [product_theta_series_over_sigma, Finset.prod_ne_zero_iff]
      intro s _
      rw [Γ.gaussian_sum_scaling τ hτ, Equiv.apply_symm_apply]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ fun h0 => ?_) (Γ.scalar_nonzero_from_nonzero_component τ hτ)) fun h0 => ?_
      · have h1 := unit_norm_eq_one_x M
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      · have h1 := h_sigma_exists (e.symm s)
        rw [h0, norm_zero] at h1
        exact absurd h1 (not_le.2 (mul_pos obtain_cover (Real.exp_pos _)))

theorem divisibility_threshold_existence (hr : global_uniform_bound_gaussian_theta_transformations) (hf : all_properties_hold_eventually) (g : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ideal_radical_nonvanishing g M := by
  obtain ⟨c, M₀, hL⟩ := prop_holds_for_divisible_M hr g
  choose M₁ hM₁ using hf
  refine ⟨M₀ + ∑ g' ∈ Finset.range (g + 1), M₁ g', fun M hM m_le_m_sq h4 => ?_⟩
  refine ideal_radical_nonvanishing_from_hypothesis (hL M (by omega) hM h4) fun g' hg' => ?_
  have hle : M₁ g' ≤ ∑ g' ∈ Finset.range (g + 1), M₁ g' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hg'))
  exact hM₁ g' M hM (by omega) h4

end bounded_height_framework_2.gaussian_theta_transformations
