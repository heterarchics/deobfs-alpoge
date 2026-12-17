import Mathlib
import Proofs.bounded_homogeneous_matrix_bounds
import Proofs.symplectic_mobius_action

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem homogeneous_eval_scaling_group_action_height_bounds {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (s : ℂ) (x : ι → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hk : ∑ i, d i = k := by
    rw [← Finsupp.degree_eq_sum]; exact (hP.degree_eq_sum_deg_support hd).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hk]
  ring

private theorem norm_bound_homogeneous_polynomial {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (x : ι → ℂ) :
    ‖eval x P‖ ≤ (∑ d ∈ P.support, ‖P.coeff d‖) * ‖x‖ ^ k := by
  rw [eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hk : ∑ i, d i = k := by
    rw [← Finsupp.degree_eq_sum]; exact (hP.degree_eq_sum_deg_support hd).symm
  rw [← hk, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _

private theorem norm_invariance_under_permutation {ι : Type} [Fintype ι] (π : ι ≃ ι) (a b : ι → ℂ)
    (h : ∀ i, ‖a (π i)‖ = ‖b i‖) : ‖a‖ = ‖b‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
      rw [← π.apply_symm_apply j, h]; exact norm_le_pi_norm b _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      rw [← h]; exact norm_le_pi_norm a _)

private theorem frac_ring_poly_reflexive {κ : Type} (x : κ → ℂ) : valid_params_probabilistic_independence_bounds x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩

private theorem frac_ring_poly_relation_is_symmetric {κ : Type} {x y : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) : valid_params_probabilistic_independence_bounds y x := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero hs, by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

private theorem relation_trans_bounded_dependence_structure {κ : Type} {x y z : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) (h' : valid_params_probabilistic_independence_bounds y z) : valid_params_probabilistic_independence_bounds x z := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

private theorem int_to_rat_mul (A B : matrix_over g ℤ) : omega_is_good (A * B) = omega_is_good A * omega_is_good B := by
  show (A * B).map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ)
  exact Matrix.map_mul

private theorem ring_hom_one_matrix_quadratic_form_bounds_2 : omega_is_good (1 : matrix_over g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem group_action_preserves_subset (hL : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance γ.1 τ ∈ symm_implies g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).1

private theorem action_composition_group_action_height_bounds_2 (hL : symplectic_action_axiom) (γ δ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance (γ * δ).1 τ = multiplicative_action_instance γ.1 (multiplicative_action_instance δ.1 τ) := by
  simp only [(hL g).1]
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, int_to_rat_mul]
  exact (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).2.2 _ ((hL g).2.1 γ).1

private theorem gl_rep_one (hL : symplectic_action_axiom) (τ : triplet_structure g) : multiplicative_action_instance (1 : multiplicative_submultiplicative g).1 τ = τ := by
  rw [(hL g).1, show (1 : multiplicative_submultiplicative g).1 = 1 from rfl, ring_hom_one_matrix_quadratic_form_bounds_2]
  exact ((hL g).2.2.1 τ).1

private theorem group_action_left_inv (hL : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance γ.1 (multiplicative_action_instance γ⁻¹.1 τ) = τ := by
  rw [← action_composition_group_action_height_bounds_2 hL _ _ hτ, mul_inv_cancel, gl_rep_one hL]

private theorem action_inverse_cancels_orbit_closure_filter (hL : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance γ⁻¹.1 (multiplicative_action_instance γ.1 τ) = τ := by
  rw [← action_composition_group_action_height_bounds_2 hL _ _ hτ, inv_mul_cancel, gl_rep_one hL]

private theorem membership_equiv_condition (hL : symplectic_action_axiom) {M : ℕ} (γ : multiplicative_submultiplicative g) :
    γ ∈ lift_matrix_invariance g M ↔ ∀ τ ∈ symm_implies g, valid_params_probabilistic_independence_bounds (rational_theta_series M τ) (rational_theta_series M (multiplicative_action_instance γ.1 τ)) := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => intro τ _; rw [gl_rep_one hL]; exact frac_ring_poly_reflexive _
  | mul x y _ _ hx hy =>
    intro τ hτ
    rw [action_composition_group_action_height_bounds_2 hL _ _ hτ]
    exact relation_trans_bounded_dependence_structure (hy τ hτ) (hx _ (group_action_preserves_subset hL y hτ))
  | inv x _ hx =>
    intro τ hτ
    have h := hx _ (group_action_preserves_subset hL x⁻¹ hτ)
    rw [group_action_left_inv hL x hτ] at h
    exact frac_ring_poly_relation_is_symmetric h

section Base
variable {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))}

private theorem existence_permutation_root_of_unity (hM : 0 < M) (hB : Base g M c 𝒯) (hL : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) :
    ∃ (π : separating_model_data g M ≃ separating_model_data g M) (ζ : separating_model_data g M → ℂ), (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧
      ∀ τ ∈ symm_implies g, ∃ s : ℂ, s ≠ 0 ∧ ‖s‖ ^ 2 = ‖(den γ.1 τ).det‖ ∧
        ∀ i, rational_theta_series M (multiplicative_action_instance γ.1 τ) (π i) = s * ζ i * rational_theta_series M τ i := by
  obtain ⟨π, ζ, hζ, -, h⟩ := hB.mono γ
  refine ⟨π, ζ, hζ, fun τ hτ => ?_⟩
  obtain ⟨s, hs, hi⟩ := h τ hτ
  have hd : (den γ.1 τ).det ≠ 0 := (((hL g).2.1 γ).2 τ hτ).1
  have hn : 8 * M ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))] at hs
    exact hd ((pow_eq_zero_iff hn).1 hs.symm)
  refine ⟨s, hs0, ?_, hi⟩
  have h2 := congrArg norm hs
  rw [norm_pow, norm_pow, show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul] at h2
  exact (pow_left_inj₀ (by positivity) (norm_nonneg _) hn).1 h2

private theorem theta_equivariance (hM : 0 < M) (hB : Base g M c 𝒯) (hL : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ₁ τ₂ : triplet_structure g}
    (h₁ : τ₁ ∈ symm_implies g) (h₂ : τ₂ ∈ symm_implies g) (h : valid_params_probabilistic_independence_bounds (rational_theta_series M τ₁) (rational_theta_series M τ₂)) :
    valid_params_probabilistic_independence_bounds (rational_theta_series M (multiplicative_action_instance γ.1 τ₁)) (rational_theta_series M (multiplicative_action_instance γ.1 τ₂)) := by
  obtain ⟨π, ζ, -, hm⟩ := existence_permutation_root_of_unity hM hB hL γ
  obtain ⟨s₁, hs₁, -, e₁⟩ := hm τ₁ h₁
  obtain ⟨s₂, hs₂, -, e₂⟩ := hm τ₂ h₂
  obtain ⟨t, ht, e⟩ := h
  refine ⟨s₂ * t / s₁, div_ne_zero (mul_ne_zero hs₂ ht) hs₁, funext fun j => ?_⟩
  obtain ⟨i, rfl⟩ := π.surjective j
  rw [Pi.smul_apply, smul_eq_mul, e₁, e₂, e, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
    eq_div_iff hs₁]
  ring

private theorem zero_set_preserved_under_action (hM : 0 < M) (hB : Base g M c 𝒯) (hL : symplectic_action_axiom) (γ : multiplicative_submultiplicative g)
    {f : triplet_structure g → ℂ} (hf : f ∈ unrestricted_homogeneous_eval_set (g := g) M) :
    ∃ f' ∈ unrestricted_homogeneous_eval_set (g := g) M, ∀ τ ∈ symm_implies g, (f' τ = 0 ↔ f (multiplicative_action_instance γ.1 τ) = 0) := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨π, ζ, -, hm⟩ := existence_permutation_root_of_unity hM hB hL γ
  let q : separating_model_data g M → MvPolynomial (separating_model_data g M) ℂ := fun j => C (ζ (π.symm j)) * X (π.symm j)
  have hQ : (bind₁ q P).IsHomogeneous k := by
    have h := hP.aeval q (n := 1) fun j => isHomogeneous_C_mul_X _ _
    rwa [one_mul, aeval_eq_bind₁] at h
  refine ⟨fun τ => eval (rational_theta_series M τ) (bind₁ q P), ⟨k, _, hQ, fun _ => trivial, rfl⟩, fun τ hτ => ?_⟩
  obtain ⟨s, hs, -, e⟩ := hm τ hτ
  have hact : rational_theta_series M (multiplicative_action_instance γ.1 τ) = s • fun j => ζ (π.symm j) * rational_theta_series M τ (π.symm j) := by
    funext j
    obtain ⟨i, rfl⟩ := π.surjective j
    rw [e, Pi.smul_apply, smul_eq_mul, π.symm_apply_apply]
    ring
  have homogeneous_form_eval_diophantine_approximation_main_2 : eval (rational_theta_series M τ) (bind₁ q P) = eval (fun j => ζ (π.symm j) * rational_theta_series M τ (π.symm j)) P := by
    change aeval (rational_theta_series M τ) (bind₁ q P) = aeval (fun j => ζ (π.symm j) * rational_theta_series M τ (π.symm j)) P
    rw [aeval_bind₁]
    refine congrArg (fun F => aeval F P) (funext fun j => ?_)
    simp [q]
  show eval (rational_theta_series M τ) (bind₁ q P) = 0 ↔ eval (rational_theta_series M (multiplicative_action_instance γ.1 τ)) P = 0
  rw [hact, homogeneous_eval_scaling_group_action_height_bounds hP, homogeneous_form_eval_diophantine_approximation_main_2, mul_eq_zero_iff_left (pow_ne_zero k hs)]

private theorem eval_is_modular_function (hB : Base g M c 𝒯) (P : MvPolynomial (separating_model_data g M) ℂ) :
    differentiable_on_matrix_subset fun τ => eval (rational_theta_series M τ) P := by
  unfold differentiable_on_matrix_subset
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiableOn_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (hB.jet_implies i)

end Base

theorem index_type_option_holds : differential_order := by
  intro g M 𝒯 h_intro_var_3
  obtain ⟨hM, -, c, c', η, -, -, -, -, -, hB⟩ := h_intro_var_3
  have hL := helper_lemma
  have hn : 8 * M ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have hN : (lift_matrix_invariance g M).Normal := ⟨fun n hn γ => by
    rw [membership_equiv_condition hL] at hn ⊢
    intro τ hτ
    have h₁ := group_action_preserves_subset hL γ⁻¹ hτ
    have h := theta_equivariance hM hB hL γ h₁ (group_action_preserves_subset hL n h₁) (hn _ h₁)
    rwa [group_action_left_inv hL γ hτ, ← action_composition_group_action_height_bounds_2 hL _ _ h₁, ← action_composition_group_action_height_bounds_2 hL _ _ hτ] at h⟩
  refine ⟨membership_equiv_condition hL, hN, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have key : ∀ γ : multiplicative_submultiplicative g, ∃ p : (separating_model_data g M ≃ separating_model_data g M) × (separating_model_data g M → ℂ), (∀ i, p.2 i ^ (8 * M ^ 2) = 1) ∧
        ∀ τ ∈ symm_implies g, ∃ s : ℂ, s ≠ 0 ∧ ∀ i, rational_theta_series M (multiplicative_action_instance γ.1 τ) (p.1 i) = s * p.2 i * rational_theta_series M τ i :=
      fun γ => by
        obtain ⟨π, ζ, hζ, h⟩ := existence_permutation_root_of_unity hM hB hL γ
        exact ⟨(π, ζ), hζ, fun τ hτ => by
          obtain ⟨s, hs, -, e⟩ := h τ hτ
          exact ⟨s, hs, e⟩⟩
    choose Φ hΦ using key
    have hroots : {z : ℂ | z ^ (8 * M ^ 2) = 1}.Finite :=
      (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)]
        exact hz
    have hfin : (Set.range Φ).Finite :=
      ((Set.finite_univ (α := separating_model_data g M ≃ separating_model_data g M)).prod
        (Set.Finite.pi (t := fun _ : separating_model_data g M => {z : ℂ | z ^ (8 * M ^ 2) = 1}) fun _ => hroots)).subset
        (by rintro _ ⟨γ, rfl⟩; exact ⟨trivial, fun i _ => (hΦ γ).1 i⟩)
    have h_c_prime_2 : ∀ γ δ, Φ γ = Φ δ → δ * γ⁻¹ ∈ lift_matrix_invariance g M := by
      intro γ δ e
      rw [membership_equiv_condition hL]
      intro τ hτ
      have h₁ := group_action_preserves_subset hL γ⁻¹ hτ
      obtain ⟨s, hs, twisted_eval_hom⟩ := (hΦ γ).2 _ h₁
      obtain ⟨t, -, etale_and_subring⟩ := (hΦ δ).2 _ h₁
      have es' : ∀ i, rational_theta_series M τ ((Φ δ).1 i) = s * (Φ δ).2 i * rational_theta_series M (multiplicative_action_instance γ⁻¹.1 τ) i := by
        intro i
        have h := twisted_eval_hom i
        rwa [e, group_action_left_inv hL γ hτ] at h
      refine ⟨t / s, div_ne_zero ?_ hs, funext fun j => ?_⟩
      · rintro rfl
        obtain ⟨T, hT, valuation_subring_integral⟩ := hB.Z_F_family _ (group_action_preserves_subset hL δ h₁)
        obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
        obtain ⟨i', rfl⟩ := (Φ δ).1.surjective i
        exact valuation_subring_integral (Finset.prod_eq_zero hi (by rw [etale_and_subring, zero_mul, zero_mul]))
      · obtain ⟨i, rfl⟩ := (Φ δ).1.surjective j
        rw [action_composition_group_action_height_bounds_2 hL _ _ hτ, etale_and_subring, Pi.smul_apply, smul_eq_mul, es', div_mul_eq_mul_div, eq_div_iff hs]
        ring
    have : Finite (multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M) := by
      have : Finite (Set.range Φ) := hfin.to_subtype
      refine Finite.of_surjective
        (fun p : Set.range Φ => (QuotientGroup.mk p.2.choose : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M)) fun q => ?_
      induction q using QuotientGroup.induction_on with
      | H γ =>
        refine ⟨⟨Φ γ, γ, rfl⟩, ?_⟩
        have hc := (⟨γ, rfl⟩ : Φ γ ∈ Set.range Φ).choose_spec
        show (QuotientGroup.mk _ : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M) = QuotientGroup.mk γ
        rw [QuotientGroup.eq]
        simpa [mul_assoc] using hN.conj_mem _ (h_c_prime_2 _ _ hc) (⟨γ, rfl⟩ : Φ γ ∈ Set.range Φ).choose⁻¹
    exact Subgroup.finiteIndex_of_finite_quotient
  ·
    intro τ hτ h0
    obtain ⟨T, hT, valuation_subring_integral⟩ := hB.Z_F_family τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
    exact valuation_subring_integral (Finset.prod_eq_zero hi (congrFun h0 i))
  ·
    rintro γ W ⟨T, hT, rfl⟩
    refine ⟨{f' | f' ∈ unrestricted_homogeneous_eval_set M ∧ ∃ f ∈ T, ∀ τ ∈ symm_implies g, (f' τ = 0 ↔ f (multiplicative_action_instance γ⁻¹.1 τ) = 0)},
      fun f' hf' => hf'.1, ?_⟩
    ext τ
    constructor
    · rintro ⟨σ, ⟨hσ, hz⟩, rfl⟩
      refine ⟨group_action_preserves_subset hL γ hσ, fun f' ⟨_, f, hf, hiff⟩ => (hiff _ (group_action_preserves_subset hL γ hσ)).2 ?_⟩
      rw [action_inverse_cancels_orbit_closure_filter hL γ hσ]
      exact hz f hf
    · rintro ⟨hτ, hz⟩
      refine ⟨multiplicative_action_instance γ⁻¹.1 τ, ⟨group_action_preserves_subset hL _ hτ, fun f hf => ?_⟩, group_action_left_inv hL γ hτ⟩
      obtain ⟨f', hf', hiff⟩ := zero_set_preserved_under_action hM hB hL γ⁻¹ (hT hf)
      exact (hiff τ hτ).1 (hz f' ⟨hf', f, hf, hiff⟩)
  ·
    rintro W ⟨T, hT, rfl⟩
    ext τ
    constructor
    · rintro ⟨γ, hγ, τ', ⟨hτ', hz⟩, rfl⟩
      refine ⟨group_action_preserves_subset hL γ hτ', fun f hf => ?_⟩
      obtain ⟨t, -, e⟩ := (membership_equiv_condition hL γ).1 hγ τ' hτ'
      have h0 := hz f hf
      obtain ⟨k, P, hP, -, rfl⟩ := hT hf
      show eval (rational_theta_series M (multiplicative_action_instance γ.1 τ')) P = 0
      have k_nonneg : eval (rational_theta_series M τ') P = 0 := h0
      rw [e, homogeneous_eval_scaling_group_action_height_bounds hP, k_nonneg, mul_zero]
    · intro hτ
      exact ⟨1, one_mem _, τ, hτ, (gl_rep_one hL τ).symm⟩
  ·
    intro γ τ hτ
    obtain ⟨π, ζ, hζ, hm⟩ := existence_permutation_root_of_unity hM hB hL γ
    obtain ⟨s, -, hs, e⟩ := hm τ hτ
    have h : ‖rational_theta_series M (multiplicative_action_instance γ.1 τ)‖ = ‖s‖ * ‖rational_theta_series M τ‖ := by
      rw [← norm_smul]
      refine norm_invariance_under_permutation π _ _ fun i => ?_
      rw [e, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_eq_one_of_pow_eq_one (hζ i) hn, mul_one]
    rw [h, mul_pow, hs]
  ·
    intro k P hP
    refine ⟨eval_is_modular_function hB P, fun τ _ τ' _ s e => ?_, ⟨∑ d ∈ P.support, ‖P.coeff d‖, fun τ _ => ?_⟩⟩
    · show eval (rational_theta_series M τ') P = s ^ k * eval (rational_theta_series M τ) P
      rw [e, homogeneous_eval_scaling_group_action_height_bounds hP]
    · exact norm_bound_homogeneous_polynomial hP _

end matrix_quadratic_form_bounds
