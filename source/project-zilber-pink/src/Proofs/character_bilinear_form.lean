import Mathlib
import Proofs.analytic_closure_props
set_option autoImplicit false

noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex

section Basic
variable {ι : Type}

private lemma add_mul_single_index_vector_analyticity (s t : ℝ) : exp_decay_factor (s + t) = exp_decay_factor s * exp_decay_factor t := by
  unfold exp_decay_factor; rw [← Complex.exp_add]; push_cast; ring_nf

private lemma q_param_norm_formula (t : ℝ) : ‖exp_decay_factor t‖ = 1 := by
  unfold exp_decay_factor
  rw [Complex.norm_exp]
  simp

private lemma character_trivial_on_integers (z : ℤ) : exp_decay_factor z = 1 := by
  unfold exp_decay_factor
  have : (2 * (Real.pi : ℂ) * I * ((z : ℝ) : ℂ)) = (z : ℂ) * (2 * Real.pi * I) := by push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

private lemma exp_int_mul_eq_pow_single_index_vector (z : ℤ) (t : ℝ) : exp_decay_factor (z * t) = exp_decay_factor t ^ z := by
  unfold exp_decay_factor
  rw [← Complex.exp_int_mul]; push_cast; ring_nf

private lemma bilinear_form_add_left_first [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) : alternating_bilinear_form_siegel_parabolic_covering E (x + y) z = alternating_bilinear_form_siegel_parabolic_covering E x z + alternating_bilinear_form_siegel_parabolic_covering E y z := by
  simp [alternating_bilinear_form_siegel_parabolic_covering, add_dotProduct]

private lemma bilinear_form_add_right_second [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) : alternating_bilinear_form_siegel_parabolic_covering E x (y + z) = alternating_bilinear_form_siegel_parabolic_covering E x y + alternating_bilinear_form_siegel_parabolic_covering E x z := by
  simp [alternating_bilinear_form_siegel_parabolic_covering, mulVec_add, dotProduct_add]

private lemma bilinear_integer_scaling [Fintype ι] (E : Matrix ι ι ℤ) (M N : ℕ) (x y : ι → ℤ) :
    alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index M x) (apply_group_element_at_index N y) = ((x ⬝ᵥ E *ᵥ y : ℤ) : ℝ) / (M * N) := by
  simp only [alternating_bilinear_form_siegel_parabolic_covering, apply_group_element_at_index, dotProduct, mulVec, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma scaling_additive_bilinear_form_shift_operator (N : ℕ) (x y : ι → ℤ) : apply_group_element_at_index N (x + y) = apply_group_element_at_index N x + apply_group_element_at_index N y := by
  ext i; simp [apply_group_element_at_index, add_div]

private lemma scaling_scalar_mul_even {N n : ℕ} (hn : N = 2 * n) (hN : 0 < N) (x : ι → ℤ) :
    apply_group_element_at_index N ((n : ℤ) • x) = apply_group_element_at_index 2 x := by
  have quadratic_form_real_part_nonnegativity : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  ext i; simp only [apply_group_element_at_index, Pi.smul_apply, smul_eq_mul, hn]; push_cast
  field_simp

private lemma theta_norm_invariant_shift [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}
    (hθ : section_retraction_structure E J θ) (p : ι → ℝ) (d : ι → ℤ) : ‖θ (p + evaluate_over_D d)‖ = ‖θ p‖ := by
  have h2 : ‖exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D d) p / 2) * θ (p + evaluate_over_D d)‖ = ‖θ p‖ := by
    have e : exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D d) p / 2) * θ (p + evaluate_over_D d) = structure_morphism_data E (evaluate_over_D d) θ p := rfl
    rcases hθ.affine_transform d with h' | h' <;> simp [e, h']
  rwa [norm_mul, q_param_norm_formula, one_mul] at h2

private lemma theta_norm_mod2_congruence [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}
    (hθ : section_retraction_structure E J θ) (a a' : ι → ℤ) (h : ∀ i, (a i : ZMod 2) = a' i) :
    ‖θ (apply_group_element_at_index 2 a)‖ = ‖θ (apply_group_element_at_index 2 a')‖ := by
  have hd : ∀ i, ∃ d : ℤ, a i = a' i + 2 * d := by
    intro i
    obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (a' i) (a i) 2).1 (h i).symm
    exact ⟨d, by push_cast at hd; linarith⟩
  choose d hd using hd
  have : apply_group_element_at_index 2 a = apply_group_element_at_index 2 a' + evaluate_over_D d := by
    ext i; simp only [apply_group_element_at_index, evaluate_over_D, Pi.add_apply, hd i]; push_cast; ring
  rw [this, theta_norm_invariant_shift hθ]

private lemma rational_in_intermediate_field (K : IntermediateField ℚ ℂ) {N : ℕ} (hK : exp_decay_factor (1 / (2 * N ^ 2)) ∈ K) (hN : 0 < N)
    (z : ℤ) (q : ℕ) (hq : q ∣ 2 * N ^ 2) : exp_decay_factor (z / q) ∈ K := by
  obtain ⟨r, hr⟩ := hq
  have zero_character_bounded_denominator : (q : ℝ) ≠ 0 := by
    rintro h0; simp at h0; subst h0; simp at hr; omega
  have : (z : ℝ) / q = ((z * r : ℤ) : ℝ) * (1 / (2 * N ^ 2)) := by
    have hr' : (2 * (N : ℝ) ^ 2) = q * r := by exact_mod_cast hr
    rw [hr']; push_cast
    have hr0 : (r : ℝ) ≠ 0 := by
      rintro h0; rw [h0, mul_zero] at hr'; have : (0 : ℝ) < 2 * N ^ 2 := by positivity
      linarith
    field_simp
  rw [this, exp_int_mul_eq_pow_single_index_vector]
  exact zpow_mem hK _

private lemma galois_automorphism_preserves_unit_norm (K : IntermediateField ℚ ℂ) (τ : K ≃ₐ[ℚ] K) (x : K) (q : ℕ) (hq : 0 < q)
    (z : ℤ) (hx : (x : ℂ) = exp_decay_factor (z / q)) : ‖(τ x : ℂ)‖ = 1 := by
  have h1 : x ^ q = 1 := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow, hx, IntermediateField.coe_one, ← zpow_natCast, ← exp_int_mul_eq_pow_single_index_vector]
    have zero_character_bounded_denominator : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have : ((q : ℤ) : ℝ) * ((z : ℝ) / q) = ((z : ℤ) : ℝ) := by push_cast; field_simp
    rw [this, character_trivial_on_integers]
  have h2 : (τ x) ^ q = 1 := by rw [← map_pow, h1, map_one]
  apply Complex.norm_eq_one_of_pow_eq_one (n := q) _ hq.ne'
  rw [← IntermediateField.coe_pow, h2, IntermediateField.coe_one]

private lemma coprime_implies_unit_zmod {d M : ℤ} {q : ℕ} (h : IsCoprime d M) (hq : (q : ℤ) ∣ M) :
    IsUnit (d : ZMod q) := by
  obtain ⟨x, y, hxy⟩ := h
  have h' := congrArg (Int.cast : ℤ → ZMod q) hxy
  push_cast at h'
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd M q).2 hq, mul_zero, add_zero] at h'
  exact ⟨⟨_, _, by rw [mul_comm]; exact h', h'⟩, rfl⟩

private lemma integer_action_cast_compat [Fintype ι] (q : ℕ) (u : Matrix ι ι ℤ) (x : ι → ℤ) :
    (fun i => (((u *ᵥ x) i : ℤ) : ZMod q)) = u.map (Int.cast : ℤ → ZMod q) *ᵥ fun i => (x i : ZMod q) := by
  funext i
  exact RingHom.map_mulVec (Int.castRingHom (ZMod q)) u x i

private lemma zmod_val_roundtrip_bilinear_form_shift_operator (q : ℕ) [NeZero q] (x : ι → ZMod q) :
    (fun i => (((x i).val : ℤ) : ZMod q)) = x := by
  funext i; simp

private lemma near_identity_injective [Fintype ι] [DecidableEq ι] {q : ℕ} (U : Matrix ι ι (ZMod q))
    (hU : IsUnit U.det) : Function.Injective (U *ᵥ ·) := by
  intro x y hxy
  have := congrArg (U⁻¹ *ᵥ ·) hxy
  simpa [mulVec_mulVec, nonsing_inv_mul U hU] using this

private lemma sigma_transform_scaled_theta [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {N n : ℕ}
    (hn : N = 2 * n) (hN : 0 < N) {σ' : ℂ ≃+* ℂ} {u : Matrix ι ι ℤ} {κ : ℂ} {e : ι → ℤ}
    (hc : ∀ a, σ' (θ (apply_group_element_at_index N a)) = κ * structure_morphism_data E (apply_group_element_at_index 2 e) θ (apply_group_element_at_index N (u *ᵥ a))) (a : ι → ℤ) :
    σ' (θ (apply_group_element_at_index 2 a)) = κ * exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index 2 e) (apply_group_element_at_index 2 (u *ᵥ a)) / 2) * θ (apply_group_element_at_index 2 (u *ᵥ a + e)) := by
  have h := hc ((n : ℤ) • a)
  rw [scaling_scalar_mul_even hn hN, mulVec_smul, scaling_scalar_mul_even hn hN] at h
  rw [h, structure_morphism_data, scaling_additive_bilinear_form_shift_operator]; ring

private lemma norm_kappa_equals_one [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : section_retraction_structure E J θ) (kernel_nonzero : ∃ a, θ (apply_group_element_at_index 2 a) ≠ 0) {u : Matrix ι ι ℤ} {M : ℤ}
    (hcop : IsCoprime u.det M) (hM : (2 : ℤ) ∣ M) {κ : ℂ} {e : ι → ℤ}
    (hr : ∀ a, ‖θ (apply_group_element_at_index 2 a)‖ = ‖κ‖ * ‖θ (apply_group_element_at_index 2 (u *ᵥ a + e))‖) : ‖κ‖ = 1 := by
  set U := u.map (Int.cast : ℤ → ZMod 2)
  have hU : IsUnit U.det := by
    have := RingHom.map_det (Int.castRingHom (ZMod 2)) u
    simp only [eq_intCast] at this
    rw [show U.det = ((Int.castRingHom (ZMod 2)).mapMatrix u).det from rfl, ← this]
    exact coprime_implies_unit_zmod hcop (by exact_mod_cast hM)
  set g : (ι → ZMod 2) → ℝ := fun x => ‖θ (apply_group_element_at_index 2 fun i => ((x i).val : ℤ))‖
  have hg : ∀ a : ι → ℤ, g (fun i => (a i : ZMod 2)) = ‖θ (apply_group_element_at_index 2 a)‖ := fun a =>
    theta_norm_mod2_congruence hθ _ _ fun i => by simp
  set f : (ι → ZMod 2) → (ι → ZMod 2) := fun x => U *ᵥ x + fun i => (e i : ZMod 2)
  have hf : Function.Bijective f := by
    refine Finite.injective_iff_bijective.1 fun x y hxy => near_identity_injective U hU ?_
    simpa [f] using hxy
  have reduce_polynomial_identity_to_S : ∀ x, g x = ‖κ‖ * g (f x) := by
    intro x
    have := hr fun i => ((x i).val : ℤ)
    rw [← hg (u *ᵥ _ + e)] at this
    convert this using 3
    funext i
    simp only [f, Pi.add_apply, Int.cast_add]
    rw [congrFun (integer_action_cast_compat 2 u _) i, zmod_val_roundtrip_bilinear_form_shift_operator]
  have hsum : ∑ x, g x = ‖κ‖ * ∑ x, g x := by
    conv_lhs => rw [Finset.sum_congr rfl fun x _ => reduce_polynomial_identity_to_S x]
    rw [← Finset.mul_sum, hf.sum_comp g]
  have hpos : 0 < ∑ x, g x := by
    obtain ⟨a, ha⟩ := kernel_nonzero
    refine Finset.sum_pos' (fun x _ => norm_nonneg _) ⟨fun i => (a i : ZMod 2), Finset.mem_univ _, ?_⟩
    rw [hg a]; exact norm_pos_iff.2 ha
  have : (‖κ‖ - 1) * ∑ x, g x = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

private lemma bilinear_form_div_two_eq_real_dot_product [Fintype ι] (E : Matrix ι ι ℤ) (M N : ℕ) (x y : ι → ℤ) :
    exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index M x) (apply_group_element_at_index N y) / 2) = exp_decay_factor (((x ⬝ᵥ E *ᵥ y : ℤ) : ℝ) / ((2 * M * N : ℕ) : ℝ)) := by
  rw [bilinear_integer_scaling]; push_cast; ring_nf

private lemma finite_submonoid_contains_inverse {G : Type*} [Group G] [Finite G] (S : Submonoid G) {x : G}
    (hx : x ∈ S) : x⁻¹ ∈ S := by
  have h1 := orderOf_pos x
  have : x⁻¹ = x ^ (orderOf x - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', Nat.sub_add_cancel h1, pow_orderOf_eq_one]
  rw [this]; exact S.pow_mem hx _

end Basic

section Group
variable {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ)
  (k K : IntermediateField ℚ ℂ) (N m : ℕ) (L : AddSubgroup (ι → ℤ)) (hΦ : ∀ a b, epsilon_lift E θ N a b ∈ K)

private def is_g_invariant_measurable (σ : K ≃ₐ[ℚ] K) : Prop := ∀ x : K, (x : ℂ) ∈ k → σ x = x

private def good_function_structure_probabilistic_independence_bounds (γ : (K ≃ₐ[ℚ] K) × ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))) : Prop :=
  is_g_invariant_measurable k K γ.1 ∧ (∀ a ∈ L, ∃ a' ∈ L, γ.2 (truncated_composition_in_kernel N (m • a)) = truncated_composition_in_kernel N (m • a')) ∧
  ∀ a, ∃ (a' : ι → ZMod (2 * N ^ 2)) (c : K), (∀ τ, is_g_invariant_measurable k K τ → ‖(τ c : ℂ)‖ = 1) ∧
    ∀ b, γ.1 ⟨_, hΦ a b⟩ = c * ⟨_, hΦ a' (γ.2 b)⟩

private def good_pair_submonoid :
    Submonoid ((K ≃ₐ[ℚ] K) × ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))) where
  carrier := {γ | good_function_structure_probabilistic_independence_bounds E θ k K N m L hΦ γ}
  one_mem' := by
    refine ⟨fun x _ => rfl, fun a ha => ⟨a, ha, rfl⟩, fun a => ⟨a, 1, fun τ _ => by simp, fun b => ?_⟩⟩
    simp
  mul_mem' := by
    rintro ⟨σ₁, v₁⟩ ⟨σ₂, v₂⟩ ⟨hf₁, hL₁, hT₁⟩ ⟨hf₂, hL₂, hT₂⟩
    refine ⟨fun x hx => ?_, fun a ha => ?_, fun a => ?_⟩
    · simp only [Prod.fst_mul, AlgEquiv.mul_apply]
      rw [hf₂ x hx, hf₁ x hx]
    · obtain ⟨a₂, ha₂, e₂⟩ := hL₂ a ha
      obtain ⟨a₁, ha₁, e₁⟩ := hL₁ a₂ ha₂
      exact ⟨a₁, ha₁, by simp only [Prod.snd_mul, LinearEquiv.mul_apply]; rw [e₂, e₁]⟩
    · obtain ⟨a₂, c₂, hc₂, e₂⟩ := hT₂ a
      obtain ⟨a₁, c₁, hc₁, e₁⟩ := hT₁ a₂
      refine ⟨a₁, σ₁ c₂ * c₁, fun τ hτ => ?_, fun b => ?_⟩
      · have h_tau_fixes_map : is_g_invariant_measurable k K (τ * σ₁) := fun x hx => by
          rw [AlgEquiv.mul_apply, hf₁ x hx, hτ x hx]
        rw [map_mul, IntermediateField.coe_mul, norm_mul, ← AlgEquiv.mul_apply, hc₂ _ h_tau_fixes_map, hc₁ _ hτ,
          one_mul]
      · simp only [Prod.fst_mul, Prod.snd_mul, AlgEquiv.mul_apply, LinearEquiv.mul_apply]
        rw [e₂, map_mul, e₁, mul_assoc]

omit [DecidableEq ι] in
private lemma reduce_matrix_mod (u : Matrix ι ι ℤ) (x : ι → ℤ) :
    truncated_composition_in_kernel N (u *ᵥ x) = u.map (Int.cast : ℤ → ZMod (2 * N ^ 2)) *ᵥ truncated_composition_in_kernel N x :=
  integer_action_cast_compat _ u x

private lemma dense_nonempty (h0 : eigenvalue_bound_set) (h_abs_bound_3 : connected_component_subgroup) {J : Matrix ι ι ℝ} {η : ℝ} (hθ : section_retraction_structure E J θ)
    (hD : structure_ambient_group_axioms k θ η) (hN : 0 < N) (homogeneous_form_eval_diophantine_approximation_main_2 : Even N) (h_log_le_sub_one_2 : k ≤ K) (hK : exp_decay_factor (1 / (2 * N ^ 2)) ∈ K)
    (hlift : ∀ σ : K ≃ₐ[ℚ] K, ∃ σ' : ℂ ≃+* ℂ, ∀ x : K, σ' x = σ x)
    (h_extra_46 : rep_pair_admissibility E θ k (fun _ u => ∀ a ∈ L, u *ᵥ a ∈ L)) (σ : K ≃ₐ[ℚ] K) (hσ : is_g_invariant_measurable k K σ) :
    ∃ v, good_function_structure_probabilistic_independence_bounds E θ k K N m L hΦ (σ, v) := by
  obtain ⟨n, hn⟩ : ∃ n, N = 2 * n := by obtain ⟨n, hn⟩ := homogeneous_form_eval_diophantine_approximation_main_2; exact ⟨n, by omega⟩
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨σ', hσ'⟩ := hlift σ
  have h_sigma_fixes : ∀ x ∈ k, σ' x = x := fun x hx => by
    rw [hσ' ⟨x, h_log_le_sub_one_2 hx⟩, hσ ⟨x, h_log_le_sub_one_2 hx⟩ hx]
  obtain ⟨u, hcomp, m_log_q_le_k⟩ := h_extra_46 σ' h_sigma_fixes N hN
  have hcop := (h0 ι E θ σ' u N hN).2 hθ.to_mvpolynomial.teichm_ller_lift hcomp
  obtain ⟨⟨κ, e, hc1⟩, norm_inv_two_complex_le_one⟩ := hcomp
  set U : Matrix ι ι (ZMod (2 * N ^ 2)) := u.map Int.cast
  have hU : IsUnit U.det := by
    have := RingHom.map_det (Int.castRingHom (ZMod (2 * N ^ 2))) u
    simp only [eq_intCast] at this
    rw [show U.det = ((Int.castRingHom _).mapMatrix u).det from rfl, ← this]
    exact coprime_implies_unit_zmod hcop (by push_cast; exact dvd_refl _)
  let v : (ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)) := AddEquiv.toIntLinearEquiv
    { toFun := (U *ᵥ ·), invFun := (U⁻¹ *ᵥ ·),
      left_inv := fun x => by simp [mulVec_mulVec, nonsing_inv_mul U hU],
      right_inv := fun x => by simp [mulVec_mulVec, mul_nonsing_inv U hU],
      map_add' := mulVec_add U }
  have boolean_component_weight : ∀ b, v b = U *ᵥ b := fun _ => rfl
  have hh : ∀ a, θ (apply_group_element_at_index 2 a) = κ * exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index 2 e) (apply_group_element_at_index 2 (u *ᵥ a)) / 2) * θ (apply_group_element_at_index 2 (u *ᵥ a + e)) :=
    fun a => by rw [← sigma_transform_scaled_theta hn hN hc1, h_sigma_fixes _ (hD.mem a)]
  have hκ : ‖κ‖ = 1 := by
    refine norm_kappa_equals_one hθ hD.ne hcop (M := 2 * (N : ℤ) ^ 2) (e := e) ⟨_, rfl⟩ fun a => ?_
    conv_lhs => rw [hh a]
    rw [norm_mul, norm_mul, q_param_norm_formula, mul_one]
  have z_sub_x_ne_zero : 2 * 2 * 2 ∣ 2 * N ^ 2 := ⟨n ^ 2, by rw [hn]; ring⟩
  have h4 : 2 * 2 * N ∣ 2 * N ^ 2 := ⟨n, by rw [hn]; ring⟩
  obtain ⟨a₀, ha₀⟩ := hD.ne
  obtain ⟨h_q, h_z_exists_4⟩ : ∃ z, exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index 2 e) (apply_group_element_at_index 2 (u *ᵥ a₀)) / 2) = z := ⟨_, rfl⟩
  have hh₀ := hh a₀
  rw [h_z_exists_4] at hh₀
  have h_eq_14 : h_q = exp_decay_factor (((e ⬝ᵥ E *ᵥ (u *ᵥ a₀) : ℤ) : ℝ) / ((2 * 2 * 2 : ℕ) : ℝ)) := by
    rw [← h_z_exists_4, bilinear_form_div_two_eq_real_dot_product]
  have h_39 : h_q ∈ K := by rw [h_eq_14]; exact rational_in_intermediate_field K hK hN _ _ z_sub_x_ne_zero
  have kernel_nonzero : h_q * θ (apply_group_element_at_index 2 (u *ᵥ a₀ + e)) ≠ 0 := by
    intro k_nonneg; apply ha₀; rw [hh₀, mul_assoc, k_nonneg, mul_zero]
  have h_kappa_3 : κ ∈ K := by
    have : κ = θ (apply_group_element_at_index 2 a₀) * (h_q * θ (apply_group_element_at_index 2 (u *ᵥ a₀ + e)))⁻¹ := by
      rw [hh₀, mul_assoc κ, mul_inv_cancel_right₀ kernel_nonzero]
    rw [this]
    exact mul_mem (h_log_le_sub_one_2 (hD.mem a₀)) (inv_mem (mul_mem h_39 (h_log_le_sub_one_2 (hD.mem _))))
  have h_norm_one : ∀ τ : K ≃ₐ[ℚ] K, is_g_invariant_measurable k K τ → ‖(τ ⟨κ, h_kappa_3⟩ : ℂ)‖ = 1 := by
    intro τ hτ
    have hrel : (⟨θ (apply_group_element_at_index 2 a₀), h_log_le_sub_one_2 (hD.mem a₀)⟩ : K) =
        ⟨κ, h_kappa_3⟩ * (⟨h_q, h_39⟩ * ⟨θ (apply_group_element_at_index 2 (u *ᵥ a₀ + e)), h_log_le_sub_one_2 (hD.mem _)⟩) :=
      Subtype.ext (by simp only [IntermediateField.coe_mul]; rw [hh₀, mul_assoc])
    have := congrArg (fun x => ‖((τ x : K) : ℂ)‖) hrel
    simp only [map_mul, IntermediateField.coe_mul, norm_mul] at this
    rw [hτ ⟨θ (apply_group_element_at_index 2 a₀), _⟩ (hD.mem a₀), hτ ⟨θ (apply_group_element_at_index 2 (u *ᵥ a₀ + e)), _⟩ (hD.mem _),
      galois_automorphism_preserves_unit_norm K τ ⟨h_q, h_39⟩ 8 (by norm_num) _ h_eq_14] at this
    have h1 : ‖θ (apply_group_element_at_index 2 a₀)‖ = ‖θ (apply_group_element_at_index 2 (u *ᵥ a₀ + e))‖ := by
      conv_lhs => rw [hh a₀]
      rw [norm_mul, norm_mul, q_param_norm_formula, hκ]; ring
    have h2 : ‖θ (apply_group_element_at_index 2 (u *ᵥ a₀ + e))‖ ≠ 0 := by rw [← h1]; exact norm_ne_zero_iff.2 ha₀
    have h3 : (‖((τ ⟨κ, h_kappa_3⟩ : K) : ℂ)‖ - 1) * ‖θ (apply_group_element_at_index 2 (u *ᵥ a₀ + e))‖ = 0 := by
      linarith
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · exact absurd h h2
  refine ⟨v, hσ, fun a ha => ⟨u *ᵥ a, m_log_q_le_k a ha, ?_⟩, fun a => ?_⟩
  · rw [boolean_component_weight, ← reduce_matrix_mod, mulVec_smul]
  obtain ⟨x, hx⟩ : ∃ x : ι → ℤ, x = fun i => ((a i).val : ℤ) := ⟨_, rfl⟩
  have diophantine_homogeneity : exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index 2 e) (apply_group_element_at_index N (u *ᵥ x)) / 2) =
      exp_decay_factor (((e ⬝ᵥ E *ᵥ (u *ᵥ x) : ℤ) : ℝ) / ((2 * 2 * N : ℕ) : ℝ)) := bilinear_form_div_two_eq_real_dot_product _ _ _ _ _
  have partial_diag_in_k : exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index 2 e) (apply_group_element_at_index N (u *ᵥ x)) / 2) ∈ K := by
    rw [diophantine_homogeneity]; exact rational_in_intermediate_field K hK hN _ _ h4
  refine ⟨truncated_composition_in_kernel N (u *ᵥ x + (n : ℤ) • e), ⟨κ, h_kappa_3⟩ * ⟨_, partial_diag_in_k⟩, fun τ hτ => ?_, fun b => ?_⟩
  · rw [map_mul, IntermediateField.coe_mul, norm_mul, h_norm_one τ hτ,
      galois_automorphism_preserves_unit_norm K τ _ (2 * 2 * N) (by positivity) _ diophantine_homogeneity, one_mul]
  obtain ⟨y, hy⟩ : ∃ y : ι → ℤ, y = fun i => ((b i).val : ℤ) := ⟨_, rfl⟩
  have hb : v b = truncated_composition_in_kernel N (u *ᵥ y) := by
    rw [boolean_component_weight, reduce_matrix_mod, hy]; congr 1; exact (zmod_val_roundtrip_bilinear_form_shift_operator _ b).symm
  apply Subtype.ext
  simp only [IntermediateField.coe_mul]
  rw [← hσ', hb, (h_abs_bound_3 ι E J θ hθ).1 N hN]
  have L1 : σ' (θ (apply_group_element_at_index N y + apply_group_element_at_index N x)) = κ * structure_morphism_data E (apply_group_element_at_index 2 e) θ (apply_group_element_at_index N (u *ᵥ y) + apply_group_element_at_index N (u *ᵥ x)) := by
    rw [← scaling_additive_bilinear_form_shift_operator, hc1, mulVec_add, scaling_additive_bilinear_form_shift_operator]
  have bad_reduction_condition : apply_group_element_at_index N (u *ᵥ x + (n : ℤ) • e) = apply_group_element_at_index N (u *ᵥ x) + apply_group_element_at_index 2 e := by rw [scaling_additive_bilinear_form_shift_operator, scaling_scalar_mul_even hn hN]
  have hP : epsilon_lift E θ N a b = exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N x) (apply_group_element_at_index N y) / 2) * θ (apply_group_element_at_index N y + apply_group_element_at_index N x) := by
    rw [hx, hy]; rfl
  change σ' (epsilon_lift E θ N a b) = _
  rw [hP, map_mul, norm_inv_two_complex_le_one, L1, bad_reduction_condition]
  simp only [structure_morphism_data, bilinear_form_add_left_first, bilinear_form_add_right_second, add_div, add_mul_single_index_vector_analyticity, add_assoc]
  ring

end Group

theorem fiber_nonempty_from_hypothesis_group_action_analytic_solution : eigenvalue_bound_set → connected_component_subgroup → galois_module_decomposition := by
  intro h0 h_abs_bound_3 ι _ _ E J θ k K _ η N m L hΦ hθ hD hN homogeneous_form_eval_diophantine_approximation_main_2 h_log_le_sub_one_2 hK hlift h_extra_46
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  have : Finite ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2))) :=
    Finite.of_injective _ DFunLike.coe_injective
  refine ⟨{ good_pair_submonoid E θ k K N m L hΦ with inv_mem' := fun hx => finite_submonoid_contains_inverse _ hx },
    fun σ hσ => dense_nonempty E θ k K N m L hΦ h0 h_abs_bound_3 hθ hD hN homogeneous_form_eval_diophantine_approximation_main_2 h_log_le_sub_one_2 hK hlift h_extra_46 σ hσ,
    fun γ hγ => ?_⟩
  obtain ⟨-, hL, hT⟩ := hγ
  refine ⟨hL, fun a => ?_⟩
  obtain ⟨a', c, hc, he⟩ := hT a
  exact ⟨a', c, by simpa using hc 1 fun _ _ => rfl, fun b => by rw [he b]; rfl⟩

end bilinear_form_shift_operator
