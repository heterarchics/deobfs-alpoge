import Mathlib
import Proofs.analytic_closure_props
set_option autoImplicit false

noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex

section Basic
variable {ι : Type}

private lemma add_mul_single_index_vector_analyticity (s t : ℝ) : e_anticommutation (s + t) = e_anticommutation s * e_anticommutation t := by
  unfold e_anticommutation; rw [← Complex.exp_add]; push_cast; ring_nf

private lemma q_param_norm_formula (t : ℝ) : ‖e_anticommutation t‖ = 1 := by
  unfold e_anticommutation
  rw [Complex.norm_exp]
  simp

private lemma character_trivial_on_integers (z : ℤ) : e_anticommutation z = 1 := by
  unfold e_anticommutation
  have : (2 * (Real.pi : ℂ) * I * ((z : ℝ) : ℂ)) = (z : ℂ) * (2 * Real.pi * I) := by push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

private lemma exp_int_mul_eq_pow_single_index_vector (z : ℤ) (t : ℝ) : e_anticommutation (z * t) = e_anticommutation t ^ z := by
  unfold e_anticommutation
  rw [← Complex.exp_int_mul]; push_cast; ring_nf

private lemma bilinear_form_add_left_first [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) : sigma_ratio E (x + y) z = sigma_ratio E x z + sigma_ratio E y z := by
  simp [sigma_ratio, add_dotProduct]

private lemma bilinear_form_add_right_second [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) : sigma_ratio E x (y + z) = sigma_ratio E x y + sigma_ratio E x z := by
  simp [sigma_ratio, mulVec_add, dotProduct_add]

private lemma bilinear_form_scaled_vectors [Fintype ι] (E : Matrix ι ι ℤ) (M N : ℕ) (x y : ι → ℤ) :
    sigma_ratio E (adjugate_matrix_from_b M x) (adjugate_matrix_from_b N y) = ((x ⬝ᵥ E *ᵥ y : ℤ) : ℝ) / (M * N) := by
  simp only [sigma_ratio, adjugate_matrix_from_b, dotProduct, mulVec, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma scaling_additive_bilinear_form_shift_operator (N : ℕ) (x y : ι → ℤ) : adjugate_matrix_from_b N (x + y) = adjugate_matrix_from_b N x + adjugate_matrix_from_b N y := by
  ext i; simp [adjugate_matrix_from_b, add_div]

private lemma scaling_scalar_mul_even {N n : ℕ} (hn : N = 2 * n) (hN : 0 < N) (x : ι → ℤ) :
    adjugate_matrix_from_b N ((n : ℤ) • x) = adjugate_matrix_from_b 2 x := by
  have quadratic_form_real_part_nonnegativity : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  ext i; simp only [adjugate_matrix_from_b, Pi.smul_apply, smul_eq_mul, hn]; push_cast
  field_simp

private lemma theta_norm_invariant_shift [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}
    (hθ : relation_data_fast_growing_bounds_algebraic E J θ) (p : ι → ℝ) (d : ι → ℤ) : ‖θ (p + evaluate_over_D d)‖ = ‖θ p‖ := by
  have h2 : ‖e_anticommutation (sigma_ratio E (evaluate_over_D d) p / 2) * θ (p + evaluate_over_D d)‖ = ‖θ p‖ := by
    have e : e_anticommutation (sigma_ratio E (evaluate_over_D d) p / 2) * θ (p + evaluate_over_D d) = periodicity_data_structure E (evaluate_over_D d) θ p := rfl
    rcases hθ.affine_transform d with h' | h' <;> simp [e, h']
  rwa [norm_mul, q_param_norm_formula, one_mul] at h2

private lemma theta_norm_mod2_congruence [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}
    (hθ : relation_data_fast_growing_bounds_algebraic E J θ) (a a' : ι → ℤ) (h : ∀ i, (a i : ZMod 2) = a' i) :
    ‖θ (adjugate_matrix_from_b 2 a)‖ = ‖θ (adjugate_matrix_from_b 2 a')‖ := by
  have hd : ∀ i, ∃ d : ℤ, a i = a' i + 2 * d := by
    intro i
    obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (a' i) (a i) 2).1 (h i).symm
    exact ⟨d, by push_cast at hd; linarith⟩
  choose d hd using hd
  have : adjugate_matrix_from_b 2 a = adjugate_matrix_from_b 2 a' + evaluate_over_D d := by
    ext i; simp only [adjugate_matrix_from_b, evaluate_over_D, Pi.add_apply, hd i]; push_cast; ring
  rw [this, theta_norm_invariant_shift hθ]

private lemma rational_in_intermediate_field (K : IntermediateField ℚ ℂ) {N : ℕ} (hK : e_anticommutation (1 / (2 * N ^ 2)) ∈ K) (hN : 0 < N)
    (z : ℤ) (q : ℕ) (hq : q ∣ 2 * N ^ 2) : e_anticommutation (z / q) ∈ K := by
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
    (z : ℤ) (hx : (x : ℂ) = e_anticommutation (z / q)) : ‖(τ x : ℂ)‖ = 1 := by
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

private lemma int_matrix_vec_mul_commute_reduction [Fintype ι] (q : ℕ) (u : Matrix ι ι ℤ) (x : ι → ℤ) :
    (fun i => (((u *ᵥ x) i : ℤ) : ZMod q)) = u.map (Int.cast : ℤ → ZMod q) *ᵥ fun i => (x i : ZMod q) := by
  funext i
  exact RingHom.map_mulVec (Int.castRingHom (ZMod q)) u x i

private lemma zmod_val_roundtrip_bilinear_form_shift_operator (q : ℕ) [NeZero q] (x : ι → ZMod q) :
    (fun i => (((x i).val : ℤ) : ZMod q)) = x := by
  funext i; simp

private lemma unit_det_matrix_injective [Fintype ι] [DecidableEq ι] {q : ℕ} (U : Matrix ι ι (ZMod q))
    (hU : IsUnit U.det) : Function.Injective (U *ᵥ ·) := by
  intro x y hxy
  have := congrArg (U⁻¹ *ᵥ ·) hxy
  simpa [mulVec_mulVec, nonsing_inv_mul U hU] using this

private lemma sigma_transform_scaled_theta [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {N n : ℕ}
    (hn : N = 2 * n) (hN : 0 < N) {σ' : ℂ ≃+* ℂ} {u : Matrix ι ι ℤ} {κ : ℂ} {e : ι → ℤ}
    (hc : ∀ a, σ' (θ (adjugate_matrix_from_b N a)) = κ * periodicity_data_structure E (adjugate_matrix_from_b 2 e) θ (adjugate_matrix_from_b N (u *ᵥ a))) (a : ι → ℤ) :
    σ' (θ (adjugate_matrix_from_b 2 a)) = κ * e_anticommutation (sigma_ratio E (adjugate_matrix_from_b 2 e) (adjugate_matrix_from_b 2 (u *ᵥ a)) / 2) * θ (adjugate_matrix_from_b 2 (u *ᵥ a + e)) := by
  have h := hc ((n : ℤ) • a)
  rw [scaling_scalar_mul_even hn hN, mulVec_smul, scaling_scalar_mul_even hn hN] at h
  rw [h, periodicity_data_structure, scaling_additive_bilinear_form_shift_operator]; ring

private lemma norm_kappa_equals_one [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : relation_data_fast_growing_bounds_algebraic E J θ) (kernel_nonzero : ∃ a, θ (adjugate_matrix_from_b 2 a) ≠ 0) {u : Matrix ι ι ℤ} {M : ℤ}
    (hcop : IsCoprime u.det M) (hM : (2 : ℤ) ∣ M) {κ : ℂ} {e : ι → ℤ}
    (hr : ∀ a, ‖θ (adjugate_matrix_from_b 2 a)‖ = ‖κ‖ * ‖θ (adjugate_matrix_from_b 2 (u *ᵥ a + e))‖) : ‖κ‖ = 1 := by
  set U := u.map (Int.cast : ℤ → ZMod 2)
  have hU : IsUnit U.det := by
    have := RingHom.map_det (Int.castRingHom (ZMod 2)) u
    simp only [eq_intCast] at this
    rw [show U.det = ((Int.castRingHom (ZMod 2)).mapMatrix u).det from rfl, ← this]
    exact coprime_implies_unit_zmod hcop (by exact_mod_cast hM)
  set g : (ι → ZMod 2) → ℝ := fun x => ‖θ (adjugate_matrix_from_b 2 fun i => ((x i).val : ℤ))‖
  have hg : ∀ a : ι → ℤ, g (fun i => (a i : ZMod 2)) = ‖θ (adjugate_matrix_from_b 2 a)‖ := fun a =>
    theta_norm_mod2_congruence hθ _ _ fun i => by simp
  set f : (ι → ZMod 2) → (ι → ZMod 2) := fun x => U *ᵥ x + fun i => (e i : ZMod 2)
  have hf : Function.Bijective f := by
    refine Finite.injective_iff_bijective.1 fun x y hxy => unit_det_matrix_injective U hU ?_
    simpa [f] using hxy
  have reduce_polynomial_identity_to_S : ∀ x, g x = ‖κ‖ * g (f x) := by
    intro x
    have := hr fun i => ((x i).val : ℤ)
    rw [← hg (u *ᵥ _ + e)] at this
    convert this using 3
    funext i
    simp only [f, Pi.add_apply, Int.cast_add]
    rw [congrFun (int_matrix_vec_mul_commute_reduction 2 u _) i, zmod_val_roundtrip_bilinear_form_shift_operator]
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
    e_anticommutation (sigma_ratio E (adjugate_matrix_from_b M x) (adjugate_matrix_from_b N y) / 2) = e_anticommutation (((x ⬝ᵥ E *ᵥ y : ℤ) : ℝ) / ((2 * M * N : ℕ) : ℝ)) := by
  rw [bilinear_form_scaled_vectors]; push_cast; ring_nf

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
  (k K : IntermediateField ℚ ℂ) (N m : ℕ) (L : AddSubgroup (ι → ℤ)) (hΦ : ∀ a b, local_height E θ N a b ∈ K)

private def is_g_invariant_measurable (σ : K ≃ₐ[ℚ] K) : Prop := ∀ x : K, (x : ℂ) ∈ k → σ x = x

private def good_basis_data (γ : (K ≃ₐ[ℚ] K) × ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))) : Prop :=
  is_g_invariant_measurable k K γ.1 ∧ (∀ a ∈ L, ∃ a' ∈ L, γ.2 (subgroup_map N (m • a)) = subgroup_map N (m • a')) ∧
  ∀ a, ∃ (a' : ι → ZMod (2 * N ^ 2)) (c : K), (∀ τ, is_g_invariant_measurable k K τ → ‖(τ c : ℂ)‖ = 1) ∧
    ∀ b, γ.1 ⟨_, hΦ a b⟩ = c * ⟨_, hΦ a' (γ.2 b)⟩

private def good_pair_submonoid :
    Submonoid ((K ≃ₐ[ℚ] K) × ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))) where
  carrier := {γ | good_basis_data E θ k K N m L hΦ γ}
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
    subgroup_map N (u *ᵥ x) = u.map (Int.cast : ℤ → ZMod (2 * N ^ 2)) *ᵥ subgroup_map N x :=
  int_matrix_vec_mul_commute_reduction _ u x

private lemma almost_every_nonempty (h0 : valuation_etale_compatibility) (h_abs_bound_3 : connected_component_subgroup) {J : Matrix ι ι ℝ} {η : ℝ} (hθ : relation_data_fast_growing_bounds_algebraic E J θ)
    (hD : bounded_integral_family_bilinear_form_shift_operator k θ η) (hN : 0 < N) (aeval_homogeneous_scaling_independence_valuation : Even N) (h_log_le_sub_one_3 : k ≤ K) (hK : e_anticommutation (1 / (2 * N ^ 2)) ∈ K)
    (hlift : ∀ σ : K ≃ₐ[ℚ] K, ∃ σ' : ℂ ≃+* ℂ, ∀ x : K, σ' x = σ x)
    (h_extra_63 : stabilizer_of_intermediate_field E θ k (fun _ u => ∀ a ∈ L, u *ᵥ a ∈ L)) (σ : K ≃ₐ[ℚ] K) (hσ : is_g_invariant_measurable k K σ) :
    ∃ v, good_basis_data E θ k K N m L hΦ (σ, v) := by
  obtain ⟨n, hn⟩ : ∃ n, N = 2 * n := by obtain ⟨n, hn⟩ := aeval_homogeneous_scaling_independence_valuation; exact ⟨n, by omega⟩
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨σ', hσ'⟩ := hlift σ
  have h_sigma_fixes : ∀ x ∈ k, σ' x = x := fun x hx => by
    rw [hσ' ⟨x, h_log_le_sub_one_3 hx⟩, hσ ⟨x, h_log_le_sub_one_3 hx⟩ hx]
  obtain ⟨u, hcomp, m_log_q_le_k⟩ := h_extra_63 σ' h_sigma_fixes N hN
  have hcop := (h0 ι E θ σ' u N hN).2 hθ.map_aeval_2.teichm_ller_lift hcomp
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
  have ratio_le_sum_cross : ∀ b, v b = U *ᵥ b := fun _ => rfl
  have hh : ∀ a, θ (adjugate_matrix_from_b 2 a) = κ * e_anticommutation (sigma_ratio E (adjugate_matrix_from_b 2 e) (adjugate_matrix_from_b 2 (u *ᵥ a)) / 2) * θ (adjugate_matrix_from_b 2 (u *ᵥ a + e)) :=
    fun a => by rw [← sigma_transform_scaled_theta hn hN hc1, h_sigma_fixes _ (hD.mem a)]
  have hκ : ‖κ‖ = 1 := by
    refine norm_kappa_equals_one hθ hD.ne hcop (M := 2 * (N : ℤ) ^ 2) (e := e) ⟨_, rfl⟩ fun a => ?_
    conv_lhs => rw [hh a]
    rw [norm_mul, norm_mul, q_param_norm_formula, mul_one]
  have z_sub_x_ne_zero : 2 * 2 * 2 ∣ 2 * N ^ 2 := ⟨n ^ 2, by rw [hn]; ring⟩
  have h4 : 2 * 2 * N ∣ 2 * N ^ 2 := ⟨n, by rw [hn]; ring⟩
  obtain ⟨a₀, ha₀⟩ := hD.ne
  obtain ⟨h_q_4, h_z_exists_3⟩ : ∃ z, e_anticommutation (sigma_ratio E (adjugate_matrix_from_b 2 e) (adjugate_matrix_from_b 2 (u *ᵥ a₀)) / 2) = z := ⟨_, rfl⟩
  have hh₀ := hh a₀
  rw [h_z_exists_3] at hh₀
  have h_eq_17 : h_q_4 = e_anticommutation (((e ⬝ᵥ E *ᵥ (u *ᵥ a₀) : ℤ) : ℝ) / ((2 * 2 * 2 : ℕ) : ℝ)) := by
    rw [← h_z_exists_3, bilinear_form_div_two_eq_real_dot_product]
  have h_36 : h_q_4 ∈ K := by rw [h_eq_17]; exact rational_in_intermediate_field K hK hN _ _ z_sub_x_ne_zero
  have kernel_nonzero : h_q_4 * θ (adjugate_matrix_from_b 2 (u *ᵥ a₀ + e)) ≠ 0 := by
    intro k_nonneg_2; apply ha₀; rw [hh₀, mul_assoc, k_nonneg_2, mul_zero]
  have h_kappa_4 : κ ∈ K := by
    have : κ = θ (adjugate_matrix_from_b 2 a₀) * (h_q_4 * θ (adjugate_matrix_from_b 2 (u *ᵥ a₀ + e)))⁻¹ := by
      rw [hh₀, mul_assoc κ, mul_inv_cancel_right₀ kernel_nonzero]
    rw [this]
    exact mul_mem (h_log_le_sub_one_3 (hD.mem a₀)) (inv_mem (mul_mem h_36 (h_log_le_sub_one_3 (hD.mem _))))
  have h_norm_one : ∀ τ : K ≃ₐ[ℚ] K, is_g_invariant_measurable k K τ → ‖(τ ⟨κ, h_kappa_4⟩ : ℂ)‖ = 1 := by
    intro τ hτ
    have hrel : (⟨θ (adjugate_matrix_from_b 2 a₀), h_log_le_sub_one_3 (hD.mem a₀)⟩ : K) =
        ⟨κ, h_kappa_4⟩ * (⟨h_q_4, h_36⟩ * ⟨θ (adjugate_matrix_from_b 2 (u *ᵥ a₀ + e)), h_log_le_sub_one_3 (hD.mem _)⟩) :=
      Subtype.ext (by simp only [IntermediateField.coe_mul]; rw [hh₀, mul_assoc])
    have := congrArg (fun x => ‖((τ x : K) : ℂ)‖) hrel
    simp only [map_mul, IntermediateField.coe_mul, norm_mul] at this
    rw [hτ ⟨θ (adjugate_matrix_from_b 2 a₀), _⟩ (hD.mem a₀), hτ ⟨θ (adjugate_matrix_from_b 2 (u *ᵥ a₀ + e)), _⟩ (hD.mem _),
      galois_automorphism_preserves_unit_norm K τ ⟨h_q_4, h_36⟩ 8 (by norm_num) _ h_eq_17] at this
    have h1 : ‖θ (adjugate_matrix_from_b 2 a₀)‖ = ‖θ (adjugate_matrix_from_b 2 (u *ᵥ a₀ + e))‖ := by
      conv_lhs => rw [hh a₀]
      rw [norm_mul, norm_mul, q_param_norm_formula, hκ]; ring
    have h2 : ‖θ (adjugate_matrix_from_b 2 (u *ᵥ a₀ + e))‖ ≠ 0 := by rw [← h1]; exact norm_ne_zero_iff.2 ha₀
    have h3 : (‖((τ ⟨κ, h_kappa_4⟩ : K) : ℂ)‖ - 1) * ‖θ (adjugate_matrix_from_b 2 (u *ᵥ a₀ + e))‖ = 0 := by
      linarith
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · exact absurd h h2
  refine ⟨v, hσ, fun a ha => ⟨u *ᵥ a, m_log_q_le_k a ha, ?_⟩, fun a => ?_⟩
  · rw [ratio_le_sum_cross, ← reduce_matrix_mod, mulVec_smul]
  obtain ⟨x, hx⟩ : ∃ x : ι → ℤ, x = fun i => ((a i).val : ℤ) := ⟨_, rfl⟩
  have diophantine_homogeneity : e_anticommutation (sigma_ratio E (adjugate_matrix_from_b 2 e) (adjugate_matrix_from_b N (u *ᵥ x)) / 2) =
      e_anticommutation (((e ⬝ᵥ E *ᵥ (u *ᵥ x) : ℤ) : ℝ) / ((2 * 2 * N : ℕ) : ℝ)) := bilinear_form_div_two_eq_real_dot_product _ _ _ _ _
  have partial_diag_in_k : e_anticommutation (sigma_ratio E (adjugate_matrix_from_b 2 e) (adjugate_matrix_from_b N (u *ᵥ x)) / 2) ∈ K := by
    rw [diophantine_homogeneity]; exact rational_in_intermediate_field K hK hN _ _ h4
  refine ⟨subgroup_map N (u *ᵥ x + (n : ℤ) • e), ⟨κ, h_kappa_4⟩ * ⟨_, partial_diag_in_k⟩, fun τ hτ => ?_, fun b => ?_⟩
  · rw [map_mul, IntermediateField.coe_mul, norm_mul, h_norm_one τ hτ,
      galois_automorphism_preserves_unit_norm K τ _ (2 * 2 * N) (by positivity) _ diophantine_homogeneity, one_mul]
  obtain ⟨y, hy⟩ : ∃ y : ι → ℤ, y = fun i => ((b i).val : ℤ) := ⟨_, rfl⟩
  have hb : v b = subgroup_map N (u *ᵥ y) := by
    rw [ratio_le_sum_cross, reduce_matrix_mod, hy]; congr 1; exact (zmod_val_roundtrip_bilinear_form_shift_operator _ b).symm
  apply Subtype.ext
  simp only [IntermediateField.coe_mul]
  rw [← hσ', hb, (h_abs_bound_3 ι E J θ hθ).1 N hN]
  have L1 : σ' (θ (adjugate_matrix_from_b N y + adjugate_matrix_from_b N x)) = κ * periodicity_data_structure E (adjugate_matrix_from_b 2 e) θ (adjugate_matrix_from_b N (u *ᵥ y) + adjugate_matrix_from_b N (u *ᵥ x)) := by
    rw [← scaling_additive_bilinear_form_shift_operator, hc1, mulVec_add, scaling_additive_bilinear_form_shift_operator]
  have good_pair_condition_algebraic_independence_heights_3 : adjugate_matrix_from_b N (u *ᵥ x + (n : ℤ) • e) = adjugate_matrix_from_b N (u *ᵥ x) + adjugate_matrix_from_b 2 e := by rw [scaling_additive_bilinear_form_shift_operator, scaling_scalar_mul_even hn hN]
  have hP : local_height E θ N a b = e_anticommutation (sigma_ratio E (adjugate_matrix_from_b N x) (adjugate_matrix_from_b N y) / 2) * θ (adjugate_matrix_from_b N y + adjugate_matrix_from_b N x) := by
    rw [hx, hy]; rfl
  change σ' (local_height E θ N a b) = _
  rw [hP, map_mul, norm_inv_two_complex_le_one, L1, good_pair_condition_algebraic_independence_heights_3]
  simp only [periodicity_data_structure, bilinear_form_add_left_first, bilinear_form_add_right_second, add_div, add_mul_single_index_vector_analyticity, add_assoc]
  ring

end Group

theorem fiber_nonempty_from_hypothesis_group_action_analytic_solution : valuation_etale_compatibility → connected_component_subgroup → galois_module_decomposition := by
  intro h0 h_abs_bound_3 ι _ _ E J θ k K _ η N m L hΦ hθ hD hN aeval_homogeneous_scaling_independence_valuation h_log_le_sub_one_3 hK hlift h_extra_63
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  have : Finite ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2))) :=
    Finite.of_injective _ DFunLike.coe_injective
  refine ⟨{ good_pair_submonoid E θ k K N m L hΦ with inv_mem' := fun hx => finite_submonoid_contains_inverse _ hx },
    fun σ hσ => almost_every_nonempty E θ k K N m L hΦ h0 h_abs_bound_3 hθ hD hN aeval_homogeneous_scaling_independence_valuation h_log_le_sub_one_3 hK hlift h_extra_63 σ hσ,
    fun γ hγ => ?_⟩
  obtain ⟨-, hL, hT⟩ := hγ
  refine ⟨hL, fun a => ?_⟩
  obtain ⟨a', c, hc, he⟩ := hT a
  exact ⟨a', c, by simpa using hc 1 fun _ _ => rfl, fun b => by rw [he b]; rfl⟩

end bilinear_form_shift_operator
