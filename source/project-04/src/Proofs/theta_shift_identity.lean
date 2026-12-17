module
public import Proofs.gaussian_theta_summability
public import Proofs.gaussian_theta_transforms_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private theorem has_sum_product_of_summable {β : Type*} (n : ℕ) (f : Fin n → β → ℂ)
    (hf : ∀ i, Summable fun b => ‖f i b‖) :
    HasSum (fun x : Fin n → β => ∏ i, f i (x i)) (∏ i, ∑' b, f i b) ∧
      Summable fun x : Fin n → β => ‖∏ i, f i (x i)‖ := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero, norm_one]
    exact ⟨hasSum_unique (fun _ : Fin 0 → β => (1 : ℂ)),
      (hasSum_unique (fun _ : Fin 0 → β => (1 : ℝ))).summable⟩
  | succ n hn =>
    obtain ⟨ih, h_ih⟩ := hn (fun i => f i.succ) fun i => hf i.succ
    have h0 : Summable fun b => ‖f 0 b‖ := hf 0
    have hh : HasSum (fun p : β × (Fin n → β) => f 0 p.1 * ∏ i, f i.succ (p.2 i))
        (∏ i, ∑' b, f i b) := by
      rw [Fin.prod_univ_succ, ← ih.tsum_eq, tsum_mul_tsum_of_summable_norm h0 h_ih]
      exact (summable_mul_of_summable_norm h0 h_ih).hasSum
    have hs := Summable.mul_norm h0 h_ih
    let e : β × (Fin n → β) ≃ (Fin (n + 1) → β) := Fin.consEquiv fun _ => β
    have H_product_rule : ∀ p : β × (Fin n → β), ∏ i, f i (e p i) = f 0 p.1 * ∏ i, f i.succ (p.2 i) :=
      fun p => Fin.prod_univ_succ _
    have h_sum_elim_eq : (fun x : Fin (n + 1) → β => ∏ i, f i (x i)) ∘ e =
        fun p => f 0 p.1 * ∏ i, f i.succ (p.2 i) := funext H_product_rule
    have hnorm : (fun x : Fin (n + 1) → β => ‖∏ i, f i (x i)‖) ∘ e =
        fun p => ‖f 0 p.1 * ∏ i, f i.succ (p.2 i)‖ := funext fun p => congrArg norm (H_product_rule p)
    exact ⟨e.hasSum_iff.mp (h_sum_elim_eq ▸ hh), e.summable_iff.mp (hnorm ▸ hs)⟩

private def theta_shift_quadratic_form {m : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c V : Fin m → Fin g → ℂ) : ℂ :=
  Real.pi * I * ∑ i, V i ⬝ᵥ τ *ᵥ V i + 2 * Real.pi * I * ∑ i, V i ⬝ᵥ c i -
    Real.pi * I * ((m : ℂ)⁻¹ * ((∑ i, V i) ⬝ᵥ τ *ᵥ ∑ i, V i))

private theorem theta_product_shift_identity {m : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Fin m → Fin g → ℂ) (v : Fin m → Fin g → ℝ) :
    ∏ i, theta_term_theta_series_summability_2 τ (fun j => z j + c i j) (v i) =
      exp (theta_shift_quadratic_form τ c fun i j => (v i j : ℂ)) *
        theta_term_theta_series_summability_2 ((m : ℂ)⁻¹ • τ) z fun j => ∑ i, v i j := by
  have hW : (fun j => ((∑ i, v i j : ℝ) : ℂ)) = ∑ i, fun j => (v i j : ℂ) := by
    funext j
    simp [Finset.sum_apply]
  have hz : ∀ i, (fun j => z j + c i j) = z + c i := fun i => rfl
  simp only [theta_term_theta_series_summability_2, ← Complex.exp_sum, ← Complex.exp_add, hW, hz]
  congr 1
  unfold theta_shift_quadratic_form
  simp only [dotProduct_add, mul_add, Finset.sum_add_distrib, smul_mulVec, dotProduct_smul, smul_eq_mul,
    sum_dotProduct, ← Finset.mul_sum]
  ring

private theorem theta_shift_quadratic_additive {m : ℕ} (hm : m ≠ 0) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c V W : Fin m → Fin g → ℂ) (P : Fin g → ℂ) (hW : ∀ i, W i = V i + P) :
    theta_shift_quadratic_form τ c W = theta_shift_quadratic_form τ c V + 2 * Real.pi * I * ∑ i, P ⬝ᵥ c i := by
  have unitary_inverse_product : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hS : ∑ i, W i = ∑ i, V i + (m : ℂ) • P := by
    simp only [hW, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  have hQ : ∑ i, W i ⬝ᵥ τ *ᵥ W i = ∑ i, V i ⬝ᵥ τ *ᵥ V i + (∑ i, V i) ⬝ᵥ τ *ᵥ P +
      P ⬝ᵥ τ *ᵥ (∑ i, V i) + (m : ℂ) * (P ⬝ᵥ τ *ᵥ P) := by
    simp only [hW, add_dotProduct, dotProduct_add, mulVec_add, Finset.sum_add_distrib, sum_dotProduct,
      dotProduct_sum, mulVec_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hC : ∑ i, W i ⬝ᵥ c i = ∑ i, V i ⬝ᵥ c i + ∑ i, P ⬝ᵥ c i := by
    simp only [hW, add_dotProduct, Finset.sum_add_distrib]
  unfold theta_shift_quadratic_form
  rw [hS, hQ, hC]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  field_simp
  ring

private def weighted_sum_beta_x {m M : ℕ} (β : Fin m → shift_pair g M) (x : Fin m → Fin g → ℤ) : Fin g → ℤ :=
  fun j => ∑ i, ((M : ℤ) * x i j + ((β i).1 j : ℕ))

private def shift_by_M_times_k {m : ℕ} (M : ℕ) (x : Fin m → Fin g → ℤ) (k : Fin g → ℤ) : Fin m → Fin g → ℤ :=
  fun i j => x i j + M * k j

private def real_part_beta_x {m M : ℕ} (β : Fin m → shift_pair g M) (x : Fin m → Fin g → ℤ) (i : Fin m) :
    Fin g → ℝ :=
  fun j => (x i j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M

private def complex_beta_offset {m M : ℕ} (β : Fin m → shift_pair g M) (i : Fin m) : Fin g → ℂ :=
  fun j => (((β i).2 j : ℕ) : ℂ) / M

private def theta_exponent_with_beta {m M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (β : Fin m → shift_pair g M)
    (x : Fin m → Fin g → ℤ) : ℂ :=
  exp (theta_shift_quadratic_form τ (complex_beta_offset β) fun i j => (real_part_beta_x β x i j : ℂ))

private theorem sum_real_part_equals_weighted_sum_div_M {m M : ℕ} (hM : 0 < M) (β : Fin m → shift_pair g M)
    (x : Fin m → Fin g → ℤ) (j : Fin g) : ∑ i, real_part_beta_x β x i j = (weighted_sum_beta_x β x j : ℝ) / M := by
  have hMr : (M : ℝ) ≠ 0 := by positivity
  simp only [real_part_beta_x, weighted_sum_beta_x]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

private theorem weighted_sum_shift_law {m M : ℕ} (β : Fin m → shift_pair g M) (x : Fin m → Fin g → ℤ)
    (k : Fin g → ℤ) (j : Fin g) :
    weighted_sum_beta_x β (shift_by_M_times_k M x k) j = weighted_sum_beta_x β x j + ((m * M ^ 2 : ℕ) : ℤ) * k j := by
  have h : ∀ i, (M : ℤ) * (x i j + M * k j) + ((β i).1 j : ℕ) =
      ((M : ℤ) * x i j + ((β i).1 j : ℕ)) + M * M * k j := fun i => by ring
  simp only [weighted_sum_beta_x, shift_by_M_times_k, h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private theorem theta_exponent_periodic {m M : ℕ} (hm : 0 < m) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (β : Fin m → shift_pair g M) (x : Fin m → Fin g → ℤ) (k : Fin g → ℤ) :
    theta_exponent_with_beta τ β (shift_by_M_times_k M x k) = theta_exponent_with_beta τ β x := by
  have combined_geometry_hyp : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hint : ∑ i, (fun j => (M : ℂ) * k j) ⬝ᵥ complex_beta_offset β i =
      ((∑ i, ∑ j, k j * ((β i).2 j : ℕ) : ℤ) : ℂ) := by
    simp only [dotProduct, complex_beta_offset]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp
  unfold theta_exponent_with_beta
  rw [theta_shift_quadratic_additive hm.ne' τ (complex_beta_offset β) (fun i j => (real_part_beta_x β x i j : ℂ)) _
    (fun j => (M : ℂ) * k j) fun i => ?_]
  · rw [hint, Complex.exp_add, mul_comm (2 * (Real.pi : ℂ) * I), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · funext j
    simp only [real_part_beta_x, shift_by_M_times_k, Pi.add_apply]
    push_cast
    ring

private def int_to_fin_mod_gaussian_theta_transformations_4 {N : ℕ} (hN : 0 < N) (x : ℤ) : Fin N :=
  ⟨(x % N).toNat, by
    have h1 := Int.emod_nonneg x (by omega : (N : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < N)
    generalize x % (N : ℤ) = r at h1 h2 ⊢
    omega⟩

private theorem nat_mod_cast_eq_int_mod {N : ℕ} (hN : 0 < N) (x : ℤ) : ((int_to_fin_mod_gaussian_theta_transformations_4 hN x : ℕ) : ℤ) = x % N :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

private theorem fin_add_multiple_mod_eq_self {N : ℕ} (u : Fin N) (k : ℤ) : ((u : ℕ) + (N : ℤ) * k) % N = (u : ℕ) := by
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast u.2)]

private theorem fin_add_multiple_div_eq_k {N : ℕ} (u : Fin N) (k : ℤ) : ((u : ℕ) + (N : ℤ) * k) / N = k := by
  have hN : (N : ℤ) ≠ 0 := by
    have := u.pos
    omega
  rw [Int.add_mul_ediv_left _ _ hN, Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast u.2), zero_add]

private def fiber_equiv_preimage_singleton {m M : ℕ} (hN : 0 < m * M ^ 2) (β : Fin m → shift_pair g M)
    (u : Fin g → Fin (m * M ^ 2)) :
    {x // weighted_sum_beta_x β x = fun j => ((u j : ℕ) : ℤ)} × (Fin g → ℤ) ≃
      ((fun x j => int_to_fin_mod_gaussian_theta_transformations_4 hN (weighted_sum_beta_x β x j)) ⁻¹' {u} : Set (Fin m → Fin g → ℤ)) where
  toFun p := ⟨shift_by_M_times_k M p.1.1 p.2, by
    refine Set.mem_preimage.2 (Set.mem_singleton_iff.2 (funext fun j => Fin.ext ?_))
    have h : ((int_to_fin_mod_gaussian_theta_transformations_4 hN (weighted_sum_beta_x β (shift_by_M_times_k M p.1.1 p.2) j) : ℕ) : ℤ) = ((u j : ℕ) : ℤ) := by
      rw [nat_mod_cast_eq_int_mod, weighted_sum_shift_law, congrFun p.1.2 j]
      exact fin_add_multiple_mod_eq_self (u j) (p.2 j)
    exact_mod_cast h⟩
  invFun x := (⟨shift_by_M_times_k M x.1 (fun j => -(weighted_sum_beta_x β x.1 j / (m * M ^ 2 : ℕ))), by
      funext j
      have hx : (fun j => int_to_fin_mod_gaussian_theta_transformations_4 hN (weighted_sum_beta_x β x.1 j)) = u := x.2
      rw [weighted_sum_shift_law, ← congrFun hx j, nat_mod_cast_eq_int_mod, Int.emod_def]
      ring⟩,
    fun j => weighted_sum_beta_x β x.1 j / (m * M ^ 2 : ℕ))
  left_inv p := by
    obtain ⟨⟨x, hx⟩, k⟩ := p
    have hq : ∀ j, weighted_sum_beta_x β (shift_by_M_times_k M x k) j / (m * M ^ 2 : ℕ) = k j := fun j => by
      rw [weighted_sum_shift_law, congrFun hx j]
      exact fin_add_multiple_div_eq_k (u j) (k j)
    refine Prod.ext (Subtype.ext ?_) (funext hq)
    funext i j
    simp only [shift_by_M_times_k, hq]
    ring
  right_inv x := Subtype.ext (by
    funext i j
    simp only [shift_by_M_times_k]
    ring)

private theorem scalar_mul_preserves_property_gaussian_theta_transformations_3 {m : ℕ} (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) :
    symmetric_positive_definite_imag ((m : ℂ)⁻¹ • τ) := by
  have hc : (m : ℂ)⁻¹ = (((m : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have height_invariance_under_field_embedding : ((m : ℂ)⁻¹ • τ).map Complex.im = (m : ℝ)⁻¹ • τ.map Complex.im := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, hc, smul_eq_mul,
      Complex.im_ofReal_mul, smul_eq_mul]
  refine ⟨hτ.1.smul _, ?_⟩
  rw [height_invariance_under_field_embedding]
  exact hτ.2.smul (by positivity)

theorem product_expansion_via_lattice {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_imag τ) (β : Fin m → shift_pair g M) :
    ∃ l : (Fin g → Fin (m * M ^ 2)) → ℂ, ∀ z : Fin g → ℂ, ∏ i, rational_point_lattice_term 0 M τ z (β i) =
      ∑ u, l u * scaled_lattice_sum 0 (m * M) ((m : ℂ)⁻¹ • τ) (fun j => ((u j : ℕ) : ℝ) / M) z := by
  classical
  have hN : 0 < m * M ^ 2 := by positivity
  refine ⟨fun u => ∑' x : {x // weighted_sum_beta_x β x = fun j => ((u j : ℕ) : ℤ)}, theta_exponent_with_beta τ β x.1, fun z => ?_⟩
  have result_component := scalar_mul_preserves_property_gaussian_theta_transformations_3 hm hτ
  obtain ⟨hsum, hnorm⟩ := has_sum_product_of_summable m
    (fun i (n : Fin g → ℤ) => theta_term_theta_series_summability_2 τ (fun j => z j + complex_beta_offset β i j)
      fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M)
    fun i => (summable_product_norm_unit_shift 0 hτ (fun j => (((β i).1 j : ℕ) : ℝ) / M)
      (fun j => z j + complex_beta_offset β i j)).congr fun n => by simp [multiset_product_of_reals]
  have hsum' : HasSum (fun x => ∏ i, theta_term_theta_series_summability_2 τ (fun j => z j + complex_beta_offset β i j) (real_part_beta_x β x i))
      (∏ i, ∑' n : Fin g → ℤ, theta_term_theta_series_summability_2 τ (fun j => z j + complex_beta_offset β i j)
        fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M) := hsum
  have h_log_height_bound_8 : Summable fun x =>
      ‖∏ i, theta_term_theta_series_summability_2 τ (fun j => z j + complex_beta_offset β i j) (real_part_beta_x β x i)‖ := hnorm
  have hA : ∀ x, ∏ i, theta_term_theta_series_summability_2 τ (fun j => z j + complex_beta_offset β i j) (real_part_beta_x β x i) =
      theta_exponent_with_beta τ β x * theta_term_theta_series_summability_2 ((m : ℂ)⁻¹ • τ) z fun j => (weighted_sum_beta_x β x j : ℝ) / M := fun x => by
    rw [theta_product_shift_identity]
    congr 2
    funext j
    exact sum_real_part_equals_weighted_sum_div_M hM β x j
  have hL : ∏ i, rational_point_lattice_term 0 M τ z (β i) = ∏ i, ∑' n : Fin g → ℤ,
      theta_term_theta_series_summability_2 τ (fun j => z j + complex_beta_offset β i j) fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M := by
    simp only [rational_point_lattice_term, shifted_lattice_sum, multiset_product_of_reals, Multiset.map_zero, Multiset.prod_zero, one_mul,
      complex_beta_offset]
  rw [hL, (hsum'.tsum_fiberwise fun x j => int_to_fin_mod_gaussian_theta_transformations_4 hN (weighted_sum_beta_x β x j)).unique (hasSum_fintype _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← (fiber_equiv_preimage_singleton hN β u).tsum_eq]
  have hT : Summable fun k : Fin g → ℤ =>
      ‖theta_term_theta_series_summability_2 ((m : ℂ)⁻¹ • τ) z fun j => ((u j : ℕ) : ℝ) / M + ((m * M : ℕ) : ℝ) * k j‖ :=
    (summable_product_norm_integer_shift 0 (by positivity : 0 < m * M) result_component (fun j => ((u j : ℕ) : ℝ) / M) z).congr fun k => by
      simp [multiset_product_of_reals]
  have kernel_nonzero : theta_term_theta_series_summability_2 ((m : ℂ)⁻¹ • τ) z (fun j => ((u j : ℕ) : ℝ) / M) ≠ 0 := Complex.exp_ne_zero _
  have hG : Summable fun x : {x // weighted_sum_beta_x β x = fun j => ((u j : ℕ) : ℤ)} => ‖theta_exponent_with_beta τ β x.1‖ := by
    refine ((h_log_height_bound_8.comp_injective Subtype.val_injective).div_const
      ‖theta_term_theta_series_summability_2 ((m : ℂ)⁻¹ • τ) z fun j => ((u j : ℕ) : ℝ) / M‖).congr fun x => ?_
    have hx : (fun j => (weighted_sum_beta_x β x.1 j : ℝ) / M) = fun j => ((u j : ℕ) : ℝ) / M := by
      funext j
      rw [congrFun x.2 j]
      push_cast
      rfl
    simp only [Function.comp_apply, hA, hx, norm_mul]
    rw [mul_div_assoc, div_self (norm_ne_zero_iff.2 kernel_nonzero), mul_one]
  unfold scaled_lattice_sum
  simp only [multiset_product_of_reals, Multiset.map_zero, Multiset.prod_zero, one_mul]
  rw [tsum_mul_tsum_of_summable_norm hG hT]
  refine tsum_congr fun p => ?_
  show ∏ i, theta_term_theta_series_summability_2 τ (fun j => z j + complex_beta_offset β i j) (real_part_beta_x β (shift_by_M_times_k M p.1.1 p.2) i) = _
  rw [hA, theta_exponent_periodic hm hM]
  congr 2
  funext j
  rw [weighted_sum_shift_law, congrFun p.1.2 j]
  have hMr : (M : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

end bounded_height_framework.gaussian_theta_transformations
