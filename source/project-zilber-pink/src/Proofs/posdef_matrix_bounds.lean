import Proofs.quadratic_form_diophantine
import Proofs.bounded_geometry_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.E
open Matrix Finset
open fast_growing_bounds_algebraic.growth_bounds_and_global_properties (has_real_valuation_class)
theorem existence_bound_A32 {R n c₁ c₃ c : ℕ} {s η : ℝ} (pair_relation_def : 8192 ≤ R) (nR : n ≤ R) (l1 : c₁ ≤ R) (m_divisible_by_three : c₃ ≤ R) (s1 : 1 ≤ Real.exp (Real.exp R) * s)
    (s2 : s ≤ 1) (e1 : 1 ≤ Real.exp (Real.exp R) * η) (witt_index_inr_inr_inr_inl : Real.exp (Real.exp (Real.exp (Real.exp R))) ≤ c) : 0 < s ∧ 0 < η ∧
    ∃ u C : ℕ, ((2 : ℝ) ≤ 2 ^ u ∧ (R : ℝ) ≤ 2 ^ u ∧ ((2 : ℝ) ^ c₁) ^ n ≤ 2 ^ u ∧ (η / (2 * (n + 1))) ^ (-s)⁻¹ ≤ 2 ^ u) ∧
      2 * 2 ^ c₁ < Real.exp (η / 2) ^ C ∧ (u * 13 + c₃) * (n + 1) + (n + (R + (R + 1) * n) * ⌈s⌉₊) * C * 2 ≤ c := by
  have Rx : R ≤ Real.exp (Real.exp R) := by linarith [Real.add_one_le_exp (R : ℝ), Real.add_one_le_exp (Real.exp R)]
  have x0 := Real.exp_pos (Real.exp R)
  generalize Real.exp (Real.exp R) = x at *
  have bounded_integer_matrix_independent_structure := (Nat.ceil_lt_add_one x0.le).le.trans (Real.add_one_le_exp x)
  have h_log_cubed_2 := Nat.le_ceil x
  generalize ⌈x⌉₊ = N at *
  have existence_of_dvr_extension : R ≤ N := Nat.cast_le.1 (Rx.trans h_log_cubed_2)
  have s0 := (mul_pos_iff_of_pos_left x0).1 (one_pos.trans_le s1)
  have eta_pos := (mul_pos_iff_of_pos_left x0).1 (one_pos.trans_le e1)
  have triangular_action_conditions : (8192 : ℝ) ≤ N := by exact_mod_cast pair_relation_def.trans existence_of_dvr_extension
  have nN : (n : ℝ) ≤ N := by exact_mod_cast nR.trans existence_of_dvr_extension
  have p : ∀ a ≤ N * N, (2 : ℝ) ^ a ≤ 2 ^ (4 * N ^ 2 * N) := fun a l => pow_le_pow_right₀ one_le_two (l.trans (Nat.mul_le_mul_right _
    (by nlinarith)))
  have q : ∀ a : ℕ, (a : ℝ) ≤ 2 ^ a := fun a => by exact_mod_cast Nat.lt_two_pow_self.le
  refine ⟨s0, eta_pos, 4 * N ^ 2 * N, 2 * N * (c₁ + 1), ⟨(pow_one _).ge.trans (p 1 (by nlinarith)), (q R).trans (p R (by nlinarith)),
    (pow_mul _ _ _).ge.trans (p _ (Nat.mul_le_mul (l1.trans existence_of_dvr_extension) (nR.trans existence_of_dvr_extension))), ?_⟩, ?_, Nat.cast_le.1 (le_trans ?_ witt_index_inr_inr_inr_inl)⟩
  · rw [inv_neg, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), pow_mul, ← Real.rpow_natCast _ N]
    refine (Real.rpow_le_rpow (by positivity) (le_trans ?_ (q _)) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (((inv_le_iff_one_le_mul₀ s0).2 s1).trans h_log_cubed_2))
    rw [inv_div, div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left (((inv_le_iff_one_le_mul₀ eta_pos).2 e1).trans h_log_cubed_2) (by positivity)).trans ?_
    push_cast
    nlinarith
  · rw [← pow_succ', pow_mul, ← Real.exp_nat_mul]
    refine pow_lt_pow_left₀ (lt_of_le_of_lt ?_ (Real.add_one_lt_exp (ne_of_gt ?_))) two_pos.le c₁.succ_ne_zero <;> push_cast <;>
      nlinarith [mul_le_mul_of_nonneg_right h_log_cubed_2 eta_pos.le]
  have cancellation_mod_three : ⌈s⌉₊ ≤ 1 := Nat.ceil_le.2 (s2.trans_eq Nat.cast_one.symm)
  have height_bound_implications : 1 ≤ N := by omega
  have N2 : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  have projective_three_points : N ≤ N ^ 3 := Nat.le_self_pow three_ne_zero N
  refine (Nat.cast_le.2 (show _ ≤ (4 * N ^ 2 * N * 13 + N ^ 3) * (N + N) + (N ^ 2 + (N ^ 2 + (N + N) * N) * 1) * (2 * N * (N + N)) * 2 by
    gcongr <;> omega)).trans (le_trans ?_ ((Real.pow_div_factorial_le_exp N (by positivity) 6).trans (Real.exp_le_exp.2 bounded_integer_matrix_independent_structure)))
  rw [le_div_iff₀ (by positivity), show (N : ℝ) ^ 6 = N ^ 4 * (N * N) by ring]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (show (138 * 720 : ℝ) ≤ N * N by nlinarith) (by positivity))
  simp only [Nat.factorial]
  push_cast
  ring
variable {n : ℕ} {c : ℝ}
theorem posdef_matrix_factorization_and_determinant_bounds (h : has_real_valuation_class c n) : 1 ≤ c ∧ ∀ Q : sq_matrix n ℝ, Q.PosDef → ∃ (P : gl_int n) (χ : ℕ → ℝ), (∀ i, 0 < χ i) ∧
    (∀ i i', i ≤ i' → i' < n → χ i ≤ χ i') ∧ (∀ i, zeta_first_n_coords Q (P.1ᵀ i) ≤ c * χ i ∧ ∀ m, m i ≠ 0 → χ i ≤ c * zeta_first_n_coords Q (P.1 *ᵥ m)) ∧
    ∀ j (h : j ≤ n), ∏ i ∈ range j, χ i ≤ c * entropy_bound_m Q j ∧ entropy_bound_m Q j ≤ c * ∏ i ∈ range j, χ i ∧ ∀ (T : ℝ) (Q' : sq_matrix n ℝ), Q'.PosDef →
      (T • Q - Q').PosSemidef → entropy_bound_m Q' j ≤ T ^ j * entropy_bound_m Q j ∧ ((T • Q' - Q).PosSemidef → (∀ i i', i < j → j ≤ i' → i' < n →
        c * T ^ (2 * n) * χ i ≤ χ i') → entropy_bound_m Q' j = h_mu_property Q' ((P.1.submatrix id (Fin.castLE h)).map Int.cast)) := by
  obtain ⟨c1, h⟩ := h
  refine ⟨c1, fun Q q => ?_⟩
  obtain ⟨P, χ, monomial_to_poly, ⟨-, p, w_of_EE_identity, w_of_WEx_identity⟩, k⟩ := h Q q
  obtain ⟨χ', e, p'⟩ : ∃ χ' : ℕ → ℝ, (∀ i : Fin n, χ' i = χ i) ∧ ∀ i, 0 < χ' i :=
    ⟨fun i => if h : i < n then χ ⟨i, h⟩ else 1, fun i => dif_pos i.2, fun i => by beta_reduce; split_ifs; exacts [p _, one_pos]⟩
  have c0 := one_pos.trans_le c1
  have t : ∀ m, zeta_first_n_coords Q (P.1 *ᵥ m) = int_to_rat_coe (cast_vec_int_to_rat m) ⬝ᵥ ((matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1)ᵀ * Q * matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1) *ᵥ int_to_rat_coe (cast_vec_int_to_rat m) := fun m => by
    rw [zeta_first_n_coords, matrix_mul_cast_commutes, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (int_to_rat_coe _), vecMul_transpose]; rfl
  refine ⟨P, χ', p', fun i i' l l' => (e ⟨i, by omega⟩).trans_le ((monomial_to_poly l).trans_eq (e ⟨i', l'⟩).symm), fun i => ⟨?_, fun m z => ?_⟩,
    fun j l => ?_⟩
  · rw [e, ← inv_mul_le_iff₀ c0, ← show P.1 *ᵥ Pi.single i 1 = P.1ᵀ i from mulVec_single_one _ _, t,
      show int_to_rat_coe (cast_vec_int_to_rat (Pi.single i 1)) = Pi.single i 1 from funext fun a => by by_cases o : a = i <;> simp [int_to_rat_coe, cast_vec_int_to_rat, o], single_one_dotProduct,
      mulVec_single_one]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (inv_pos.2 c0).le).trans (w_of_EE_identity i i)
  · rw [e, ← inv_mul_le_iff₀ c0, t]
    refine (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right (p i).le ?_).trans (single_le_sum
      (fun a _ => mul_nonneg (p a).le (sq_nonneg _)) (mem_univ i))) (inv_pos.2 c0).le).trans (w_of_WEx_identity _)
    simpa [int_to_rat_coe, cast_vec_int_to_rat] using (by exact_mod_cast Int.one_le_abs z : (1 : ℝ) ≤ |(m i : ℝ)|)
  rw [prod_range, show ∏ i : Fin j, χ' i = ∏ i, χ (Fin.castLE l i) from prod_congr rfl fun i _ => e (i.castLE l)]
  exact (k j l).imp_right (.imp_right fun u T Q' a b => (u T Q' a b).imp_right fun v a b => v a fun i i' x y =>
    e i ▸ e i' ▸ b i i' x y i'.2)
variable (h : matrix_structured_properties) (hm : has_real_valuation_class c n) {s η T : ℝ}
include h hm
theorem bound_on_matrix_norm_diophantine_bounds {a : ℕ} (ha : c < 2 ^ a) (s0 : 0 < s) : ∀ (G Z Y : ℝ) (Q : sq_matrix n ℝ), Q.PosDef → 1 ≤ G → 2 ≤ Y → 0 ≤ Z → Z ≤ Y →
    (∀ a ≠ 0, 1 ≤ Z * zeta_first_n_coords Q a) → property_z_monotone_in_R s G Q ≤ Y ^ (n + (a + (a + 1) * n) * ⌈s⌉₊) := by
  obtain ⟨c1, k⟩ := posdef_matrix_factorization_and_determinant_bounds hm
  intro G Z Y Q q g y z0 z t
  obtain ⟨P, χ, p, -, w, k⟩ := k Q q
  have one_le_y_x : 1 ≤ Y := by linarith
  have cayley_transform_cayley_transform_exponential : c ≤ Y ^ a := ha.le.trans (pow_le_pow_left₀ two_pos.le y a)
  refine (sum_le_card_nsmul _ _ (Y ^ ((a + (a + 1) * n) * ⌈s⌉₊)) fun j m => ?_).trans ?_
  · have l := mem_range_succ_iff.1 m
    have m0 := scaled_determinant_positive h q le_rfl l
    have u : 1 ≤ ∏ i ∈ range j, Y ^ (a + 1) * χ i := product_of_ge_one_matrix_norm_diophantine_bounds fun i o => by
      have o' := (mem_range.1 o).trans_le l
      refine (t (P.1ᵀ ⟨i, o'⟩) fun e => ?_).trans ((mul_le_mul_of_nonneg_left (w ⟨i, o'⟩).1 z0).trans ?_)
      · have := congrFun₂ P.inv_mul ⟨i, o'⟩ ⟨i, o'⟩
        rw [one_apply_eq, show _ = _ ⬝ᵥ P.1ᵀ ⟨i, o'⟩ from mul_apply, e, dotProduct_zero] at this
        exact zero_ne_one this
      · rw [← mul_assoc, pow_succ']
        exact mul_le_mul_of_nonneg_right (mul_le_mul z cayley_transform_cayley_transform_exponential (by linarith) (by linarith)) (p i).le
    simp only [factorial_power_bound_inductive_growth_and_conjugacy_bounds, one_pow, prod_const_one, mul_one] at m0
    rw [prod_mul_distrib, prod_const, card_range, ← pow_mul] at u
    have v : (factorial_power_bound_inductive_growth_and_conjugacy_bounds G Q j)⁻¹ ≤ Y ^ (a + (a + 1) * n) := by
      rw [inv_le_iff_one_le_mul₀ (scaled_determinant_positive h q g l), pow_add, mul_comm (Y ^ a), mul_assoc]
      exact u.trans (mul_le_mul (pow_le_pow_right₀ one_le_y_x (Nat.mul_le_mul_left _ l)) ((k j l).1.trans (mul_le_mul cayley_transform_cayley_transform_exponential
        (le_mul_of_one_le_right m0.le (product_of_ge_one_matrix_norm_diophantine_bounds fun i _ => one_le_pow₀ g)) m0.le (by positivity)))
          (prod_pos fun i _ => p i).le (by positivity))
    rw [Real.rpow_neg (scaled_determinant_positive h q g l).le, ← Real.inv_rpow (scaled_determinant_positive h q g l).le, pow_mul, ← Real.rpow_natCast _ ⌈s⌉₊]
    exact (Real.rpow_le_rpow (inv_pos.2 (scaled_determinant_positive h q g l)).le v s0.le).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_y_x) (Nat.le_ceil s))
  rw [card_range, nsmul_eq_mul, pow_add Y n]
  exact mul_le_mul_of_nonneg_right ((by exact_mod_cast Nat.lt_two_pow_self : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ n).trans
    (pow_le_pow_left₀ two_pos.le y n)) (by positivity)
theorem ramification_property_of_sequence (s0 : 0 < s) (eta_pos : 0 < η) (h_eta_ne_one : η ≤ 1) (T1 : 1 ≤ T) {U : ℝ} (u1 : 2 ≤ U) (double_submodule_via_product : c ≤ U) (triple_product_of_t_minus_one_is_zero : T ^ n ≤ U)
    (u4 : (η / (2 * (n + 1))) ^ (-s)⁻¹ ≤ U) : ∃ K : ℝ, 1 ≤ K ∧ K ≤ U ^ 13 ∧ ∀ (H : ℝ) (Q : sq_matrix n ℝ) (ι : Type) [Fintype ι]
    (Q' : ι → sq_matrix n ℝ), 1 ≤ H → Q.PosDef → (∀ p, (Q' p).PosDef ∧ (T • Q - Q' p).PosSemidef ∧ (T • Q' p - Q).PosSemidef) →
    (∀ j (B : Matrix (Fin n) (Fin (j + 1)) ℤ), (B.map (Int.cast : ℤ → ℝ)).rank = j + 1 → (∀ k, zeta_first_n_coords Q (Bᵀ k) < 1 ∧
      ∀ w, zeta_first_n_coords Q w ≤ H * zeta_first_n_coords Q (Bᵀ k) → ∃ z, w = B *ᵥ z) →
        ∑ p, h_mu_property (Q' p) (B.map Int.cast) ^ (-s) ≤ (1 - η) * Fintype.card ι * h_mu_property Q (B.map Int.cast) ^ (-s)) →
    (∀ a ≠ 0, 1 ≤ (K * H) ^ (n + 1) * zeta_first_n_coords Q a) ∨ ∑ p, property_z_monotone_in_R s (K * H) (Q' p) ≤ (1 - η / 2) * Fintype.card ι * property_z_monotone_in_R s (K * H) Q := by
  obtain ⟨c1, k⟩ := posdef_matrix_factorization_and_determinant_bounds hm
  obtain ⟨ε, e2, e1, e⟩ : ∃ ε ≤ U, 1 ≤ ε ∧ ε ^ (-s) = η / (2 * (n + 1)) := ⟨_, u4,
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) ((div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)]))
      (inv_nonpos.2 (by linarith)), Real.rpow_inv_rpow (by positivity) (by linarith)⟩
  have t1 := one_le_pow₀ (n := n) T1
  have t2 := one_le_pow₀ (n := 2 * n) T1
  obtain ⟨L, hL⟩ : ∃ L, L = c * (T ^ n * ε * c) := ⟨_, rfl⟩
  have o := fun {a b : ℝ} => one_le_mul_of_one_le_of_one_le (a := a) (b := b)
  have L1 : 1 ≤ L := hL ▸ o c1 (o (o t1 e1) c1)
  have K1 := o (o L1 L1) (o (o c1 t2) (o one_le_two c1))
  refine ⟨_, K1, by
    rw [hL, two_mul n, pow_add, show U ^ 13 = U * (U * U * U) * (U * (U * U * U)) * (U * (U * U) * (U * U)) by ring]
    gcongr, fun H Q ι _ Q' H1 q q' matrix_entry_bound_conjTranspose => or_iff_not_imp_left.2 fun twisted_coeval_term => ?_⟩
  clear u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero u4 e2
  have h_main_conjunction := o K1 H1
  generalize hG : _ * H = G at h_main_conjunction twisted_coeval_term
  obtain ⟨P, χ, p, monomial_to_poly, w, k'⟩ := k Q q
  have m0 := fun j l => scaled_determinant_positive h q h_main_conjunction (j := j) l
  have a0 : ∀ j ∈ range (n + 1), 0 ≤ factorial_power_bound_inductive_growth_and_conjugacy_bounds G Q j ^ (-s) := fun j m => Real.rpow_nonneg (m0 j (mem_range_succ_iff.1 m)).le _
  have mem_A_zero_iff : 0 ≤ property_z_monotone_in_R s G Q := sum_nonneg a0
  have h_nonneg_13 : ∀ j, 0 < ∏ i ∈ range j, G ^ (n - i) := fun j => by positivity
  have sj : ∀ a, ∃ m, a = P.1 *ᵥ m := fun a => ⟨P⁻¹.1 *ᵥ a, by rw [mulVec_mulVec, P.mul_inv, one_mulVec]⟩
  simp only [property_z_monotone_in_R]
  rw [sum_comm]
  refine (sum_le_sum (g := fun j => (1 - η) * Fintype.card ι * factorial_power_bound_inductive_growth_and_conjugacy_bounds G Q j ^ (-s) + Fintype.card ι * (η / (2 * (n + 1)) * property_z_monotone_in_R s G Q))
    fun j m => ?_).trans_eq (by rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, property_z_monotone_in_R]; push_cast; field_simp; ring)
  have l := mem_range_succ_iff.1 m
  by_cases derivation_valuation_product_estimate : ∀ j' ≤ n, factorial_power_bound_inductive_growth_and_conjugacy_bounds G Q j ≤ T ^ n * ε * factorial_power_bound_inductive_growth_and_conjugacy_bounds G Q j'
  swap
  · obtain ⟨j', l', b⟩ : ∃ j' ≤ n, T ^ n * ε * factorial_power_bound_inductive_growth_and_conjugacy_bounds G Q j' < factorial_power_bound_inductive_growth_and_conjugacy_bounds G Q j := by simpa using derivation_valuation_product_estimate
    refine le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (a0 j m))
      ((sum_le_card_nsmul _ _ _ fun r _ => ?_).trans_eq (nsmul_eq_mul _ _))
    obtain ⟨_, _, -, -, -, u⟩ := k _ (q' r).1
    have v := mul_le_mul_of_nonneg_right ((u j l).2.2 T Q q (q' r).2.2).1 (h_nonneg_13   j).le
    rw [mul_assoc] at b v
    refine (Real.rpow_le_rpow_of_nonpos (mul_pos (by linarith) (m0 j' l'))           (le_of_mul_le_mul_left (b.le.trans (v.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ T1 l) (scaled_determinant_positive h (q' r).1       h_main_conjunction l).le))) (by linarith)) (by linarith)).trans ?_
    rw [Real.mul_rpow (by linarith) (m0 j' l').le, e]
    exact mul_le_mul_of_nonneg_left (single_le_sum a0 (mem_range_succ_iff.2          l')) (by positivity)
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  have v0 : ∀ j, 0 < ∏ i ∈ range j, χ i * G ^ (n - i) := fun j => prod_pos fun i _ => mul_pos (p i) (by positivity)
  have matrix_map_subtype : ∀ j' ≤ n, ∏ i ∈ range j, χ i * G ^ (n - i) ≤ L * ∏ i ∈ range j', χ i * G ^ (n - i) := fun j' l' => by
    rw [prod_mul_distrib, prod_mul_distrib, hL]
    refine (mul_le_mul_of_nonneg_right (k' j l).1 (h_nonneg_13 j).le).trans ((mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left
      ((derivation_valuation_product_estimate j' l').trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (k' j' l').2.1 (h_nonneg_13 j').le) (by positivity)))
        (by linarith)).trans_eq (by ring)))
  have up : ∀ i, j ≤ i → i < n → 1 ≤ L * (χ i * G ^ (n - j)) := fun i a b => by
    have := matrix_map_subtype (j + 1) (by omega)
    rw [prod_range_succ, mul_left_comm, le_mul_iff_one_le_right (v0 j)] at this
    exact this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (monomial_to_poly j i a b) (by positivity)) (by linarith))
  have cG : L * L * (c * T ^ (2 * n)) ≤ G ∧ L * L * (2 * c * c * H) ≤ G := hG ▸ ⟨
    (le_mul_of_one_le_right (by positivity) (o (o one_le_two c1) H1)).trans_eq (by ring),
    (le_mul_of_one_le_right (by positivity) t2).trans_eq (by ring)⟩
  have supported_by_K_only : 2 * (c * L) ≤ G := (le_mul_of_one_le_right (by positivity) (o L1 (o c1 H1))).trans (le_of_eq_of_le (by ring) cG.2)
  rcases j with _ | j
  · refine absurd (fun a z => ?_) twisted_coeval_term
    obtain ⟨m, rfl⟩ := sj a
    obtain ⟨i, z⟩ := Function.ne_iff.1 (show m ≠ 0 from fun u => z (by rw [u, mulVec_zero]))
    have u := (w i).2 m z
    have u0 := (mul_pos_iff_of_pos_left (one_pos.trans_le c1)).1 ((p i).trans_le u)
    refine (up i i.1.zero_le i.2).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u (by positivity))
      (by linarith)).trans ?_)
    rw [Nat.sub_zero, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left supported_by_K_only (mul_pos (pow_pos (one_pos.trans_le h_main_conjunction) n) u0).le, (by positivity : 0 ≤ G ^ n * G * zeta_first_n_coords Q _)]
  have bounded_of_succ : ∀ i ≤ j, G * χ i * G ^ (n - (j + 1)) ≤ L := fun i a => by
    have := matrix_map_subtype j (by omega)
    rw [prod_range_succ, mul_comm L, mul_le_mul_iff_right₀ (v0 j), show n - j = n - (j + 1) + 1 by omega, pow_succ'] at this
    exact le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_right (monomial_to_poly i j a (by omega)) (by positivity)).trans this)
  have val_power_bound : ∀ i i' (R : ℝ), i < j + 1 → j + 1 ≤ i' → i' < n → L * L * R ≤ G → R * χ i ≤ χ i' := fun i i' R a b b' r => by
    have := p i
    have := p i'
    refine le_of_mul_le_mul_left (((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right r (p i).le)).trans
      ((le_mul_of_one_le_right (by positivity) (up i' b b')).trans ?_)) (by positivity : 0 < L * L)
    exact le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left (bounded_of_succ i (by omega)) (by positivity : 0 ≤ L * χ i')).trans_eq (by ring))
  have eq := fun Q' a b b' => ((k' _ l).2.2 T Q' a b).2 b' fun i i' a b b' => val_power_bound i i' _ a b b' cG.1
  have diagonal_torus_element_root_group_frobenius : (T • Q - Q).PosSemidef := by simpa only [sub_smul, one_smul] using q.posSemidef.smul (sub_nonneg.2 T1)
  have g_at_base := fun (Q' : sq_matrix n ℝ) (a : Q'.PosDef) => ((mul_pos_iff_of_pos_right (h_nonneg_13 _)).1 (scaled_determinant_positive h a h_main_conjunction l)).le
  simp only [factorial_power_bound_inductive_growth_and_conjugacy_bounds, Real.mul_rpow (g_at_base _ q) (h_nonneg_13 _).le, fun r => Real.mul_rpow (g_at_base _ (q' r).1) (h_nonneg_13 (j + 1)).le (z := -s)]
  rw [← sum_mul, ← mul_assoc, eq Q q diagonal_torus_element_root_group_frobenius diagonal_torus_element_root_group_frobenius, sum_congr rfl fun r _ => by rw [eq _ (q' r).1 (q' r).2.1 (q' r).2.2]]
  refine mul_le_mul_of_nonneg_right (matrix_entry_bound_conjTranspose j _ ((rank_le_width _).antisymm ?_) fun i => ?_) (Real.rpow_nonneg (h_nonneg_13 _).le _)
  · have := rank_mul_le_right ((P⁻¹.1.submatrix (Fin.castLE l) id).map (Int.castRingHom ℝ))
      ((P.1.submatrix id (Fin.castLE l)).map (Int.castRingHom ℝ))
    rwa [← Matrix.map_mul, ← submatrix_mul _ _ _ _ _ Function.bijective_id, P.inv_mul, submatrix_one _ (Fin.castLE_injective l),
      Matrix.map_one _ (map_zero _) (map_one _), rank_one, Fintype.card_fin] at this
  have u : zeta_first_n_coords Q ((P.1.submatrix id (Fin.castLE l))ᵀ i) ≤ c * χ i := (w (i.castLE l)).1
  have := p i
  refine ⟨u.trans_lt ?_, fun a b => ?_⟩
  · have := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_main_conjunction)).trans (bounded_of_succ i (by omega))
    nlinarith [mul_le_mul_of_nonneg_right supported_by_K_only (p i).le, (by positivity : 0 < c * L * χ i)]
  obtain ⟨m, rfl⟩ := sj a
  refine ⟨m ∘ Fin.castLE l, funext fun r => (Fintype.sum_of_injective _ (Fin.castLE_injective l) _ _ (fun i' z => ?_) fun _ => rfl).symm⟩
  rw [show m i' = 0 from by_contra fun z' => ?_, mul_zero]
  have := (val_power_bound i i' _ i.2 (not_lt.1 fun y => z ⟨⟨i', y⟩, rfl⟩) i'.2 cG.2).trans (((w i').2 m z').trans (mul_le_mul_of_nonneg_left
    (b.trans (mul_le_mul_of_nonneg_left u (by linarith))) (by linarith)))
  nlinarith [(by positivity : 0 < c * c * H * χ i)]
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.E
