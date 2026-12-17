import Proofs.lie_algebra_approximation
import Proofs.quasi_parallelogram_law
import Proofs.lie_algebra_inclusion_map
import Proofs.valuation_subring_approx
import Proofs.valuation_height_approximation_2
set_option autoImplicit false
noncomputable section

section
namespace theta_series_lie_algebra.valuation_gauss_sum_transcendence
theorem valuation_inequality_exponent_bound_holds : height_bounds_and_theta_series_approximation.valuation_inequality_exponent_bound := by
  refine ⟨6, rfl, fun 𝔸 Λ Γ _ _ _ j H K lam φ ψ S h0 => ?_⟩
  have r_le_f_r : ∀ a b m, b = a + j m → φ b ≤ ψ a := fun a b m e => e ▸ S.le a m
  have phi_le_psi_of_neg_shift : ∀ a b m, b = -(a + j m) → φ b ≤ ψ a := fun a b m e => by rw [e, S.even]; exact S.le a m
  have affine_transform : ∀ a m, ψ (a + j m) = ψ a := fun a m => le_antisymm
    (by obtain ⟨k, hk⟩ := S.ex (a + j m); rw [← hk]; exact r_le_f_r _ _ (m + k) (by rw [map_add, add_assoc]))
    (by obtain ⟨k, hk⟩ := S.ex a; rw [← hk]; exact r_le_f_r _ _ (k - m) (by rw [map_sub]; abel))
  have ev : ∀ a, ψ (-a) ≤ ψ a := fun a => by
    obtain ⟨k, hk⟩ := S.ex (-a); rw [← hk]; exact phi_le_psi_of_neg_shift _ _ (-k) (by rw [map_neg]; abel)
  have K0 : K ≠ 0 := (zero_lt_one.trans_le S.one.1).ne'
  have p_adic_prime_nonzero : lam ≠ 0 := (zero_lt_one.trans_le S.one.2).ne'
  have c0 := mul_ne_zero K0 p_adic_prime_nonzero
  have kl : K * (lam * lam) ≤ K * lam * (K * lam) := by
    rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (le_mul_of_one_le_left' S.one.1))
  have up : ∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ K * lam * (K * lam) * (ψ P * ψ P * ψ Q * ψ Q) := fun P Q => by
    obtain ⟨a, ha⟩ := S.ex (P + Q)
    obtain ⟨b, hb⟩ := S.ex (P - Q)
    obtain ⟨c, hc⟩ := S.cls (a + b)
    obtain ⟨d, hd⟩ := S.cls 0
    obtain ⟨m, hm⟩ := S.base_case_trivial_2 (P + Q + j a) (P - Q + j b) (j (a + b + (2 : ℤ) • c)) (j (0 + (2 : ℤ) • d))
      (-P - j (a + b + c + d)) (by simp only [map_add, map_zsmul, map_zero]; module)
    rw [ha, hb] at hm
    have e := mul_le_mul' (mul_le_mul' (mul_le_mul'
      (r_le_f_r Q (P + Q + j a + (-P - j (a + b + c + d)) + H • j m) (H • m - b - c - d) (by
        simp only [map_add, map_sub, map_zsmul]; module))
      (phi_le_psi_of_neg_shift Q (P - Q + j b + (-P - j (a + b + c + d)) + H • j m) (a + c + d - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module)))
      (phi_le_psi_of_neg_shift P (j (a + b + (2 : ℤ) • c) + (-P - j (a + b + c + d)) + H • j m) (d - c - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module)))
      (phi_le_psi_of_neg_shift P (j (0 + (2 : ℤ) • d) + (-P - j (a + b + c + d)) + H • j m) (a + b + c - d - H • m) (by
        simp only [map_add, map_sub, map_zsmul, map_zero]; module))
    calc _ ≤ ψ (P + Q) * ψ (P - Q) * ((lam * _) * (lam * _)) := le_mul_of_one_le_right' (one_le_mul hc hd)
      _ = lam * lam * (ψ (P + Q) * ψ (P - Q) * φ (j (a + b + (2 : ℤ) • c)) * φ (j (0 + (2 : ℤ) • d))) := by ac_rfl
      _ ≤ lam * lam * (K * (ψ Q * ψ Q * ψ P * ψ P)) := mul_le_mul' le_rfl (hm.trans (mul_le_mul' le_rfl e))
      _ = K * (lam * lam) * (ψ P * ψ P * ψ Q * ψ Q) := by ac_rfl
      _ ≤ _ := mul_le_mul' kl le_rfl
  have lo : ∀ P Q, ψ P * ψ P * ψ Q * ψ Q ≤ K * lam * (K * lam) * (ψ (P + Q) * ψ (P - Q)) := fun P Q => by
    obtain ⟨a, ha⟩ := S.ex P
    obtain ⟨b, hb⟩ := S.ex Q
    obtain ⟨m, hm⟩ := S.base_case_trivial_2 (P + j a) (P + j a) (Q + j b) (-(Q + j b)) (-(P + j a)) (by module)
    rw [S.even, ha, hb] at hm
    have z := (r_le_f_r 0 (P + j a + -(P + j a) + H • j m) (H • m) (by rw [map_zsmul]; module)).trans S.up
    have e := mul_le_mul' (mul_le_mul' (mul_le_mul' z z)
      (phi_le_psi_of_neg_shift (P - Q) (Q + j b + -(P + j a) + H • j m) (a - b - H • m) (by simp only [map_sub, map_zsmul]; module)))
      (phi_le_psi_of_neg_shift (P + Q) (-(Q + j b) + -(P + j a) + H • j m) (a + b - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module))
    calc _ ≤ K * (lam * lam * ψ (P - Q) * ψ (P + Q)) := hm.trans (mul_le_mul' le_rfl e)
      _ = K * (lam * lam) * (ψ (P + Q) * ψ (P - Q)) := by ac_rfl
      _ ≤ _ := mul_le_mul' kl le_rfl
  have c1 : 1 ≤ K * lam := one_le_mul S.one.1 S.one.2
  simp only [mul_assoc _ K lam]
  generalize K * lam = c at c0 c1 up lo
  have cp : 0 ≤ theta_log_map c := theta_constant_function_zero (Γ := Γ) ▸ (log_bound_by_cubic one_ne_zero c0).2 c1
  have Q : quasi_parallelogram_law (fun a => theta_log_map (ψ a)) (theta_log_map c + theta_log_map c) := ⟨add_nonneg cp cp,
    fun a => congrArg theta_log_map (le_antisymm (ev a) (by simpa using ev (-a))),
    fun P Q => by simpa [valuation_to_additive_mul, h0, c0] using (log_bound_by_cubic (by simp [h0]) (by simp [h0, c0])).2 (up P Q),
    fun P Q => by simpa [valuation_to_additive_mul, h0, c0] using (log_bound_by_cubic (by simp [h0]) (by simp [h0, c0])).2 (lo P Q)⟩
  have main_result_final : c * c ≤ c ^ 6 := by rw [← sq]; exact pow_le_pow_right₀ c1 (by norm_num)
  have sq' : ∀ a b : Γ, (a * b) ^ 2 = a * a * b * b := fun a b => by rw [sq]; ac_rfl
  refine ⟨fun P Q => ⟨sq' _ _ ▸ (up P Q).trans (mul_le_mul' main_result_final le_rfl), sq' _ _ ▸ (lo P Q).trans (mul_le_mul' main_result_final le_rfl)⟩,
    fun P x n hn ⟨m, hm⟩ => ?_, fun P n => ⟨?_, ?_⟩, fun r p B m n germ_valuation_axioms h1 h2 hm => ?_⟩
  · rw [← log_bound_by_cubic (h0 _) (by simp [h0, c0]), valuation_to_additive_mul (by simp [c0]) (h0 _), sub_measure_pow_scaling c0]
    have := Q.tor hn (x := x) (fun a k => by
      rw [mul_comm, mul_smul, natCast_zsmul, ← hm, ← map_zsmul, affine_transform]) P
    linear_combination (norm := (apply le_of_eq; module)) this
  · rw [← log_bound_by_cubic (by simp [h0]) (by simp [h0, c0]), valuation_to_additive_mul (by simp [c0]) (h0 _), sub_measure_pow_scaling c0, sub_measure_pow_scaling (h0 _)]
    linear_combination (norm := (apply le_of_eq; module)) Q.neg_2.mul P n + nsmul_nonneg cp (4 * (n ^ 2 + 1))
  · rw [← log_bound_by_cubic (h0 _) (by simp [h0, c0]), valuation_to_additive_mul (by simp [c0]) (by simp [h0]), sub_measure_pow_scaling c0, sub_measure_pow_scaling (h0 _)]
    linear_combination (norm := (apply le_of_eq; module)) Q.mul P n + nsmul_nonneg cp (4 * (n ^ 2 + 1))
  · have e_base_sequence : B ≠ 0 := (zero_lt_one.trans_le germ_valuation_axioms).ne'
    have bp : 0 ≤ theta_log_map B := theta_constant_function_zero (Γ := Γ) ▸ (log_bound_by_cubic one_ne_zero e_base_sequence).2 germ_valuation_axioms
    have t : ∀ a, ψ a ≤ B ∧ 1 ≤ B * ψ a → theta_log_map (ψ a) ≤ theta_log_map B ∧ -theta_log_map (ψ a) ≤ theta_log_map B := fun a h => by
      have := (log_bound_by_cubic one_ne_zero (mul_ne_zero e_base_sequence (h0 a))).2 h.2
      rw [theta_constant_function_zero, valuation_to_additive_mul e_base_sequence (h0 a)] at this
      exact ⟨(log_bound_by_cubic (h0 a) e_base_sequence).2 h.1, by linear_combination (norm := (apply le_of_eq; module)) this⟩
    have quarter_min := mul_ne_zero e_base_sequence c0
    constructor
    · rw [← log_bound_by_cubic (h0 _) (pow_ne_zero _ quarter_min), sub_measure_pow_scaling quarter_min, valuation_to_additive_mul e_base_sequence c0]
      linear_combination (norm := (apply le_of_eq; module)) Q.height_sum_le_bounded_arithmetic_instances_3 p bp (fun i => t _ (h1 i)) (fun i i' c => t _ (h2 i i' c)) n m hm +
        nsmul_nonneg cp (2 * (n ^ 2 + 1)) + nsmul_nonneg bp (4 * (n ^ 2 + 1))
    · rw [← log_bound_by_cubic one_ne_zero (mul_ne_zero (pow_ne_zero _ quarter_min) (h0 _)), theta_constant_function_zero, valuation_to_additive_mul (pow_ne_zero _ quarter_min) (h0 _),
        sub_measure_pow_scaling quarter_min, valuation_to_additive_mul e_base_sequence c0]
      have := Q.neg_2.height_sum_le_bounded_arithmetic_instances_3 p bp (fun i => by simpa using (t _ (h1 i)).symm)
        (fun i i' c => by simpa using (t _ (h2 i i' c)).symm) n m hm
      linear_combination (norm := (apply le_of_eq; module)) this + nsmul_nonneg cp (2 * (n ^ 2 + 1)) + nsmul_nonneg bp (4 * (n ^ 2 + 1))
end theta_series_lie_algebra.valuation_gauss_sum_transcendence
end
section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans reindexed_product_function unit_factor_of_two complex_exponential_at_rational covering_set_property)
variable {g r M : ℕ}
theorem valuation_bound_with_exponent_144 (witt_trunc_lift : theta_function_existence_statement) : ∃ e : ℕ, e = 144 ∧ ∀ g r M (c₀ : separating_model_data g M), 4 ∣ M → 0 < M → ∀ T ∈ extended_siegel_domain g r,
    theta_series_lie_algebra.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, units_map_matrix (M * L) c₀ T a ∈ A) →
    (∀ k, complex_exponential_at_rational (2 * (M * L)) k ∈ A ∧ ν (complex_exponential_at_rational (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (fin_g_coproduct g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : lie_algebra_basis_structure (g + r), ∃ m : lie_algebra_basis_structure g, ν (units_map_matrix (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • p_is_unit m)) ≠ 0) →
    (∀ c, ν (F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T c) ≤ B) →
    (∃ U, is_valid_cover U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T c)) → ∀ (a : lie_algebra_basis_structure (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (units_map_matrix (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : lie_algebra_basis_structure g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (units_map_matrix (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • p_is_unit m)) := by
  obtain ⟨e, h_growth_bound_4, tr⟩ := valuation_gauss_sum_transcendence.valuation_inequality_exponent_bound_holds
  refine ⟨3 * ((e + 2) * e), by rw [h_growth_bound_4], ?_⟩
  clear h_growth_bound_4
  rintro g r M c₀ ⟨q, hq⟩ hM T hT n0 L hL Γ _ ν A K B hK hB pi_pow_mem_A one_point_measure_def mul three_way_shifted_sum nz bound_monotone_exponent ⟨U, ⟨⟨U₀, beta_representation_prop, derivation_integrality⟩, submonoid_of_integrality⟩, lo⟩ a n hn
  have p_adic_prime_nonzero : 0 < M * L := Nat.mul_pos hM hL
  have S := eval_satisfies_valuation_height_approximation witt_trunc_lift p_adic_prime_nonzero c₀ hT n0
  have co := co_reduction_formula hM hL c₀ T
  generalize units_map_matrix (M * L) c₀ T = u at *
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = (M * L : ℕ) := ⟨_, rfl⟩
  have hl' : (M : ℤ) * L = l := by rw [hl]; push_cast; rfl
  have log_4_le_3 : l = 4 * L * q := by rw [← hl', hq]; push_cast; ring
  rw [← hl] at S nz ⊢
  rw [hl'] at co hn
  let φ : lie_algebra_basis_structure (g + r) → Γ := fun a => ν (u a)
  have matrix_int_cast : ∀ {a b k}, u a = complex_exponential_at_rational (2 * (M * L)) k * u b → φ a = φ b := fun {a b k} h => by
    simp only [φ]; rw [h, mul _ (one_point_measure_def k).1 _ (pi_pow_mem_A b), (one_point_measure_def k).2, one_mul]
  have red : ∀ (a : lie_algebra_basis_structure (g + r)) (m : lie_algebra_basis_structure g), ∃ c : fin_g_coproduct g → Fin 4, φ (a + l • p_is_unit m) = φ (a + l • p_is_unit fun i => ((c i : ℕ) : ℤ)) := fun a m => by
    have : ∀ i, ∃ (c : Fin 4) (k : ℤ), m i = (c : ℕ) + 4 * k := fun i =>
      ⟨⟨(m i % 4).toNat, by omega⟩, m i / 4, by simp only; omega⟩
    choose c k h using this
    refine ⟨c, Eq.trans (congrArg φ ?_) (matrix_int_cast (S.affine_transform _ k))⟩
    rw [show m = (fun i => ((c i : ℕ) : ℤ)) + (4 : ℤ) • k from funext h, inclusion_additive, inclusion_smul]; module
  choose cm preservation using fun a : lie_algebra_basis_structure (g + r) => Finite.exists_max fun c : fin_g_coproduct g → Fin 4 => φ (a + l • p_is_unit fun i => ((c i : ℕ) : ℤ))
  let ψ : lie_algebra_basis_structure (g + r) → Γ := fun a => φ (a + l • p_is_unit fun i => ((cm a i : ℕ) : ℤ))
  have le : ∀ (a : lie_algebra_basis_structure (g + r)) (m : lie_algebra_basis_structure g), φ (a + l • p_is_unit m) ≤ ψ a := fun a m => by obtain ⟨c, h⟩ := red a m; exact h.trans_le (preservation a c)
  have weight_le_of_val_zero_le : ∀ a, φ a ≤ ψ a := fun a => by simpa [show p_is_unit (r := r) (0 : lie_algebra_basis_structure g) = 0 from (inclusion_linear_map r).map_zero] using le a 0
  have pB : ∀ o, ψ ((-(4 * l)) • up (index_map_apply o)) ≤ B := fun o => by
    have q0 : 0 < q := by omega
    have := bound_monotone_exponent (o, fun i => ⟨q * cm ((-(4 * l)) • up (index_map_apply o)) i, by
      exact (Nat.mul_lt_mul_of_pos_left (Fin.is_lt _) q0).trans_eq (by omega)⟩)
    rw [← co] at this
    refine le_of_eq_of_le (congrArg φ ?_) this
    congr 1
    conv_lhs => rw [log_4_le_3, mul_smul, ← inclusion_smul, ← log_4_le_3]
    rfl
  have w_is_grade_zero : (-(4 * l)) • up (g := g) (index_map_apply (none : optional_ordered_pair r)) = 0 :=
    funext_sum_elim (by simp [up]) (by simp [up]) (by simp [up]) (by simp [up, index_map_apply])
  obtain ⟨-, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := tr _ _ Γ (l • inclusion_linear_map r).toAddMonoidHom 2 K B φ ψ ⟨⟨hK, hB⟩, fun a => congrArg ν (S.even a),
    fun a b c d y h => by
      have galois_division_valuation : ∀ a b c d, u a * u b * u c * u d ∈ A ∧ ν (u a * u b * u c * u d) = φ a * φ b * φ c * φ d :=
        fun a b c d => ⟨mul_mem (mul_mem (mul_mem (pi_pow_mem_A a) (pi_pow_mem_A b)) (pi_pow_mem_A c)) (pi_pow_mem_A d), by
          rw [mul _ (mul_mem (mul_mem (pi_pow_mem_A a) (pi_pow_mem_A b)) (pi_pow_mem_A c)) _ (pi_pow_mem_A d), mul _ (mul_mem (pi_pow_mem_A a) (pi_pow_mem_A b)) _ (pi_pow_mem_A c),
            mul _ (pi_pow_mem_A a) _ (pi_pow_mem_A b)]⟩
      obtain ⟨i, hi⟩ := three_way_shifted_sum _ (galois_division_valuation a b c d).1 _ (fun i => mul_mem (one_point_measure_def _).1 (galois_division_valuation _ _ _ _).1) (S.base_case_trivial_2 a b c d y h)
      rw [(galois_division_valuation _ _ _ _).2, mul _ (one_point_measure_def _).1 _ (galois_division_valuation _ _ _ _).1, (one_point_measure_def _).2, one_mul, (galois_division_valuation _ _ _ _).2, mul_smul] at hi
      exact ⟨unit_factor_of_two i, hi⟩, le, fun a => ⟨_, rfl⟩, w_is_grade_zero ▸ pB none, fun m => by
      obtain ⟨c, hc, h⟩ := beta_representation_prop.2 m
      choose k hk using h
      have := lo _ (derivation_integrality c hc)
      rw [← co, w_is_grade_zero, zero_add] at this
      refine ⟨k, this.trans_eq (congrArg (B * φ ·) ?_)⟩
      change _ = l • p_is_unit _
      rw [← inclusion_smul, ← inclusion_smul, ← hl']
      congr 1; funext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination (L : ℤ) * hk i⟩ fun a h => by
    obtain ⟨m, hm⟩ := nz a
    exact hm (le_zero_iff.1 (h ▸ le a m))
  have integer_matrix_one : 1 ≤ K * B := one_le_mul hK hB
  have graph_subalgebra : ∀ o, ψ ((-(4 * l)) • up (index_map_apply o)) ≤ B * (K * B) ^ e ∧ 1 ≤ B * (K * B) ^ e * ψ ((-(4 * l)) • up (index_map_apply o)) :=
    fun o => ⟨(pB o).trans (le_mul_of_one_le_right' (one_le_pow₀ integer_matrix_one)), by
      obtain ⟨c, hc⟩ := submonoid_of_integrality o
      have := lo _ hc
      rw [← co] at this
      rw [mul_assoc]
      refine this.trans (mul_le_mul' le_rfl ((weight_le_of_val_zero_le _).trans (t2 _ _ M hM ⟨(4 : ℤ) • fun i => ((c i : ℕ) : ℤ), ?_⟩)))
      change l • p_is_unit _ = _
      rw [inclusion_smul, ← hl']; module⟩
  have e1 : ∀ i : Fin r, index_map_apply (some ⟨(i, i), le_rfl⟩) = Pi.single i 1 := fun i => by
    funext j; simp [index_map_apply, Pi.single_apply]
  have e2 : ∀ (i i' : Fin r) (h : i < i'), (-(4 * l)) • up (g := g) (index_map_apply (some ⟨(i, i'), h.le⟩)) =
      (-(4 * l)) • up (Pi.single i 1) + (-(4 * l)) • up (Pi.single i' 1) := fun i i' h => by
    rw [← smul_add]; congr 1
    refine funext_sum_elim (by simp [up]) (by simp [up]) (by simp [up]) fun j => ?_
    by_cases a1 : j = i
    · simp [up, index_map_apply, a1, h.ne]
    · simp [up, index_map_apply, a1, Pi.single_apply]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 * (M * L) := ⟨_, rfl⟩
  have hN' : (N : ℤ) = 4 * l := by rw [hN, hl]; push_cast; rfl
  obtain ⟨s1, s2⟩ := opaque_implication_3 r (fun i => (-(4 * l)) • up (Pi.single i 1)) (B * (K * B) ^ e)
    (fun j => -a (.inr (Fin.natAdd g j))) (N * n) (one_le_mul hB (one_le_pow₀ integer_matrix_one)) (fun i => e1 i ▸ graph_subalgebra _)
    (fun i i' ne => by
      rcases lt_or_gt_of_ne ne with h | h
      · exact e2 i i' h ▸ graph_subalgebra _
      · rw [add_comm]; exact e2 i' i h ▸ graph_subalgebra _) (by simpa [hN'] using hn)
  have eisenstein_e2 : ∑ j, -a (.inr (Fin.natAdd g j)) • (-(4 * l)) • up (g := g) (Pi.single j 1) =
      (4 * l) • up fun j => a (.inr (Fin.natAdd g j)) := by
    rw [up_single_basis fun j => a _, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by module
  rw [eisenstein_e2] at s1 s2
  have sh : ∀ m : lie_algebra_basis_structure g, φ (N • a + l • p_is_unit m) = φ (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • p_is_unit m) := fun m => by
    obtain ⟨k, hk⟩ := low_sum_eq S (4 * l) (fun j => a (.inl (Fin.natAdd g j)))
      (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • p_is_unit m + (2 * (2 * l)) • p_is_unit (probability_x a))
    refine Eq.trans (congrArg φ ?_) ((matrix_int_cast hk).trans (matrix_int_cast (S.affine_transform _ _)))
    conv_lhs => rw [← natCast_zsmul, hN', kernel_span_decomposition a]
    simp only [mul_smul (4 * l), ← Finset.smul_sum]
    module
  rw [← show ψ (N • a) = _ from le_antisymm ((sh _).trans_le (le _ _)) ((sh _).symm.trans_le (le _ _))] at s1 s2
  obtain ⟨cancellation_mod_three, existence_bound_nat_param⟩ := sum_bounded_by_next_growth a N
  have triangular_action_conditions : N ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have b : (K * B) ^ (e * (N ^ 2 + 1)) * (B * (K * B) ^ e * K * B) ^ (e * ((N * n) ^ 2 + 1)) ≤
      ((B * K) ^ (3 * ((e + 2) * e) * (n ^ 2 + 1))) ^ N ^ 2 := by
    have : B * (K * B) ^ e * K * B ≤ (K * B) ^ (e + 2) := by
      rw [mul_assoc _ K, pow_succ, pow_succ']
      exact mul_le_mul' (mul_le_mul' (le_mul_of_one_le_left' hK) le_rfl) le_rfl
    refine (mul_le_mul' le_rfl (pow_le_pow_left' this _)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_mul, mul_comm B, mul_pow N]
    refine pow_le_pow_right₀ integer_matrix_one ?_
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero triangular_action_conditions
    rw [hx]
    generalize n ^ 2 = y
    have : 3 * ((e + 2) * e) * (y + 1) * (x + 1) = e * (x + 1 + 1) + (e + 2) * (e * ((x + 1) * y + 1)) +
      e * (2 * (e + 2) * (x + 1) * y + (3 * e + 5) * x + 2 * e + 2) := by ring
    exact this ▸ Nat.le_add_right _ _
  refine ⟨(weight_le_of_val_zero_le a).trans (le_of_pow_le_pow_left₀ triangular_action_conditions zero_le' (cancellation_mod_three.trans ((mul_le_mul' le_rfl s1).trans b))),
    fun i => ((cm a i : ℕ) : ℤ), (one_le_pow_iff_of_nonneg zero_le' triangular_action_conditions).1 (s2.trans ((mul_le_mul' le_rfl existence_bound_nat_param).trans ?_))⟩
  rw [mul_pow _ (ν _), ← mul_assoc, mul_comm (_ ^ (e * ((N * n) ^ 2 + 1)))]
  exact mul_le_mul' b le_rfl
theorem valuation_bound_with_correction (witt_trunc_lift : theta_function_existence_statement) : ∃ e : ℕ, e = 144 ∧ ∀ g r M (c₀ : separating_model_data g M), 4 ∣ M → 0 < M → ∀ T ∈ extended_siegel_domain g r,
    theta_series_lie_algebra.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (O : ValuationSubring ℂ) (B : O.ValueGroup), 1 ≤ B →
    (∀ c, O.valuation (F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T c) ≤ B) →
    (∃ U, is_valid_cover U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T c)) → ∀ (a : lie_algebra_basis_structure (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n →
      O.valuation (units_map_matrix (M * L) c₀ T a) ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) ∧ ∃ m : lie_algebra_basis_structure g,
      1 ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) * O.valuation (units_map_matrix (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • p_is_unit m)) := by
  obtain ⟨e, h_growth_bound_4, h⟩ := valuation_bound_with_exponent_144 witt_trunc_lift
  refine ⟨e, h_growth_bound_4, fun g r M c₀ h4 hM T hT n0 L hL O B hB => ?_⟩
  have p_adic_prime_nonzero : 0 < M * L := Nat.mul_pos hM hL
  have v2 : 0 < O.valuation 2 := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 two_ne_zero)
  refine h g r M c₀ h4 hM T hT n0 L hL _ O.valuation ⊤ _ B
    (one_le_pow₀ ((one_le_inv₀ v2).2 ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)))) hB (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * L) ^ 2) (by positivity)).1 (by
      rw [← map_pow, inverse_left_action p_adic_prime_nonzero, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => ?_) fun a => ?_
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (f i)
    refine ⟨i, ?_⟩
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos v2 g), ← map_pow, ← map_mul, e]
    exact O.valuation.map_sum_le fun k _ => hi k
  · obtain ⟨m, hm⟩ := (eval_satisfies_valuation_height_approximation witt_trunc_lift p_adic_prime_nonzero c₀ hT n0).nz a
    exact ⟨(2 : ℤ) • m, O.valuation.ne_zero_iff.2 (by rwa [inclusion_smul, ← mul_smul, mul_comm _ (2 : ℤ)])⟩
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
end
section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans reindexed_product_function unit_factor_of_two complex_exponential_at_rational covering_set_property)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting lattice_reindexing_linear_maps integer_matrix_properties shift_le_out rho_structure one_le_two_pow_nat)
open MvPolynomial (aeval)
variable {g r M m : ℕ}
theorem auxiliary_transcendence_measure_bound (witt_trunc_lift : theta_function_existence_statement) (r : ℕ) : ∃ E : ℕ, E = 288 * (r ^ 2 + 1) ∧ ∀ g M m (c₀ : separating_model_data g M), 4 ∣ M → 0 < M → ∀ T₁ ∈ extended_siegel_domain g r,
    theta_series_lie_algebra.co M T₁ (none, c₀) ≠ 0 → ∀ (σ 𝕃 : Type) [Field 𝕃] [CharZero 𝕃] (T : σ → 𝕃) (ξ : Fin m → 𝕃) (j : 𝕃 →+* ℂ)
    (x : coefficient_sum_type g r M → Fin m) (w : 𝕃) (N X D Y : ℕ), (∀ c, j (ξ (x c)) = F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T₁ c) → 0 < N →
    N ≤ 2 ^ X → (∀ i, lattice_reindexing_linear_maps T (N * ξ i) X (2 ^ X)) → w ≠ 0 → lattice_reindexing_linear_maps T w 1 1 → 0 < D →
    (∃ U, is_valid_cover U ∧ ∀ c ∈ U, ∃ f, integer_matrix_properties f D (2 ^ D) ∧ ξ (x c) * aeval ξ f = w ^ X) → (D + g + X) * E ≤ Y →
    ∀ (L : ℕ) (a : lie_algebra_basis_structure (g + r)) (y : 𝕃), 0 < L → ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r → j y = units_map_matrix L c₀ T₁ a →
    (2 * N) ^ Y * w ^ Y * y ∈ over_element_in_subring T ∧ lattice_reindexing_linear_maps T (w * ((2 * N) ^ Y * w ^ Y * y)) (Y + 1 + X * Y) (2 ^ ((2 * X + 3) * Y)) := by
  obtain ⟨e, h_growth_bound_4, e2_product_positive⟩ := valuation_bound_with_correction witt_trunc_lift
  obtain ⟨e', h_exponent_bound_2, gb⟩ := valuation_bound_with_exponent_144 witt_trunc_lift
  refine ⟨(e + e') * (r ^ 2 + 1), by rw [h_growth_bound_4, h_exponent_bound_2], ?_⟩
  clear h_growth_bound_4 h_exponent_bound_2
  rintro g M m c₀ h4 hM T₁ hT n0 σ 𝕃 _ _ T ξ j x w N X D Y hx triangular_action_conditions h_bracket_n_x hξ w_is_grade_zero hw zero_pos_def ⟨U, hU, inv⟩ hY L a y hL ha hy
  have option_eval_selector : j w ≠ 0 := (map_ne_zero j).2 w_is_grade_zero
  have ja : ∀ f : MvPolynomial (Fin m) ℤ, j (aeval ξ f) = eval_ring_hom_transcendence_valuation_bounds_3 (fun i => j (ξ i)) f := fun f =>
    MvPolynomial.comp_aeval_apply ξ j.toIntAlgHom f
  have pos : ∀ (O : ValuationSubring ℂ) {z : ℂ}, z ≠ 0 → 0 < O.valuation z := fun O z h =>
    zero_lt_iff.2 (O.valuation.ne_zero_iff.2 h)
  have height_bound_implications : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 triangular_action_conditions.ne'
  have vb := fun (O : ValuationSubring ℂ) (h1 : ∀ i, j (N * ξ i) ∈ O) (h2 : j w ∈ O) => by
    have bound_iterated : 1 ≤ (O.valuation N)⁻¹ := (one_le_inv₀ (pos O height_bound_implications)).2 (linear_recurrence_and_polynomial_bounds.valuation_nat_le_one_transcendence_valuation_bounds _ N)
    have k_leq_R_bound : 1 ≤ (O.valuation (j w))⁻¹ ^ X :=
      one_le_pow₀ ((one_le_inv₀ (pos O option_eval_selector)).2 ((O.valuation_le_one_iff _).2 h2))
    have card_le_two_pow_T : ∀ i, O.valuation (j (ξ i)) ≤ (O.valuation N)⁻¹ := fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ (pos O height_bound_implications), ← map_mul, ← map_natCast j, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (h1 i)
    exact e2_product_positive g r M c₀ h4 hM T₁ hT n0 L hL O ((O.valuation N)⁻¹ ^ D * (O.valuation (j w))⁻¹ ^ X)
      (one_le_mul (one_le_pow₀ bound_iterated) k_leq_R_bound) (fun c => hx c ▸ (card_le_two_pow_T _).trans
        ((le_self_pow₀ bound_iterated zero_pos_def.ne').trans (le_mul_of_one_le_right' k_leq_R_bound))) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, eval_shifted⟩ := inv c hc
      rw [mul_comm (_ ^ D), mul_assoc, inv_pow _ X, le_inv_mul_iff₀ (pow_pos (pos O option_eval_selector) X), mul_one, ← map_pow,
        ← map_pow j, ← eval_shifted, map_mul j, map_mul, hx, mul_comm, ja]
      exact mul_le_mul' (linear_recurrence_and_polynomial_bounds.multivar_poly_valuation_bound bound_iterated card_le_two_pow_T (linear_recurrence_and_polynomial_bounds.form_preservation_diophantine.poly_q_is _ _ _ _ sf).1) le_rfl⟩
  rw [add_mul e, mul_add, add_mul, add_mul, add_mul, add_mul] at hY
  generalize hE : e * (r ^ 2 + 1) = E at hY
  generalize h_k_exists_3 : e' * (r ^ 2 + 1) = E' at hY
  have x_right_var : (2 * N) ^ Y * w ^ Y * y ∈ over_element_in_subring T := linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_2.2 fun O hO => by
    obtain ⟨O, rfl⟩ := valuation_gauss_sum_transcendence.valuation_subring_comap_exists_valuation_gauss_sum_transcendence j O
    have h2 : j w ∈ O := linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 hw.1 _ hO
    have := (vb O (fun i => linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 (hξ i).1 _ hO) h2 _ r (scalar_mul_preserves_l1_bound M ha)).1
    rw [eval_scale_invariant hM, hE, ← hy] at this
    rw [ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
    simp only [map_mul, map_pow, mul_pow, map_natCast, map_ofNat j, ← pow_mul] at this ⊢
    refine (mul_le_mul' le_rfl this).trans (le_of_eq_of_le (by ac_rfl) (mul_le_one' (mul_le_one'
      (eq_of_forall_mul_equiv (pos O two_ne_zero) ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) (show g * E ≤ Y by omega))
      (eq_of_forall_mul_equiv (pos O height_bound_implications) (linear_recurrence_and_polynomial_bounds.valuation_nat_le_one_transcendence_valuation_bounds _ N) (show D * E ≤ Y by omega)))
      (eq_of_forall_mul_equiv (pos O option_eval_selector) ((O.valuation_le_one_iff _).2 h2) (show X * E ≤ Y by omega))))
  refine ⟨x_right_var, mul_mem hw.1 x_right_var, fun φ ρ r1 r2 => ?_⟩
  by_cases f_i_nonzero : val φ w = 0
  · rw [linear_recurrence_and_polynomial_bounds.val_map_mul φ hw.val_in_ring_of_int (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds x_right_var), f_i_nonzero, zero_mul, norm_zero]; positivity
  obtain ⟨A, ψ, mem, hψ⟩ := valuation_subring_extension_valuation_height_approximation (j.comp (integral_closure_with_rationals T).subtype) φ (j.injective.comp Subtype.val_injective) ⟨w, hw.val_in_ring_of_int⟩ option_eval_selector
    (by rwa [← linear_recurrence_and_polynomial_bounds.for_all_F_S])
  replace hψ : ∀ b ∈ integral_closure_with_rationals T, j b ∈ A ∧ val ψ (j b) = val φ b := fun b hb =>
    ⟨mem _ fun O h _ => h ⟨b, hb⟩, (hψ ⟨b, hb⟩).trans (linear_recurrence_and_polynomial_bounds.for_all_F_S φ hb).symm⟩
  have p_adic_prime_nonzero : 0 < M * L := Nat.mul_pos hM hL
  have one : ∀ (O : ValuationSubring ℂ), (∀ b : integral_closure_with_rationals T, j b ∈ O) → (j w)⁻¹ ∈ O → ∀ a : lie_algebra_basis_structure (g + r), units_map_matrix (M * L) c₀ T₁ a ∈ O ∧
      ∃ m : lie_algebra_basis_structure g, 1 ≤ O.valuation (units_map_matrix (M * L) c₀ T₁ (a + ((M * L : ℕ) : ℤ) • p_is_unit m)) := fun O h1 h2 a => by
    have u : ∀ n : ℕ, n ≠ 0 → O.valuation n = 1 := fun n hn => linear_recurrence_and_polynomial_bounds.unit_valuation_is_one_transcendence_valuation_bounds (Nat.cast_ne_zero.2 hn) (natCast_mem O n)
      (by simpa using h1 ⟨_, linear_recurrence_and_polynomial_bounds.mem_adjoin_of_ratCast T (n : ℚ)⁻¹⟩)
    have := vb O (fun i => h1 ⟨_, (hξ i).val_in_ring_of_int⟩) (h1 ⟨w, hw.val_in_ring_of_int⟩) a (∑ j, |a (.inr (Fin.natAdd g j))|).toNat
      ((Int.self_le_toNat _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ 4 * (M * L)))))
    simp only [u N triangular_action_conditions.ne', show O.valuation 2 = 1 by exact_mod_cast u 2 two_ne_zero,
      linear_recurrence_and_polynomial_bounds.unit_valuation_is_one_transcendence_valuation_bounds option_eval_selector (h1 ⟨w, hw.val_in_ring_of_int⟩) h2, inv_one, one_pow, one_mul] at this
    exact ⟨(O.valuation_le_one_iff _).1 this.1, this.2⟩
  have pi_pow_mem_A : ∀ a, units_map_matrix (M * L) c₀ T₁ a ∈ A := fun a => mem _ fun O h1 h2 => (one O h1 h2 a).1
  have xi_in_closure : ∀ i, ξ i ∈ integral_closure_with_rationals T := fun i => linear_recurrence_and_polynomial_bounds.mem_of_nat_mul triangular_action_conditions (hξ i).val_in_ring_of_int
  have t0 : 0 < ‖val φ w‖ := norm_pos_iff.2 f_i_nonzero
  have t1 : ‖val φ w‖ ≤ ρ := by simpa using hw.2 φ ρ r1 r2
  have h_beta_le_iterate : 1 ≤ 2 ^ X * ρ ^ X := one_le_mul_of_one_le_of_one_le (one_le_two_pow_nat X) (one_le_pow₀ r1)
  have beta_plus_one_le_iter : ∀ i, ‖val φ (ξ i)‖ ≤ 2 ^ X * ρ ^ X := fun i => (linear_recurrence_and_polynomial_bounds.valuation_norm_le_scaled φ triangular_action_conditions (xi_in_closure i)).trans ((hξ i).2 φ ρ r1 r2)
  obtain ⟨ω, omega_embed_inl_zero, hω⟩ : ∃ ω, 1 ≤ ω ∧ ω * ‖val φ w‖ = ρ := ⟨_, (one_le_div t0).2 t1, div_mul_cancel₀ _ t0.ne'⟩
  obtain ⟨B, hB⟩ : ∃ B : NNReal, (B : ℝ) = 2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X := ⟨⟨_, by positivity⟩, rfl⟩
  have eval_rename_sum_exists : 2 ^ X * ρ ^ X ≤ B := hB ▸ ((le_self_pow₀ h_beta_le_iterate zero_pos_def.ne').trans (le_mul_of_one_le_left (by positivity) (one_le_two_pow_nat D))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ omega_embed_inl_zero))
  have := (gb g r M c₀ h4 hM T₁ hT n0 L hL NNReal (fun z => ‖val ψ z‖₊) A (2 ^ g) B (one_le_pow₀ one_le_two)
    (NNReal.coe_le_coe.1 (h_beta_le_iterate.trans eval_rename_sum_exists)) pi_pow_mem_A (fun k => by
      have one_point_measure_def := mem _ fun O _ _ => even_power_in_valuation_subring p_adic_prime_nonzero k O
      exact ⟨one_point_measure_def, NNReal.eq (norm_eq_one_of_pow_eq_one (n := 32 * (M * L) ^ 2)
        (by rw [← linear_recurrence_and_polynomial_bounds.val_map_pow ψ one_point_measure_def, inverse_left_action p_adic_prime_nonzero, linear_recurrence_and_polynomial_bounds.val_phi_one]) (by positivity))⟩)
    (fun p hp q hq => by simp only [linear_recurrence_and_polynomial_bounds.val_map_mul ψ hp hq, nnnorm_mul]) (fun p hp f hf e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖val ψ (f i)‖₊
      have := congrArg (fun z => ‖val ψ z‖₊) e
      simp only [show (2 : ℂ) ^ g = (2 ^ g : ℕ) by push_cast; rfl, linear_recurrence_and_polynomial_bounds.val_map_mul ψ (natCast_mem A _) hp, linear_recurrence_and_polynomial_bounds.val_phi_nat_cast,
        linear_recurrence_and_polynomial_bounds.val_phi_finset_sum ψ _ fun i _ => hf i, nnnorm_mul, Complex.nnnorm_natCast] at this
      refine ⟨i, le_of_mul_le_mul_left (this.trans_le ((nnnorm_sum_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun k _ => hi k).trans_eq ?_))) (by positivity)⟩
      simp [pow_add, mul_assoc]) (fun a => by
      obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker ψ) (RingHom.ker_ne_top ψ)
      obtain ⟨m, hm⟩ := (one O (fun b => h1 (hψ b b.2).1) (h1 (mem _ fun _ _ h => h)) a).2
      exact ⟨m, fun h => absurd (O.mem_nonunits_iff.1 (h2 ⟨⟨_, pi_pow_mem_A _⟩,
        (linear_recurrence_and_polynomial_bounds.for_all_F_S ψ (pi_pow_mem_A _)).symm.trans (nnnorm_eq_zero.1 h), rfl⟩)) (not_lt.2 hm)⟩)
    (fun c => NNReal.coe_le_coe.1 (by rw [← hx, (hψ _ (xi_in_closure _)).2]; exact (beta_plus_one_le_iter _).trans eval_rename_sum_exists)) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, eval_shifted⟩ := inv c hc
      have := congrArg (fun z => ‖val φ z‖) eval_shifted
      simp only [linear_recurrence_and_polynomial_bounds.val_map_mul φ (xi_in_closure _) (linear_recurrence_and_polynomial_bounds.aeval_in_subfield _ xi_in_closure f), linear_recurrence_and_polynomial_bounds.val_phi_aeval φ xi_in_closure, linear_recurrence_and_polynomial_bounds.val_map_pow φ hw.val_in_ring_of_int, norm_mul,
        norm_pow] at this
      rw [← NNReal.coe_le_coe, ← hx, (hψ _ (xi_in_closure _)).2, NNReal.coe_mul, hB, coe_nnnorm, NNReal.coe_one]
      refine (one_le_pow₀ r1 (n := X)).trans ?_
      conv_lhs => rw [← hω, mul_pow, ← this, ← mul_assoc, mul_comm, ← mul_assoc]
      gcongr
      exact sf _ _ h_beta_le_iterate beta_plus_one_le_iter⟩ _ r (scalar_mul_preserves_l1_bound M ha)).1
  have y_coord := pi_pow_mem_A ((M : ℤ) • a)
  rw [eval_scale_invariant hM, ← hy] at this y_coord
  rw [h_k_exists_3, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow, NNReal.coe_mul, hB, NNReal.coe_pow, NNReal.coe_two] at this
  have combined_param : w * (((2 * N) ^ Y : ℕ) * w ^ Y) ∈ integral_closure_with_rationals T := mul_mem hw.val_in_ring_of_int (mul_mem (natCast_mem _ _) (pow_mem hw.val_in_ring_of_int Y))
  rw [← (hψ _ (mul_mem hw.val_in_ring_of_int (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds x_right_var))).2, show w * ((2 * N) ^ Y * w ^ Y * y) = w * (((2 * N) ^ Y : ℕ) * w ^ Y) * y
    by push_cast; ring, map_mul, linear_recurrence_and_polynomial_bounds.val_map_mul ψ (hψ _ combined_param).1 y_coord, (hψ _ combined_param).2, linear_recurrence_and_polynomial_bounds.val_map_mul φ hw.val_in_ring_of_int (mul_mem (natCast_mem _ _)
    (pow_mem hw.val_in_ring_of_int Y)), linear_recurrence_and_polynomial_bounds.val_map_mul φ (natCast_mem _ _) (pow_mem hw.val_in_ring_of_int Y), linear_recurrence_and_polynomial_bounds.val_map_pow φ hw.val_in_ring_of_int, linear_recurrence_and_polynomial_bounds.val_phi_nat_cast, norm_mul,
    norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have a1 : (((2 * N) ^ Y : ℕ) : ℝ) ≤ (2 * 2 ^ X) ^ Y := by exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h_bracket_n_x) Y
  have a2 : (2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X * 2 ^ g) ^ E' ≤ 2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y := by
    generalize 2 ^ X * ρ ^ X = β at h_beta_le_iterate
    simp only [mul_pow, ← pow_mul]
    gcongr <;> first | exact one_le_two | omega
  calc _ ≤ ‖val φ w‖ * ((2 * 2 ^ X) ^ Y * ‖val φ w‖ ^ Y) * (2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y) :=
        mul_le_mul (by gcongr) (this.trans a2) (norm_nonneg _) (by positivity)
    _ = 2 ^ ((2 * X + 3) * Y) * ((ω * ‖val φ w‖) ^ (Y + 1) * ρ ^ (X * Y)) := by ring
    _ = _ := by rw [hω, ← pow_add]
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
end
section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans reindexed_product_function unit_factor_of_two complex_exponential_at_rational covering_set_property)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting lattice_reindexing_linear_maps integer_matrix_properties shift_le_out rho_structure one_le_two_pow_nat)
open matrix_quadratic_form_bounds.number_theoretic_transfer.I (product_card_bound_analytic_combinatorics)
open MvPolynomial (aeval)
variable {g r M m : ℕ}
theorem main_conclusion_valuation_height_approximation (witt_trunc_lift : theta_function_existence_statement) (field_automorphism_transfer_instance : galois_equivariance_statement_height_bounds_and_theta_series_approximation) (aut : F.structural_axioms) : algebraic_field_extension_bound := by
  intro g r M m n lv R₀ hB₀ hg₀ hr₀ h_continuous_bound hm₀ _
  classical
  have M0 := lw_implies_positive_valuation_height_approximation lv
  obtain ⟨E, h_growth_bound_4, hE⟩ := auxiliary_transcendence_measure_bound witt_trunc_lift r
  let threshold_bound_height_bound_thue_siegel : ℕ → ℕ := fun X => (2 * (X * X) + 2 * X + 1 + Fintype.card (coefficient_sum_type g r M) + g + X) * E
  let q := Fintype.card (fin_g_coproduct (g + r) × fin_g_coproduct (g + r))
  have right_gap_positive_part_langlands_T_sequence_bounds : approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds _ threshold_bound_height_bound_thue_siegel := ((((((((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 2).mul (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.mul approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth)).add ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 2).mul approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth)).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 1)).add
    (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const _)).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const g)).add approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth).mul (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const E))
  have bound_iterated := (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 32).mul (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.pow 2)
  have k_leq_R_bound := (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const (8 * M ^ 2)).mul (bound_iterated.pow q)
  obtain ⟨c, c_exists, hc⟩ := approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.ex <| (((((right_gap_positive_part_langlands_T_sequence_bounds.add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 1)).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.mul right_gap_positive_part_langlands_T_sequence_bounds)).add ((((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 2).mul approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 3)).mul
    right_gap_positive_part_langlands_T_sequence_bounds)).add approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.mul (bound_iterated.mul (k_leq_R_bound.mul k_leq_R_bound)))).add ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const (m + 1)).add ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 2).mul
      ((((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 4).mul approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth).pow (g + g)).mul ((((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 8).mul approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 1)).pow r))))
  have h_card_triple_bounded := good_triples_height.R.card_triple_param_bounded_by_E hB₀ hg₀ hr₀ h_continuous_bound
  have q_le_approx_bound : q ≤ approximation_growth_bounds.E 2 R₀ := good_triples_height.R.card_product_bounded_by_E (hB₀.E 1) (good_triples_height.R.sum_k_n_le_F_R hB₀ hg₀ hr₀)
  refine ⟨c, (by refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 2) hB₀ ?_) (by norm_num); rw [c_exists, h_growth_bound_4]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide)), ?_⟩
  clear c_exists h_growth_bound_4 h_card_triple_bounded q_le_approx_bound
  rintro L _ _ _ I c₀ C t S X Z T ξ ev N G l ⟨span_of_pair, monomial_to_poly, ⟨Q, sQ, modular_e4⟩, ty, -⟩ odd ⟨⟨s1, s2, n1, shift_two, int_weight_to_lie, exists_derivative_operator⟩, ok⟩
  have c1 := hc X span_of_pair
  have c2 := hc (X + l) (by omega)
  beta_reduce at c1 c2
  have p_adic_prime_nonzero := odd.pos
  obtain ⟨scaling_factor_existence, sU⟩ := ok l odd
  let w : L := cond t.isLeft 1 (T 0)
  have w_is_grade_zero : w ≠ 0 ∧ lattice_reindexing_linear_maps T w 1 1 := by
    simp only [w]; cases t.isLeft
    exacts [⟨monomial_to_poly.basis.1.ne_zero 0, lattice_reindexing_linear_maps.projection_2 0⟩, ⟨one_ne_zero, lattice_reindexing_linear_maps.one_2.mono zero_le_one le_rfl⟩]
  let U : Bool → lie_algebra_basis_structure (g + r) → L := fun b => cond b (G.U' l) (G.U l)
  have block_extract_lower_right : ∀ b, cond b G.T' G.T ∈ extended_siegel_domain g r ∧ theta_series_lie_algebra.co M (cond b G.T' G.T) (none, c₀) ≠ 0 ∧
      (∀ c, G.j (ξ (cond b I.u' I.u c)) = F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) (cond b G.T' G.T) c) ∧
      ∀ a, G.j (U b a) = units_map_matrix l c₀ (cond b G.T' G.T) a := fun b => by
    cases b
    exacts [⟨s1, n1, fun c => (exists_derivative_operator c).1, fun a => (sU a).1⟩, ⟨s2, shift_two, fun c => (exists_derivative_operator c).2, fun a => (sU a).2⟩]
  have hU := fun b a (ha : bounded_strip_region l a) => hE g M m c₀ (Dvd.dvd.trans ⟨16, rfl⟩ lv.1) M0 _ (block_extract_lower_right b).1 (block_extract_lower_right b).2.1 _ L T ξ G.j
    _ w N X _ (threshold_bound_height_bound_thue_siegel X) (block_extract_lower_right b).2.2.1 monomial_to_poly.pos monomial_to_poly.le monomial_to_poly.hs w_is_grade_zero.1 w_is_grade_zero.2 (by omega)
    (by simpa only [← modular_e4] using polynomial_evaluation_bound_valuation_height_approximation ty sQ le_rfl b) le_rfl l a _ p_adic_prime_nonzero (sum_of_right_block_entries_bounded ha) ((block_extract_lower_right b).2.2.2 a)
  generalize threshold_bound_height_bound_thue_siegel X = Y at hU c1
  have x_param_var : ∀ k, G.ζ l k ∈ over_element_in_subring T := fun k => linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_2.2 fun O _ => by
    obtain ⟨O, rfl⟩ := valuation_gauss_sum_transcendence.valuation_subring_comap_exists_valuation_gauss_sum_transcendence G.j O
    exact ValuationSubring.mem_comap.2 (scaling_factor_existence k ▸ even_power_in_valuation_subring p_adic_prime_nonzero k O)
  have int : ∀ b a, bounded_strip_region l a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * U b a ∈ over_element_in_subring T := by
    intro b a ha e he
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show Y ≤ X ^ c by omega)
    obtain ⟨k', hk'⟩ : ∃ k', T 0 ^ e = w ^ Y * T 0 ^ k' := by
      simp only [w]
      cases h : t.isLeft
      · exact ⟨e - Y, by rw [cond_false, ← pow_add]; congr 1; simp [h] at he; omega⟩
      · exact ⟨e, by simp⟩
    have := mul_mem (hU b a ha).1 (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) k) (pow_mem (linear_recurrence_and_polynomial_bounds.T_i_in T 0) k'))
    convert this using 1
    rw [hk, hk']; ring
  have sub := fun l => IntermediateField.subset_adjoin (kernel_sub T)
    (Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | bounded_strip_region l a} ∪ G.U' l '' {a | bounded_strip_region l a})
  have large_bound_formula : ∀ E : IntermediateField (kernel_sub T) L, w * ((2 * N) ^ Y * w ^ Y) ∈ E := fun E => by
    have : w ∈ E := by
      simp only [w]; cases t.isLeft
      exacts [E.algebraMap_mem ⟨_, linear_recurrence_and_polynomial_bounds.mem_adjoin_range_T T 0⟩, one_mem E]
    exact mul_mem this (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) Y) (pow_mem this Y))
  have triangular_action_conditions : (N : L) ≠ 0 := Nat.cast_ne_zero.2 monomial_to_poly.pos.ne'
  let x : (Fin m ⊕ Unit) ⊕ Bool × integral_inverse_pair g r l → L := Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ l 1) fun p =>
    if bounded_strip_region l (coefficient_zero_on_inr p.2) then w * ((2 * N) ^ Y * w ^ Y * U p.1 (coefficient_zero_on_inr p.2)) else 0
  have eK : G.K l T ξ = IntermediateField.adjoin (kernel_sub T) (Set.range x) := by
    refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.2 ?_)
    · have hx : ∀ i, x i ∈ IntermediateField.adjoin (kernel_sub T) (Set.range x) := fun i =>
        IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
      generalize IntermediateField.adjoin (kernel_sub T) (Set.range x) = E at hx ⊢
      have d : ∀ k a : L, k ≠ 0 → k ∈ E → k * a ∈ E → a ∈ E := fun k a h0 hk h => by
        have := mul_mem (inv_mem hk) h
        rwa [inv_mul_cancel_left₀ h0] at this
      have a1 : ∀ k, G.ζ l k ∈ E := fun k => by
        rw [show G.ζ l k = G.ζ l 1 ^ k from G.j.injective (by rw [map_zpow₀, scaling_factor_existence, scaling_factor_existence, symplectic_congruence_valuation.exponential_identity_even, symplectic_congruence_valuation.exponential_identity_even, zpow_one])]
        exact zpow_mem (hx (.inl (.inr ()))) k
      have a2 : ∀ b a, bounded_strip_region l a → U b a ∈ E := fun b a ha => by
        obtain ⟨p, k, h1, h2⟩ := decomposition_existence_valuation_height_approximation p_adic_prime_nonzero (eval_satisfies_valuation_height_approximation witt_trunc_lift p_adic_prime_nonzero c₀ (block_extract_lower_right b).1 (block_extract_lower_right b).2.1) ha
        rw [← scaling_factor_existence, ← (block_extract_lower_right b).2.2.2, ← (block_extract_lower_right b).2.2.2, ← map_mul] at h2
        have := hx (.inr (b, p))
        simp only [x, Sum.elim_inr, if_pos h1, ← mul_assoc w] at this
        rw [G.j.injective h2]
        exact mul_mem (a1 k) (d _ _ (mul_ne_zero (mul_ne_zero w_is_grade_zero.1 (pow_ne_zero _ (mul_ne_zero two_ne_zero triangular_action_conditions)))
          (pow_ne_zero _ w_is_grade_zero.1)) (mul_assoc w _ _ ▸ large_bound_formula E) this)
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
      exacts [d N _ triangular_action_conditions (natCast_mem E N) (hx (.inl (.inl i))), a1 k, a2 false a ha, a2 true a ha]
    · rintro _ ⟨(i | i) | ⟨b, p⟩, rfl⟩
      · exact mul_mem (natCast_mem (G.K l T ξ) N) (sub l (.inl (.inl (.inl ⟨i, rfl⟩))))
      · exact sub l (.inl (.inl (.inr ⟨1, rfl⟩)))
      · simp only [x, Sum.elim_inr]
        split_ifs with h
        · rw [← mul_assoc]
          refine mul_mem (large_bound_formula (G.K l T ξ)) ?_
          cases b
          exacts [sub l (.inl (.inr ⟨_, h, rfl⟩)), sub l (.inr ⟨_, h, rfl⟩)]
        · exact zero_mem (G.K l T ξ)
  have al : Algebra.IsAlgebraic (kernel_sub T) L := monomial_to_poly.basis.isAlgebraic_field
  have fd : FiniteDimensional (kernel_sub T) (G.K l T ξ) :=
    eK ▸ IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  refine ⟨x_param_var, fun a ha e he => ⟨int false a ha e he, int true a ha e he⟩, fd, ?_, ?_, _, inferInstance, x, ?_, eK, ?_⟩
  · have graph_subalgebra : 0 < 32 * l ^ 2 := by positivity
    have : NeZero (32 * l ^ 2) := ⟨graph_subalgebra.ne'⟩
    have pr := symplectic_congruence_valuation.primitive_root_exp_one_over_n graph_subalgebra
    have large_bound_formula : Countable (kernel_sub T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
    have supported_by_K_only : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (kernel_sub T) L).trans
      (max_le Cardinal.mk_le_aleph0      le_rfl))
    let E := IntermediateField.adjoin    (kernel_sub T) (Set.range ξ)
    let K := IntermediateField.adjoin    E (Set.range (G.ζ l) ∪ G.U l '' {a | bounded_strip_region l a} ∪ G.U' l '' {a | bounded_strip_region l a})
    have e : G.K l T ξ = K.restrictScalars (kernel_sub T) := by
      rw [IntermediateField.adjoin_adjoin_left, TransferData.K, ← Set.union_assoc, ← Set.union_assoc]
    rw [e] at fd ⊢
    have adjoin_finite_dim : FiniteDimensional (kernel_sub T) K := fd
    have iterated_shift_composition : FiniteDimensional E K := Module.Finite.right (kernel_sub T) E K
    have rk := symplectic_congruence_valuation.unit_submodule_dim_le (D := Fin (32 * l ^ 2) × cyclic_vector_property_cartan_subalgebra_spectral g r M l × cyclic_vector_property_cartan_subalgebra_spectral g r M l) K (fun ι d =>
        (∀ k h, G.j (ι ⟨G.ζ l k, h⟩)     = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
        (∀ a h, G.j (ι ⟨G.U l a, h⟩)     = iterated_power_tower_bounded_height_finiteness c₀ G.T d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' l a, h⟩) = iterated_power_tower_bounded_height_finiteness c₀ G.T' d.2.2 a)
      (fun ι => by
        obtain ⟨s, hs⟩ := symplectic_congruence_valuation.automorphism_conjugacy aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
        replace hs : ∀ x h, G.j (ι ⟨x,   h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
        have fx : ∀ i, s (G.j (ξ i))     = G.j (ξ i) := fun i => by
          have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
          exact (hs _ (K.algebraMap_mem  ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
        obtain ⟨d, hd⟩ := galois_descent_realization field_automorphism_transfer_instance witt_trunc_lift lv p_adic_prime_nonzero s1 n1 (σ := s) (int_weight_to_lie ▸ fx _) fun c => (exists_derivative_operator c).1 ▸ fx _
        obtain ⟨d', hd'⟩ := galois_descent_realization      field_automorphism_transfer_instance witt_trunc_lift lv p_adic_prime_nonzero s2 shift_two (σ := s) (int_weight_to_lie ▸ fx _) fun c => (exists_derivative_operator c).2 ▸ fx _
        obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
          rw [← map_pow, pr.pow_eq_one,  map_one])
        exact ⟨(⟨i, hi⟩, d, d'), fun     k h => by rw [hs, scaling_factor_existence, symplectic_congruence_valuation.exponential_identity_even, map_zpow₀, e],
          fun a h => by rw [hs, (sU      a).1, hd], fun a h => by rw [hs, (sU a).2, hd']⟩)
      fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
        rintro _ ((⟨k, rfl⟩ | ⟨a, _,     rfl⟩) | ⟨a, _, rfl⟩)
        exacts [G.j.injective ((h.1      _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
          G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
    refine (Module.finrank_mul_finrank   (kernel_sub T) E K).ge.trans (le_trans ?_ (((Nat.le_add_left _ _).trans
      (Nat.le_add_right _ _)).trans      c2))
    have bound_iterated : 32 * l ^ 2 ≤ 32 * (X + l) ^ 2 := by gcongr; omega
    have k_leq_R_bound : Fintype.card (cyclic_vector_property_cartan_subalgebra_spectral g r M l) ≤ 8 * M ^ 2 * (32 * (X + l) ^ 2) ^ q := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound_iterated _)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
    exact Nat.mul_le_mul (monomial_to_poly.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul bound_iterated (Nat.mul_le_mul k_leq_R_bound k_leq_R_bound)))
  · intro l' hl'
    obtain ⟨norm_of_matrix_mul_vec, h_norm_matrix_mul⟩ := ok l' (odd.of_dvd_nat hl')
    obtain ⟨p, rfl⟩ := exists_eq_mul_left_of_dvd hl'
    have p0 : 0 < p := Nat.pos_of_mul_pos_right p_adic_prime_nonzero
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact sub _ (.inl (.inl (.inl ⟨i, rfl⟩)))
    · refine sub _ (.inl (.inl (.inr ⟨p ^ 2 * k, G.j.injective ?_⟩)))
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p0.ne'
      rw [scaling_factor_existence, norm_of_matrix_mul_vec, complex_exponential_at_rational, complex_exponential_at_rational]; congr 1; push_cast; field_simp
    · exact sub _ (.inl (.inr ⟨_, boundedness_scaling ha p, G.j.injective (by rw [(sU _).1, (h_norm_matrix_mul _).1, eval_scale_invariant p0])⟩))
    · exact sub _ (.inr ⟨_, boundedness_scaling ha p, G.j.injective (by rw [(sU _).2, (h_norm_matrix_mul _).2, eval_scale_invariant p0])⟩)
  · refine le_trans ?_ ((Nat.le_add_left _ _).trans c2)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    gcongr <;> omega
  · rintro ((i | i) | ⟨b, p⟩)
    · exact (monomial_to_poly.hs i).mono (by omega) ((shift_le_out.top_level_sigma_equals_base X).le (by omega))
    · refine lattice_reindexing_linear_maps.mono (D := 0) (B := 1) ⟨x_param_var 1, fun φ ρ _ _ => ?_⟩ (Nat.zero_le _) (one_le_two_pow_nat _)
      rw [pow_zero, mul_one]
      refine (norm_eq_one_of_pow_eq_one (n := 32 * l ^ 2) ?_ (by positivity)).le
      change val φ (G.ζ l 1) ^ _ = 1
      rw [← linear_recurrence_and_polynomial_bounds.val_map_pow φ (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds (x_param_var 1)), show G.ζ l 1 ^ (32 * l ^ 2) = 1 from G.j.injective (by
        rw [map_pow, scaling_factor_existence, inverse_left_action p_adic_prime_nonzero, map_one]), linear_recurrence_and_polynomial_bounds.val_phi_one]
    · simp only [x, Sum.elim_inr]
      split_ifs with h
      · exact (hU b _ h).2.mono (by omega) ((shift_le_out.top_level_sigma_equals_base _).le (by omega))
      · exact lattice_reindexing_linear_maps.integrable_zero_2 (by positivity)
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
end
