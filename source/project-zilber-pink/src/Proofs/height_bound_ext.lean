import Proofs.diophantine_approximation_bounds_4
import Proofs.quasi_parallelogram_law
import Proofs.valuation_height_approximation
import Proofs.trace_projector_lemma
import Proofs.field_extension_measure
import Proofs.logheight_subadditivity
set_option autoImplicit false
noncomputable section
section
namespace theta_series_lie_algebra.valuation_gauss_sum_transcendence
theorem height_function_with_bounded_exponent_exists : height_bounds_and_theta_series_approximation.height_function_statement := by
  refine ⟨6, le_rfl, fun 𝔸 Λ Γ _ _ _ j H K lam φ ψ S h0 => ?_⟩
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
theorem bounded_coefficient_growth_under_valuation (witt_trunc_lift : theta_function_existence_statement) (tr : height_function_statement) : ∃ e : ℕ, e ≤ 144 ∧ ∀ g r M (c₀ : separating_model_data g M), 4 ∣ M → 0 < M → ∀ T ∈ extended_siegel_domain g r,
    theta_series_lie_algebra.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, units_map_matrix (M * L) c₀ T a ∈ A) →
    (∀ k, complex_exponential_at_rational (2 * (M * L)) k ∈ A ∧ ν (complex_exponential_at_rational (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (fin_g_coproduct g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : lie_algebra_basis_structure (g + r), ∃ m : lie_algebra_basis_structure g, ν (units_map_matrix (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • p_is_unit m)) ≠ 0) →
    (∀ c, ν (F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T c) ≤ B) →
    (∃ U, is_valid_cover U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T c)) → ∀ (a : lie_algebra_basis_structure (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (units_map_matrix (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : lie_algebra_basis_structure g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (units_map_matrix (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • p_is_unit m)) := by
  obtain ⟨e, nonzero_weight_existence_main_implication_chains_2, tr⟩ := tr
  refine ⟨3 * ((e + 2) * e), by nlinarith, ?_⟩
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
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
end
section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans reindexed_product_function unit_factor_of_two complex_exponential_at_rational covering_set_property)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (smul_linear_map trace_JAJA rule_entry)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (rho_structure)
variable {g r M : ℕ}
theorem ext_implies_maa_point_existence : lie_algebra_height_and_submodule.Ext → derivation_eval_structure.maa_point_existence := by
  rintro ⟨-, -, -, -, -, ⟨-, -, -, -, graded_alg_hom_iterated, gc⟩, -, eta2_over_eta3_cubed, -⟩ g
  rintro M ⟨c, 𝒯, G⟩ r T k σ ⟨hT, _, hz, hk⟩ hσ
  have hM := G.compatible_structure_canonical_family.1
  have B := graded_alg_hom_iterated g r M c 𝒯 G
  obtain ⟨T₁, u, m, -, -, s, s0, hs⟩ := gc g r M hM G.p_adic_main_theorem σ (by
    rw [matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.epsilon_M_exp_identity, map_pow]; exact congrArg (· ^ 4) (hσ _ hz)) T hT
  obtain ⟨c₀, n0⟩ := (B.off T hT).2 none
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, e⟩ := B.sep T₁ m.tgt T hT ⟨_, div_ne_zero n0 (mul_ne_zero s0 n1), funext fun c => by
    have := hσ _ (hk c (none, c₀))
    rw [map_div₀, div_eq_div_iff n1 n0] at this
    rw [hs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : multiplicative_submultiplicative (g + r), fixes_low_vectors ε ∧ approx_mod_integer (2 * M) (submatrix_top_left_sum_type ε.1) 1 ∧ multiplicative_action_instance γ.1 T₁ = multiplicative_action_instance ε.1 T₁ := by
    obtain a | ⟨rfl, a⟩ := (B.gamma_component_divisibility γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, compatible_complex_real_algebra_structure.neg_congruence_flip a, (compatible_complex_real_algebra_structure.action_neg_invariant _ _).symm⟩
  have double_poly_map : compatible_isomorphism_structure σ T (multiplicative_action_instance ε.1 T₁) fun N => ε.1 * u N := ((eta2_over_eta3_cubed g r).1 _ _ _ _ m).2.1 _ _ _
    ((eta2_over_eta3_cubed g r).2 ε e0 (poly_q.rel_dvd_of_dvd (G.compatible_structure_canonical_family.2.1.mul_left 2) e1) T₁ m.tgt)
  exact ⟨_, (e.trans e2).symm ▸ double_poly_map⟩
theorem ext_implies_transcendence_measure_bound : lie_algebra_height_and_submodule.Ext → lie_algebra_height_and_submodule.transcendence_measure_statement := by
  rintro ⟨-, -, -, -, -, ⟨-, bound_iterated, -⟩, -⟩ g R₀ hR hg
  obtain ⟨e, nonzero_weight_existence_main_implication_chains_2, gb⟩ := bounded_coefficient_growth_under_valuation compatible_complex_real_algebra_structure.base_instance valuation_gauss_sum_transcendence.height_function_with_bounded_exponent_exists
  replace nonzero_weight_existence_main_implication_chains_2 : e ≤ R₀ := nonzero_weight_existence_main_implication_chains_2.trans (le_trans (by norm_num) hR)
  refine ⟨(Fintype.card (fin_g_coproduct g → Fin 2) + (g + 1)) * e, (approximation_growth_bounds.approximate_function (k := 0) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card))), fun r M h4 hM T hT c₀ n0 N n x m hN hm Γ _ ν t hp => ?_⟩
  rw [← (((bound_iterated g r).1 T hT).2.2.2 M (none, c₀)).2] at n0 ⊢
  obtain ⟨p, hR⟩ := @Finite.exists_max _ _ _ ⟨(0, (none, c₀), (none, c₀))⟩ _
    fun p : Fin 2 × coefficient_sum_type g r M × coefficient_sum_type g r M => ν (![1, 1 / 2] p.1 * scaling_factor_existence (theta_series_lie_algebra.co M T) p.2)
  obtain ⟨R, modular_e6⟩ : ∃ R, R = ν (![1, 1 / 2] p.1 * scaling_factor_existence (theta_series_lie_algebra.co M T) p.2) := ⟨_, rfl⟩
  rw [← modular_e6] at hR
  have height_zero_real : ∀ a b, ν (theta_series_lie_algebra.co M T a / theta_series_lie_algebra.co M T b) ≤ R := fun a b => (congrArg ν (one_mul _).symm).trans_le (hR (0, a, b))
  have r1 : 1 ≤ R := by have := height_zero_real (none, c₀) (none, c₀); rwa [div_self n0, map_one] at this
  have r2 : ν (1 / 2) ≤ R := (congrArg ν (by simp [scaling_factor_existence, n0])).trans_le (hR (1, (none, c₀), (none, c₀)))
  have p_adic_prime_nonzero : 0 < M * N := Nat.mul_pos hM hN
  have := (gb g r M c₀ h4 hM T hT n0 N hN Γ ν ⊤ (R ^ g * t ^ Fintype.card (fin_g_coproduct g → Fin 2)) R
    (one_le_mul (one_le_pow₀ r1) (one_le_pow₀ hp.1)) r1 (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * N) ^ 2) (by positivity)).1 (by
      rw [← map_pow, inverse_left_action p_adic_prime_nonzero, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ν (f i)
      refine ⟨i, ?_⟩
      rw [show x = (1 / 2) ^ g * ∑ i, f i by rw [← e, ← mul_assoc, ← mul_pow]; simp, map_mul, map_pow, mul_assoc]
      exact mul_le_mul' (pow_le_pow_left' r2 g) (valuation_sum_bound_valuation_height_approximation hp _ hi)) (fun a => by
      obtain ⟨m, hm⟩ := (eval_satisfies_valuation_height_approximation compatible_complex_real_algebra_structure.base_instance p_adic_prime_nonzero c₀ hT n0).nz a
      exact ⟨(2 : ℤ) • m, (map_ne_zero ν).2 (by rwa [inclusion_smul, ← mul_smul, mul_comm _ (2 : ℤ)])⟩) (fun c => height_zero_real _ _)
    ((exists_g_properties h4 hM c₀ hT n0).imp fun U h => ⟨h.1, fun c hc => le_of_eq_of_le (by
      rw [← map_mul, F.proportional_entries_from, div_mul_div_cancel₀ (h.2 c hc), div_self n0, map_one]) (mul_le_mul' (height_zero_real (none, c₀) c) le_rfl)⟩)
    ((M : ℤ) • ((4 : ℕ) : ℤ) • (p_is_unit x + up (-(N : ℤ) • m))) n (scalar_mul_preserves_l1_bound M (by
      simp only [Pi.smul_apply, Pi.add_apply, inclusion_inr_natAdd_zero, up, Sum.elim_inr, Fin.addCases_right, zero_add, smul_eq_mul, abs_mul,
        abs_neg, Nat.abs_cast, ← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)) (by norm_num)))).1
  rw [eval_scale_invariant hM, compatible_complex_real_algebra_structure.eq_normalized_sum_divided_by_co, ← evaluation_scalar_multiple_invariance four_pos, ← evaluation_scaling_identity bound_iterated hT hN, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul,
    ← pow_mul, mul_comm] at this
  refine Finset.sup_le fun i _ => ?_
  rw [Subsingleton.elim i 0, mul_assoc]
  refine this.trans (mul_le_mul' (pow_le_pow_right₀ hp.1 (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    ((pow_le_pow_right₀ r1 (Nat.mul_le_mul_right _ (Nat.le_add_left _ (Fintype.card (fin_g_coproduct g → Fin 2))))).trans ?_))
  rw [modular_e6, ← map_pow]
  exact Finset.le_sup (f := fun p : Fin 2 × coefficient_sum_type g r M × coefficient_sum_type g r M => ν ((![1, 1 / 2] p.1 * scaling_factor_existence (theta_series_lie_algebra.co M T) p.2) ^ _))
    (Finset.mem_univ p)
theorem ext_implies_field_extension_bound : lie_algebra_height_and_submodule.Ext → lie_algebra_height_and_submodule.field_extension_statement := by
  rintro ⟨-, -, -, -, -, ⟨-, bound_iterated, -⟩, -⟩ g r M hM R₀ hR hg hr h_integral
  classical
  obtain ⟨c, nat_matrix_to_real, hc⟩ := (((poly_bound.const 2).mul (poly_bound.identity_is_polynomial_growth.pow 2)).mul (((poly_bound.const 2).mul (((poly_bound.const M).mul poly_bound.identity_is_polynomial_growth).pow 2)).pow
    (Fintype.card (fin_g_coproduct (g + r) × fin_g_coproduct (g + r))))).bound_witness (approximation_growth_bounds.approximate_function (k := 0) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card)))
  refine ⟨c, nat_matrix_to_real, fun T k _ N 𝓜 hN mk => ?_⟩
  have hT := (mk (RingEquiv.refl ℂ) fun _ _ => rfl).choose_spec.src
  have p_adic_prime_nonzero : 0 < M * N := Nat.mul_pos hM hN
  have p2 : 0 < 2 * N ^ 2 := by positivity
  have : NeZero (2 * N ^ 2) := ⟨p2.ne'⟩
  have pr := symplectic_congruence_valuation.primitive_root_exp_one_over_n p2
  let s : lie_algebra_basis_structure (g + r) → ℂ := fun a => filtration_matroid T fun i => (a i : ℚ) / (M * N : ℕ)
  let κ := separating_model_data g M × (fin_g_coproduct g → Fin (2 * N ^ 2)) × 𝓜
  let a₁ : κ → lie_algebra_basis_structure (g + r) := fun p => (M : ℤ) • (p_is_unit (fun i => ((p.2.1 i : ℕ) : ℤ)) + up (-(N : ℤ) • p.2.2.1))
  let a₀ : κ → lie_algebra_basis_structure (g + r) := fun p => (N : ℤ) • compatible_complex_real_algebra_structure.construct_vector_from_key (none, p.1)
  obtain ⟨k', fd, le, rk, mem⟩ := bilinear_form_shift_operator.factorial_le_f bilinear_form_shift_operator.hypothesis_implication_opaque k (Option κ)
    (fun o => o.elim (ex (1 / (2 * N ^ 2 : ℕ))) fun p => s (a₁ p) / s (a₀ p))
    (Finset.univ.image fun (d : Fin (2 * N ^ 2) × (fin_g_coproduct (g + r) × fin_g_coproduct (g + r) → Fin (2 * (M * N) ^ 2))) o =>
      o.elim (ex (1 / (2 * N ^ 2 : ℕ)) ^ d.1.1) fun p => s (trace_sequence d.2 (a₁ p)) / s (trace_sequence d.2 (a₀ p))) fun σ hσ => by
    obtain ⟨u, m⟩ := mk σ hσ
    obtain ⟨z, z0, hz⟩ := m.val
    obtain ⟨d, hd⟩ := matrix_mod_K_approximation (K := 2 * (M * N) ^ 2) (by positivity) (m.row (2 * (M * N) ^ 2))
    have e : ∀ a, σ (s a) = z * s (trace_sequence d a) := fun a =>
      (hz _ _ (by positivity) dvd_rfl a).trans (congrArg _ (compatible_complex_real_algebra_structure.joint_condition_transfer hT.1 p_adic_prime_nonzero (hd a).1 (hd a).2))
    obtain ⟨i, hi, block_index_injection⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (ex (1 / (2 * N ^ 2 : ℕ)))) (by
      rw [← map_pow, pr.pow_eq_one, map_one])
    refine Finset.mem_image.2 ⟨(⟨i, hi⟩, d), Finset.mem_univ _, funext fun o => ?_⟩
    cases o with
    | none => exact block_index_injection
    | some p => simp only [Option.elim_some]; rw [map_div₀, e, e, mul_div_mul_left _ _ z0]
  refine ⟨k', fd, le, rk.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans (le_trans ?_ (hc (N + 2) (by omega))))),
    mem none, fun c₀ x m hm => ?_⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    beta_reduce
    gcongr <;> omega
  · have index_three : ∀ x : ℤ, 0 ≤ x % (2 * N ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
    let x' : fin_g_coproduct g → Fin (2 * N ^ 2) := fun i => ⟨(x i % (2 * N ^ 2 : ℕ)).toNat,
      (Int.toNat_lt (index_three _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
    have d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ x i - (x' i : ℕ) := fun i => by
      rw [Int.toNat_of_nonneg (index_three _)]; exact Int.dvd_self_sub_emod
    clear_value x'
    choose y hy using d
    rw [← (((bound_iterated g r).1 T hT).2.2.2 M (none, c₀)).2, evaluation_scaling_identity bound_iterated hT hN, compatible_complex_real_algebra_structure.co_gaussian_formula hM, evaluation_scalar_multiple_invariance hN M, mul_comm N,
      compatible_complex_real_algebra_structure.joint_condition_transfer hT.1 hN (b := p_is_unit (fun i => ((x' i : ℕ) : ℤ)) + up (-(N : ℤ) • m)) (fun i => ⟨p_is_unit y i, by
        rw [show x = (fun i => ((x' i : ℕ) : ℤ)) + ((2 * N ^ 2 : ℕ) : ℤ) • y from funext fun i => eq_add_of_sub_eq' (hy i),
          inclusion_additive, inclusion_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩) (funext fun j => by simp), evaluation_scalar_multiple_invariance hM N]
    exact mem (some (c₀, x', ⟨m, hm⟩))
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
end
section
namespace theta_series_lie_algebra.valuation_gauss_sum_transcendence
open Matrix matrix_quadratic_form_bounds theta_series_lie_algebra.lie_algebra_height_and_submodule theta_series_lie_algebra.lie_algebra_height_and_submodule.I
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence quotient_ker_one_minus_sigma_mod_range)
open bilinear_form_shift_operator (apply_group_element_at_index evaluate_over_D structure_morphism_data)
variable {g r : ℕ}
theorem minimal_height_on_two_point_set_at_most_one (h0 : quotient_ker_one_minus_sigma_mod_range) (h1 : main_conjugation_result) : minimal_height_height_bounds_and_theta_series_approximation ![(1 : ℂ), 1 / 2] ≤ (1 : ℕ) := by
  have := derivation_eval_structure.product_sum_eval ⊥
  have a := derivation_eval_structure.pow_structure_compatibility_and_submodule_decomposition h0 ⊥ (x := 2) (by simp) (-1)
  have b := derivation_eval_structure.pow_structure_compatibility_and_submodule_decomposition h0 ⊥ (x := 2) (by simp) 0
  have c := ((h1.1 _ _ ![(1 : ℂ), 2] ![(1 : ℂ), 1] 1 fun Γ _ ν t p => by
    have x : (1 : Γ) ≤ trace_JAJA ν ![(1 : ℂ), 1] := le_trans (by simp) (valuation_le_sup_weighted_valuation_and_theta_function ν _ 0)
    have y := p.2 1 1
    rw [one_add_one_eq_two, max_self, map_one, mul_one] at y
    refine le_trans (Finset.sup_le fun i _ => ?_) (le_mul_of_one_le_right' x)
    fin_cases i
    · simpa using p.1
    · simpa using y).2 ((h0.1 _ _).2.1.2 ⟨Function.ne_iff.2 ⟨0, by simp⟩, fun i j => by
      fin_cases i <;> fin_cases j <;> simpa using isAlgebraic_one⟩) (Function.ne_iff.2 ⟨0, by simp⟩)).2
  simp only [derivation_eval_structure.integer_bounded_by_99, _root_.zpow_neg_one, zpow_zero, Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero, Nat.cast_one, Nat.cast_zero,
    one_mul, zero_mul] at a b c ⊢
  rw [one_div, a]
  linarith
def nonvanishing_and_field_extension_property (g r M b : ℕ) : Prop := (∀ T ∈ extended_siegel_domain g r, co M T ≠ 0) ∧ ∃ c C : ℕ, c ≤ b ∧ C ≤ b ∧ ∀ (T : triplet_structure (g + r)) k, derivation_eval_structure.minimal_idempotent_structure M T k →
  ∀ (N n : ℕ) (𝓜 : Finset (Fin r → ℤ)), 0 < N → (∀ m ∈ 𝓜, ∑ j, |m j| ≤ n) →
    ∃ (k' : vector_field_and_frame_conditions) (κ : Type) (_ : Fintype κ) (Z : κ → ℂ) (ϑ : ℂ), ϑ ≠ 0 ∧ FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧ polynomial_data_structure Z ∧
      minimal_height_height_bounds_and_theta_series_approximation Z ≤ C + minimal_height_height_bounds_and_theta_series_approximation (scaling_factor_existence (co M T)) ∧ ∀ x, ∀ m ∈ 𝓜, base_change_data k' Z (c * (n ^ 2 + 1)) (c * (n ^ 2 + 1)) (smul_linear_map T (apply_group_element_at_index N x) m / ϑ)
theorem nonvanishing_property_holds_under_ext (E : Ext) (h0 : quotient_ker_one_minus_sigma_mod_range) (h1 : main_conjugation_result) {g r M R₀ : ℕ} (h_mu_property : derivation_eval_structure.hypothesis_structure_nonzero_weights g M) (hR : approximation_growth_bounds.growth_param_conditions R₀) (hg : g ≤ R₀) (hr : r ≤ R₀)
    (hM : M ≤ R₀) : nonvanishing_and_field_extension_property g r M (approximation_growth_bounds.E 2 R₀) := by
  have submatrix_2 := height_bounds_and_theta_series_approximation.K.ext_implies_maa_point_existence E g M h_mu_property
  obtain ⟨c₁, 𝒯, G⟩ := h_mu_property
  have M0 := G.compatible_structure_canonical_family.1
  have off := (E.b.2.2.2.2.1 g r M c₁ 𝒯 G).off
  have ne : ∀ T ∈ extended_siegel_domain g r, co M T ≠ 0 := fun T hT => ((off T hT).2 none).elim fun c hc => Function.ne_iff.2 ⟨_, hc⟩
  obtain ⟨e, bound_iterated, he⟩ := height_bounds_and_theta_series_approximation.K.ext_implies_transcendence_measure_bound E g R₀ hR hg
  obtain ⟨c, k_leq_R_bound, hc⟩ := height_bounds_and_theta_series_approximation.K.ext_implies_field_extension_bound E g r M M0 R₀ hR hg hr hM
  have hC := minimal_height_on_two_point_set_at_most_one h0 h1
  refine ⟨ne, e + c, 1, (approximation_growth_bounds.approximate_function (k := 1) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card))), (approximation_growth_bounds.approximate_function (k := 1) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card))), fun T k conditional_select N n 𝓜 triangular_action_conditions hm => ?_⟩
  have := conditional_select.2.1
  have := derivation_eval_structure.product_sum_eval k
  obtain ⟨c₀, n0⟩ := (off T conditional_select.1).2 none
  have one : scaling_factor_existence (co M T) ((none, c₀), (none, c₀)) = 1 := div_self n0
  rw [(((E.b.2.1 g r).1 T conditional_select.1).2.2.2 M (none, c₀)).2] at n0
  obtain ⟨k', fd, le, seminorm_vanishes_on_j, z, boolean_component_weight⟩ := hc T k N 𝓜 triangular_action_conditions fun σ f => submatrix_2 r T k σ conditional_select f
  have a2 : polynomial_data_structure ![(1 : ℂ), 1 / 2] := (linear_form_nonzero_image (k := k) h0 (Function.ne_iff.2 ⟨0, by simp⟩) fun i j =>
    div_mem (by fin_cases i <;> simp) (by fin_cases j <;> simp)).1
  obtain ⟨integer_matrix_one, total_scale⟩ := h1.2.2 _ _ _ _ a2 (linear_form_nonzero_image h0 (ne T conditional_select.1) conditional_select.2.2.2).2
  refine ⟨k', _, inferInstance, _, _, n0, fd, le,
    seminorm_vanishes_on_j.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))), z, integer_matrix_one, by rw [total_scale]; linarith,
    fun x m h => ⟨boolean_component_weight c₀ x m h, fun Γ _ ν t p => ?_⟩⟩
  have : Nonempty (Fin 2 × coefficient_sum_type g r M × coefficient_sum_type g r M) := ⟨0, (none, c₀), (none, c₀)⟩
  have b := (valuation_le_sup_weighted_valuation_and_theta_function ν _ 0).trans (he r M G.compatible_structure_canonical_family.2.1 M0 T conditional_select.1 c₀ n0 N n x m triangular_action_conditions (hm m h) Γ ν t p)
  rw [norm_pow_bound] at b
  have l := Nat.mul_le_mul_right (n ^ 2 + 1) (Nat.le_add_right e c)
  exact b.trans (mul_le_mul' (pow_le_pow_right₀ p.1 l) (pow_le_pow_right₀
    (le_trans (by simp [one]) (valuation_le_sup_weighted_valuation_and_theta_function ν _ (0, (none, c₀), (none, c₀)))) l))
end theta_series_lie_algebra.valuation_gauss_sum_transcendence
end
section
namespace theta_series_lie_algebra.valuation_gauss_sum_transcendence
open Matrix matrix_quadratic_form_bounds theta_series_lie_algebra.lie_algebra_height_and_submodule theta_series_lie_algebra.lie_algebra_height_and_submodule.I
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence quotient_ker_one_minus_sigma_mod_range)
open bilinear_form_shift_operator (apply_group_element_at_index evaluate_over_D structure_morphism_data)
variable {g r : ℕ}
theorem ext_implies_cohomological_dimension_growth_bound : Ext → quotient_ker_one_minus_sigma_mod_range → main_conjugation_result → universal_product_expansion_holds → derivation_eval_structure.cohomological_dimension_growth_bound := by
  intro E h0 h1 period_domain_implies_product_expansion g M h_mu_property r R₀ hR hg hr hM
  have M0 : 0 < M := h_mu_property.elim fun _ x => x.elim fun _ y => y.compatible_structure_canonical_family.1
  obtain ⟨ne, c, C, quarter_min, embed_left_real, V⟩ := nonvanishing_property_holds_under_ext E h0 h1 h_mu_property hR hg hr hM
  obtain ⟨c₁, nat_matrix_to_real, b₁⟩ := (((((polynomial_growth_bounds_5.const (2 * M)).mul (polynomial_growth_bounds_5.identity_is_polynomial_growth.pow 2)).add polynomial_growth_bounds_5.iterate_R_ge_two).pow c).add
    (((polynomial_growth_bounds_5.const (c * (r ^ 2 + 1))).mul (polynomial_growth_bounds_5.const (C + 1 + Fintype.card (coefficient_sum_type g r M)))).add
      ((polynomial_growth_bounds_5.iterate_R_ge_two.mul polynomial_growth_bounds_5.identity_is_polynomial_growth).pow (Fintype.card (fin_g_coproduct g))))).bound_witness (approximation_growth_bounds.approximate_function (k := 2) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card)))
  refine ⟨c₁, nat_matrix_to_real, fun T k α D conditional_select of_symm_c ⟨zero_pos_def, A, hA⟩ => ?_⟩
  obtain ⟨γ, hγ, b, s, hs, rfl⟩ := (((E.weight_div_mul_left.2.1 g r).1 ℚ).1 α).1 of_symm_c
  have hT := conditional_select.1
  have hτ : delta_i T ∈ symm_implies g := hT.2
  obtain ⟨eT, subspace_family_trivial, -⟩ := (E.weight_div_mul_left.2.2.1 g r).1 T hT
  have e' := ((E.weight_div_mul_left.2.2.1 g r).2.1 _ hτ (abs_ev T) _ subspace_family_trivial).2.2.2.2 γ hγ b s hs
  rw [eT] at e'
  obtain ⟨hτ', h_chain_boxes, -⟩ := ((E.fr.hL2 g).2.2.2 γ hγ).2 _ hτ
  obtain ⟨m', t1, t2, sum_bounded_by_next_growth, -⟩ := (E.weight_div_mul_left.2.2.1 g r).2.1 _ hτ' (toR γ * abs_ev T + map_to_real_x b)
    (at_5 T + real_cast_bound_at_level (map_to_real_x s + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (toR γ * abs_ev T))) (subspace_family_trivial.add (IsSymm.map
    ((hs.map _).add ((((E.weight_div_mul_left.1 g r).1 ℝ 0 0 0 0 0 (map_to_real_x b) (toR γ * abs_ev T) 0 0).2.2.2.1).smul (2 : ℝ)⁻¹)) _))
  have galois_descent_criterion_number_theoretic_transfer : (D : ℚ) ≠ 0 := by exact_mod_cast zero_pos_def.ne'
  have h_d_ne_zero_3 : (D : ℝ) ≠ 0 := by exact_mod_cast zero_pos_def.ne'
  have en : ∀ p q, six_zero_instance γ b s (g_inverse_lipschitz g r p) (g_inverse_lipschitz g r q) = A (g_inverse_lipschitz g r p) (g_inverse_lipschitz g r q) / D := fun p q => by
    have := congrFun (congrFun hA (g_inverse_lipschitz g r p)) (g_inverse_lipschitz g r q)
    rw [map_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ galois_descent_criterion_number_theoretic_transfer]
  let A₀ : matrix_over g ℤ := of fun i j => A (g_inverse_lipschitz g r (.inl i)) (g_inverse_lipschitz g r (.inl j))
  let B : theta_series_lie_algebra.is_product_function g r ℤ := of fun i j => A (g_inverse_lipschitz g r (.inl i)) (g_inverse_lipschitz g r (.inr (.inr j)))
  let S : neighborhood_structure r ℤ := of fun i j => A (g_inverse_lipschitz g r (.inr (.inl i))) (g_inverse_lipschitz g r (.inr (.inr j)))
  have a0 : omega_is_good A₀ = (D : ℚ) • γ := by
    ext i j
    have : γ i j = A₀ i j / D := by simpa [six_zero_instance, fromBlocks_2, A₀, B, S] using en (.inl i) (.inl j)
    rw [Matrix.smul_apply, this, smul_eq_mul, mul_div_cancel₀ _ galois_descent_criterion_number_theoretic_transfer]; rfl
  have index_three : ∀ i j, map_to_real_x b i j = B i j / D := fun i j => by
    have : b i j = B i j / D := by simpa [six_zero_instance, fromBlocks_2, A₀, B, S] using en (.inl i) (.inr (.inr j))
    rw [map_to_real_x, map_apply, this]; push_cast; rfl
  have s0 : ∀ m : Fin r → ℤ, zeta_first_n_coords (real_cast_bound_at_level (map_to_real_x s)) m / 2 = (m ⬝ᵥ S *ᵥ m : ℤ) / (2 * D : ℕ) := fun m => by
    have e1 : map_to_real_x s = (D : ℝ)⁻¹ • S.map (Int.cast : ℤ → ℝ) + (2 : ℝ)⁻¹ • ((map_to_real_x b)ᵀ * J (Fin g) ℝ * map_to_real_x b) := by
      ext i j
      have : s i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j = S i j / D := by
        simpa [six_zero_instance, fromBlocks_2, A₀, B, S] using en (.inr (.inl i)) (.inr (.inr j))
      rw [sub_eq_iff_eq_add] at this
      rw [← J_commutes_left_right_diag, map_to_real_x, map_apply, this]
      simp only [toR, map_to_real_x, Matrix.add_apply, Matrix.smul_apply, map_apply, mul_apply, transpose_apply, smul_eq_mul]
      push_cast; ring
    have e2 := alternating_form_antisym (map_to_real_x b *ᵥ evaluate_over_D m) (map_to_real_x b *ᵥ evaluate_over_D m)
    rw [quadratic_form_of_real_lift, e1, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, bilinear_J_identity,
      show alternating_form (map_to_real_x b *ᵥ evaluate_over_D m) (map_to_real_x b *ᵥ evaluate_over_D m) = 0 by linarith, smul_zero, add_zero]
    simp only [evaluate_over_D, dotProduct, mulVec, map_apply, smul_eq_mul]
    push_cast; ring
  have tr : ∀ X : matrix_over g ℚ, toR X = (Rat.castHom ℝ).mapMatrix X := fun _ => rfl
  have diagonal_torus_element_root_group_frobenius : ∀ X : matrix_over g ℤ, omega_is_good X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have g1 := SymplecticGroup.mem_iff'.1 hγ
  have g2 : (toR γ)ᵀ * J (Fin g) ℝ * toR γ = J (Fin g) ℝ := by
    have := congrArg toR g1
    rwa [tr (_ * _), map_mul, map_mul, ← tr (J _ _), J_commutes_left_right_diag] at this
  have eta2_over_eta3_cubed : toR γ * -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) = 1 := mul_eq_one_comm.1 (by
    rw [neg_mul, mul_assoc, mul_assoc, ← mul_assoc (toR γ)ᵀ, g2, J_squared, neg_neg])
  have a1 : toR (omega_is_good A₀) = (D : ℝ) • toR γ := by rw [a0]; ext i j; simp [toR]
  have analytic_zeta_polynomial_dependence_result : ∀ i j, (-(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ)) i j =
      (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) : matrix_over g ℤ) i j / D := fun i j => by
    have : toR (omega_is_good (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ))) = (D : ℝ) • -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) := by
      rw [diagonal_torus_element_root_group_frobenius, map_neg, map_mul, map_mul, ← diagonal_torus_element_root_group_frobenius (J _ _), integer_jordan_block_rational, tr, map_neg, map_mul, map_mul, ← tr (J _ _), J_commutes_left_right_diag,
        smul_neg, ← smul_mul_assoc, ← mul_smul_comm, ← transpose_smul, ← a1]; rfl
    have := congrFun (congrFun this i) j
    rw [Matrix.smul_apply, smul_eq_mul, toR, omega_is_good, map_apply, map_apply, Rat.cast_intCast] at this
    rw [this, mul_div_cancel_left₀ _ h_d_ne_zero_3]
  obtain ⟨σ, n, x, h_prime_order, key⟩ := period_domain_implies_product_expansion.1 g A₀ D zero_pos_def (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change omega_is_good _ = omega_is_good _
      have : omega_is_good A₀ᵀ = (omega_is_good A₀)ᵀ := rfl
      rw [diagonal_torus_element_root_group_frobenius, diagonal_torus_element_root_group_frobenius, map_mul, map_mul, map_zsmul, ← diagonal_torus_element_root_group_frobenius, ← diagonal_torus_element_root_group_frobenius, ← diagonal_torus_element_root_group_frobenius, this, a0, integer_jordan_block_rational, transpose_smul, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, g1, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1; push_cast; ring)) _ hτ _ hτ' (by
    rw [a1, h_chain_boxes, smul_mul_assoc, mul_smul_comm, nonsing_inv_mul_cancel_right _ _
      ((isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ eta2_over_eta3_cubed))])
  simp only [a1, smul_mulVec, inv_smul_smul₀ h_d_ne_zero_3] at key
  have triangular_action_conditions : 2 * M * D ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, k_prime_bound, fd, le, seminorm_vanishes_on_j, conditional_vector_map, local_coefficient, one_point_weighted_sum_probabilistic_independence_bounds, ok⟩ := V T k conditional_select (2 * M * D ^ 2) r (Finset.univ.image indicator_index)
    (Nat.pos_of_ne_zero triangular_action_conditions) fun m hm => by
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hm
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
      rcases o with _ | p
      · simp [indicator_index]
      · simp only [indicator_index, Option.elim_some]; split_ifs <;> simp
  have N2 : 2 * (2 * M * D ^ 2) ^ 2 ≠ 0 := by positivity
  rw [← e'] at m' t1 t2 sum_bounded_by_next_growth
  obtain ⟨norm_of_matrix_mul_vec, ht⟩ := scaled_vector_bound_trace_identities_and_valuation_bounds (k := k') h1 local_coefficient (div_ne_zero h_prime_order k_prime_bound) (ne _ m') fun p => by
    obtain ⟨a₁, e1⟩ := divisibility_lift_trace_identities_and_valuation_bounds (N := M) (N' := M * D) ⟨D, rfl⟩ (by positivity) fun i => ((p.2 i : ℕ) : ℤ)
    obtain ⟨a₂, e2⟩ := divisibility_lift_trace_identities_and_valuation_bounds (N := D * 1) (N' := M * D) ⟨M, by ring⟩ (by positivity) (B *ᵥ indicator_index p.1)
    rw [← scaled_matrix_vector_product B index_three, identity_coeff_at_index] at e2
    obtain ⟨a₃, g_inverse_lipschitz⟩ := divisibility_lift_trace_identities_and_valuation_bounds (N := D * (M * D)) ⟨2, by ring⟩ triangular_action_conditions (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) *ᵥ (a₁ + a₂))
    rw [← scaled_matrix_vector_product _ analytic_zeta_polynomial_dependence_result] at g_inverse_lipschitz
    have eventually_property_c_at_top : apply_group_element_at_index (M * D) a₁ + apply_group_element_at_index (M * D) a₂ = toR γ *ᵥ apply_group_element_at_index (2 * M * D ^ 2) a₃ := by
      rw [← g_inverse_lipschitz, mulVec_mulVec, eta2_over_eta3_cubed, one_mulVec, scaling_additive_bilinear_form_shift_operator]
    choose x' hx using fun m => divisibility_lift_trace_identities_and_valuation_bounds (N := 2 * D ^ 2) ⟨M, by ring⟩ triangular_action_conditions (x m)
    have sh := theta_shift_transformation_trace_identities_and_valuation_bounds (mobius_transform_matrix_quadratic_form_bounds γ (delta_i T)) (apply_group_element_at_index (M * D) a₁) (map_to_real_x b) (toR γ * abs_ev T) (at_5 T + real_cast_bound_at_level (map_to_real_x s)) (indicator_index p.1)
    rw [e2, eventually_property_c_at_top, lower_tail_eq_indicator_icio _ (_ *ᵥ _), ← mulVec_mulVec, ← mulVec_add, quadratic_form_additivity_trace_identities_and_valuation_bounds (at_5 T) (real_cast_bound_at_level (map_to_real_x s)), add_div, s0,
      matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.exp_addition_formula] at sh
    have fin : σ / ϑ * co M (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance γ b s) T) p = ∑ m, ex ((-alternating_form (apply_group_element_at_index (M * D) a₁) (apply_group_element_at_index (M * D) a₂) / 2 : ℝ) : ℂ) *
        (ex ((indicator_index p.1 ⬝ᵥ S *ᵥ indicator_index p.1 : ℤ) / (2 * D : ℕ)) * (ex (n m / (8 * D ^ 4 : ℕ)) *
          (ex ((-alternating_form (apply_group_element_at_index (2 * M * D ^ 2) (x' m)) (apply_group_element_at_index (2 * M * D ^ 2) a₃) / 2 : ℝ) : ℂ) *
            (smul_linear_map T (apply_group_element_at_index (2 * M * D ^ 2) (x' m + a₃)) (indicator_index p.1) / ϑ)))) := by
      have submonoid_element_is_nonsingular : real_cast_bound_at_level (map_to_real_x s + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (toR γ * abs_ev T)) =
          real_cast_bound_at_level (map_to_real_x s) + real_cast_bound_at_level ((2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (toR γ * abs_ev T)) := Matrix.map_add _ Complex.ofReal_add _ _
      rw [co_decomposition_formula E M m', smul_linear_map, t1, t2, sum_bounded_by_next_growth, e1, submonoid_element_is_nonsingular, ← add_assoc]
      refine (congrArg (σ / ϑ * ·) sh).trans ?_
      have matrix_right_inverse := congrArg (· * (ex ((-alternating_form (apply_group_element_at_index (M * D) a₁) (apply_group_element_at_index (M * D) a₂) / 2 : ℝ) : ℂ) *
        ex ((-alternating_form (toR γ *ᵥ apply_group_element_at_index (2 * M * D ^ 2) a₃) (toR γ *ᵥ abs_ev T *ᵥ evaluate_over_D (indicator_index p.1)) / 2 : ℝ) : ℂ) *
        (ex (zeta_first_n_coords (at_5 T) (indicator_index p.1) / 2) * ex ((indicator_index p.1 ⬝ᵥ S *ᵥ indicator_index p.1 : ℤ) / (2 * D : ℕ))) / ϑ))
        (key (apply_group_element_at_index (2 * M * D ^ 2) a₃ + abs_ev T *ᵥ evaluate_over_D (indicator_index p.1)))
      simp only [Finset.sum_mul] at matrix_right_inverse
      refine Eq.trans (by ring) (matrix_right_inverse.trans (Finset.sum_congr rfl fun m _ => ?_))
      have exp_decay_factor : theta_series_lie_algebra.exp_decay_factor (n m / (8 * D ^ 4)) = ex (n m / (8 * D ^ 4 : ℕ)) := by push_cast; rfl
      have := sum_compat (delta_i T) (apply_group_element_at_index (2 * M * D ^ 2) (x' m)) (abs_ev T *ᵥ evaluate_over_D (indicator_index p.1)) (apply_group_element_at_index (2 * M * D ^ 2) a₃) g2
      rw [exp_decay_factor, hx, smul_linear_map, scaling_additive_bilinear_form_shift_operator, ← zeta_first_n_coords]
      linear_combination (ex ((-alternating_form (apply_group_element_at_index (M * D) a₁) (apply_group_element_at_index (M * D) a₂) / 2 : ℝ) : ℂ) * ex (n m / (8 * D ^ 4 : ℕ)) *
        (ex (zeta_first_n_coords (at_5 T) (indicator_index p.1) / 2) * ex ((indicator_index p.1 ⬝ᵥ S *ᵥ indicator_index p.1 : ℤ) / (2 * D : ℕ))) / ϑ) * this
    rw [fin]
    exact base_change_data.height_sum_le_bounded_arithmetic_instances_3 _ fun m => base_change_data.factorization_exponent_stability_result N2 conditional_vector_map (by
      rw [show 2 * (2 * M * D ^ 2) ^ 2 = 2 * (M * D) ^ 2 * (4 * D ^ 2) by ring, pow_mul, exponential_root_of_unity_trace_identities_and_valuation_bounds (by positivity),
        one_pow]) (base_change_data.factorization_exponent_stability_result N2 conditional_vector_map (root_of_unity_power_trace_identities_and_valuation_bounds_3 ⟨4 * M ^ 2 * D ^ 3, by ring⟩ N2 _) (base_change_data.factorization_exponent_stability_result N2 conditional_vector_map
          (root_of_unity_power_trace_identities_and_valuation_bounds_3 ⟨M ^ 2, by ring⟩ N2 _) (base_change_data.factorization_exponent_stability_result N2 conditional_vector_map (exponential_root_of_unity_trace_identities_and_valuation_bounds triangular_action_conditions _ _)
            (ok _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))))
  have := conditional_select.2.1
  obtain ⟨al, h_is_algebraic_6⟩ := linear_form_nonzero_image h0 (ne T hT) conditional_select.2.2.2
  have p0 := norm_nonneg_trace_identities_and_valuation_bounds h0 al
  have p1 := conjugate_norm_bound_trace_identities_and_valuation_bounds h0 h1 al h_is_algebraic_6
  have D1 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have extract_witness_from_existential_bounded_field_degree_framework := (b₁ (D + 2) (by linarith)).2
  have q_bracket_bound : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by
    push_cast; gcongr; linarith
  have pm_identity : ((Finset.univ : Finset (fin_g_coproduct g → Fin (2 * D))).card : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (fin_g_coproduct g) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr; linarith
  generalize c * (r ^ 2 + 1) = e at ht extract_witness_from_existential_bounded_field_degree_framework
  rw [Nat.cast_add] at ht
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at extract_witness_from_existential_bounded_field_degree_framework
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have kappa_injective : (0 : ℝ) ≤ Fintype.card (coefficient_sum_type g r M) := Nat.cast_nonneg _
  have ev_negation_identity : (0 : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (fin_g_coproduct g) := by positivity
  have four_arg_typed_product : (0 : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by positivity
  refine ⟨k', le, seminorm_vanishes_on_j.trans (Nat.mul_le_mul_left _ ?_), ⟨m', fd, le conditional_select.2.2.1, norm_of_matrix_mul_vec⟩, ?_⟩
  · have : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ (D + 2) ^ c₁ := q_bracket_bound.trans (le_trans (le_add_of_nonneg_right (by positivity)) extract_witness_from_existential_bounded_field_degree_framework)
    exact_mod_cast this
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right extract_witness_from_existential_bounded_field_degree_framework (by linarith))
    have := mul_le_mul_of_nonneg_left (one_point_weighted_sum_probabilistic_independence_bounds.trans (add_le_add le_rfl p1)) e0
    nlinarith [mul_nonneg ev_negation_identity p0, mul_nonneg four_arg_typed_product p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0, mul_nonneg e0 kappa_injective]
end theta_series_lie_algebra.valuation_gauss_sum_transcendence
end
section
namespace theta_series_lie_algebra.valuation_gauss_sum_transcendence
open Matrix matrix_quadratic_form_bounds theta_series_lie_algebra.lie_algebra_height_and_submodule theta_series_lie_algebra.lie_algebra_height_and_submodule.I
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence quotient_ker_one_minus_sigma_mod_range)
open theta_series_lie_algebra.derivation_eval_structure (orbit_embedding)
open bilinear_form_shift_operator (apply_group_element_at_index evaluate_over_D structure_morphism_data map_int_to_rat)
variable {g r : ℕ}
theorem trace_field_degree_bound_under_diophantine_approximation (nz : hypothesis_bundle_lie_algebra_height_and_submodule) : Ext → quotient_ker_one_minus_sigma_mod_range → main_conjugation_result → universal_product_expansion_holds → derivation_eval_structure.submodule_diophantine_approximation_bound → trace_field_statement := by
  intro E h0 h1 period_domain_implies_product_expansion existence_of_commuting_projection g M h_mu_property r R₀ hR hg hr hM
  obtain ⟨ne, c, C, quarter_min, embed_left_real, V⟩ := nonvanishing_property_holds_under_ext E h0 h1 h_mu_property hR hg hr hM
  obtain ⟨e, be, existence_of_commuting_projection⟩ := existence_of_commuting_projection g r R₀ hR hg hr
  obtain ⟨c₁, nat_matrix_to_real, b₁⟩ := ((polynomial_growth_bounds_5.iterate_R_ge_two.add (((((polynomial_growth_bounds_5.const 4).mul ((polynomial_growth_bounds_5.identity_is_polynomial_growth.pow e).pow 2)).mul polynomial_growth_bounds_5.identity_is_polynomial_growth).add polynomial_growth_bounds_5.iterate_R_ge_two).pow c)).add
    ((((polynomial_growth_bounds_5.const (2 * r * c)).mul ((((polynomial_growth_bounds_5.const r).mul polynomial_growth_bounds_5.identity_is_polynomial_growth).pow 2).add polynomial_growth_bounds_5.one_2)).mul (polynomial_growth_bounds_5.const (C + 2))).add
      ((polynomial_growth_bounds_5.iterate_R_ge_two.mul (polynomial_growth_bounds_5.identity_is_polynomial_growth.pow e)).pow (Fintype.card (fin_g_coproduct g × Fin r))))).bound_witness (approximation_growth_bounds.approximate_function (k := 2) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card)))
  refine ⟨c₁, nat_matrix_to_real, fun T k X Y q v₀ U pt q0 dehydrate_polynomial sp st mem => ?_⟩
  have hT := pt.1
  have hτ : delta_i T ∈ symm_implies g := hT.2
  have covering_property_fast_growing_bounds_algebraic : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have compact_uniform_bound_adjoint_nilpotent_bilinear := (b₁ (Y + 2) (by linarith)).2
  beta_reduce at compact_uniform_bound_adjoint_nilpotent_bilinear
  obtain ⟨D, P, hD, pj, hU⟩ := existence_of_commuting_projection _ hτ U Y sp st
  have hD' : (D : ℝ) ≤ (Y + 2) ^ e := by exact_mod_cast hD
  have zero_pos_def := pj.1
  have h_d_ne_zero_3 : (D : ℝ) ≠ 0 := by exact_mod_cast zero_pos_def.ne'
  have ev_negation_identity : (0 : ℝ) ≤ (2 * (Y + 2) ^ e) ^ Fintype.card (fin_g_coproduct g × Fin r) := by positivity
  have four_arg_typed_product : (0 : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by positivity
  have field_extension_rational_function_closure : (0 : ℝ) ≤ (2 * r * c : ℕ) * ((r * (Y + 2)) ^ 2 + 1) * (C + 2 : ℕ) := by positivity
  refine ⟨2, two_pos, by exact_mod_cast (by linarith : (2 : ℝ) ≤ (Y + 2) ^ c₁), fun χ hχ h_character_bound => ?_⟩
  have a1 : bilinear_form_shift_operator.map_to_real_x (map_int_to_rat ((2 : ℤ) • P - (D : ℤ) • 1)) = (2 : ℝ) • bilinear_form_shift_operator.map_to_real_x (map_int_to_rat P) - (D : ℝ) • 1 := by
    ext i j
    simp only [bilinear_form_shift_operator.map_to_real_x, map_int_to_rat, map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply]
    split_ifs <;> simp
  have ball_norm_equivalence : ∀ {R : Type} [CommRing R] (A : matrix_over g R), extract_witness_from_existential_bounded_field_degree_framework (Fin r) (-A) = -extract_witness_from_existential_bounded_field_degree_framework (Fin r) A := fun A =>
    blockDiagonal_neg fun _ => A
  obtain ⟨σ, h_prime_order, key⟩ := period_domain_implies_product_expansion.2 g _ hτ (Fin r) ((2 : ℤ) • P - (D : ℤ) • 1) D ⟨zero_pos_def, by
    have two_pow_le_ack_three : Pᵀ * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℤ) * P = (D : ℤ) • (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℤ) * P) := by
      rw [pj.2.2.1, mul_assoc, pj.2.1, mul_smul_comm]
    simp only [ball_norm_equivalence, transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_neg, neg_mul, two_pow_le_ack_three]
    rw [pj.2.2.1]; module, by
    have : extract_witness_from_existential_bounded_field_degree_framework (Fin r) (cast_to_complex (delta_i T)) * bilinear_form_shift_operator.map_to_real_x (map_int_to_rat P) = bilinear_form_shift_operator.map_to_real_x (map_int_to_rat P) * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (cast_to_complex (delta_i T)) := pj.2.2.2
    change _ * bilinear_form_shift_operator.map_to_real_x _ = bilinear_form_shift_operator.map_to_real_x _ * _
    rw [a1, ball_norm_equivalence]
    exact ((Commute.smul_right this (2 : ℝ)).sub_right ((Commute.one_right _).smul_right (D : ℝ))).neg_left⟩
  rw [show theta_series_lie_algebra.map_to_real_x (map_int_to_rat ((2 : ℤ) • P - (D : ℤ) • 1)) = _ from a1] at key
  have triangular_action_conditions : 2 * D ^ 2 * 2 * q ≠ 0 := by positivity
  have N2 : 2 * (2 * D ^ 2 * 2 * q) ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, k_prime_bound, fd, le, seminorm_vanishes_on_j, conditional_vector_map, local_coefficient, one_point_weighted_sum_probabilistic_independence_bounds, ok⟩ := V T k ⟨hT, pt.2.1, pt.2.2.1, pt.2.2.2.1⟩
    (2 * D ^ 2 * 2 * q) (r * (Y + 2)) (Fintype.piFinset fun _ => Finset.Icc (-(Y + 2)) (Y + 2)) (Nat.pos_of_ne_zero triangular_action_conditions)
    fun m hm => (Finset.sum_le_card_nsmul _ _ (Y + 2 : ℤ) fun j _ =>
      abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hm j))).trans (by simp)
  generalize ha : c * ((r * (Y + 2)) ^ 2 + 1) = a at ok
  have index_three : ∀ i j, map_to_real_x (scale_integer_matrix q v₀) i j = v₀ i j / q := fun i j => by simp [map_to_real_x, scale_integer_matrix, div_eq_inv_mul]
  have prod_card_bound : ∀ (A : neighborhood_structure r ℤ), (∀ i j, |A i j| ≤ Y + 2) → ∀ N', N' ∣ 2 * D ^ 2 * 2 * q → ∀ x : fin_g_coproduct g × Fin r → ℤ,
      base_change_data k' Z (r * a) (r * a) ((∏ j, structure_morphism_data (-J (Fin g) ℤ) (apply_group_element_at_index N' fun i => x (i, j)) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra (delta_i T))
        fun i => orbit_embedding ((abs_ev T + map_to_real_x (scale_integer_matrix q v₀)) * A.map (Int.cast : ℤ → ℝ)) (i, j)) *
          ex ((∑ j, zeta_first_n_coords (Q_a_le_J T (scale_integer_matrix q v₀)) fun i => A i j) / 2) / ϑ ^ r) := fun A hA N' d x => by
    have := base_change_data.height_prod_le (k := k') (Z := Z) (a := a) (b := a) Finset.univ
      (f := fun j => lower_tail_sup (delta_i T) (apply_group_element_at_index N' fun i => x (i, j)) ((abs_ev T + map_to_real_x (scale_integer_matrix q v₀)) *ᵥ evaluate_over_D fun i => A i j) *
        ex (zeta_first_n_coords (Q_a_le_J T (scale_integer_matrix q v₀)) (fun i => A i j) / 2) / ϑ) fun j => by
      obtain ⟨a₁, e1⟩ := divisibility_lift_trace_identities_and_valuation_bounds d triangular_action_conditions fun i => x (i, j)
      obtain ⟨a₂, e2⟩ := divisibility_lift_trace_identities_and_valuation_bounds (N := q * 1) ⟨4 * D ^ 2, by ring⟩ triangular_action_conditions (v₀ *ᵥ fun i => A i j)
      rw [← scaled_matrix_vector_product v₀ index_three, identity_coeff_at_index] at e2
      rw [Q_a_le_J, theta_shift_transformation_trace_identities_and_valuation_bounds, e1, e2, ← scaling_additive_bilinear_form_shift_operator, mul_div_assoc]
      exact base_change_data.factorization_exponent_stability_result N2 conditional_vector_map (exponential_root_of_unity_trace_identities_and_valuation_bounds triangular_action_conditions _ _)
        (ok _ _ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (hA i j))))
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ex_sum_to_prod, ← Finset.sum_div] at this
    simp only [trace_norm_lt_one]
    exact this
  have coefficient_true_branch := ((gaussian_sum_period_domain.period_domain_gaussian_sum_triple_product E.fr.complexification_tensor_lift_2 E.fr.base_exists_all_c (gaussian_sum_period_domain.D1_lt_d E.fr.complexification_tensor_lift_2) g).2 _ hτ).1
  have h_coefficient_true := nz _ _ _ _ g coefficient_true_branch (gaussian_sum_period_domain.two_pow_d_le_D g _ hτ)
  have two : ∀ A B : neighborhood_structure r ℤ, (∀ i j, |A i j| ≤ Y + 2) → (∀ i j, |B i j| ≤ Y + 2) →
      (D : ℝ)⁻¹ • ((2 : ℝ) • bilinear_form_shift_operator.map_to_real_x (map_int_to_rat P) - (D : ℝ) • 1) *ᵥ orbit_embedding ((abs_ev T + map_to_real_x (scale_integer_matrix q v₀)) * A.map (Int.cast : ℤ → ℝ)) =
        orbit_embedding ((abs_ev T + map_to_real_x (scale_integer_matrix q v₀)) * B.map (Int.cast : ℤ → ℝ)) → ∃ F G : ℂ, F ≠ 0 ∧ base_change_data k' Z (r * a) (r * a) F ∧
      base_change_data k' Z (r * a + (Finset.univ : Finset (fin_g_coproduct g × Fin r → Fin (2 * D))).card) (r * a) G ∧
      σ * F * ex ((∑ j, zeta_first_n_coords (Q_a_le_J T (scale_integer_matrix q v₀)) fun i => A i j) / 2) =
        G * ex ((∑ j, zeta_first_n_coords (Q_a_le_J T (scale_integer_matrix q v₀)) fun i => B i j) / 2) := fun A B hA hB e => by
    choose η hη using fun j => h_coefficient_true fun i => orbit_embedding ((abs_ev T + map_to_real_x (scale_integer_matrix q v₀)) * B.map (Int.cast : ℤ → ℝ)) (i, j)
    obtain ⟨ζ, x, hζ, matrix_right_inverse⟩ := key 2 two_pos fun p => ((η p.2 p.1 : ℕ) : ℤ)
    have matrix_left_inverse := matrix_right_inverse (orbit_embedding ((abs_ev T + map_to_real_x (scale_integer_matrix q v₀)) * A.map (Int.cast : ℤ → ℝ)))
    rw [e] at matrix_left_inverse
    refine ⟨_, _, ?_, prod_card_bound B hB 2 ⟨D ^ 2 * 2 * q, by ring⟩ fun p => ((η p.2 p.1 : ℕ) : ℤ),
      base_change_data.height_sum_le_bounded_arithmetic_instances_3 _ fun m => base_change_data.factorization_exponent_stability_result N2 conditional_vector_map (x := ζ m) (by
        rw [mul_pow _ q, ← mul_assoc, pow_mul, hζ, one_pow]) (prod_card_bound A hA _ (Dvd.intro _ rfl) (x m)), ?_⟩
    · refine div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => ?_) (exponential_never_zero _)) (pow_ne_zero _ k_prime_bound)
      have : apply_group_element_at_index 2 (fun i => ((η j i : ℕ) : ℤ)) = bilinear_form_shift_operator.unit_factor_two (η j) := by ext i; simp [apply_group_element_at_index, bilinear_form_shift_operator.unit_factor_two]
      rw [this]; exact mul_ne_zero (ne_zero_graded_complex_eigenspace _) (hη j)
    · simp only [← mul_div_assoc, ← mul_assoc, ← Finset.sum_div, ← Finset.sum_mul, ← matrix_left_inverse]
      ring
  obtain ⟨r1, r2⟩ := projector_eigenvalue_and_annihilation_over_reals pj hU hχ mem
  have va : ∀ a b : theta_series_lie_algebra.is_product_function g r ℝ, orbit_embedding (a + b) = orbit_embedding a + orbit_embedding b := fun _ _ => rfl
  have eval_theta : ∀ a b : theta_series_lie_algebra.is_product_function g r ℝ, orbit_embedding (a - b) = orbit_embedding a - orbit_embedding b := fun _ _ => rfl
  have cast_vec_int_to_rat : ∀ (R : Type) [CommRing R] (A : neighborhood_structure r ℤ), A.map (Int.cast : ℤ → R) = (Int.castRingHom R).mapMatrix A :=
    fun _ _ _ => rfl
  have one_le_I_one : ∀ i j, |(1 : neighborhood_structure r ℤ) i j| ≤ 1 := fun i j => by rw [one_apply]; split_ifs <;> simp
  obtain ⟨F, G, ackermann_13, delta_mul_preserves_relation, h_coeff_bound_5, e1⟩ := two (1 + χ) (1 - χ)
    (fun i j => (abs_add_le _ _).trans (by linarith [one_le_I_one i j, h_character_bound i j]))
    (fun i j => (abs_sub _ _).trans (by linarith [one_le_I_one i j, h_character_bound i j])) (by
      rw [cast_vec_int_to_rat, cast_vec_int_to_rat, map_add, map_sub, map_one, ← cast_vec_int_to_rat, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, va _ (_ * _), eval_theta,
        sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, mulVec_add, r1, r2, inv_smul_eq_iff₀ h_d_ne_zero_3]
      module)
  obtain ⟨F', G', solve_linear_system, h_two_witness_2, weighted_summable_zero, e2⟩ := two 0 0 (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (by
    rw [cast_vec_int_to_rat, map_zero, Matrix.mul_zero]
    exact (congrArg _ (mulVec_zero _)).trans (smul_zero _))
  rw [mul_left_inj' (exponential_never_zero _)] at e2
  have witt_trunc_lift : (χ.map (Int.cast : ℤ → ℂ))ᵀ = χ.map Int.cast := hχ.1.map _
  rw [show (∑ j, zeta_first_n_coords (Q_a_le_J T (scale_integer_matrix q v₀)) fun i => (1 + χ) i j) / 2 = 
      (2 : ℕ) * (χ.map (Int.cast : ℤ → ℂ) * Q_a_le_J T (scale_integer_matrix q v₀)).trace +
      (∑ j, zeta_first_n_coords (Q_a_le_J T (scale_integer_matrix q v₀)) fun i => (1 - χ) i j) / 2 by
    rw [sum_of_columns_equals_trace, sum_of_columns_equals_trace, cast_vec_int_to_rat, cast_vec_int_to_rat ℂ (1 - χ), map_add, map_sub, map_one, ← cast_vec_int_to_rat]
    simp only [transpose_add, transpose_sub, transpose_one, witt_trunc_lift, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
      trace_add, trace_sub, trace_mul_comm (Q_a_le_J T (scale_integer_matrix q v₀)) (χ.map (Int.cast : ℤ → ℂ))]
    push_cast; ring, matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.exp_addition_formula, ← mul_assoc, mul_left_inj' (exponential_never_zero _)] at e1
  intro β
  replace e1 : σ * F * β = G := e1
  clear_value β
  obtain ⟨norm_of_matrix_mul_vec, ht⟩ := scaled_vector_bound_trace_identities_and_valuation_bounds (k := k') (x := ![1, β]) h1 local_coefficient (mul_ne_zero (mul_ne_zero h_prime_order solve_linear_system) ackermann_13)
    (Function.ne_iff.2 ⟨0, by simp⟩) (Fin.forall_fin_two.2 ⟨by
      rw [cons_val_zero, mul_one, e2]; exact weighted_summable_zero.mul delta_mul_preserves_relation, by
      rw [show σ * F' * F * ![1, β] 1 = G * F' by rw [← e1]; simp only [cons_val_one, cons_val_zero]; ring]
      exact h_coeff_bound_5.mul h_two_witness_2⟩)
  have := pt.2.1
  have p0 := norm_nonneg_trace_identities_and_valuation_bounds h0 (linear_form_nonzero_image h0 (ne T hT) pt.2.2.2.1).2
  have h_q_le_y2 : (q : ℝ) ≤ Y + 2 := by exact_mod_cast dehydrate_polynomial.trans (Nat.le_add_right Y 2)
  refine ⟨k', fd, le, seminorm_vanishes_on_j.trans (Nat.mul_le_mul_left _ ?_), by simpa using norm_of_matrix_mul_vec 1 0, ?_⟩
  · have : (((2 * D ^ 2 * 2 * q + 2) ^ c : ℕ) : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by
      rw [show 2 * D ^ 2 * 2 = 4 * D ^ 2 by ring]; push_cast; gcongr
    exact_mod_cast this.trans (by linarith : _ ≤ ((Y : ℝ) + 2) ^ c₁)
  · have pm_identity : ((Finset.univ : Finset (fin_g_coproduct g × Fin r → Fin (2 * D))).card : ℝ) ≤
        (2 * (Y + 2) ^ e) ^ Fintype.card (fin_g_coproduct g × Fin r) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr
    have idempotent_commutes_with_a : ((2 * r * c : ℕ) : ℝ) * ((r * (Y + 2)) ^ 2 + 1) = 2 * (r * a : ℕ) := by rw [← ha]; push_cast; ring
    rw [idempotent_commutes_with_a, Nat.cast_add C] at compact_uniform_bound_adjoint_nilpotent_bilinear
    generalize r * a = b at ht compact_uniform_bound_adjoint_nilpotent_bilinear
    have e0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right compact_uniform_bound_adjoint_nilpotent_bilinear (by linarith))
    have := mul_le_mul_of_nonneg_left one_point_weighted_sum_probabilistic_independence_bounds e0
    rw [show ((2 : ℕ) : ℝ) = 2 from rfl]
    nlinarith [mul_nonneg ev_negation_identity p0, mul_nonneg four_arg_typed_product p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0]
end theta_series_lie_algebra.valuation_gauss_sum_transcendence
end
section
namespace theta_series_lie_algebra.homogeneous_limit_heights
open Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra.derivation_eval_structure
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence quotient_ker_one_minus_sigma_mod_range)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure main_conjugation_result Le scale_integer_matrix Q_a_le_J)
open theta_series_lie_algebra.B (weighted_matrix_sum monomial_to_poly indicator_index construct_H_from_e int_to_real_matrix_map)
variable {g r M : ℕ}
theorem shifted_cohomological_bound_from_trace_field : lie_algebra_height_and_submodule.Ext → quotient_ker_one_minus_sigma_mod_range → main_conjugation_result → symmetric_matrix_trace_ideal_bound → integral_power_series_subring → lie_algebra_height_and_submodule.trace_field_statement → shifted_cohomological_bound := by
  intro X h0 h1 weight_equiv_negation hds beta g₁
  intro M h_mu_property g₀ r R₀ hR hg₀ hg₁ hr h_integral
  obtain ⟨c₂, beta_prop, hb⟩ := beta g₁ M h_mu_property r R₀ hR hg₁ hr h_integral
  obtain ⟨hM, hd⟩ : 0 < M ∧ 2 * 2 ∣ M := h_mu_property.elim fun _ x => x.elim fun _ y => ⟨y.compatible_structure_canonical_family.1, y.compatible_structure_canonical_family.2.1⟩
  obtain ⟨c₁, weight_equiv_neg, ho⟩ := weight_equiv_negation r R₀ hR hr
  have ad_J_is_idempotent_cubed := X.weight_div_mul_left.2.2.1
  have kernel_nonzero : ∀ {g : ℕ}, ∀ T ∈ extended_siegel_domain g r, ∀ o, ∃ c, co M T (o, c) ≠ 0 := fun {g} T hT o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.b.1 g M hM ((dvd_mul_right _ _).trans hd) (delta_i T) hT.2).1 (abs_ev T *ᵥ monomial_to_poly o))
    exact ⟨i, by rw [B.coefficient_formula_theta_series_quadratic_forms hT]; exact mul_ne_zero hi (B.complex_exp_ne_zero_torus_fourier_theta_series _)⟩
  have quadratic_form_real_part_nonnegativity : ∀ {g : ℕ}, ∀ T ∈ extended_siegel_domain g r, co M T ≠ 0 := fun T hT =>
    let ⟨c, h⟩ := kernel_nonzero T hT none; Function.ne_iff.2 ⟨_, h⟩
  obtain ⟨a, idempotent_commutes_with_a⟩ : ∃ a, a = (c₁ + 2) * c₂ := ⟨_, rfl⟩
  obtain ⟨A, eA⟩ : ∃ A, A = 1 + r * r * (Fintype.card (coefficient_sum_type g₁ r M) * Fintype.card (coefficient_sum_type (g₀ + g₁) r M) + 1) := ⟨_, rfl⟩
  refine ⟨(a + (1 + c₁ + a)) * (r * r) + (A + a), by rw [idempotent_commutes_with_a, eA]; exact (approximation_growth_bounds.approximate_function (k := 4) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card))),
    fun T₀ t₀ T₁ t₁ k Y 𝔨 U L ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ ⟨⟨_, h_convex_comb_2, trans_basis_subset, tb⟩, _, sU, conjugation_linear_map_matrix_conjugation_and_sylvester_2⟩ ad boolean_component_weight => ?_⟩
  choose c hc using kernel_nonzero T₁ t₁
  obtain ⟨S₁, cross_term_hyp_2, q₁⟩ := exists_symmetric_set_with_given_coefficients (fun o => log (co M T₁ (none, c none) / co M T₁ (o, c o)) / (Real.pi * I))
    (by rw [div_self (hc none), log_one, zero_div])
  obtain ⟨u₀, -, -, -, -⟩ := shift (M := M) ad_J_is_idempotent_cubed t₀ cross_term_hyp_2.neg
  obtain ⟨u₁, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, h_snd_bound⟩ := shift (M := M) ad_J_is_idempotent_cubed t₁ cross_term_hyp_2
  have int_weight_to_lie := ((hds g₀ g₁ r).1 T₀ t₀ T₁ t₁).2.2.2.2.2.1 _ cross_term_hyp_2.neg
  rw [neg_neg] at int_weight_to_lie
  have hz := ((hds g₀ g₁ r).1 _ u₀ _ u₁).2.2.2.2.2.2.1 M
  rw [int_weight_to_lie] at hz
  have hη : ∀ o, co M (T₁ + corner_pair g₁ S₁) (o, c o) = co M T₁ (none, c none) := fun o => by
    have e : ∀ w : ℂ, 2 * Real.pi * I * (w / (Real.pi * I) / 2) = w := fun w => by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
    rw [h_snd_bound, q₁, ex, e, exp_log (div_ne_zero (hc none) (hc o)), mul_div_cancel₀ _ (hc o)]
  rw [← double_submodule_via_product] at ad
  rw [← triple_product_of_t_minus_one_is_zero] at boolean_component_weight
  have eta_pos := hc none
  clear double_submodule_via_product triple_product_of_t_minus_one_is_zero h_snd_bound q₁ int_weight_to_lie hc
  generalize co M T₁ (none, c none) = η at hη eta_pos
  generalize T₁ + corner_pair g₁ S₁ = T at u₁ u4 hz hη ad boolean_component_weight
  have hj : ∀ o x y, ∃ j, co M (T₀ + corner_pair g₀ (-S₁)) (o, x) * co M T (o, y) = co M (combine_tori T₀ T₁) j := fun o x y => by
    refine ⟨(o, Sum.elim (Fin.append (x ∘ .inl) (y ∘ .inl)) (Fin.append (x ∘ .inr) (y ∘ .inr))), ?_⟩
    rw [hz]
    congr 3 <;> funext i <;> rcases i with i | i <;> simp
  have hx : ∀ i, ∃ j, η * co M (T₀ + corner_pair g₀ (-S₁)) i = co M (combine_tori T₀ T₁) j := fun i => by
    rw [mul_comm, ← hη i.1]; exact hj _ _ _
  have hy : ∀ i, ∃ j, η⁻¹ * co M T i = scaling_factor_existence (co M (combine_tori T₀ T₁)) j := fun i => by
    obtain ⟨x, x0⟩ := kernel_nonzero _ u₀ i.1
    obtain ⟨j, e⟩ := hj i.1 x i.2
    obtain ⟨j', e'⟩ := hj i.1 x (c i.1)
    exact ⟨(j, j'), by rw [scaling_factor_existence, ← e, ← e', mul_div_mul_left _ _ x0, hη, div_eq_inv_mul]⟩
  have az := secondary_result h0 pair_four_eq_neg_2 (quadratic_form_real_part_nonnegativity _ matrix_right_inverse)
  have z0 := measure_nonneg_field_extensions_and_dependence_measures h0 az
  obtain ⟨embed_single_coord, one_point_to_k⟩ := tag_submodule_bounded_by_filtration h1 az (quadratic_form_real_part_nonnegativity _ u₀) eta_pos hx
  obtain ⟨ar, pr⟩ := theta_series_lie_algebra.lie_algebra_height_and_submodule.I.transform_preserves_nonvanishing_and_bounds_height h1 az z0
  obtain ⟨ay, one_point_to_pair_snd⟩ := tag_submodule_bounded_by_filtration h1 ar (quadratic_form_real_part_nonnegativity _ u₁) (inv_ne_zero eta_pos) hy
  obtain ⟨local_trivialization, h_annihilator_2⟩ := theta_series_lie_algebra.lie_algebra_height_and_submodule.I.transform_preserves_nonvanishing_and_bounds_height h1 ay (measure_nonneg_field_extensions_and_dependence_measures h0 ay)
  have submatrix_reindex : triangular_group_structure k (co M (T₀ + corner_pair g₀ (-S₁))) := fun i i' => by
    obtain ⟨j, e⟩ := hx i
    obtain ⟨j', e'⟩ := hx i'
    rw [← mul_div_mul_left _ _ eta_pos, e, e']; exact pair_four_eq_neg_2 j j'
  have ry : triangular_group_structure k (co M T) := fun i i' => by
    obtain ⟨j, e⟩ := hy i
    obtain ⟨j', e'⟩ := hy i'
    rw [← mul_div_mul_left _ _ (inv_ne_zero eta_pos), e, e']; exact div_mem (pair_four_eq_neg_2 _ _) (pair_four_eq_neg_2 _ _)
  obtain ⟨D, χ, zero_pos_def, D1, hχ, hL⟩ := ho L Y h_convex_comb_2 conjugation_linear_map_matrix_conjugation_and_sylvester_2
  have D' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 zero_pos_def.ne'
  obtain ⟨S₂, e₂⟩ : ∃ S₂ : triplet_structure r, S₂ = (D : ℂ)⁻¹ • of fun i j => ((χ i j).map (Int.cast : ℤ → ℂ) * at_5 T).trace := ⟨_, rfl⟩
  have s2_is_symm : S₂.IsSymm := e₂ ▸ IsSymm.smul (IsSymm.ext fun i j => by simp only [of_apply, (hχ i j).2.1]) _
  have ax_schining_main : 0 < Y + 2 := by omega
  have hW : (Y + (Y + 2) ^ c₁ + 2) ^ c₂ ≤ (Y + 2) ^ a := by
    rw [idempotent_commutes_with_a, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.pow_pos (n := c₁) ax_schining_main
    rw [pow_add]
    generalize (Y + 2) ^ c₁ = w at this ⊢
    nlinarith [Nat.mul_le_mul_left Y this, Nat.zero_le (w * Y * Y)]
  have f_i_nonzero : map_to_real_x (scale_integer_matrix 1 (0 : theta_series_lie_algebra.is_product_function g₁ r ℤ)) = 0 := by ext i j; simp [map_to_real_x, scale_integer_matrix]
  have step : ∀ (p : Fin r × Fin r) (K : vector_field_and_frame_conditions), FiniteDimensional ℚ K → k ≤ K → ∃ K' : vector_field_and_frame_conditions, (FiniteDimensional ℚ K' ∧
      K ≤ K' ∧ Module.finrank ℚ K' ≤ Module.finrank ℚ K * (Y + 2) ^ (a + (1 + c₁ + a)) ∧ ex (S₂ p.1 p.2 / 2) ∈ K') ∧
      polynomial_data_structure ![1, ex (S₂ p.1 p.2 / 2)] ∧ minimal_height_height_bounds_and_theta_series_approximation ![1, ex (S₂ p.1 p.2 / 2)] ≤ (Y + 2) ^ a * (minimal_height_height_bounds_and_theta_series_approximation (scaling_factor_existence (co M T)) + 1) := by
    intro p K vanishing_set_function_family def_index_map
    obtain ⟨n, n0, n1, hβ⟩ := hb T K _ (Y + (Y + 2) ^ c₁) 1 0 U
      ⟨u₁, vanishing_set_function_family, def_index_map unit_shift_lemma, fun i j => def_index_map (ry i j), le_max_left _ _, le_max_right _ _⟩ one_pos
      (le_add_left (Nat.pow_pos ax_schining_main))
      (sU.trans (Submodule.span_mono fun w ⟨w_of_EE_identity, Z, w_of_WEx_identity, W_cubed_zero⟩ => ⟨w_of_EE_identity, Z, fun i j => (w_of_WEx_identity i j).trans
        (by exact_mod_cast Nat.le_add_right _ _), W_cubed_zero⟩))
      (fun w hw => by
        have := ad.2.2
        generalize cast_to_complex (delta_i T) = to_real_block_matrix at this
        induction this using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨b, hb, rfl⟩ := h
          exact Submodule.subset_span ⟨_, trans_basis_subset b hb w hw, Matrix.map_mul (f := Rat.castHom ℝ)⟩
        | zero => rw [Matrix.zero_mul]; exact zero_mem _
        | add _ _ _ _ h h' => rw [Matrix.add_mul]; exact add_mem h h'
        | smul s _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h)
      (by rwa [f_i_nonzero, add_zero])
    obtain ⟨K₁, f₁, l₁, d₁, m₁, pβ⟩ := hβ (χ p.1 p.2)
      ⟨(hχ _ _).1, fun w hw w' hw' => (hχ _ _).2.2.2 _ (tb w hw w' hw')⟩
      fun i j => ((hχ _ _).2.2.1 i j).trans (by push_cast; omega)
    have twisted_eval_hom : Q_a_le_J T (scale_integer_matrix 1 0) = at_5 T := by
      rw [Q_a_le_J, f_i_nonzero]; ext i j; simp [make_tuple, real_cast_bound_at_level]
    have eβ : ex (n * ((χ p.1 p.2).map Int.cast * Q_a_le_J T (scale_integer_matrix 1 0)).trace) = ex (S₂ p.1 p.2 / 2) ^ (2 * D * n) := by
      rw [B.exp_power_rule, twisted_eval_hom, e₂, Matrix.smul_apply, of_apply, smul_eq_mul]
      congr 1
      push_cast; field_simp
    rw [eβ] at m₁ pβ
    have triangular_action_conditions : 0 < 2 * D * n := by positivity
    obtain ⟨K', f', l', d', m'⟩ := exists_field_extension_for_power K₁ triangular_action_conditions m₁
    have h_downward : polynomial_data_structure ![1, ex (S₂ p.1 p.2 / 2)] := secondary_result h0 (k := K') (fun i j => div_mem
      (by fin_cases i; exacts [one_mem _, m']) (by fin_cases j; exacts [one_mem _, m']))
      (Function.ne_iff.2 ⟨0, one_ne_zero⟩)
    refine ⟨K', ⟨f', l₁.trans l', d'.trans ?_, m'⟩, h_downward, ?_⟩
    · rw [pow_add, pow_add, pow_add, ← mul_assoc (Module.finrank ℚ K), pow_one]
      exact Nat.mul_le_mul (d₁.trans (Nat.mul_le_mul_left _ hW))
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega) D1) (n1.trans hW))
    · have e := ((h1.2.1 _ _ h_downward).2 (2 * D * n)).2
      rw [show ![1, ex (S₂ p.1 p.2 / 2)] ^ (2 * D * n) = ![1, ex (S₂ p.1 p.2 / 2) ^ (2 * D * n)] from
        funext fun i => by fin_cases i; exacts [one_pow _, rfl]] at e
      refine (le_mul_of_one_le_left (measure_nonneg_field_extensions_and_dependence_measures h0 h_downward) (Nat.one_le_cast.2 triangular_action_conditions)).trans (e.ge.trans (pβ.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (by linarith [measure_nonneg_field_extensions_and_dependence_measures h0 local_trivialization]))))
  obtain ⟨K, vanishing_set_function_family, def_index_map, iterated_shift_composition, lift_affine_point⟩ := error_bound_for_injective_evaluation k _ _ (fun p K f l => (step p K f l).imp fun _ h => h.1) Finset.univ
  let e : Fin r × Fin r → coefficient_sum_type g₀ r M → ℂ := fun p i => ex (construct_H_from_e (monomial_to_poly i.1) p.1 * (S₂ p.1 p.2 * construct_H_from_e (monomial_to_poly i.1) p.2) / 2)
  have he : ∀ p i, ∃ b, e p i = ![1, ex (S₂ p.1 p.2 / 2)] b := fun p i => by
    have v : ∀ j, construct_H_from_e (monomial_to_poly i.1) j = 0 ∨ construct_H_from_e (monomial_to_poly i.1) j = 1 := fun j => by
      rcases i with ⟨_ | q, _⟩
      · simp [construct_H_from_e, monomial_to_poly, int_to_real_matrix_map, indicator_index]
      · simp only [construct_H_from_e, monomial_to_poly, int_to_real_matrix_map, indicator_index, Option.elim]; split_ifs <;> simp
    rcases v p.1 with a | a
    · exact ⟨0, by simp [e, a, B.complex_exponential_at_zero_equals_one]⟩
    rcases v p.2 with b | b
    · exact ⟨0, by simp [e, b, B.complex_exponential_at_zero_equals_one]⟩
    · exact ⟨1, by simp [e, a, b]⟩
  obtain ⟨v₀, -, -, -, height_one_spectrum_at_five⟩ := shift (M := M) ad_J_is_idempotent_cubed t₀ (cross_term_hyp_2.neg.add s2_is_symm)
  have embed_torsion : co M (T₀ + corner_pair g₀ (-S₁ + S₂)) = fun i => co M (T₀ + corner_pair g₀ (-S₁)) i * ∏ p, e p i := funext fun i => by
    rw [height_one_spectrum_at_five, (shift ad_J_is_idempotent_cubed t₀ cross_term_hyp_2.neg).2.2.2.2, B.quadratic_form_additive_theta_series_quadratic_forms, add_div, B.exp_addition_formula, mul_assoc]
    congr 2
    simp only [e, ex, ← exp_sum, Fintype.sum_prod_type, weighted_matrix_sum, dotProduct, mulVec, Finset.mul_sum, Finset.sum_div]
  have cr_applied : (Finset.univ : Finset (Fin r × Fin r)).card = r * r := by simp
  refine ⟨-S₁ + S₂, K, cross_term_hyp_2.neg.add s2_is_symm, ?_, def_index_map, iterated_shift_composition.trans ?_, ⟨v₀, vanishing_set_function_family, def_index_map unit_shift_lemma, fun i j => ?_⟩, ?_⟩
  · have := (extend_scalars_submodule_theta_series_lie_algebra ℂ L).smul_mem (D : ℂ)⁻¹ (hL ℂ (at_5 T) ((ad_J_is_idempotent_cubed g₁ r).1 T u₁).2.1)
    rw [smul_sub, inv_smul_smul₀ D', ← e₂, u4] at this
    convert this using 1
    abel
  · rw [cr_applied, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ax_schining_main (Nat.le_add_right _ _))
  · have m : ∀ i, ∏ p, e p i ∈ K := fun i => prod_mem fun p hp => by
      obtain ⟨b, hb⟩ := he p i
      rw [hb]
      fin_cases b
      exacts [one_mem _, lift_affine_point p hp]
    rw [embed_torsion, mul_div_mul_comm]
    exact mul_mem (def_index_map (submatrix_reindex i j)) (div_mem (m i) (m j))
  · rw [embed_torsion]
    refine (twisted_gl_map h1 embed_single_coord (quadratic_form_real_part_nonnegativity _ u₀) (fun p => (step p k matrix_left_inverse le_rfl).elim fun _ h => h.2) (fun _ _ => B.complex_exp_ne_zero_torus_fourier_theta_series _) he
      Finset.univ).2.trans ?_
    have w_of_EE_identity : (1 : ℝ) ≤ (Y : ℝ) + 2 := by linarith [Y.cast_nonneg (α := ℝ)]
    have w_of_WEx_identity : (A : ℝ) ≤ ((Y : ℝ) + 2) ^ A := by
      exact_mod_cast A.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ Y + 2) A)
    have W_cubed_zero := one_le_pow₀ (n := a) w_of_EE_identity
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right w_of_WEx_identity (by positivity)).trans
      ((pow_add _ A a).ge.trans (pow_le_pow_right₀ w_of_EE_identity (Nat.le_add_left _ _)))) (by linarith))
    have W_Ex_zero_if_EE_eigen := h_annihilator_2.trans (mul_le_mul_of_nonneg_left (one_point_to_pair_snd.trans pr) (Nat.cast_nonneg _))
    rw [cr_applied, eA]
    rw [← mul_assoc, ← Nat.cast_mul] at W_Ex_zero_if_EE_eigen
    generalize Fintype.card (coefficient_sum_type g₁ r M) * Fintype.card (coefficient_sum_type (g₀ + g₁) r M) = q at W_Ex_zero_if_EE_eigen ⊢
    generalize r * r = ρ
    push_cast
    generalize ((Y : ℝ) + 2) ^ a = w at W_cubed_zero ⊢
    have h_val_eq_max : minimal_height_height_bounds_and_theta_series_approximation (scaling_factor_existence (co M T)) + 1 ≤ ((q : ℝ) + 1) * (minimal_height_height_bounds_and_theta_series_approximation (co M (combine_tori T₀ T₁)) + 1) := by
      nlinarith [q.cast_nonneg (α := ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left h_val_eq_max (mul_nonneg (ρ.cast_nonneg (α := ℝ)) (zero_le_one.trans W_cubed_zero)),
      mul_le_mul_of_nonneg_right W_cubed_zero z0]
end theta_series_lie_algebra.homogeneous_limit_heights
end
