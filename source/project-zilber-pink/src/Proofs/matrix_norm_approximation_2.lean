import Mathlib
import Proofs.nonarchimedean_matrix_bounds

set_option autoImplicit false

namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix

theorem matrix_norm_monotone_weight_decomposition_proximity {n : ℕ} {K : Type} [Field K] {v : Val K} {r r' : ℝ} {A : Matrix (Fin n) (Fin n) K}
    (h : lifting_condition_integrality_embedding_bounded v r A) (hr : r ≤ r') : lifting_condition_integrality_embedding_bounded v r' A := fun i j => (h i j).trans hr

theorem p_adic_norm_lower_bound {l : ℕ} [Fact l.Prime] (m : ℕ) (h3 : l = 3 → 0 < m) : ((l : ℝ) ^ m)⁻¹ ≤ ‖(3 : ℚ_[l])‖ := by
  have l_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  by_cases hl : l = 3
  · subst hl
    have hm := h3 rfl
    have e : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
      have := Padic.norm_p (p := 3)
      simpa using this
    rw [e]
    push_cast
    exact inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) hm.ne')
  · have hnd : ¬ ((l : ℤ) ∣ 3) := by
      intro hd
      have : l ∣ 3 := by exact_mod_cast hd
      rcases (Nat.dvd_prime Nat.prime_three).1 this with h | h
      · exact (Fact.out : l.Prime).one_lt.ne' h
      · exact hl h
    have h1 : ¬ ‖((3 : ℤ) : ℚ_[l])‖ < 1 := fun h => hnd (Padic.norm_intCast_lt_one_iff.1 h)
    have h2 : (1 : ℝ) ≤ ‖(3 : ℚ_[l])‖ := by
      push_cast at h1
      exact not_lt.1 h1
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ l_ne_one)).trans h2

theorem lattice_function_monotone_weight_decomposition_proximity {n : ℕ} (L : structure_alt_jac n) {l : ℕ} [Fact l.Prime] {r r' : ℝ} (h : |r| ≤ |r'|) :
    bounded_kernel_set L (p_adic_val l) r ≤ bounded_kernel_set L (p_adic_val l) r' := by
  intro g hg
  obtain ⟨hG, hu⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨⟨a1, a2⟩, ⟨bound_iterated, k_leq_R_bound⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
  exact Subgroup.mem_inf.2 ⟨hG, (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, matrix_norm_monotone_weight_decomposition_proximity a2 h⟩, ⟨bound_iterated, matrix_norm_monotone_weight_decomposition_proximity k_leq_R_bound h⟩⟩⟩

theorem conjugation_norm_bound_weight_decomposition_proximity {n l : ℕ} [Fact l.Prime] (m : ℕ) (r : ℝ) (k t : GL (Fin n) ℚ_[l])
    (hk : lifting_condition_integrality_embedding_bounded (p_adic_val l) |r| (k.1 - 1)) (ht : shift_le_out (p_adic_val l) ((l : ℝ) ^ m) t) :
    lifting_condition_integrality_embedding_bounded (p_adic_val l) ((l : ℝ) ^ m * |r| * (l : ℝ) ^ m) ((t⁻¹ * k * t).1 - 1) := by
  have e : (t⁻¹ * k * t).1 - 1 = (t⁻¹).1 * (k.1 - 1) * t.1 := by
    rw [mul_sub, sub_mul, mul_one, Units.inv_mul, Units.val_mul, Units.val_mul]
  rw [e]
  exact (ht.2.mul hk (by positivity) (abs_nonneg r)).mul ht.1 (by positivity) (by positivity)

theorem conjugate_in_lattice {n : ℕ} (L : structure_alt_jac n) {l : ℕ} [Fact l.Prime] (m : ℕ) (h3 : l = 3 → 0 < m)
    (k t : GL (Fin n) ℚ_[l]) (hk : k ∈ bounded_kernel_set L (p_adic_val l) ((l : ℝ) ^ (3 * m))⁻¹) (g_le_t : t ∈ G L ℚ_[l])
    (ht : shift_le_out (p_adic_val l) ((l : ℝ) ^ m) t) : t⁻¹ * k * t ∈ base_case_prop L l := by
  have h_last_bound_4 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have l_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have val : (l : ℝ) ^ m * |((l : ℝ) ^ (3 * m))⁻¹| * (l : ℝ) ^ m = ((l : ℝ) ^ m)⁻¹ := by
    rw [abs_of_nonneg (by positivity), show 3 * m = m + m + m by ring, pow_add, pow_add]
    have : (0 : ℝ) < (l : ℝ) ^ m := by positivity
    field_simp
  have base : ∀ k' ∈ bounded_kernel_set L (p_adic_val l) ((l : ℝ) ^ (3 * m))⁻¹,
      lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 (t⁻¹ * k' * t).1 ∧ lifting_condition_integrality_embedding_bounded (p_adic_val l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * k' * t).1 - 1) := by
    intro k' hk'
    obtain ⟨_, hu⟩ := Subgroup.mem_inf.1 hk'
    obtain ⟨⟨_, a2⟩, _⟩ := (Submonoid.mem_units_iff _ _).1 hu
    have b := conjugation_norm_bound_weight_decomposition_proximity m _ k' t a2 ht
    rw [val] at b
    have b' : lifting_condition_integrality_embedding_bounded (p_adic_val l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * k' * t).1 - 1) :=
      matrix_norm_monotone_weight_decomposition_proximity b (by rw [abs_of_nonneg (norm_nonneg _)]; exact p_adic_norm_lower_bound m h3)
    refine ⟨?_, b'⟩
    have : (t⁻¹ * k' * t).1 = 1 + ((t⁻¹ * k' * t).1 - 1) := by abel
    rw [this]
    exact lifting_condition_integrality_embedding_bounded.add identity_matrix_degree_zero (matrix_norm_monotone_weight_decomposition_proximity b (inv_le_one_of_one_le₀ (one_le_pow₀ l_ne_one)))
  have h_alg_map_mem : k ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hk).1
  refine Subgroup.mem_inf.2 ⟨(G L ℚ_[l]).mul_mem ((G L ℚ_[l]).mul_mem ((G L ℚ_[l]).inv_mem g_le_t) h_alg_map_mem) g_le_t,
    (Submonoid.mem_units_iff _ _).2 ⟨base k hk, ?_⟩⟩
  rw [show (t⁻¹ * k * t)⁻¹ = t⁻¹ * k⁻¹ * t by group]
  exact base k⁻¹ ((bounded_kernel_set L (p_adic_val l) _).inv_mem hk)

theorem local_approximation_property_holds : base_case_congruence_lift := by
  intro n L l _ δ w t e m ht hb h3
  have h_last_bound_4 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have l_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have g_le_t : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 ht).1
  have i_two_ge_one : ((l : ℝ) ^ (3 * m))⁻¹ ≤ ((l : ℝ) ^ m)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ l_ne_one (by omega))
  have a3 : |((l : ℝ) ^ (3 * m))⁻¹| ≤ |‖(3 : ℚ_[l])‖| := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact i_two_ge_one.trans (p_adic_norm_lower_bound m h3)
  have a1 : |((l : ℝ) ^ m)⁻¹| ≤ |‖(3 : ℚ_[l])‖| := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact p_adic_norm_lower_bound m h3
  refine ⟨⟨le_rfl, lattice_function_monotone_weight_decomposition_proximity L a3, lattice_function_monotone_weight_decomposition_proximity L a1, g_le_t, hb⟩, ?_, ?_⟩
  · refine ⟨{(QuotientGroup.mk (1 : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ base_case_prop L l)}, (Finset.card_singleton _).le, ?_, ?_⟩
    · intro k hk o ho
      rw [Finset.mem_singleton] at ho ⊢
      subst ho
      rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
      simpa using (base_case_prop L l).inv_mem (Subgroup.mem_inf.1 hk).1
    · intro k hk
      have c := conjugate_in_lattice L m h3 k t hk g_le_t hb
      refine ⟨t, ht, ?_, 1, (unipotent_radical_subgroup L ℚ_[l]).one_mem, by simpa using c⟩
      rw [Finset.mem_singleton, QuotientGroup.eq]
      simpa using (base_case_prop L l).inv_mem c
  · refine ⟨{1}, Finset.card_singleton _, ?_⟩
    intro k hk
    rw [Finset.mem_singleton] at hk
    subst hk
    refine ⟨(bounded_kernel_set L (p_adic_val l) _).one_mem, ⟨1, (unipotent_radical_subgroup L ℚ_[l]).one_mem, by simp⟩, ?_⟩
    intro k' hk' _ _ _ _
    rw [Finset.mem_singleton] at hk'
    exact hk'.symm

end almost_complex_lattice_automorphic.weight_decomposition_proximity
