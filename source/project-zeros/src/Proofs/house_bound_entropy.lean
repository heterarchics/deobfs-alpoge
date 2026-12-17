module
public import Proofs.evaluation_subspace_matrix
public import Proofs.upper_triangular_power_product
public import Proofs.house_bound_infrastructure
public import Proofs.block_diag_resultant
public import Proofs.uniform_house_bound
public import Proofs.height_map_lower_bound
public import Proofs.basis_matrix_lift_properties
public import Proofs.house_bound_coefficients

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field normed_smul_metric_space

namespace house_bound_transfer

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem injective_mulVec_over_ring_of_int {κ ι : Type} [Fintype ι] {t : Matrix κ ι (𝓞 L)}
    (ht : Function.Injective (toF t : Matrix κ ι L).mulVec) : Function.Injective t.mulVec := by
  intro x y hxy
  have hinj : Function.Injective (algebraMap (𝓞 L) L) := FaithfulSMul.algebraMap_injective (𝓞 L) L
  have key : ∀ w : ι → 𝓞 L, (toF t : Matrix κ ι L).mulVec (fun i => algebraMap (𝓞 L) L (w i)) =
      fun j => algebraMap (𝓞 L) L (t.mulVec w j) := by
    intro w
    funext j
    exact (RingHom.map_mulVec (algebraMap (𝓞 L) L) t w j).symm
  have h2 : (fun j => algebraMap (𝓞 L) L (t.mulVec x j)) = fun j => algebraMap (𝓞 L) L (t.mulVec y j) := by
    rw [hxy]
  have h1 := ht ((key x).trans (h2.trans (key y).symm))
  funext i
  exact hinj (congrFun h1 i)

theorem exists_uniform_house_bound_constant : ∃ A : ℝ, 1 ≤ A ∧ ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (g : Matrix κ' κ (𝓞 L))
    (X : ℝ), (∀ i j, NumberField.house ((g i j : 𝓞 L) : L) ≤ X) → matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (basis_matrix_lift h.ω g)) (A * X) := by
  obtain ⟨c0, hc0, hypothesis_name_2⟩ := coefficients_bounded_by_house h.ω
  set S : ℝ := ∑ d, NumberField.house ((h.ω d : 𝓞 L) : L) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun d _ => NumberField.house_nonneg _
  refine ⟨c0 * S + 1, by nlinarith [mul_nonneg hc0 hS0], ?_⟩
  intro κ κ' _ _ g X hX p q
  show |(((h.ω.repr (g p.1 q.1 * h.ω q.2) p.2 : ℤ) : ℚ) : ℝ)| ≤ _
  rw [Rat.cast_intCast]
  refine (hypothesis_name_2 _ _).trans ?_
  have h_log_height_nonneg_4 : 0 ≤ X := (NumberField.house_nonneg _).trans (hX p.1 q.1)
  have hw : NumberField.house ((h.ω q.2 : 𝓞 L) : L) ≤ S :=
    Finset.single_le_sum (f := fun d => NumberField.house ((h.ω d : 𝓞 L) : L))
      (fun d _ => NumberField.house_nonneg _) (Finset.mem_univ q.2)
  have hm : NumberField.house (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ X * S := by
    have hmul : (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) = ((g p.1 q.1 : 𝓞 L) : L) * ((h.ω q.2 : 𝓞 L) : L) := by
      push_cast; rfl
    rw [hmul]
    exact (NumberField.house_mul_le _ _).trans (mul_le_mul (hX p.1 q.1) hw (NumberField.house_nonneg _) h_log_height_nonneg_4)
  calc c0 * NumberField.house (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ c0 * (X * S) :=
        mul_le_mul_of_nonneg_left hm hc0
    _ ≤ (c0 * S + 1) * X := by nlinarith [mul_nonneg hc0 hS0]

theorem norm_bound_mono {κ κ' : Type} {t : Matrix κ' κ ℚ} {N N' : ℝ} (ht : matrix_bounded_by_entropy_decomposition_determinant t N) (hN : N ≤ N') :
    matrix_bounded_by_entropy_decomposition_determinant t N' := fun i j => (ht i j).trans hN

theorem ceiling_power_log_bound {A K : ℝ} (hA : 1 ≤ A) (hK : 1 ≤ K) (k b : ℕ) (hb : 1 ≤ b) :
    1 ≤ ⌈A * K ^ matrix_dim k b⌉₊ ∧
      Real.log (⌈A * K ^ matrix_dim k b⌉₊ : ℝ) ≤ (Real.log (2 * A) + 2 * k * Real.log K) * b := by
  have h_eta_2 : 1 ≤ K ^ matrix_dim k b := one_le_pow₀ hK
  have hY : 1 ≤ A * K ^ matrix_dim k b := by nlinarith
  have hc : A * K ^ matrix_dim k b ≤ (⌈A * K ^ matrix_dim k b⌉₊ : ℝ) := Nat.le_ceil _
  refine ⟨Nat.one_le_cast.mp (hY.trans hc), ?_⟩
  have hlt : (⌈A * K ^ matrix_dim k b⌉₊ : ℝ) < A * K ^ matrix_dim k b + 1 := Nat.ceil_lt_add_one (by linarith)
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : Real.log (⌈A * K ^ matrix_dim k b⌉₊ : ℝ) ≤ Real.log (2 * A * K ^ matrix_dim k b) :=
    Real.log_le_log (by linarith) (by nlinarith)
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h1
  have h_remainder_12 : ((matrix_dim k b : ℕ) : ℝ) = 2 * k * b := by simp [matrix_dim]
  rw [h_remainder_12] at h1
  have inverse_in_a_prime : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
  have h_main_goal : 0 ≤ Real.log K := Real.log_nonneg hK
  have h3 := mul_le_mul_of_nonneg_left hb' inverse_in_a_prime
  nlinarith

theorem log_inequality {k b n1 composite_ceil d : ℕ} (hn : n1 + 2 * composite_ceil = 6 * k * b) (hd : 1 ≤ d) (hb : 1 ≤ b) :
    3 * entropy_bound_m (n1 + 2 * composite_ceil) + 3 * ((n1 : ℝ) + 2 * (composite_ceil : ℝ)) * Real.log d ≤
      18 * k * (1 + (Real.log (6 * (k + 1)) + Real.log d) / Real.log 2) * b * Real.log (2 * b) := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos one_lt_two
  have log_two_le : Real.log 2 ≤ Real.log (2 * b) := Real.log_le_log (by norm_num) (by linarith)
  have h_log_nonneg_49 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hlk : 0 ≤ Real.log (6 * (k + 1)) := Real.log_nonneg (by linarith)
  have hnR : ((n1 : ℝ) + 2 * (composite_ceil : ℝ)) = 6 * k * b := by exact_mod_cast hn
  set S := Real.log (6 * (k + 1)) + Real.log d with h_s_def_2
  have hS : 0 ≤ S := add_nonneg hlk h_log_nonneg_49
  have h0 : (0 : ℝ) ≤ 6 * k * b := by positivity
  have filter_eval_clear_denominator : entropy_bound_m (n1 + 2 * composite_ceil) ≤ 6 * k * b * (Real.log (2 * b) + Real.log (6 * (k + 1))) := by
    unfold entropy_bound_m
    rw [hn]
    push_cast
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have h_k_le_d : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h1 : Real.log (2 * (6 * k    * b)) ≤ Real.log (2 * b) + Real.log (6 * (k + 1)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) (by nlinarith)
      exact mul_le_mul_of_nonneg_left   h1 h0
  have fraction_surj : S ≤ S / Real.log 2 * Real.log (2 * b) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ linear_le_tower]
    exact mul_le_mul_of_nonneg_left log_two_le hS
  calc 3 * entropy_bound_m (n1 + 2 * composite_ceil) + 3 * ((n1 : ℝ) + 2 * (composite_ceil : ℝ)) * Real.log d
      ≤ 3 * (6 * k * b * (Real.log (2 * b) + Real.log (6 * (k + 1)))) + 3 * (6 * k * b) * Real.log d := by
        rw [hnR]; linarith
    _ = 18 * k * b * (Real.log (2 * b) + S) := by rw [h_s_def_2]; ring
    _ ≤ 18 * k * b * (Real.log (2 * b) + S / Real.log 2 * Real.log (2 * b)) := by
        have : (0 : ℝ) ≤ 18 * k * b := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
    _ = _ := by ring

theorem submodule_map_smul_eq_map {ι κ : Type} [Fintype ι] [Fintype κ] {c : L} (hc : c ≠ 0) (t : Matrix κ ι L)
    (X : h.W.M.Sub ι) : matroid_structure_entropy_decomposition_determinant_4.Sub.map (c • t) X = matroid_structure_entropy_decomposition_determinant_4.Sub.map t X := by
  apply Subtype.ext
  ext y
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c • x, X.1.smul_mem c hx, by rw [entropy_decomposition_determinant.matrix_vec_mul_smul, map_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨c⁻¹ • x, X.1.smul_mem _ hx, ?_⟩
    rw [entropy_decomposition_determinant.matrix_vec_mul_smul, map_smul, _root_.smul_smul, mul_inv_cancel₀ hc, _root_.one_smul]

end house_bound_transfer

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem lower_bound_with_correction (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.matrix_family_structure k), E.H ≤ H → E.twisted_all_steps_in_complement (0, 1) → ∀ b : ℕ, 1 ≤ b →
    ∀ z u : Fin k → h.W.M.F, h.W.sub_module_closure_inductive (evaluation_subspace h z b) → h.W.sub_module_closure_inductive (evaluation_subspace h u b) →
      subspace_measure_difference h E u b - C * b * ((finite_strict_complete_distance.is_pow_of_succ (evaluation_subspace h z b) - finite_strict_complete_distance.is_pow_of_succ (evaluation_subspace h z b ⊓ evaluation_subspace h u b)) +
          (finite_strict_complete_distance.is_pow_of_succ (evaluation_subspace h u b) - finite_strict_complete_distance.is_pow_of_succ (evaluation_subspace h z b ⊓ evaluation_subspace h u b))) - C * b * Real.log (2 * b) ≤
        subspace_measure_difference h E z b := by
  classical
  obtain ⟨carlson_lucks_ideal, quotient_group_bound, hpp⟩ := house_bound_with_inverse_matrix (h := h) k H
  obtain ⟨Cb, range_bdd_above, h_place_height⟩ := house_bound_coefficients.exists_uniform_house_bound h k H
  obtain ⟨A, hA, hnorm⟩ := house_bound_transfer.exists_uniform_house_bound_constant h
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_alg_indep_apply : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hK2 : 1 ≤ 2 * (2 * (H : ℝ) + 1) * Cb := by nlinarith
  obtain ⟨c1, hc1, l_ne_one⟩ : ∃ c1 : ℝ, 0 ≤ c1 ∧ ∀ b : ℕ, 1 ≤ b →
      1 ≤ ⌈A * carlson_lucks_ideal ^ matrix_dim k b⌉₊ ∧ Real.log (⌈A * carlson_lucks_ideal ^ matrix_dim k b⌉₊ : ℝ) ≤ c1 * b :=
    ⟨Real.log (2 * A) + 2 * k * Real.log carlson_lucks_ideal,
      add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by positivity) (Real.log_nonneg quotient_group_bound)),
      fun b hb => house_bound_transfer.ceiling_power_log_bound hA quotient_group_bound k b hb⟩
  obtain ⟨c2, norm_inv_two_complex_le_one, linear_le_tower⟩ : ∃ c2 : ℝ, 0 ≤ c2 ∧ ∀ b : ℕ, 1 ≤ b →
      1 ≤ ⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ matrix_dim k b⌉₊ ∧
        Real.log (⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ matrix_dim k b⌉₊ : ℝ) ≤ c2 * b :=
    ⟨Real.log (2 * A) + 2 * k * Real.log (2 * (2 * (H : ℝ) + 1) * Cb),
      add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by positivity) (Real.log_nonneg hK2)),
      fun b hb => house_bound_transfer.ceiling_power_log_bound hA hK2 k b hb⟩
  have hd : 1 ≤ Fintype.card h.D := by
    have kernel_nonzero_2 : Nonempty h.D := h.ω.index_nonempty
    exact Fintype.card_pos
  obtain ⟨C_normalized, index_membership, hm⟩ : ∃ C_normalized : ℝ, 0 ≤ C_normalized ∧ ∀ b n1 composite_ceil : ℕ, n1 + 2 * composite_ceil = 6 * k * b → 1 ≤ b →
      3 * entropy_bound_m (n1 + 2 * composite_ceil) + 3 * ((n1 : ℝ) + 2 * (composite_ceil : ℝ)) * Real.log (Fintype.card h.D) ≤
        C_normalized * b * Real.log (2 * b) := by
    have linear_le_tower : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hS : 0 ≤ (Real.log (6 * (k + 1)) + Real.log (Fintype.card h.D)) / Real.log 2 :=
      div_nonneg (add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by exact_mod_cast hd))) linear_le_tower.le
    exact ⟨18 * k * (1 + (Real.log (6 * (k + 1)) + Real.log (Fintype.card h.D)) / Real.log 2),
      by positivity, fun b n1 composite_ceil hn hb => house_bound_transfer.log_inequality hn hd hb⟩
  refine ⟨c1 + c2 + 2 * C_normalized, by positivity, ?_⟩
  intro E morphism_point h₀ b hb z u hz hu
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have corollary_Q : (0 : ℝ) ≤ b := by linarith
  obtain ⟨Q, hQ, log_height_bound_3⟩ := hpp E morphism_point h₀ b
  have hc : ((((theta_element E).coeff 0 : 𝓞 L) : L) ^ matrix_dim k b) ≠ 0 := pow_ne_zero _ (block_diagonal_resultant.coeff_zero_nonzero_block_diagonal_resultant E h₀)
  have h_intro_var_7 : Function.Injective (Matrix.mulVec (((toF (swap_limit E b) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L) * (toF (dual_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin k × Fin (2 * b)) L))) := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact block_diagonal_resultant.matrix_product_det_nonzero E b
  have h_matrix_product : (toF (swap_limit E b) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L) * (toF (power_product_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin (matrix_dim k b)) L) * (toF Q : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L) =
      ((((theta_element E).coeff 0 : 𝓞 L) : L) ^ matrix_dim k b) • ((toF (swap_limit E b) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L) *
        (toF (dual_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L)) := by
    rw [Matrix.mul_assoc, show (toF (power_product_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin (matrix_dim k b)) L) *
        (toF Q : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L) =
        ((((theta_element E).coeff 0 : 𝓞 L) : L) ^ matrix_dim k b) • (toF (dual_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L) from hQ,
      Matrix.mul_smul]
  have mul_vec_injective : Function.Injective (toF Q : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L).mulVec := by
    intro x y hxy
    apply h_intro_var_7
    have h1 := congrArg (fun w => Matrix.mulVec (((toF (swap_limit E b) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L) * (toF (power_product_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin (matrix_dim k b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L)) w) hxy
    simp only [Matrix.mulVec_mulVec, h_matrix_product, Matrix.smul_mulVec] at h1
    exact smul_right_injective _ hc h1
  have h_mul_vec_injective : Function.Injective (Matrix.mulVec (((toF (swap_limit E b) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L) * (toF (power_product_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin (matrix_dim k b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L))) := by
    intro x y hxy
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
    exact toF_matrix_mulVec_injective (h := h) E h₀ b (mulvec_injective_evaluation_subspace (h := h) E b hxy)
  have h_to_f_eq : (toF (swap_limit E b * power_product_matrix E b) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L) =
      (toF (swap_limit E b) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L) * (toF (power_product_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin (matrix_dim k b)) L) := Matrix.map_mul
  have h_injective_2 := injective_mulVec_preserved_under_map h.ω (house_bound_transfer.injective_mulVec_over_ring_of_int mul_vec_injective)
  have inj_on_pt := injective_mulVec_preserved_under_map h.ω
    (house_bound_transfer.injective_mulVec_over_ring_of_int (t := swap_limit E b * power_product_matrix E b) (by rw [h_to_f_eq]; exact h_mul_vec_injective))
  obtain ⟨hN1, h_log_nonneg_26⟩ := l_ne_one b hb
  have exp_norm_squared_eq_one : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (basis_matrix_lift h.ω Q)) ((⌈A * carlson_lucks_ideal ^ matrix_dim k b⌉₊ : ℕ) : ℝ) :=
    house_bound_transfer.norm_bound_mono (hnorm Q (carlson_lucks_ideal ^ matrix_dim k b) log_height_bound_3) (Nat.le_ceil _)
  have h_house_bound_3 : ∀ i j, NumberField.house (((swap_limit E b * power_product_matrix E b) i j : 𝓞 L) : L) ≤
      (2 * (2 * (H : ℝ) + 1) * Cb) ^ matrix_dim k b := by
    intro i j
    rw [Matrix.mul_apply]
    push_cast
    refine (NumberField.house_sum_le_sum_house _ _).trans ?_
    have log_height_bound : ∀ m, NumberField.house (((swap_limit E b i m : 𝓞 L) : L) * ((power_product_matrix E b m j : 𝓞 L) : L)) ≤
        (2 * (H : ℝ) + 1) ^ matrix_dim k b * Cb ^ matrix_dim k b := by
      intro m
      refine (NumberField.house_mul_le _ _).trans (mul_le_mul ?_ (h_place_height E morphism_point b m j) (NumberField.house_nonneg _)
        (by positivity))
      refine (house_bound_evaluation_subspace_2 (h := h) E b i m).trans (pow_le_pow_left₀ (by positivity) ?_ _)
      have : (E.H : ℝ) ≤ H := by exact_mod_cast morphism_point
      linarith
    refine (Finset.sum_le_sum fun m _ => log_height_bound m).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : ((matrix_dim k b : ℕ) : ℝ) ≤ 2 ^ matrix_dim k b := by exact_mod_cast (Nat.lt_two_pow_self (n := matrix_dim k b)).le
    have h_pow_nonneg_6 : 0 ≤ Cb ^ matrix_dim k b := pow_nonneg (by linarith) _
    calc ((matrix_dim k b : ℕ) : ℝ) * ((2 * (H : ℝ) + 1) ^ matrix_dim k b * Cb ^ matrix_dim k b)
        ≤ 2 ^ matrix_dim k b * ((2 * (H : ℝ) + 1) ^ matrix_dim k b * Cb ^ matrix_dim k b) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg (by positivity) h_pow_nonneg_6)
      _ = (2 * (2 * (H : ℝ) + 1) * Cb) ^ matrix_dim k b := by rw [mul_pow, mul_pow]; ring
  obtain ⟨hN2, h_log_two_nonneg⟩ := linear_le_tower b hb
  have h_det_bound_5 : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (basis_matrix_lift h.ω (swap_limit E b * power_product_matrix E b)))
      ((⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ matrix_dim k b⌉₊ : ℕ) : ℝ) :=
    house_bound_transfer.norm_bound_mono (hnorm _ _ h_house_bound_3) (Nat.le_ceil _)
  have h_sup_w_pos : h.W.sub_module_closure_inductive (evaluation_subspace h z b ⊓ evaluation_subspace h u b) := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.inf hz hu
  have sub_map_eq := sub_map_Q_equals (h := h) E h₀ z b Q hc hQ
  have h_ring_hom_eval := sub_map_Q_equals (h := h) E h₀ u b Q hc hQ
  have h_unipotent_radical_subgroup : h.W.sub_module_closure_inductive (full_subspace h E u b) := by rw [← h_ring_hom_eval]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ hu
  have le_maximal : h.W.sub_module_closure_inductive (matroid_structure_entropy_decomposition_determinant_4.Sub.map (toF Q) (evaluation_subspace h z b ⊓ evaluation_subspace h u b)) := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ h_sup_w_pos
  have h_card_sum : matroid_structure_entropy_decomposition_determinant_4.Sub.map (toF Q) (evaluation_subspace h z b ⊓ evaluation_subspace h u b) ≤ full_subspace h E u b := by
    rw [← h_ring_hom_eval]; exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_right
  have s1 := Ext.height_map_lower_bound h.toExt hz h_sup_w_pos inf_le_left Q h_injective_2 hN1 exp_norm_squared_eq_one
  have s2 := Ext.height_map_lower_bound h.toExt h_unipotent_radical_subgroup le_maximal h_card_sum (swap_limit E b * power_product_matrix E b) inj_on_pt hN2 h_det_bound_5
  have v_le_bound_expr : ∀ X : h.W.M.Sub (Fin k × Fin (2 * b)),
      matroid_structure_entropy_decomposition_determinant_4.Sub.map ((toF (swap_limit E b) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L) *
        (toF (dual_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L)) X ≤ X →
      (matroid_structure_entropy_decomposition_determinant_4.Sub.map (toF Q) X).map (toF (swap_limit E b * power_product_matrix E b)) = X := by
    intro X hX
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, h_to_f_eq, h_matrix_product, house_bound_transfer.submodule_map_smul_eq_map h hc]
    exact block_diagonal_resultant.submodule_map_eq_of_det_ne_zero (block_diagonal_resultant.matrix_product_det_nonzero E b) hX
  have h_map_result : matroid_structure_entropy_decomposition_determinant_4.Sub.map ((toF (swap_limit E b) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L) *
      (toF (dual_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L)) (evaluation_subspace h z b ⊓ evaluation_subspace h u b) ≤
        evaluation_subspace h z b ⊓ evaluation_subspace h u b :=
    le_inf ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_left).trans (block_diagonal_resultant.matrix_product_submodule_le E z b))
      ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_right).trans (block_diagonal_resultant.matrix_product_submodule_le E u b))
  rw [← h_ring_hom_eval, v_le_bound_expr _ (block_diagonal_resultant.matrix_product_submodule_le E u b), v_le_bound_expr _ h_map_result] at s2
  have hmono := (finite_strict_complete_distance.val_strictMono_x (M := h.W.M) (ι := Fin k × Fin (2 * b))).monotone
  have imaginary_part_inequality : 0 ≤ finite_strict_complete_distance.is_pow_of_succ (evaluation_subspace h z b) - finite_strict_complete_distance.is_pow_of_succ (evaluation_subspace h z b ⊓ evaluation_subspace h u b) := sub_nonneg.2 (hmono inf_le_left)
  have main_implication_one_holds_number_theoretic_transfer : 0 ≤ finite_strict_complete_distance.is_pow_of_succ (evaluation_subspace h u b) - finite_strict_complete_distance.is_pow_of_succ (evaluation_subspace h z b ⊓ evaluation_subspace h u b) := sub_nonneg.2 (hmono inf_le_right)
  have h_monotone_4 := (finite_strict_complete_distance.val_strictMono_x (M := h.W.M) (ι := Fin (matrix_dim k b))).monotone
  have h_per_vertex_budget : 0 ≤ finite_strict_complete_distance.is_pow_of_succ (matroid_structure_entropy_decomposition_determinant_4.Sub.map (toF Q) (evaluation_subspace h u b)) - finite_strict_complete_distance.is_pow_of_succ (matroid_structure_entropy_decomposition_determinant_4.Sub.map (toF Q) (evaluation_subspace h z b ⊓ evaluation_subspace h u b)) :=
    sub_nonneg.2 (h_monotone_4 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_right))
  have h_log_cubed_bound_4 : finite_strict_complete_distance.is_pow_of_succ (matroid_structure_entropy_decomposition_determinant_4.Sub.map (toF Q) (evaluation_subspace h u b)) - finite_strict_complete_distance.is_pow_of_succ (matroid_structure_entropy_decomposition_determinant_4.Sub.map (toF Q) (evaluation_subspace h z b ⊓ evaluation_subspace h u b)) ≤
      finite_strict_complete_distance.is_pow_of_succ (evaluation_subspace h u b) - finite_strict_complete_distance.is_pow_of_succ (evaluation_subspace h z b ⊓ evaluation_subspace h u b) := by
    have e1 := finite_strict_complete_distance.rank_map_decomposition (toF Q : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L) (evaluation_subspace h u b)
    have e2 := finite_strict_complete_distance.rank_map_decomposition (toF Q : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L) (evaluation_subspace h z b ⊓ evaluation_subspace h u b)
    have eval_rename_sum_inr_eq_aeval_map := hmono (inf_le_inf_right (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (toF Q : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L) ⊥)
      (inf_le_right : evaluation_subspace h z b ⊓ evaluation_subspace h u b ≤ evaluation_subspace h u b))
    linarith
  have hn1 : Fintype.card (Fin k × Fin (2 * b)) + 2 * Fintype.card (Fin (matrix_dim k b)) = 6 * k * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, matrix_dim]; ring
  have hn2 : Fintype.card (Fin (matrix_dim k b)) + 2 * Fintype.card (Fin k × Fin (2 * b)) = 6 * k * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, matrix_dim]; ring
  have m1 := hm b _ _ hn1 hb
  have double_poly_map := hm b _ _ hn2 hb
  have hL : 0 ≤ Real.log (2 * b) := Real.log_nonneg (by linarith)
  have tower_le_l : 0 ≤ Real.log (⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ matrix_dim k b⌉₊ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hN2)
  have p1 := mul_le_mul_of_nonneg_left h_log_nonneg_26 imaginary_part_inequality
  have p2 := mul_le_mul_of_nonneg_right h_log_cubed_bound_4 tower_le_l
  have two_pow_le_ack_three := mul_le_mul_of_nonneg_left h_log_two_nonneg main_implication_one_holds_number_theoretic_transfer
  have q_bracket_bound := mul_nonneg (mul_nonneg hc1 corollary_Q) main_implication_one_holds_number_theoretic_transfer
  have pm_identity := mul_nonneg (mul_nonneg norm_inv_two_complex_le_one corollary_Q) imaginary_part_inequality
  have ev_negation_identity := mul_nonneg (mul_nonneg index_membership corollary_Q) imaginary_part_inequality
  have four_arg_typed_product := mul_nonneg (mul_nonneg index_membership corollary_Q) main_implication_one_holds_number_theoretic_transfer
  have field_extension_rational_function_closure := mul_nonneg (mul_nonneg hc1 corollary_Q) hL
  have pointwise_has_witness := mul_nonneg (mul_nonneg norm_inv_two_complex_le_one corollary_Q) hL
  unfold subspace_measure_difference
  rw [← sub_map_eq, ← h_ring_hom_eval]
  linarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2
