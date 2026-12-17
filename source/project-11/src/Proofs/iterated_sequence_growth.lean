import Proofs.diophantine_elimination
import Proofs.diophantine_approximation_dichotomy

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.iterated_sequence_growth
open bounded_height_framework bounded_height_framework.V MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

def iterated_inequality_sequence (A : ℕ) : ℕ → ℕ
  | 0 => A
  | j + 1 => auxiliary_degree_parameter_def A (iterated_inequality_sequence A j) + 2

def tower_sequence_iterated_sequence_growth (m c : ℕ) : ℕ → ℕ
  | 0 => m + 1
  | r + 1 => (2 * tower_sequence_iterated_sequence_growth m c r + 2) ^ c

theorem f_lower_bound (A L : ℕ) : L + 3 ≤ auxiliary_degree_parameter_def A L := by
  unfold auxiliary_degree_parameter_def witt_vector_height_assembly.hensel_lift_transcendence.threshold_parameter
  have h : 0 < 10 ^ 12 * (2 ^ (4 * A + 4) + 1) ^ 3 * 1 := by positivity
  calc L + 3 = 1 * (L + 2 + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

theorem f_upper_bound (A L : ℕ) : auxiliary_degree_parameter_def A L + 5 ≤ 2 ^ (12 * A + 56) * (L + 3) := by
  unfold auxiliary_degree_parameter_def witt_vector_height_assembly.hensel_lift_transcendence.threshold_parameter
  have e : 2 ^ (12 * A + 56) = 17592186044416 * (2 ^ (4 * A + 4)) ^ 3 := by
    rw [← pow_mul, show (17592186044416 : ℕ) = 2 ^ 44 by norm_num, ← pow_add]
    congr 1
    ring
  rw [e]
  have hP : 1 ≤ 2 ^ (4 * A + 4) := Nat.one_le_two_pow
  generalize 2 ^ (4 * A + 4) = P at hP ⊢
  have h1 : (P + 1) ^ 3 ≤ 8 * P ^ 3 :=
    calc (P + 1) ^ 3 ≤ (2 * P) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * P ^ 3 := by ring
  have h2 : 0 < P ^ 3 * (L + 3) := Nat.mul_pos (pow_pos hP 3) (Nat.succ_pos _)
  have h3 : 10 ^ 12 * (P + 1) ^ 3 * 1 * (L + 2 + 1) ≤ 8000000000000 * (P ^ 3 * (L + 3)) := by
    have h := Nat.mul_le_mul_right (L + 3) (Nat.mul_le_mul_left (10 ^ 12) h1)
    calc _ = 10 ^ 12 * (P + 1) ^ 3 * (L + 3) := by ring
      _ ≤ 10 ^ 12 * (8 * P ^ 3) * (L + 3) := h
      _ = _ := by ring
  have h4 : 17592186044416 * P ^ 3 * (L + 3) = 17592186044416 * (P ^ 3 * (L + 3)) := by ring
  rw [h4]
  generalize 10 ^ 12 * (P + 1) ^ 3 * 1 * (L + 2 + 1) = U at h3 ⊢
  generalize P ^ 3 * (L + 3) = Q at h2 h3 ⊢
  omega

theorem iterated_seq_strictly_increasing (A j : ℕ) : iterated_inequality_sequence A j + 3 ≤ iterated_inequality_sequence A (j + 1) := by
  have h := f_lower_bound A (iterated_inequality_sequence A j)
  simp only [iterated_inequality_sequence]
  omega

theorem iterated_seq_monotone (A : ℕ) : Monotone (iterated_inequality_sequence A) :=
  monotone_nat_of_le_succ fun j => by have := iterated_seq_strictly_increasing A j; omega

theorem iterated_seq_lower_bound_by_A (A j : ℕ) : A ≤ iterated_inequality_sequence A j := iterated_seq_monotone A (Nat.zero_le j)

theorem iterated_seq_exponential_bound (A j : ℕ) : iterated_inequality_sequence A j + 3 ≤ 2 ^ ((12 * A + 56) * j) * (A + 3) := by
  induction j with
  | zero => simp [iterated_inequality_sequence]
  | succ j ih =>
    calc iterated_inequality_sequence A (j + 1) + 3 = auxiliary_degree_parameter_def A (iterated_inequality_sequence A j) + 5 := by simp only [iterated_inequality_sequence]
      _ ≤ 2 ^ (12 * A + 56) * (iterated_inequality_sequence A j + 3) := f_upper_bound A        _
      _ ≤ 2 ^ (12 * A + 56) * (2 ^ ((12 * A + 56) * j) * (A + 3)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem iterated_seq_diagonal_bound (A : ℕ) : iterated_inequality_sequence A A + A + 2 ≤ 2 ^ (100 * (A + 1) ^ 2) := by
  have h1 := iterated_seq_exponential_bound A A
  have h2 : A + 2 < 2 ^ (A + 2) := Nat.lt_two_pow_self
  have h3 : A < 2 ^ A := Nat.lt_two_pow_self
  have h4 : 2 ^ A ≤ 2 ^ ((12 * A + 56) * A + A + 2) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h5 : 2 ^ ((12 * A + 56) * A) * (A + 3) ≤ 2 ^ ((12 * A + 56) * A + A + 2) := by
    rw [add_assoc, pow_add]
    exact Nat.mul_le_mul_left _ h2
  have reduction_coordinate_height_dichotomy : 2 ^ ((12 * A + 56) * A + A + 2) * 2 ≤ 2 ^ (100 * (A + 1) ^ 2) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  have h7 := h1.trans h5
  clear h1 h5
  generalize 2 ^ ((12 * A + 56) * A + A + 2) = P at h4 reduction_coordinate_height_dichotomy h7
  generalize 2 ^ (100 * (A + 1) ^ 2) = Q at reduction_coordinate_height_dichotomy
  generalize 2 ^ A = R at h3 h4
  omega

theorem tower_strictly_exceeds_base (m c : ℕ) (hc : c ≠ 0) : ∀ r, m < tower_sequence_iterated_sequence_growth m c r
  | 0 => Nat.lt_succ_self m
  | r + 1 => (tower_strictly_exceeds_base m c hc r).trans_le
      ((by omega : tower_sequence_iterated_sequence_growth m c r ≤ 2 * tower_sequence_iterated_sequence_growth m c r + 2).trans (Nat.le_self_pow hc _))

theorem power_inequality_4q_le (q c : ℕ) (hc : 2 ≤ c) : 4 * q ≤ (2 * q + 2) ^ c :=
  calc 4 * q ≤ (2 * q + 2) ^ 2 := by nlinarith
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hc

theorem tower_sequence_upper_bound (m c : ℕ) (hc : 1 ≤ c) : ∀ r, tower_sequence_iterated_sequence_growth m c r + 1 ≤
    (m + 2) ^ (3 * c) ^ r
  | 0 => by
    show m + 1 + 1 ≤ (m + 2) ^ (3 * c) ^ 0
    rw [pow_zero, pow_one]
  | r + 1 => by
    have ih := tower_sequence_upper_bound m c hc r
    have e1 : 1 ≤ (3 * c) ^ r := Nat.one_le_pow _ _ (by omega)
    have hY : 2 ≤ m + 2 := by omega
    show (2 * tower_sequence_iterated_sequence_growth m c r + 2) ^ c + 1 ≤ _
    rw [pow_succ (3 * c) r]
    generalize tower_sequence_iterated_sequence_growth m c r = q at ih
    generalize (3 * c) ^ r = e at ih e1
    generalize m + 2 = Y at hY ih
    have a : 2 * q + 2 ≤ Y ^ (e + 1) := by
      rw [pow_succ']
      have := Nat.mul_le_mul_right (Y ^ e) hY
      omega
    have b : (2 * q + 2) ^ c ≤ Y ^ ((e + 1) * c) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left a c
    have p : 1 ≤ (2 * q + 2) ^ c := Nat.one_le_pow _ _ (by omega)
    have d : 2 * Y ^ ((e + 1) * c) ≤ Y ^ ((e + 1) * c + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hY
    have f : Y ^ ((e + 1) * c + 1) ≤ Y ^ (e * (3 * c)) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)
    omega

theorem tower_bound_by_complexity_parameter (A : ℕ) : (3 * 2 ^ 2 ^ iterated_inequality_sequence A A) ^ A ≤ complexity_parameter_variable_elimination_step_group A := by
  have hL := iterated_seq_diagonal_bound A
  have e : complexity_parameter_variable_elimination_step_group A = 2 ^ 2 ^ 2 ^ (100 * (A + 1) ^ 2) := rfl
  rw [e]
  generalize iterated_inequality_sequence A A = L at hL
  generalize 100 * (A + 1) ^ 2 = N at hL
  have h1 : 3 * 2 ^ 2 ^ L ≤ 2 ^ (2 ^ L + 2) := by
    rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
    omega
  have h2 : (2 ^ L + 2) * A ≤ 2 ^ (L + 2 + A) := by
    rw [pow_add, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
    have h := Nat.one_le_two_pow (n := L)
    have hA : A ≤ 2 ^ A := Nat.lt_two_pow_self.le
    generalize 2 ^ L = P at h
    generalize 2 ^ A = Q at hA
    nlinarith [Nat.mul_le_mul (show P + 2 ≤ 4 * P by omega) hA]
  have h3 : L + 2 + A ≤ 2 ^ N := by omega
  calc (3 * 2 ^ 2 ^ L) ^ A ≤ (2 ^ (2 ^ L + 2)) ^ A := Nat.pow_le_pow_left h1 A
    _ = 2 ^ ((2 ^ L + 2) * A) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ (L + 2 + A) := Nat.pow_le_pow_right two_pos h2
    _ ≤ 2 ^ 2 ^ 2 ^ N := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h3)

theorem double_exponential_bound_iterated_sequence_growth (A : ℕ) : 2 ^ 2 ^ iterated_inequality_sequence A A ≤ complexity_parameter_variable_elimination_step_group A := by
  have hL := iterated_seq_diagonal_bound A
  have e : complexity_parameter_variable_elimination_step_group A = 2 ^ 2 ^ 2 ^ (100 * (A + 1) ^ 2) := rfl
  rw [e]
  generalize iterated_inequality_sequence A A = L at hL
  generalize 100 * (A + 1) ^ 2 = N at hL
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

theorem double_exp_inequality {F s : ℕ} (hs : s ≤ F) : (2 ^ 2 ^ F * s + 1 + 1) ^ 2 ≤ 2 ^ 2 ^ (F + 2) := by
  have h1 : s + 2 ≤ 2 ^ 2 ^ F := by
    have a : F < 2 ^ F := Nat.lt_two_pow_self
    have b : 2 ^ F < 2 ^ 2 ^ F := Nat.lt_two_pow_self
    omega
  have e : (2 ^ 2 ^ F * 2 ^ 2 ^ F) ^ 2 = 2 ^ 2 ^ (F + 2) := by
    rw [← pow_add, ← pow_mul]
    congr 1
    rw [pow_add 2 F 2]
    ring
  rw [← e]
  have hK : 1 ≤ 2 ^ 2 ^ F := Nat.one_le_two_pow
  generalize 2 ^ 2 ^ F = K at h1 hK
  exact Nat.pow_le_pow_left (by nlinarith [Nat.mul_le_mul_left K h1]) 2

theorem bounded_poly_degree_monotone_in_bound {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : number_field_height_closure.size_constraints X b P)
    (hX : 1 ≤ X)
    (h_idempotent_eq : X ≤ X') (hb : b ≤ b') : number_field_height_closure.size_constraints X' b' P :=
  ⟨h.1.trans hb, h.2.trans ((Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left h_idempotent_eq b'))⟩

theorem predicate_invariant_under_rename {X b : ℕ} {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ}
    (h : number_field_height_closure.size_constraints X b P) : number_field_height_closure.size_constraints X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have e : mv_polynomial_l1_norm_polynomial_l1_norm_height (rename f P) = mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
    unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
    rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h =>
        Finsupp.mapDomain_injective hf h]
    exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]
  exact (show number_field_height_closure.mv_polynomial_l1_norm_polynomial_l1_norm_height (rename f P) = number_field_height_closure.mv_polynomial_l1_norm_polynomial_l1_norm_height P from e) ▸ h.2

theorem rational_predicate_monotone {X b b' s : ℕ} {u : Fin s → ℚ} (hX : 1 ≤ X) (hb : b ≤ b')
    (h : number_field_height_closure.exists_bounded_vanishing_polynomial_algebraic_height_bounds_5 X b u) : number_field_height_closure.exists_bounded_vanishing_polynomial_algebraic_height_bounds_5 X b' u := by
  obtain ⟨H, H0, hH, he⟩ := h
  exact ⟨H, H0, bounded_poly_degree_monotone_in_bound hH hX le_rfl hb, he⟩

def finset_embedding_to_fin {ι : Type} (T : Finset ι) : Fin T.card ↪ ι :=
  T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem finset_embedding_mem {ι : Type} (T : Finset ι) (a : Fin T.card) : finset_embedding_to_fin T a ∈ T := (T.equivFin.symm a).2

theorem finset_embedding_range_eq {ι : Type} (T : Finset ι) : Finset.univ.map (finset_embedding_to_fin T) = T := by
  ext x
  refine ⟨fun hx => ?_, fun hx => Finset.mem_map.2 ⟨T.equivFin ⟨x, hx⟩, Finset.mem_univ _, ?_⟩⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
    exact finset_embedding_mem T a
  · simp [finset_embedding_to_fin]

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.iterated_sequence_growth

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
open bounded_height_framework bounded_height_framework.V MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open iterated_sequence_growth (iterated_inequality_sequence tower_sequence_iterated_sequence_growth)

theorem main_result_via_implication_prop_a : iterated_sequence_growth := by
  classical
  intro hC hS A m k ι Φ _ _ y ξ t J hA hk hξ hy left_kernel_of_one_minus_eps
  obtain ⟨c, hc⟩ : ∃ c, c = 2 ^ 2 ^ iterated_sequence_growth.iterated_inequality_sequence A A := ⟨_, rfl⟩
  have c2 : 2 ≤ c := by
    rw [hc]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos
        (Nat.one_le_two_pow (n := iterated_sequence_growth.iterated_inequality_sequence A A)))
  have hP1 : c ≤ complexity_parameter_variable_elimination_step_group A := by rw [hc]; exact iterated_sequence_growth.double_exponential_bound_iterated_sequence_growth A
  have hP2 : (3 * c) ^ A ≤ complexity_parameter_variable_elimination_step_group A := by rw [hc]; exact iterated_sequence_growth.tower_bound_by_complexity_parameter A
  have supported_by_k : ∀ n ≤ iterated_sequence_growth.iterated_inequality_sequence A A, 2 ^ 2 ^ n ≤ c := fun n hn => by
    rw [hc]
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hn)
  clear hc
  generalize complexity_parameter_variable_elimination_step_group A = E at left_kernel_of_one_minus_eps hP1 hP2 ⊢
  have derivation_coefficient_uniqueness : ∀ r j (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (X : ℕ), j + r = A → T.card ≤ r →
      (∀ a, t a ∈ T) → 2 ≤ X → (∀ i, number_field_height_closure.size_constraints X (2 ^ 2 ^ iterated_sequence_growth.iterated_inequality_sequence A j) (ρ i)) →
          jacobian_nondegeneracy_algebraic_independence_bounding T ρ y →
      (iterated_sequence_growth.tower_sequence_iterated_sequence_growth m c r : ℝ) * Real.log X ≤ J → diophantine_approximation_property_def m E J (y ∘ t) ∨
        ∃ (s : ℕ) (v : Fin s → ι → ℚ), k ≤ s ∧ LinearIndependent ℚ v ∧ nonvanishing_condition_variable_elimination_step_group ξ y v (2 * J) := by
    intro r
    induction r with
    | zero =>
      intro j T ρ X _ hT ht
      exact absurd (Finset.card_pos.2 ⟨_, ht ⟨0, hk⟩⟩) (by omega)
    | succ r ih =>
      intro j T ρ X iterated_ratio_eq_g hT ht hX hρ hE h_log_height_bound_2
      have hs : 0 < T.card := Finset.card_pos.2 ⟨_, ht ⟨0, hk⟩⟩
      have L1 : iterated_sequence_growth.iterated_inequality_sequence A (j + 1) ≤ iterated_sequence_growth.iterated_inequality_sequence A A :=
          iterated_sequence_growth.iterated_seq_monotone A (by omega)
      have is_anti_derivation := iterated_sequence_growth.iterated_seq_lower_bound_by_A A j
      have binary_cubic_form := iterated_sequence_growth.f_lower_bound A (iterated_sequence_growth.iterated_inequality_sequence A j)
      have hF : auxiliary_degree_parameter_def A (iterated_sequence_growth.iterated_inequality_sequence A j) + 2 ≤ iterated_sequence_growth.iterated_inequality_sequence A A := L1
      have q0 := iterated_sequence_growth.tower_strictly_exceeds_base m c (by omega) r
      have relative_measure_of_cell_submodule : 0 ≤ Real.log X := Real.log_natCast_nonneg X
      have total_coeff_degree : 2 ^ 2 ^ auxiliary_degree_parameter_def A (iterated_sequence_growth.iterated_inequality_sequence A j) ≤ c := supported_by_k _ (by omega)
      have group_prop_last : 2 ^ 2 ^ (auxiliary_degree_parameter_def A (iterated_sequence_growth.iterated_inequality_sequence A j) + 2) ≤ c := supported_by_k _ hF
      have bound_monotone_exponent : (2 * iterated_sequence_growth.tower_sequence_iterated_sequence_growth m c r + 2) ^ 2 ^ 2 ^ auxiliary_degree_parameter_def A
          (iterated_sequence_growth.iterated_inequality_sequence A j) ≤
          iterated_sequence_growth.tower_sequence_iterated_sequence_growth m c (r + 1) :=
        Nat.pow_le_pow_right (by omega) total_coeff_degree
      have h4 : 4 * iterated_sequence_growth.tower_sequence_iterated_sequence_growth m c r ≤ iterated_sequence_growth.tower_sequence_iterated_sequence_growth m c (r + 1) :=
          iterated_sequence_growth.power_inequality_4q_le _ c c2
      have h_a4_ne_zero : ((4 * iterated_sequence_growth.tower_sequence_iterated_sequence_growth m c r : ℕ) : ℝ) ≤ iterated_sequence_growth.tower_sequence_iterated_sequence_growth m c
          (r + 1) := Nat.cast_le.2 h4
      push_cast at h_a4_ne_zero
      have step := hS A (iterated_sequence_growth.iterated_inequality_sequence A j) (2 * iterated_sequence_growth.tower_sequence_iterated_sequence_growth m c r) X T.card
          ι Φ
          (iterated_sequence_growth.finset_embedding_to_fin T) ρ y ξ J hA is_anti_derivation hs
        hX hρ (by rw [iterated_sequence_growth.finset_embedding_range_eq]; exact hE) hξ hy
        (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 bound_monotone_exponent) relative_measure_of_cell_submodule) h_log_height_bound_2)
      rcases step with ⟨v, boolean_component_weight, hfr⟩ | hrel
      · right
        refine ⟨T.card, v, ?_, boolean_component_weight, hfr⟩
        have h := Finset.card_le_card (s := Finset.univ.map t) (t := T) fun x hx => by
          obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
          exact ht a
        simpa using h
      · obtain ⟨X', h_idempotent_eq, hX1, hX2⟩ := number_field_height_closure.diophantine_approximation_dichotomy.exists_X_prime_log_bound (J := J)
            (Q := iterated_sequence_growth.tower_sequence_iterated_sequence_growth m c r)
          ((Nat.zero_le m).trans_lt q0) hX (le_trans (mul_le_mul_of_nonneg_right h_a4_ne_zero relative_measure_of_cell_submodule) h_log_height_bound_2)
        have hX' : 2 ≤ X' := hX.trans h_idempotent_eq
        obtain ⟨H, H0, hH, matrix_degree_bounds_and_growth⟩ := number_field_height_closure.diophantine_approximation_dichotomy.diophantine_approximation_transfer_diophantine_approximation_dichotomy_2 hs
            (by omega) hX' hX2 hrel
        have hinj := (iterated_sequence_growth.finset_embedding_to_fin T).injective
        have hb : T.card ≤ auxiliary_degree_parameter_def A (iterated_sequence_growth.iterated_inequality_sequence A j) := by omega
        have hb2 := iterated_sequence_growth.double_exp_inequality hb
        have cut := hC X' (2 ^ 2 ^ auxiliary_degree_parameter_def A (iterated_sequence_growth.iterated_inequality_sequence A j) * T.card + 1) k ι T ρ y t
            (rename (iterated_sequence_growth.finset_embedding_to_fin T) H)
          hX' hE (fun h => H0 (rename_injective _ hinj (h.trans (map_zero _).symm)))
          ((vars_rename _ H).trans fun x hx => by
            obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
            exact iterated_sequence_growth.finset_embedding_mem T a)
          (iterated_sequence_growth.predicate_invariant_under_rename hinj hH) (by rw [aeval_rename]; exact matrix_degree_bounds_and_growth)
        rcases cut with monic_root_height_bound | ⟨j', h_root_bound_case, h_root_bound, R, hR, h_k_exists⟩
        · left
          refine ⟨X', hX', le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 q0.le)
            (Real.log_natCast_nonneg _)) hX1, iterated_sequence_growth.rational_predicate_monotone (by omega) ?_ monic_root_height_bound⟩
          exact ((Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)).trans
              (hb2.trans (group_prop_last.trans hP1))
        · refine ih (j + 1) (T.erase j') (Function.update ρ j' R) X' (by omega) ?_ ?_ hX' ?_ h_k_exists hX1
          · rw [Finset.card_erase_of_mem h_root_bound_case]
            omega
          · exact fun a => Finset.mem_erase.2 ⟨fun h => h_root_bound ⟨a, h⟩, ht a⟩
          · intro i
            rw [Function.update_apply]
            split_ifs with hi
            · exact iterated_sequence_growth.bounded_poly_degree_monotone_in_bound hR (by omega) le_rfl hb2
            · exact iterated_sequence_growth.bounded_poly_degree_monotone_in_bound (hρ i) (by omega) h_idempotent_eq
                (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos
                  (iterated_sequence_growth.iterated_seq_monotone A (Nat.le_succ j))))
  have hQ : iterated_sequence_growth.tower_sequence_iterated_sequence_growth m c A + 1 ≤ (m + 2) ^ E :=
    (iterated_sequence_growth.tower_sequence_upper_bound m c (by omega) A).trans
      (Nat.pow_le_pow_right (by omega) hP2)
  refine derivation_coefficient_uniqueness A 0 Finset.univ (fun _ => 0) 2 (by omega) (by rw [Finset.card_univ]; omega)
    (fun a => Finset.mem_univ _) le_rfl (fun _ => ⟨by simp, by simp [number_field_height_closure.mv_polynomial_l1_norm_polynomial_l1_norm_height]⟩)
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v boolean_component_weight _ => funext fun l =>
        boolean_component_weight l (Finset.mem_univ l)⟩ ?_
  have h2 : Real.log ((2 : ℕ) : ℝ) ≤ 1 := by
    rw [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  calc (iterated_sequence_growth.tower_sequence_iterated_sequence_growth m c A : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤
      iterated_sequence_growth.tower_sequence_iterated_sequence_growth m c A * 1 :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ ≤ ((m + 2) ^ E : ℕ) := by rw [mul_one]; exact Nat.cast_le.2 (by omega)
    _ ≤ J := left_kernel_of_one_minus_eps

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
