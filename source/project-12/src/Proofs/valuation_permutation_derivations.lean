import Proofs.valuation_dichotomy_properties

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex
open Classical bounded_height_framework.valuation_derivation_framework Equiv

namespace valuation_permutation_derivations

def valuation_max_of_derivations {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (u : Fin 4 → F) : Γ :=
  max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k))

theorem max_valuation_permutation_invariance {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    norm_sup w (u ∘ σ) = norm_sup w u := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem derivation_inverse_negation_valuation_permutation_derivations {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : derivative_ratio_valuation_dichotomy_main D x⁻¹ = -derivative_ratio_valuation_dichotomy_main D x := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_inv, smul_eq_mul]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · field_simp

theorem pp_symmetry_in_indices {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold pp
  have e : u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  have e2 : u j * u i * (-derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 = -(u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) := by ring
  rw [e, derivation_inverse_negation_valuation_permutation_derivations, e2, Valuation.map_neg]

theorem pp_permutation_equivariance_valuation_permutation_derivations {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [max_valuation_permutation_invariance]
  rfl

theorem permutation_invariance_valuation_permutation_derivations {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    pair_sup D w (u ∘ σ) = pair_sup D w u := by
  unfold pair_sup
  simp only [pp_permutation_equivariance_valuation_permutation_derivations]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem pp_swap_invariance_valuation_permutation_derivations {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (a b x y : Fin 4)
    (h : a = x ∧ b = y ∨ a = y ∧ b = x) : pp D w u a b = pp D w u x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact pp_symmetry_in_indices D w u _ _

theorem max_decomposition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 3) (a b c d : Fin 4)
    (hT : ∀ j, Equiv.swap (1 : Fin 4) i.succ j = ![a, b, c, d] j) :
    cross_pair_norm D w (good_tuple_drop i u) = max (pp D w u a b) (pp D w u c d) := by
  unfold cross_pair_norm
  rw [show good_tuple_drop i u = u ∘ (Equiv.swap (1 : Fin 4) i.succ : Equiv.Perm (Fin 4)) from rfl,
    pp_permutation_equivariance_valuation_permutation_derivations, pp_permutation_equivariance_valuation_permutation_derivations, hT, hT, hT, hT]
  rfl

theorem fin4_pairing_classification : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (((a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) ∧ (c = 2 ∧ d = 3 ∨ c = 3 ∧ d = 2)) ∨
      ((a = 2 ∧ b = 3 ∨ a = 3 ∧ b = 2) ∧ (c = 0 ∧ d = 1 ∨ c = 1 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0) ∧ (c = 1 ∧ d = 3 ∨ c = 3 ∧ d = 1)) ∨
      ((a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1) ∧ (c = 0 ∧ d = 2 ∨ c = 2 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 3 ∨ a = 3 ∧ b = 0) ∧ (c = 2 ∧ d = 1 ∨ c = 1 ∧ d = 2)) ∨
      ((a = 2 ∧ b = 1 ∨ a = 1 ∧ b = 2) ∧ (c = 0 ∧ d = 3 ∨ c = 3 ∧ d = 0))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem neg_condition_permutation_invariance {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (morphism_evaluation_at_points : ¬ exists_small_pair D w u) (σ : Equiv.Perm (Fin 4)) :
    ¬ witt_congruence_pair D w (u ∘ σ) := by
  intro hN
  apply morphism_evaluation_at_points
  have hlt : cross_pair_norm D w (u ∘ σ) < pair_sup D w u := by
    have := hN.1
    rwa [permutation_invariance_valuation_permutation_derivations] at this
  unfold cross_pair_norm at hlt
  simp only [pp_permutation_equivariance_valuation_permutation_derivations] at hlt
  have h := fin4_pairing_classification (σ 0) (σ 1) (σ 2) (σ 3) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  all_goals
    rw [pp_swap_invariance_valuation_permutation_derivations D w u _ _ _ _ h1, pp_swap_invariance_valuation_permutation_derivations D w u _ _ _ _ h2] at hlt
  · refine ⟨0, ?_⟩
    rw [max_decomposition D w u 0 0 1 2 3 (fun j => by fin_cases j <;> simp)]
    exact hlt
  · refine ⟨0, ?_⟩
    rw [max_decomposition D w u 0 0 1 2 3 (fun j => by fin_cases j <;> simp),
      max_comm]
    exact hlt
  · refine ⟨1, ?_⟩
    rw [max_decomposition D w u 1 0 2 1 3 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def])]
    exact hlt
  · refine ⟨1, ?_⟩
    rw [max_decomposition D w u 1 0 2 1 3 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def]),
      max_comm]
    exact hlt
  · refine ⟨2, ?_⟩
    rw [max_decomposition D w u 2 0 3 2 1 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def])]
    exact hlt
  · refine ⟨2, ?_⟩
    rw [max_decomposition D w u 2 0 3 2 1 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def]),
      max_comm]
    exact hlt

theorem eighth_power_condition_permutation_invariance_valuation_permutation_derivations {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (σ : Equiv.Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) where
  eq := by
    have h := hu.eq
    rw [← Equiv.sum_comp σ u] at h
    exact h
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem pow_seven_le_iff_le {a b : Γ} : a ^ 7 ≤ b ^ 7 ↔ a ≤ b :=
  pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)

theorem pow_seven_lt_iff_lt {a b : Γ} : a ^ 7 < b ^ 7 ↔ a < b :=
  pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)

theorem valuation_of_permuted_tuple_product_formula {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (E : F) :
    valuation_lt_r w (u ∘ σ) E = w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ^ 7 := by
  unfold valuation_lt_r
  rw [show (∏ i, (u ∘ σ) i) = ∏ i, u i from Equiv.prod_comp σ u]
  rfl

theorem valuation_mul_div_pow_seven {F : Type} [Field F] (w : Valuation F Γ) (P x y : F) :
    w (P * x ^ 7 / y) = w P / w y * w x ^ 7 := by
  rw [map_div₀, map_mul, map_pow, mul_div_right_comm]

theorem main_valuation_bound_with_derivations {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (hF : q_add_mul_structure w δ q) (h_nu_in_lattice : permutation_existence_and_bound) (h_im_bound : nonzero_symmetric_valuation)
    (morphism_evaluation_at_points : ¬ exists_small_pair D w u) :
    valuation_max_of_derivations D w δ u ≠ 0 ∧ ∀ (σ : Equiv.Perm (Fin 4)) (E : F), solution_form D w δ q (u ∘ σ) E →
      w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ≤ valuation_max_of_derivations D w δ u ^ 2 ∧
      (perm_invariant_valuation_property D w δ q u (σ 0) → w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) = valuation_max_of_derivations D w δ u ^ 2) ∧
      (¬ perm_invariant_valuation_property D w δ q u (σ 0) → w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) < valuation_max_of_derivations D w δ u ^ 2) := by
  have hS : ∀ σ : Equiv.Perm (Fin 4), bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) := eighth_power_condition_permutation_invariance_valuation_permutation_derivations D u hu
  have apply_kfd := h_im_bound K F D u hu w δ q h2 hA hF
  have h_matrix_eq : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u = valuation_max_of_derivations D w δ u ^ 14 := by
    unfold bounded_height_framework.valuation_dichotomy_main.total_rank_sum
    simp only [morphism_evaluation_at_points, ↓reduceDIte]
    rfl
  have one_minus_s_sq : valuation_max_of_derivations D w δ u ^ 14 = (valuation_max_of_derivations D w δ u ^ 2) ^ 7 := by rw [← pow_mul]
  have hM : valuation_max_of_derivations D w δ u ≠ 0 := by
    intro h
    apply apply_kfd.1
    rw [h_matrix_eq, h]
    exact zero_pow (by norm_num)
  have hM2 : valuation_max_of_derivations D w δ u ^ 2 ≠ 0 := pow_ne_zero _ hM
  have hR : ∀ τ : Equiv.Perm (Fin 4), bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ (u ∘ τ) = (valuation_max_of_derivations D w δ u ^ 2) ^ 7 := by
    intro τ
    rw [apply_kfd.2.1 τ, h_matrix_eq, one_minus_s_sq]
  have hle : ∀ (σ : Equiv.Perm (Fin 4)) (E : F), solution_form D w δ q (u ∘ σ) E →
      w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ≤ valuation_max_of_derivations D w δ u ^ 2 := by
    intro σ E hE
    have h := ((h_nu_in_lattice K F D (u ∘ σ) (hS σ) w δ q h2 hA hF).2 E hE).1
    rw [valuation_of_permuted_tuple_product_formula, hR] at h
    exact pow_seven_le_iff_le.1 h
  refine ⟨hM, fun σ E hE => ⟨hle σ E hE, fun hr => ?_, fun hr => ?_⟩⟩
  · obtain ⟨τ, E', hτ, h_k_exists, norm_sq_eq_x⟩ := hr
    have hT' : w ((∏ i, u i) ^ 2 * E' ^ 7 / u (τ 0)) = valuation_max_of_derivations D w δ u ^ 2 := by
      rw [valuation_of_permuted_tuple_product_formula, h_matrix_eq, one_minus_s_sq] at norm_sq_eq_x
      exact le_antisymm (pow_seven_le_iff_le.1 norm_sq_eq_x.le) (pow_seven_le_iff_le.1 norm_sq_eq_x.ge)
    have h_delta_bound_4 : (τ⁻¹ * σ : Equiv.Perm (Fin 4)) 0 = 0 := by
      simp [Equiv.Perm.mul_apply, ← hτ]
    have hcomp : (u ∘ τ) ∘ (τ⁻¹ * σ : Equiv.Perm (Fin 4)) = u ∘ σ := by
      funext x
      simp
    have implies_euclidean_plane : solution_form D w δ q ((u ∘ τ) ∘ (τ⁻¹ * σ : Equiv.Perm (Fin 4))) E := hcomp ▸ hE
    have hd := ((h_nu_in_lattice K F D (u ∘ τ) (hS τ) w δ q h2 hA hF).2 E' h_k_exists).2 _ E h_delta_bound_4 implies_euclidean_plane
    rw [valuation_of_permuted_tuple_product_formula, hR, show w 2 ^ 49 = (w 2 ^ 7) ^ 7 by rw [← pow_mul], ← mul_pow] at hd
    have hd' := pow_seven_le_iff_le.1 hd
    rw [hτ] at hT' hd'
    set C := w ((∏ i, u i) ^ 2) / w (u (σ 0)) with hC
    rw [valuation_mul_div_pow_seven] at hT' hd' ⊢
    have h_exp_lower_bound : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    have hlt : C * w (E' - E) ^ 7 < C * w E' ^ 7 := by
      rw [hT']
      refine lt_of_le_of_lt hd' (mul_lt_of_lt_one_left ?_ h_exp_lower_bound)
      exact lt_of_le_of_ne zero_le (Ne.symm hM2)
    have hlt' : w (E' - E) < w E' := by
      refine pow_seven_lt_iff_lt.1 (lt_of_not_ge fun independent_on_Z => ?_)
      exact absurd (mul_le_mul_right independent_on_Z C) (not_le.2 hlt)
    have hw : w E = w E' := by
      have := Valuation.map_sub_eq_of_lt_left w hlt'
      rwa [sub_sub_cancel] at this
    rw [hw, hT']
  · refine lt_of_le_of_ne (hle σ E hE) fun h => hr ⟨σ, E, rfl, hE, ?_⟩
    rw [valuation_of_permuted_tuple_product_formula, h, h_matrix_eq, one_minus_s_sq]

theorem derivation_valuation_multiplicative_on_product {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) : derivative_ratio_valuation_dichotomy_main D (g * h) = derivative_ratio_valuation_dichotomy_main D g + derivative_ratio_valuation_dichotomy_main D h := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem pairwise_valuation_strict_upper_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (i j : Fin 4) (hij : i ≠ j)
    (hi : w (u i) < norm_sup w u) (hj : w (u j) < norm_sup w u) : pp D w u i j < pair_sup D w u := by
  classical
  have kernel_nonzero_3 : ∀ m, u m ≠ 0 := hu.ne
  have valuation_bound_submodule_2 : norm_sup w u ≠ 0 := by
    intro h0
    have := hi
    rw [h0] at this
    exact (not_lt_of_ge zero_le) this
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun m => w (u m)
  have transition_bound : w (u k) = norm_sup w u := hk.symm
  have hom : derivative_ratio_valuation_dichotomy_main D (u i / u j) = derivative_ratio_valuation_dichotomy_main D (u i / u k) - derivative_ratio_valuation_dichotomy_main D (u j / u k) := by
    have hq : u i / u k = (u i / u j) * (u j / u k) := by
      field_simp [kernel_nonzero_3 i, kernel_nonzero_3 j, kernel_nonzero_3 k]
    have := derivation_valuation_multiplicative_on_product D (u i / u j) (u j / u k) (div_ne_zero (kernel_nonzero_3 i) (kernel_nonzero_3 j))
      (div_ne_zero (kernel_nonzero_3 j) (kernel_nonzero_3 k))
    rw [← hq] at this
    rw [this]
    ring
  have hle : ∀ c : Fin 4 × Fin 4, pp D w u c.1 c.2 ≤ pair_sup D w u := fun c =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ c)
  have hN2 : (0 : Γ) < norm_sup w u ^ 2 := lt_of_le_of_ne zero_le (pow_ne_zero 2 valuation_bound_submodule_2).symm
  rcases eq_or_ne (w (derivative_ratio_valuation_dichotomy_main D (u i / u j))) 0 with h0 | h0
  ·
    have h_kronecker_zero_2 : pp D w u i j = 0 := by
      unfold pp
      rw [map_mul, map_pow, h0, zero_pow (by norm_num), mul_zero, zero_div]
    rw [h_kronecker_zero_2]
    obtain ⟨a, b, hab⟩ := hu.coprime_quadruple_derivative_nonzero
    have hpab : pp D w u a b ≠ 0 := by
      unfold pp
      refine div_ne_zero ?_ (pow_ne_zero 2 valuation_bound_submodule_2)
      rw [map_ne_zero]
      refine mul_ne_zero (mul_ne_zero (kernel_nonzero_3 a) (kernel_nonzero_3 b)) (pow_ne_zero 7 ?_)
      unfold derivative_ratio_valuation_dichotomy_main
      exact div_ne_zero hab (div_ne_zero (kernel_nonzero_3 a) (kernel_nonzero_3 b))
    exact lt_of_lt_of_le (lt_of_le_of_ne zero_le hpab.symm) (hle (a, b))
  · have h_bound_33 : w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (u i / u k))) (w (derivative_ratio_valuation_dichotomy_main D (u j / u k))) := by
      rw [hom]; exact Valuation.map_sub _ _ _
    have key : ∀ a b : Fin 4, w (u b) < norm_sup w u →
        w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ w (derivative_ratio_valuation_dichotomy_main D (u a / u k)) →
        w (u a) * w (u b) = w (u i) * w (u j) → pp D w u i j < pp D w u a k := by
      intro a b hb hx hab
      unfold pp
      rw [div_lt_div_iff_of_pos_right hN2, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
        ← hab, transition_bound]
      have hx0 : (0 : Γ) < w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 :=
        lt_of_le_of_ne zero_le (pow_ne_zero 7 h0).symm
      have key_lemma_result : w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 ≤ w (derivative_ratio_valuation_dichotomy_main D (u a / u k)) ^ 7 :=
        pow_le_pow_left₀ zero_le hx 7
      have ha0 : (0 : Γ) < w (u a) := lt_of_le_of_ne zero_le ((map_ne_zero w).2 (kernel_nonzero_3 a)).symm
      calc w (u a) * w (u b) * w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7
          < w (u a) * norm_sup w u * w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hb ha0) hx0
        _ ≤ w (u a) * norm_sup w u * w (derivative_ratio_valuation_dichotomy_main D (u a / u k)) ^ 7 := mul_le_mul_of_nonneg_left key_lemma_result zero_le
    rcases le_total (w (derivative_ratio_valuation_dichotomy_main D (u j / u k))) (w (derivative_ratio_valuation_dichotomy_main D (u i / u k))) with hxy | hxy
    · have hx : w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ w (derivative_ratio_valuation_dichotomy_main D (u i / u k)) := by
        simpa [max_eq_left hxy] using h_bound_33
      exact lt_of_lt_of_le (key i j hj hx rfl) (hle (i, k))
    · have hx : w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ w (derivative_ratio_valuation_dichotomy_main D (u j / u k)) := by
        simpa [max_eq_right hxy] using h_bound_33
      exact lt_of_lt_of_le (key j i hi hx (mul_comm _ _)) (hle (j, k))

theorem product_of_four_expanded {F : Type} [Field F] (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    ∏ i, u i = u (σ 0) * u (σ 1) * u (σ 2) * u (σ 3) := by
  rw [← Equiv.prod_comp σ u, Fin.prod_univ_four]

theorem valuation_pairwise_equality_under_constraints {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (σ : Equiv.Perm (Fin 4))
    (h0 : w (u (σ 0)) < norm_sup w u) (h2 : w (u (σ 2)) = norm_sup w u) (h3 : w (u (σ 3)) = norm_sup w u)
    (hE : w ((∏ i, u i) ^ 2 * ((u ∘ σ) 0 * specific_cross_term D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 1 / (u ∘ σ) 3) * weight_function_sum_of_ratios D (u ∘ σ) / (u ∘ σ) 2) ^ 7 / u (σ 0)) = M ^ 2)
    (h_k_exists : w ((∏ i, u i) ^ 2 * (specific_cross_term D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / u (σ 2)) ^ 7 / u (σ 2)) ≤
      M ^ 2) :
    pp D w u (σ 0) (σ 1) = M ∧ w ((∏ i, u i) * weight_function_sum_of_ratios D (u ∘ σ) ^ 7) / norm_sup w u ^ 4 = M := by
  have hP := product_of_four_expanded u σ
  have hle : ∀ i, w (u i) ≤ norm_sup w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hg : weight_function_sum_of_ratios D (u ∘ σ) = derivative_ratio_valuation_dichotomy_main D (u (σ 0) / u (σ 1)) + derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) := rfl
  generalize hH : specific_cross_term D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) = H at hE h_k_exists
  simp only [Function.comp_apply] at hE
  rw [hg] at hE ⊢
  have hk := hu (σ 0); have hs := hu (σ 1); have hr := hu (σ 2); have ht := hu (σ 3)
  have hN : norm_sup w u ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).2 hr
  have hN' : (0 : Γ) < norm_sup w u := zero_lt_iff.2 hN
  have hM' : (0 : Γ) < M := zero_lt_iff.2 hM
  set P := ∏ i, u i with h_p_def
  set o := derivative_ratio_valuation_dichotomy_main D (u (σ 1) / u (σ 3)) with ho
  set one_le_I1 := derivative_ratio_valuation_dichotomy_main D (u (σ 0) / u (σ 1)) with h_eq_image
  set three_le_two_pow_I1 := derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)) with surj_witness_2
  set N := norm_sup w u with card_def_x
  set C : F := P ^ 2 / (u (σ 0) * u (σ 2)) with hC
  have valuation_compat_2 : w C ≠ 0 := by
    rw [Valuation.ne_zero_iff, hC, hP]
    exact div_ne_zero (pow_ne_zero _ (by simp [hk, hs, hr, ht])) (mul_ne_zero hk hr)
  set X : F := u (σ 2) * (u (σ 0) * H / u (σ 2) ^ 2 + o * (one_le_I1 + three_le_two_pow_I1) / u (σ 2)) with hX
  set Y : F := u (σ 0) * (H / u (σ 2)) with hY
  set Z : F := o * (one_le_I1 + three_le_two_pow_I1) with morphism_evaluation_at_points
  have x_minus_y_eq_z : X - Y = Z := by
    rw [hX, hY, morphism_evaluation_at_points]; field_simp; ring
  have teichmuller_lift_zero_teichmuller_lift_aggregation : C * X ^ 7 =
      P ^ 2 * (u (σ 0) * H / u (σ 2) ^ 2 + o * (one_le_I1 + three_le_two_pow_I1) / u (σ 2)) ^ 7 / u (σ 0) *
        u (σ 2) ^ 6 := by
    rw [hC, hX]; field_simp; ring
  have mv_polynomial_split_var_equiv : C * Y ^ 7 = P ^ 2 * (H / u (σ 2)) ^ 7 / u (σ 2) * u (σ 0) ^ 6 := by
    rw [hC, hY]; field_simp
  have eZ : C * Z ^ 7 = (u (σ 1) * u (σ 3) * o ^ 7) * (P * (one_le_I1 + three_le_two_pow_I1) ^ 7) := by
    rw [hC, morphism_evaluation_at_points, hP]; field_simp
  have h_approx_bound_13 : w (C * X ^ 7) = M ^ 2 * N ^ 6 := by
    rw [teichmuller_lift_zero_teichmuller_lift_aggregation, map_mul, hE, map_pow, h2]
  have lift_map_x : w (C * Y ^ 7) < M ^ 2 * N ^ 6 := by
    rw [mv_polynomial_split_var_equiv, map_mul, map_pow]
    calc _ ≤ M ^ 2 * w (u (σ 0)) ^ 6 := mul_le_mul_of_nonneg_right h_k_exists zero_le
      _ < M ^ 2 * N ^ 6 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h0 zero_le (by norm_num))
          (pow_pos hM' _)
  have hYX : w Y < w X := by
    have h := lift_map_x
    rw [← h_approx_bound_13, map_mul, map_mul, map_pow, map_pow] at h
    exact lt_of_pow_lt_pow_left₀ 7 zero_le (lt_of_mul_lt_mul_left h zero_le)
  have cone_span_set : w (u (σ 1) * u (σ 3) * o ^ 7) * w (P * (one_le_I1 + three_le_two_pow_I1) ^ 7) = M ^ 2 * N ^ 6 := by
    rw [← map_mul, ← eZ, ← x_minus_y_eq_z, map_mul, map_pow, Valuation.map_sub_eq_of_lt_left w hYX, ← map_pow,
      ← map_mul, h_approx_bound_13]
  have w_analytic_at : pp D w u (σ 1) (σ 3) * (w (P * (one_le_I1 + three_le_two_pow_I1) ^ 7) / N ^ 4) = M ^ 2 := by
    unfold pp
    rw [div_mul_div_comm, cone_span_set, ← pow_add, mul_div_assoc, div_self (pow_ne_zero _ hN), mul_one]
  have m_le_g : M ≤ w (P * (one_le_I1 + three_le_two_pow_I1) ^ 7) / N ^ 4 := by
    refine le_of_mul_le_mul_left ?_ hM'
    calc M * M = M ^ 2 := (sq M).symm
      _ = _ := w_analytic_at.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hpp _ _) zero_le
  have hN2 : (0 : Γ) < N ^ 2 := pow_pos hN' _
  have ideal_power_membership_2 : (0 : Γ) < N ^ 4 := pow_pos hN' _
  have h_derived_series_le : N ^ 4 = N ^ 2 * N ^ 2 := by rw [← pow_add]
  have e1 : w (P * one_le_I1 ^ 7) / N ^ 4 = pp D w u (σ 0) (σ 1) := by
    unfold pp
    rw [← card_def_x, hP, show u (σ 0) * u (σ 1) * u (σ 2) * u (σ 3) * one_le_I1 ^ 7 =
      u (σ 0) * u (σ 1) * one_le_I1 ^ 7 * (u (σ 2) * u (σ 3)) by ring, map_mul, map_mul w (u (σ 2)),
      h2, h3,
      ← sq, h_derived_series_le, mul_div_mul_right _ _ (pow_ne_zero 2 hN)]
  have e2 : w (P * three_le_two_pow_I1 ^ 7) / N ^ 4 =
      pp D w u (σ 2) (σ 3) * (w (u (σ 0)) * w (u (σ 1)) / N ^ 2) := by
    unfold pp
    rw [← card_def_x, div_mul_div_comm, ← h_derived_series_le, ← map_mul, ← map_mul, hP]
    congr 2
    ring
  have hx : w (u (σ 0)) * w (u (σ 1)) / N ^ 2 < 1 := by
    rw [div_lt_one₀ hN2]
    calc _ ≤ w (u (σ 0)) * N := mul_le_mul_of_nonneg_left (hle _) zero_le
      _ < N * N := mul_lt_mul_of_pos_right h0 hN'
      _ = N ^ 2 := (sq N).symm
  have hlt : w (P * three_le_two_pow_I1 ^ 7) / N ^ 4 < M := by
    rw [e2]
    calc _ ≤ M * (w (u (σ 0)) * w (u (σ 1)) / N ^ 2) := mul_le_mul_of_nonneg_right (hpp _ _) zero_le
      _ < M := mul_lt_of_lt_one_right hM' hx
  have hsum := w.map_add one_le_I1 three_le_two_pow_I1
  rcases le_total (w three_le_two_pow_I1) (w one_le_I1) with h | h
  · rw [max_eq_left h] at hsum
    have padic_val_bound : w (P * (one_le_I1 + three_le_two_pow_I1) ^ 7) / N ^ 4 ≤ pp D w u (σ 0) (σ 1) := by
      rw [← e1, div_le_div_iff_of_pos_right ideal_power_membership_2, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hsum 7) zero_le
    exact ⟨le_antisymm (hpp _ _) (m_le_g.trans padic_val_bound), le_antisymm (padic_val_bound.trans (hpp _ _)) m_le_g⟩
  · rw [max_eq_right h] at hsum
    have h_card_sum : w (P * (one_le_I1 + three_le_two_pow_I1) ^ 7) / N ^ 4 ≤ w (P * three_le_two_pow_I1 ^ 7) / N ^ 4 := by
      rw [div_le_div_iff_of_pos_right ideal_power_membership_2, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hsum 7) zero_le
    exact absurd (m_le_g.trans_lt (h_card_sum.trans_lt hlt)) (lt_irrefl _)

theorem delta_logarithmic_derivative_subadditivity {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul]
  have hgh : w g * w h ≠ 0 := mul_ne_zero ((map_ne_zero w).2 hg) ((map_ne_zero w).2 hh)
  calc w (δ (g * h) - g * δ h - h * δ g) / (w g * w h)
      ≤ w 2 * (w g * w h) / (w g * w h) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_left (hA.mul g h) _
    _ = w 2 := by rw [mul_div_assoc, div_self hgh, mul_one]

theorem delta_of_one_bounded {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := hA.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at this

theorem division_by_two_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) (e : F)
    (he : w e ≤ w 2) : w (e / 2) ≤ 1 := by
  rw [map_div₀, div_eq_mul_inv]
  calc w e * (w 2)⁻¹ ≤ w 2 * (w 2)⁻¹ := mul_le_mul_left he _
    _ = 1 := mul_inv_cancel₀ ((map_ne_zero w).2 h2)

theorem valuation_mul_le_right_valuation_permutation_derivations {F : Type} [Field F] (w : Valuation F Γ) (a b : F) (ha : w a ≤ 1) :
    w (a * b) ≤ w b := by
  rw [map_mul]
  calc w a * w b ≤ 1 * w b := mul_le_mul_left ha _
    _ = w b := one_mul _

theorem derivation_quotient_valuation_bound_valuation_permutation_derivations {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (x y : F) (hx : x ≠ 0)
    (hy : y ≠ 0) :
    w (delta_symbol_half D δ (1 / y) (x / y)) ≤ max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D (x / y))) (w (derivative_ratio_valuation_dichotomy_main D y))) := by
  by_cases h_section_relation : (2 : F) = 0
  · have : delta_symbol_half D δ (1 / y) (x / y) = 0 := by simp [delta_symbol_half, h_section_relation]
    rw [this, map_zero]
    exact zero_le
  have algebra_map_prod := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at algebra_map_prod
  have h_param_power_bound := D.leibniz (1 / y) y
  rw [one_div_mul_cancel hy, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h_param_power_bound
  have h_eval_divisibility : D (x / y) = (D x - x / y * D y) / y := by
    rw [eq_div_iff hy]
    linear_combination -algebra_map_prod
  have sheaf_restrict_eq : D (1 / y) = -(1 / y * D y) / y := by
    rw [eq_div_iff hy]
    linear_combination -h_param_power_bound
  set e2 := δ (1 / y) / (1 / y) + δ y / y with e2_intertwining
  set ratio_bilinear_derivation_difference := δ (x / y) / (x / y) - δ x / x + δ y / y with h_ratio_bound_3
  have fiber_product_construction : delta_symbol_half D δ (1 / y) (x / y) =
      delta_symbol_half D δ x y + e2 / 2 * derivative_ratio_valuation_dichotomy_main D (x / y) + ratio_bilinear_derivation_difference / 2 * derivative_ratio_valuation_dichotomy_main D y := by
    simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, e2_intertwining, h_ratio_bound_3]
    rw [h_eval_divisibility, sheaf_restrict_eq]
    field_simp
    ring
  have product_le_exponential : w e2 ≤ w 2 := by
    have h1 := delta_logarithmic_derivative_subadditivity w δ hA (1 / y) y (one_div_ne_zero hy) hy
    rw [one_div_mul_cancel hy, div_one] at h1
    have e : e2 = δ 1 - (δ 1 - δ (1 / y) / (1 / y) - δ y / y) := by rw [e2_intertwining]; ring
    rw [e]
    exact Valuation.map_sub_le w (delta_of_one_bounded w δ hA) h1
  have card_le_two_pow_threshold : w ratio_bilinear_derivation_difference ≤ w 2 := by
    have h1 := delta_logarithmic_derivative_subadditivity w δ hA (x / y) y (div_ne_zero hx hy) hy
    rw [div_mul_cancel₀ x hy] at h1
    have e : ratio_bilinear_derivation_difference = -(δ x / x - δ (x / y) / (x / y) - δ y / y) := by rw [h_ratio_bound_3]; ring
    rw [e, Valuation.map_neg]
    exact h1
  rw [fiber_product_construction]
  refine Valuation.map_add_le w (Valuation.map_add_le w (le_max_left _ _) ?_) ?_
  · exact (valuation_mul_le_right_valuation_permutation_derivations w _ _ (division_by_two_valuation_bound w h_section_relation e2 product_le_exponential)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (valuation_mul_le_right_valuation_permutation_derivations w _ _ (division_by_two_valuation_bound w h_section_relation ratio_bilinear_derivation_difference card_le_two_pow_threshold)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

theorem valuation_max_power_bound_valuation_permutation_derivations (c X A B E M : Γ) (hX : X ≤ max A (max B E)) (hA : c * A ^ 7 ≤ M)
    (hB : c * B ^ 7 ≤ M) (hE : c * E ^ 7 ≤ M) : c * X ^ 7 ≤ M := by
  refine le_trans (mul_le_mul_right (pow_le_pow_left' hX 7) c) ?_
  rcases max_choice A (max B E) with h | h <;> rw [h]
  · exact hA
  · rcases max_choice B E with h' | h' <;> rw [h']
    · exact hB
    · exact hE

theorem power_cancellation_in_ordered_monoid (a X N : Γ) (hN : N ≠ 0) (k m : ℕ) (hm : m = k + 1) :
    a * N ^ k * X / N ^ m = a / N * X := by
  subst hm
  rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  rw [show a * N ^ k * X * ((N ^ k)⁻¹ * N⁻¹) = N ^ k * (N ^ k)⁻¹ * (a * N⁻¹ * X) by ac_rfl,
    mul_inv_cancel₀ (pow_ne_zero _ hN), one_mul]

theorem power_cancellation_two_in_ordered_monoid (a X N : Γ) (hN : N ≠ 0) : a * N * X / N ^ 2 = a / N * X := by
  have h := power_cancellation_in_ordered_monoid a X N hN 1 2 rfl
  rwa [pow_one] at h

theorem derivation_quotient_symmetry_valuation_permutation_derivations {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (g h : F) : w (delta_symbol_half D δ g h) = w (delta_symbol_half D δ h g) := by
  have e : delta_symbol_half D δ g h = - delta_symbol_half D δ h g := by unfold delta_symbol_half symbol; ring
  rw [e, Valuation.map_neg]

theorem valuation_ratio_bound_valuation_permutation_derivations {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (h2 : w 2 < 1)
    (hA : approximation_sequence 2 w δ) (M : Γ) (hpp : ∀ i j, pp D w u i j ≤ M)
    (hjk : ∀ k, product_weight D w δ (u ∘ Equiv.swap 0 k) ≤ M) (i j l : Fin 4) (hij : i ≠ j) (zero_set_degree_bound_degree_bounds_and_linear_dependence : i ≠ l)
    (hjl : j ≠ l) (hN : ∀ m, m ≠ i → w (u m) = norm_sup w u) :
    w (u i) / norm_sup w u * w (delta_symbol_half D δ (u l / u j) (u i / u j)) ^ 7 ≤ M := by
  have valuation_bound_submodule_2 : norm_sup w u ≠ 0 := by
    rw [← hN j (Ne.symm hij)]
    exact (Valuation.ne_zero_iff w).2 (hu j)
  have hle : w (u i) ≤ norm_sup w u := Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
  have hc : w (u i) / norm_sup w u ≤ 1 := by
    rw [div_eq_mul_inv]
    calc w (u i) * (norm_sup w u)⁻¹ ≤ norm_sup w u * (norm_sup w u)⁻¹ := mul_le_mul_left hle _
      _ = 1 := mul_inv_cancel₀ valuation_bound_submodule_2
  have H_product_rule : w (∏ k, u k) = w (u i) * norm_sup w u ^ 3 := by
    have e : ∏ k ∈ Finset.univ.erase i, w (u k) = ∏ _k ∈ Finset.univ.erase i, norm_sup w u :=
      Finset.prod_congr rfl fun k hk => hN k (Finset.ne_of_mem_erase hk)
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), e, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have h_tail_span : ∀ p q, p ≠ q → w (u i) / norm_sup w u * w (derivative_ratio_valuation_dichotomy_main D (u p / u q)) ^ 7 ≤ M := by
    intro p q hpq
    have h := hpp p q
    unfold pp at h
    rw [map_mul, map_mul, map_pow] at h
    by_cases hp : p = i
    · rw [hp] at h ⊢
      rw [hN q (fun hq => hpq (hp.trans hq.symm)), power_cancellation_two_in_ordered_monoid _ _ _ valuation_bound_submodule_2] at h
      exact h
    · rw [hN p hp] at h
      by_cases hq : q = i
      · rw [hq] at h ⊢
        rw [mul_comm (norm_sup w u) (w (u i)), power_cancellation_two_in_ordered_monoid _ _ _ valuation_bound_submodule_2] at h
        exact h
      · rw [hN q hq, ← pow_two (norm_sup w u), mul_div_right_comm, div_self (pow_ne_zero 2 valuation_bound_submodule_2),
          one_mul] at h
        exact le_trans (mul_le_of_le_one_left' hc) h
  have base : ∀ m a b d : Fin 4, Equiv.swap 0 m 1 = a → Equiv.swap 0 m 2 = b →
      Equiv.swap 0 m 3 = d → w (u i) / norm_sup w u * w (delta_symbol_half D δ (u a / u d) (u b / u d)) ^ 7 ≤ M := by
    intro m a b d ha hb hd
    have h := hjk m
    unfold product_weight at h
    rw [max_valuation_permutation_invariance] at h
    simp only [Function.comp_apply] at h
    rw [Equiv.prod_comp (Equiv.swap 0 m) u, map_mul, map_pow, H_product_rule,
      power_cancellation_in_ordered_monoid _ _ _ valuation_bound_submodule_2 3 4 rfl, ha, hb, hd] at h
    exact h
  have swap_flag : ∀ a b d : Fin 4, w (u i) / norm_sup w u * w (delta_symbol_half D δ (u a / u d) (u b / u d)) ^ 7 ≤ M →
      w (u i) / norm_sup w u * w (delta_symbol_half D δ (u b / u d) (u a / u d)) ^ 7 ≤ M := by
    intro a b d h
    rwa [derivation_quotient_symmetry_valuation_permutation_derivations]
  have scaled_log_quotient : ∀ a b d : Fin 4, a ≠ b → b ≠ d →
      w (u i) / norm_sup w u * w (delta_symbol_half D δ (u a / u d) (u b / u d)) ^ 7 ≤ M →
      w (u i) / norm_sup w u * w (delta_symbol_half D δ (u d / u b) (u a / u b)) ^ 7 ≤ M := by
    intro a b d hab homogeneous_poly_eval_bound_galois_valuation_analytic_structure h
    have e := derivation_quotient_valuation_bound_valuation_permutation_derivations D w δ h2 hA (u a / u d) (u b / u d) (div_ne_zero (hu a) (hu d))
      (div_ne_zero (hu b) (hu d))
    rw [one_div_div, div_div_div_cancel_right₀ (hu d)] at e
    exact valuation_max_power_bound_valuation_permutation_derivations _ _ _ _ _ _ e h (h_tail_span a b hab) (h_tail_span b d homogeneous_poly_eval_bound_galois_valuation_analytic_structure)
  clear hpp hjk H_product_rule hc hle
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first
      | exact absurd rfl hij
      | exact absurd rfl zero_set_degree_bound_degree_bounds_and_linear_dependence
      | exact absurd rfl hjl
      | exact base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact swap_flag _ _ _ <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact scaled_log_quotient _ _ _ (by decide) (by decide) <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact scaled_log_quotient _ _ _ (by decide) (by decide) <| scaled_log_quotient _ _ _ (by decide) (by decide) <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact swap_flag _ _ _ <| scaled_log_quotient _ _ _ (by decide) (by decide) <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact scaled_log_quotient _ _ _ (by decide) (by decide) <| swap_flag _ _ _ <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact swap_flag _ _ _ <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact scaled_log_quotient _ _ _ (by decide) (by decide) <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact scaled_log_quotient _ _ _ (by decide) (by decide) <| scaled_log_quotient _ _ _ (by decide) (by decide) <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact swap_flag _ _ _ <| scaled_log_quotient _ _ _ (by decide) (by decide) <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact scaled_log_quotient _ _ _ (by decide) (by decide) <| swap_flag _ _ _ <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact swap_flag _ _ _ <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact scaled_log_quotient _ _ _ (by decide) (by decide) <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact scaled_log_quotient _ _ _ (by decide) (by decide) <| scaled_log_quotient _ _ _ (by decide) (by decide) <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact swap_flag _ _ _ <| scaled_log_quotient _ _ _ (by decide) (by decide) <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact scaled_log_quotient _ _ _ (by decide) (by decide) <| swap_flag _ _ _ <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact swap_flag _ _ _ <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact scaled_log_quotient _ _ _ (by decide) (by decide) <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact scaled_log_quotient _ _ _ (by decide) (by decide) <| scaled_log_quotient _ _ _ (by decide) (by decide) <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact swap_flag _ _ _ <| scaled_log_quotient _ _ _ (by decide) (by decide) <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact scaled_log_quotient _ _ _ (by decide) (by decide) <| swap_flag _ _ _ <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)

theorem perm_preserves_condition_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (σ : Equiv.Perm (Fin 4)) : sub_equiv_inductive D (u ∘ σ) where
  eq := by
    show ∑ i, u (σ i) = 0
    rw [Equiv.sum_comp σ u]
    exact hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem max_seventh_power_bound_valuation_permutation_derivations {c B a b : Γ} (ha : c * a ^ 7 ≤ B) (hb : c * b ^ 7 ≤ B) :
    c * max a b ^ 7 ≤ B := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem main_inequality_case_01 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (hF : q_add_mul_structure w δ q) (many_hyp_implies : quadratic_form_val_bound) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (hjk : ∀ k, product_weight D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hu1 : w (u 1) = norm_sup w u) (hu2 : w (u 2) = norm_sup w u) (hu3 : w (u 3) = norm_sup w u)
    (iterated_tower_bounds_2 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i) ^ 2 * (specific_cross_term D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2)
    (implies_chain_step : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, u i) ^ 2 * (specific_cross_term D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2) :
    pp D w u 0 1 * (w ((∏ i, u i) * weight_function_sum_of_ratios D u ^ 7) / norm_sup w u ^ 4) < M ^ 2 := by
  have kernel_nonzero_3 : ∀ i, u i ≠ 0 := hu.ne
  have hw0 : ∀ x : F, x ≠ 0 → 0 < w x := fun x hx =>
    zero_lt_iff.mpr fun h => hx ((Valuation.zero_iff w).mp h)
  have h_pos_n : 0 < norm_sup w u := hu1 ▸ hw0 _ (kernel_nonzero_3 1)
  have m_pos_x : 0 < M := zero_lt_iff.mpr hM
  have ha0 : w (u 0) ≤ norm_sup w u := by
    unfold norm_sup
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  have h_norm_bound_6 : ∀ m, m ≠ (0 : Fin 4) → w (u m) = norm_sup w u := by
    intro m hm
    fin_cases m
    · exact absurd rfl hm
    · exact hu1
    · exact hu2
    · exact hu3
  have j_eq_j_prime : ∀ l : Fin 4, l ≠ 0 → l ≠ 1 →
      w (u 0) * w (delta_symbol_half D δ (u l / u 1) (u 0 / u 1)) ^ 7 ≤ M * norm_sup w u := by
    intro l h_last_bound l_ne_one
    have h := valuation_ratio_bound_valuation_permutation_derivations D w δ u kernel_nonzero_3 h2 hA M hpp hjk 0 1 l (by decide) (Ne.symm h_last_bound)
      (Ne.symm l_ne_one) h_norm_bound_6
    rwa [div_mul_eq_mul_div, div_le_iff₀ h_pos_n] at h
  have hom : ∀ l : Fin 4, l ≠ 0 → l ≠ 1 →
      w (u 0) * w (derivative_ratio_valuation_dichotomy_main D (u l / u 1)) ^ 7 ≤ M * norm_sup w u := by
    intro l h_last_bound l_ne_one
    have h := hpp l 1
    unfold pp at h
    rw [div_le_iff₀ (pow_pos h_pos_n 2), map_mul, map_mul, map_pow, h_norm_bound_6 l h_last_bound, hu1] at h
    refine (mul_le_mul_iff_of_pos_right h_pos_n).mp ?_
    calc w (u 0) * w (derivative_ratio_valuation_dichotomy_main D (u l / u 1)) ^ 7 * norm_sup w u
        ≤ norm_sup w u * w (derivative_ratio_valuation_dichotomy_main D (u l / u 1)) ^ 7 * norm_sup w u := by
          gcongr
      _ = norm_sup w u * norm_sup w u * w (derivative_ratio_valuation_dichotomy_main D (u l / u 1)) ^ 7 := by rw [mul_right_comm]
      _ ≤ M * norm_sup w u ^ 2 := h
      _ = M * norm_sup w u * norm_sup w u := by rw [pow_two, mul_assoc]
  have h_coord_projection_eq : w (u 0) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7 ≤ M * norm_sup w u := by
    have h := hpp 0 1
    unfold pp at h
    rw [div_le_iff₀ (pow_pos h_pos_n 2), map_mul, map_mul, map_pow, hu1] at h
    refine (mul_le_mul_iff_of_pos_right h_pos_n).mp ?_
    calc w (u 0) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7 * norm_sup w u
        = w (u 0) * norm_sup w u * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7 := by rw [mul_right_comm]
      _ ≤ M * norm_sup w u ^ 2 := h
      _ = M * norm_sup w u * norm_sup w u := by rw [pow_two, mul_assoc]
  set m : Γ := max (max (size D w δ (u 3 / u 1) (u 0 / u 1)) (size D w δ (u 2 / u 1) (u 0 / u 1)))
    (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) with hm
  have hmM : w (u 0) * m ^ 7 ≤ M * norm_sup w u := by
    refine max_seventh_power_bound_valuation_permutation_derivations (max_seventh_power_bound_valuation_permutation_derivations ?_ ?_) h_coord_projection_eq
    · exact max_seventh_power_bound_valuation_permutation_derivations (j_eq_j_prime 3 (by decide) (by decide))
        (max_seventh_power_bound_valuation_permutation_derivations (hom 3 (by decide) (by decide)) h_coord_projection_eq)
    · exact max_seventh_power_bound_valuation_permutation_derivations (j_eq_j_prime 2 (by decide) (by decide))
        (max_seventh_power_bound_valuation_permutation_derivations (hom 2 (by decide) (by decide)) h_coord_projection_eq)
  set σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3 with hσ
  have s0 : σ 0 = 2 := by rw [hσ]; decide
  have s1 : σ 1 = 3 := by rw [hσ]; decide
  have s2 : σ 2 = 0 := by rw [hσ]; decide
  have main_theorem_chain_2_main_implication_chains : σ 3 = 1 := by rw [hσ]; decide
  have swap_image : (σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) 0 = 3 := by rw [hσ]; decide
  have v0 : (u ∘ σ) 0 = u 2 := by simp only [Function.comp_apply, s0]
  have v1 : (u ∘ σ) 1 = u 3 := by simp only [Function.comp_apply, s1]
  have v2 : (u ∘ σ) 2 = u 0 := by simp only [Function.comp_apply, s2]
  have v3 : (u ∘ σ) 3 = u 1 := by simp only [Function.comp_apply, main_theorem_chain_2_main_implication_chains]
  have hK := (many_hyp_implies K F D (u ∘ σ) (perm_preserves_condition_swap D u hu σ) w δ q h2 hA hF
    (by rw [max_valuation_permutation_invariance, v3]; exact hu1)).2
  simp only [weight_function_sum_of_ratios, v0, v1, v2, v3] at hK
  set A := specific_cross_term D δ q (u ∘ σ) with ha_def_2
  set B := specific_cross_term D δ q ((u ∘ σ) ∘ Equiv.swap 0 1) with b_def
  have not_in_iterated_tower := iterated_tower_bounds_2 σ s0
  rw [s0] at not_in_iterated_tower
  have h_not_in_triple := implies_chain_step (σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) swap_image
  have hc : u ∘ ⇑(σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) = (u ∘ σ) ∘ Equiv.swap 0 1 := rfl
  rw [hc, swap_image] at h_not_in_triple
  set K0 := u 3 ^ 2 * A + u 2 ^ 2 * B -
    u 2 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) * (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) with hK0
  have hS : w K0 ≤ w 2 * (norm_sup w u * m) ^ 2 := by
    refine hK.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le ?_ 2))
    rw [hu3, hu2, map_mul, hu1]
    refine max_le (max_le ?_ ?_) ?_ <;> refine mul_le_mul' le_rfl ?_ <;> rw [hm]
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_right _ _
  set T := derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) * weight_function_sum_of_ratios D u with hT
  have h_one_le_t_pow : T = u 3 * (A / u 2) + u 2 * (B / u 3) - K0 / (u 2 * u 3) := by
    rw [hT, hK0, weight_function_sum_of_ratios]
    field_simp [kernel_nonzero_3 2, kernel_nonzero_3 3]
    ring
  have h_t_upper_bound : w T ≤
      max (max (w (u 3 * (A / u 2))) (w (u 2 * (B / u 3)))) (w (K0 / (u 2 * u 3))) := by
    rw [h_one_le_t_pow]
    exact (w.map_sub _ _).trans (max_le_max (w.map_add _ _) le_rfl)
  set C := u 0 ^ 2 * u 1 ^ 2 * u 2 * u 3 with hC
  unfold pp
  rw [div_mul_div_comm, div_lt_iff₀ (mul_pos (pow_pos h_pos_n 2) (pow_pos h_pos_n 4)), ← map_mul]
  have morphism_evaluation_at_points : u 0 * u 1 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 7 * ((∏ i, u i) * weight_function_sum_of_ratios D u ^ 7) = C * T ^ 7 := by
    rw [hC, hT, Fin.prod_univ_four]
    ring
  rw [morphism_evaluation_at_points]
  have hY : ∀ Y, w T ≤ w Y → w (C * Y ^ 7) < M ^ 2 * (norm_sup w u ^ 2 * norm_sup w u ^ 4) →
      w (C * T ^ 7) < M ^ 2 * (norm_sup w u ^ 2 * norm_sup w u ^ 4) := by
    intro Y hTY h
    refine lt_of_le_of_lt ?_ h
    rw [map_mul w C (T ^ 7), map_mul w C (Y ^ 7), map_pow, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hTY 7)
  have n_le_iterate : norm_sup w u ^ 2 * norm_sup w u ^ 4 = norm_sup w u ^ 6 := by rw [← pow_add]
  rw [n_le_iterate] at hY ⊢
  rcases le_max_iff.mp h_t_upper_bound with h | h
  · rcases le_max_iff.mp h with h | h
    · refine hY _ h ?_
      have e : C * (u 3 * (A / u 2)) ^ 7 = (∏ i, u i) ^ 2 * (A / u 2) ^ 7 / u 2 * u 3 ^ 6 := by
        rw [hC, Fin.prod_univ_four]
        field_simp [kernel_nonzero_3 2]
      rw [e, map_mul, map_pow, hu3]
      exact (mul_lt_mul_iff_of_pos_right (pow_pos h_pos_n 6)).mpr not_in_iterated_tower
    · refine hY _ h ?_
      have e : C * (u 2 * (B / u 3)) ^ 7 = (∏ i, u i) ^ 2 * (B / u 3) ^ 7 / u 3 * u 2 ^ 6 := by
        rw [hC, Fin.prod_univ_four]
        field_simp [kernel_nonzero_3 3]
      rw [e, map_mul, map_pow, hu2]
      exact (mul_lt_mul_iff_of_pos_right (pow_pos h_pos_n 6)).mpr h_not_in_triple
  · refine hY _ h ?_
    have e : C * (K0 / (u 2 * u 3)) ^ 7 * (u 2 ^ 6 * u 3 ^ 6) = u 0 ^ 2 * u 1 ^ 2 * K0 ^ 7 := by
      rw [hC]
      field_simp [kernel_nonzero_3 2, kernel_nonzero_3 3]
    have hw : w (u 2 ^ 6 * u 3 ^ 6) = norm_sup w u ^ 6 * norm_sup w u ^ 6 := by
      rw [map_mul, map_pow, map_pow, hu2, hu3]
    have e' : w (C * (K0 / (u 2 * u 3)) ^ 7) * (norm_sup w u ^ 6 * norm_sup w u ^ 6) =
        w (u 0 ^ 2 * u 1 ^ 2 * K0 ^ 7) := by
      rw [← hw, ← map_mul, e]
    refine (mul_lt_mul_iff_of_pos_right (mul_pos (pow_pos h_pos_n 6) (pow_pos h_pos_n 6))).mp ?_
    rw [e']
    have h7 : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    calc w (u 0 ^ 2 * u 1 ^ 2 * K0 ^ 7) = w (u 0) ^ 2 * norm_sup w u ^ 2 * w K0 ^ 7 := by
          rw [map_mul, map_mul, map_pow, map_pow, map_pow, hu1]
      _ ≤ w (u 0) ^ 2 * norm_sup w u ^ 2 * (w 2 * (norm_sup w u * m) ^ 2) ^ 7 := by
          gcongr
      _ = w 2 ^ 7 * ((w (u 0) * m ^ 7) ^ 2 * norm_sup w u ^ 16) := by
          simp only [mul_pow, ← pow_mul]
          rw [show norm_sup w u ^ 16 = norm_sup w u ^ 2 * norm_sup w u ^ (2 * 7) by rw [← pow_add]]
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ w 2 ^ 7 * ((M * norm_sup w u) ^ 2 * norm_sup w u ^ 16) := by
          gcongr
      _ < (M * norm_sup w u) ^ 2 * norm_sup w u ^ 16 :=
          mul_lt_of_lt_one_left (mul_pos (pow_pos (mul_pos m_pos_x h_pos_n) 2)
            (pow_pos h_pos_n 16)) h7
      _ = M ^ 2 * norm_sup w u ^ 6 * (norm_sup w u ^ 6 * norm_sup w u ^ 6) := by
          have e1 : (M * norm_sup w u) ^ 2 * norm_sup w u ^ 16 = M ^ 2 * norm_sup w u ^ 18 := by
            rw [mul_pow, mul_assoc, ← pow_add]
          have e2 : M ^ 2 * norm_sup w u ^ 6 * (norm_sup w u ^ 6 * norm_sup w u ^ 6) = M ^ 2 * norm_sup w u ^ 18 := by
            rw [mul_assoc, ← pow_add, ← pow_add]
          rw [e1, e2]

theorem perm_preserves_condition_tau {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (τ : Equiv.Perm (Fin 4)) : sub_equiv_inductive D (u ∘ τ) where
  eq := by
    show ∑ i, u (τ i) = 0
    rw [Equiv.sum_comp τ u]
    exact hu.eq
  ne i := hu.ne _
  off i j hij := hu.off _ _ (τ.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨τ.symm i, τ.symm j, by simpa using h⟩

theorem swap_composition_valuation_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (ρ : Equiv.Perm (Fin 4)) :
    product_weight D w δ (u ∘ ρ) =
      w ((∏ i, u i) * delta_symbol_half D δ (u (ρ 1) / u (ρ 3)) (u (ρ 2) / u (ρ 3)) ^ 7) / norm_sup w u ^ 4 := by
  unfold product_weight
  rw [max_valuation_permutation_invariance, show ∏ i, (u ∘ ρ) i = ∏ i, u i from Equiv.prod_comp ρ u]
  rfl

theorem product_valuation_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b c e : Fin 4)
    (hP : ∏ i, u i = u a * u b * (u c * u e)) :
    w ((∏ i, u i) * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7) / norm_sup w u ^ 4 ≤ pp D w u a b := by
  have hle : ∀ i, w (u i) ≤ norm_sup w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : 0 < norm_sup w u :=
    lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu a))) (hle a)
  unfold pp
  rw [hP, show norm_sup w u ^ 4 = norm_sup w u ^ 2 * norm_sup w u ^ 2 by rw [← pow_add],
    show u a * u b * (u c * u e) * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7 =
      u a * u b * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7 * (u c * u e) by ring, map_mul, mul_div_mul_comm]
  refine mul_le_of_le_one_right' ?_
  rw [div_le_one₀ (pow_pos hN 2), map_mul, sq]
  exact mul_le_mul' (hle c) (hle e)

theorem swap_symmetry_valuation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (P : F) (N : Γ) (g h : F) :
    w (P * delta_symbol_half D δ g h ^ 7) / N = w (P * delta_symbol_half D δ h g ^ 7) / N := by
  have e : delta_symbol_half D δ g h = -delta_symbol_half D δ h g := by
    unfold delta_symbol_half symbol
    ring
  rw [e, map_mul, map_mul, map_pow, map_pow, Valuation.map_neg]

theorem transitive_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (P : F) (N M : Γ) (a b c : Fin 4)
    (h1 : w (P * delta_symbol_half D δ (u a / u c) (u b / u c) ^ 7) / N ≤ M)
    (h3 : w (P * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7) / N ≤ M) (h4 : w (P * derivative_ratio_valuation_dichotomy_main D (u b / u c) ^ 7) / N ≤ M) :
    w (P * delta_symbol_half D δ (u c / u b) (u a / u b) ^ 7) / N ≤ M := by
  rw [← one_div_div (u b) (u c), ← div_div_div_cancel_right₀ (hu c) (u a) (u b)]
  rw [← div_div_div_cancel_right₀ (hu c) (u a) (u b)] at h3
  have hE := derivation_quotient_valuation_bound_valuation_permutation_derivations D w δ h2 hA (u a / u c) (u b / u c) (div_ne_zero (hu a) (hu c))
    (div_ne_zero (hu b) (hu c))
  have key : ∀ z : F, w (delta_symbol_half D δ (1 / (u b / u c)) (u a / u c / (u b / u c))) ≤ w z →
      w (P * delta_symbol_half D δ (1 / (u b / u c)) (u a / u c / (u b / u c)) ^ 7) / N ≤
        w (P * z ^ 7) / N := by
    intro z hz
    have hmono : ∀ A B : Γ, A ≤ B → w P * A ^ 7 / N ≤ w P * B ^ 7 / N := fun A B h => by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
    simp only [map_mul, map_pow]
    exact hmono _ _ hz
  rcases le_max_iff.1 hE with h | h
  · exact (key _ h).trans h1
  rcases le_max_iff.1 h with h | h
  · exact (key _ h).trans h3
  · exact (key _ h).trans h4

theorem main_inequality_case_10 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (hF : q_add_mul_structure w δ q) (many_hyp_implies : quadratic_form_val_bound) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (hjk : ∀ k, product_weight D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hu0 : w (u 0) = norm_sup w u) (hu2 : w (u 2) = norm_sup w u) (hu3 : w (u 3) = norm_sup w u)
    (iterated_tower_bounds_2 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i) ^ 2 * (specific_cross_term D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2)
    (implies_chain_step : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, u i) ^ 2 * (specific_cross_term D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2) :
    pp D w u 1 0 * (w ((∏ i, u i) * weight_function_sum_of_ratios D (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))) ^ 7) /
      norm_sup w u ^ 4) < M ^ 2 := by
  set τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3 with hτ
  have e0 : τ 0 = 1 := by rw [hτ]; decide
  have e1 : τ 1 = 0 := by rw [hτ]; decide
  have e2 : τ 2 = 3 := by rw [hτ]; decide
  have ratio_bilinear_derivation_difference : τ 3 = 2 := by rw [hτ]; decide
  have kernel_nonzero_3 := hu.ne
  have hP : ∏ i, (u ∘ τ) i = ∏ i, u i := Equiv.prod_comp τ u
  have hN : norm_sup w (u ∘ τ) = norm_sup w u := max_valuation_permutation_invariance w u τ
  have hpp' : ∀ i j, pp D w (u ∘ τ) i j ≤ M := fun i j => by
    have := hpp (τ i) (τ j)
    unfold pp at this ⊢
    rw [hN]
    exact this
  have local_invariant_smooth : ∀ a b c e : Fin 4, ∏ i, u i = u a * u b * (u c * u e) →
      w ((∏ i, u i) * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7) / norm_sup w u ^ 4 ≤ M := fun a b c e h =>
    (product_valuation_ratio_bound D w u kernel_nonzero_3 a b c e h).trans (hpp a b)
  have drop_first_var_aeval : w ((∏ i, u i) * delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3) ^ 7) / norm_sup w u ^ 4 ≤ M := by
    have := hjk 0
    rw [swap_composition_valuation_identity] at this
    exact this
  have product_le_c_m_sq_both_le_m : w ((∏ i, u i) * delta_symbol_half D δ (u 0 / u 3) (u 2 / u 3) ^ 7) / norm_sup w u ^ 4 ≤ M := by
    have := hjk 1
    rw [swap_composition_valuation_identity] at this
    exact this
  have product_le_c_m_sq_one_le_cm : w ((∏ i, u i) * delta_symbol_half D δ (u 0 / u 3) (u 1 / u 3) ^ 7) / norm_sup w u ^ 4 ≤ M := by
    have := hjk 2
    rw [swap_composition_valuation_identity, swap_symmetry_valuation] at this
    exact this
  have product_le_c_m_sq_one_le_cm_sym : w ((∏ i, u i) * delta_symbol_half D δ (u 1 / u 0) (u 2 / u 0) ^ 7) / norm_sup w u ^ 4 ≤ M := by
    have := hjk 3
    rw [swap_composition_valuation_identity] at this
    exact this
  have j_lt_k : ∀ k, product_weight D w δ ((u ∘ τ) ∘ Equiv.swap 0 k) ≤ M := by
    intro k
    rw [show (u ∘ ⇑τ) ∘ ⇑(Equiv.swap 0 k) = u ∘ ⇑(τ * Equiv.swap 0 k) from rfl, swap_composition_valuation_identity]
    fin_cases k
    · show w ((∏ i, u i) * delta_symbol_half D δ (u 0 / u 2) (u 3 / u 2) ^ 7) / norm_sup w u ^ 4 ≤ M
      rw [swap_symmetry_valuation]
      exact transitive_ratio_bound D w δ h2 hA u kernel_nonzero_3 _ _ M 0 2 3 product_le_c_m_sq_both_le_m
        (local_invariant_smooth 0 2 1 3 (by rw [Fin.prod_univ_four]; ring))
        (local_invariant_smooth 2 3 0 1 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i) * delta_symbol_half D δ (u 1 / u 2) (u 3 / u 2) ^ 7) / norm_sup w u ^ 4 ≤ M
      rw [swap_symmetry_valuation]
      exact transitive_ratio_bound D w δ h2 hA u kernel_nonzero_3 _ _ M 1 2 3 drop_first_var_aeval
        (local_invariant_smooth 1 2 0 3 (by rw [Fin.prod_univ_four]; ring))
        (local_invariant_smooth 2 3 0 1 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i) * delta_symbol_half D δ (u 0 / u 2) (u 1 / u 2) ^ 7) / norm_sup w u ^ 4 ≤ M
      exact transitive_ratio_bound D w δ h2 hA u kernel_nonzero_3 _ _ M 1 2 0 product_le_c_m_sq_one_le_cm_sym
        (local_invariant_smooth 1 2 0 3 (by rw [Fin.prod_univ_four]; ring))
        (local_invariant_smooth 2 0 1 3 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i) * delta_symbol_half D δ (u 0 / u 1) (u 3 / u 1) ^ 7) / norm_sup w u ^ 4 ≤ M
      rw [swap_symmetry_valuation]
      exact transitive_ratio_bound D w δ h2 hA u kernel_nonzero_3 _ _ M 0 1 3 product_le_c_m_sq_one_le_cm
        (local_invariant_smooth 0 1 2 3 (by rw [Fin.prod_univ_four]; ring))
        (local_invariant_smooth 1 3 0 2 (by rw [Fin.prod_univ_four]; ring))
  have not_in_iterated_tower : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, (u ∘ τ) i) ^ 2 * (specific_cross_term D δ q ((u ∘ τ) ∘ σ) / (u ∘ τ) (σ 0)) ^ 7 / (u ∘ τ) (σ 0)) <
        M ^ 2 := by
    intro σ hσ
    have := implies_chain_step (τ * σ) (by rw [Equiv.Perm.mul_apply, hσ, e2])
    rw [hP]
    exact this
  have h_not_in_triple : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, (u ∘ τ) i) ^ 2 * (specific_cross_term D δ q ((u ∘ τ) ∘ σ) / (u ∘ τ) (σ 0)) ^ 7 / (u ∘ τ) (σ 0)) <
        M ^ 2 := by
    intro σ hσ
    have := iterated_tower_bounds_2 (τ * σ) (by rw [Equiv.Perm.mul_apply, hσ, ratio_bilinear_derivation_difference])
    rw [hP]
    exact this
  have hv1 : w ((u ∘ τ) 1) = norm_sup w (u ∘ τ) := by
    rw [hN, Function.comp_apply, e1]; exact hu0
  have global_presentation_existence_conjecture_trivial : w ((u ∘ τ) 2) = norm_sup w (u ∘ τ) := by
    rw [hN, Function.comp_apply, e2]; exact hu3
  have h_projection : w ((u ∘ τ) 3) = norm_sup w (u ∘ τ) := by
    rw [hN, Function.comp_apply, ratio_bilinear_derivation_difference]; exact hu2
  have f := main_inequality_case_01 D (u ∘ τ) (perm_preserves_condition_tau D u hu τ) w δ q h2 hA hF many_hyp_implies M hM hpp' j_lt_k hv1 global_presentation_existence_conjecture_trivial
    h_projection not_in_iterated_tower h_not_in_triple
  have hp : pp D w (u ∘ τ) 0 1 = pp D w u 1 0 := by
    unfold pp
    rw [hN, Function.comp_apply, Function.comp_apply, e0, e1]
  rw [hp, hP, hN] at f
  exact f

theorem ratio_subtraction_rule {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) : derivative_ratio_valuation_dichotomy_main D (a / b) = derivative_ratio_valuation_dichotomy_main D a - derivative_ratio_valuation_dichotomy_main D b := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem perm_preserves_condition_sigma {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (σ : Equiv.Perm (Fin 4)) : sub_equiv_inductive D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem equal_valuation_product_simplification {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (hN : ∀ i, w (u i) = norm_sup w u) (k : Fin 4) (E : F) :
    w ((∏ i, u i) ^ 2 * (E / u k) ^ 7 / u k) = w E ^ 7 := by
  have transition_matrix_existence : w (u k) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu k)
  have h1 : ∀ i, w (u i / u k) = 1 := fun i => by
    rw [map_div₀, hN i, ← hN k, div_self transition_matrix_existence]
  have h2 : (∏ i, u i) ^ 2 * (E / u k) ^ 7 / u k = E ^ 7 * (∏ i, (u i / u k)) ^ 2 := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have := hu k
    field_simp
  rw [h2, map_mul, map_pow, map_pow, map_prod]
  simp [h1]

theorem max_seventh_power_le (a b c : Γ) (ha : a ^ 7 ≤ c) (hb : b ^ 7 ≤ c) : max a b ^ 7 ≤ c := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem main_equality_case_03 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (hF : q_add_mul_structure w δ q) (many_hyp_implies : quadratic_form_val_bound) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (hjk : ∀ k, product_weight D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hN : ∀ i, w (u i) = norm_sup w u)
    (analytic_approx : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 1 →
      w ((∏ i, u i) ^ 2 * (specific_cross_term D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) = M ^ 2)
    (iterated_tower_bounds_2 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i) ^ 2 * (specific_cross_term D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2) :
    pp D w u 0 3 * (w ((∏ i, u i) * weight_function_sum_of_ratios D u ^ 7) / norm_sup w u ^ 4) = M ^ 2 := by
  have kernel_nonzero_3 : ∀ i, u i ≠ 0 := hu.ne
  have valuation_bound_submodule_2 : norm_sup w u ≠ 0 := by rw [← hN 0]; exact (Valuation.ne_zero_iff w).2 (kernel_nonzero_3 0)
  have omega1_relation : 0 < M := zero_lt_iff.2 hM
  have h_pp_eq_pow : ∀ i j, pp D w u i j = w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 := fun i j => by
    unfold pp
    rw [map_mul, map_mul, map_pow, hN i, hN j, ← sq, mul_comm]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)
  have hom : ∀ i j, w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 ≤ M := fun i j => by rw [← h_pp_eq_pow]; exact hpp i j
  have j_eq_j_prime : ∀ l : Fin 4, l ≠ 0 → l ≠ 3 → w (delta_symbol_half D δ (u l / u 3) (u 0 / u 3)) ^ 7 ≤ M := by
    intro l h_last_bound h_witness_21
    have := valuation_ratio_bound_valuation_permutation_derivations D w δ u kernel_nonzero_3 h2 hA M hpp hjk 0 3 l (by decide) (Ne.symm h_last_bound) (Ne.symm h_witness_21)
      (fun m _ => hN m)
    rwa [hN 0, div_self valuation_bound_submodule_2, one_mul] at this
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ l : Fin 4, l ≠ 0 → l ≠ 3 → size D w δ (u l / u 3) (u 0 / u 3) ^ 7 ≤ M :=
    fun l h_last_bound h_witness_21 => max_seventh_power_le _ _ _ (j_eq_j_prime l h_last_bound h_witness_21) (max_seventh_power_le _ _ _ (hom _ _) (hom _ _))
  have hs0 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 0 = 1 := by decide
  have hs1 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 := by decide
  have pfaffian_as_determinant_of_submatrix : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 2 = 0 := by decide
  have h_unit_valuation : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 := by decide
  have height_of_finite_family_nonneg : (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) 0 = 2 := by
    decide
  have hK := (many_hyp_implies K F D (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)))
    (perm_preserves_condition_sigma D u hu _) w δ q h2 hA hF (by rw [max_valuation_permutation_invariance]; exact hN _)).2
  have not_in_t1 := analytic_approx (Equiv.swap 0 1 * Equiv.swap 1 2) hs0
  have not_in_iterated_tower := iterated_tower_bounds_2 (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1) height_of_finite_family_nonneg
  rw [hs0, equal_valuation_product_simplification w u kernel_nonzero_3 hN] at not_in_t1
  rw [height_of_finite_family_nonneg, equal_valuation_product_simplification w u kernel_nonzero_3 hN] at not_in_iterated_tower
  have e2 : specific_cross_term D δ q (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 :
      Equiv.Perm (Fin 4))) =
      specific_cross_term D δ q ((u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) ∘
        ⇑(Equiv.swap 0 1)) :=
    rfl
  rw [e2] at not_in_iterated_tower
  simp only [Function.comp_apply, hs0, hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation, weight_function_sum_of_ratios] at hK
  generalize specific_cross_term D δ q (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) = A1 at hK not_in_t1
  generalize specific_cross_term D δ q ((u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) ∘
    ⇑(Equiv.swap 0 1)) = A2 at hK not_in_iterated_tower
  have hT : max (max (w (u 2) * size D w δ (u 2 / u 3) (u 0 / u 3))
      (w (u 1) * size D w δ (u 1 / u 3) (u 0 / u 3))) (w (u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3))) ^ 7 ≤
      norm_sup w u ^ 7 * M := by
    refine max_seventh_power_le _ _ _ (max_seventh_power_le _ _ _ ?_ ?_) ?_
    · rw [mul_pow, hN]; exact mul_le_mul_right (log_height_upper_bound_height_bounds_and_monotonicity 2 (by decide) (by decide)) _
    · rw [mul_pow, hN]; exact mul_le_mul_right (log_height_upper_bound_height_bounds_and_monotonicity 1 (by decide) (by decide)) _
    · rw [map_mul, mul_pow, hN]; exact mul_le_mul_right (hom 0 3) _
  have exists_lift_with_decomposition : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
  have hNM : 0 < norm_sup w u ^ 7 * M := mul_pos (pow_pos (zero_lt_iff.2 valuation_bound_submodule_2) 7) omega1_relation
  have hX : w (u 2 ^ 2 * A1 + u 1 ^ 2 * A2 -
      u 1 * u 2 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) * (derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) + derivative_ratio_valuation_dichotomy_main D (u 0 / u 3))) <
      norm_sup w u ^ 2 * w A1 := by
    refine lt_of_pow_lt_pow_left' 7 (lt_of_le_of_lt (pow_le_pow_left' hK 7) ?_)
    rw [mul_pow, ← pow_mul, mul_comm 2 7, pow_mul]
    calc _ ≤ w 2 ^ 7 * (norm_sup w u ^ 7 * M) ^ 2 := mul_le_mul_right (pow_le_pow_left' hT 2) _
      _ < (norm_sup w u ^ 7 * M) ^ 2 := mul_lt_of_lt_one_left (pow_pos hNM 2) exists_lift_with_decomposition
      _ = (norm_sup w u ^ 2 * w A1) ^ 7 := by rw [mul_pow, mul_pow, not_in_t1, ← pow_mul, ← pow_mul]
  have h_iterate_eq : w (u 1 ^ 2 * A2) < norm_sup w u ^ 2 * w A1 := by
    rw [map_mul, map_pow, hN]
    exact mul_lt_mul_of_pos_left (lt_of_pow_lt_pow_left' 7 (not_in_t1 ▸ not_in_iterated_tower))
      (pow_pos (zero_lt_iff.2 valuation_bound_submodule_2) 2)
  have hsplit : u 1 * u 2 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) * (derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) + derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) =
      u 2 ^ 2 * A1 + (u 1 ^ 2 * A2 - (u 2 ^ 2 * A1 + u 1 ^ 2 * A2 -
        u 1 * u 2 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) * (derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) + derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)))) := by ring
  have group_inclusion_hypothesis := congrArg w hsplit
  rw [Valuation.map_add_eq_of_lt_left]
    at group_inclusion_hypothesis
  swap
  · rw [map_mul, map_pow, hN]; exact Valuation.map_sub_lt w h_iterate_eq hX
  simp only [map_mul, map_pow, hN] at group_inclusion_hypothesis
  rw [← sq, mul_assoc] at group_inclusion_hypothesis
  have equiv_left_ne_zero : w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) + derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) = w A1 :=
    mul_left_cancel₀ (pow_ne_zero 2 valuation_bound_submodule_2) group_inclusion_hypothesis
  have coord_pow_eq_m_sq : w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) ^ 7 * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) + derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) ^ 7 = M ^ 2 := by
    rw [← mul_pow, equiv_left_ne_zero, not_in_t1]
  have hg' : M ≤ w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) + derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) ^ 7 := by
    by_contra hlt
    rw [not_le] at hlt
    have := lt_of_le_of_lt (mul_le_mul_left (hom 0 3) _) (mul_lt_mul_of_pos_left hlt omega1_relation)
    rw [coord_pow_eq_m_sq, ← sq] at this
    exact lt_irrefl _ this
  have h_length_bound_2 : weight_function_sum_of_ratios D u = (derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) + derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) - 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) := by
    unfold weight_function_sum_of_ratios
    rw [ratio_subtraction_rule D _ _ (kernel_nonzero_3 0) (kernel_nonzero_3 1), ratio_subtraction_rule D _ _ (kernel_nonzero_3 2) (kernel_nonzero_3 3),
      ratio_subtraction_rule D _ _ (kernel_nonzero_3 1) (kernel_nonzero_3 2), ratio_subtraction_rule D _ _ (kernel_nonzero_3 0) (kernel_nonzero_3 3)]
    ring
  have h_j_bound_2 : w (2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 2)) < w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) + derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) := by
    refine lt_of_pow_lt_pow_left' 7 (lt_of_lt_of_le ?_ hg')
    rw [map_mul, mul_pow]
    exact lt_of_le_of_lt (mul_le_mul_right (hom 1 2) _) (mul_lt_of_lt_one_left omega1_relation exists_lift_with_decomposition)
  have h_weight_eq_4 : w (weight_function_sum_of_ratios D u) = w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) + derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) := by
    rw [h_length_bound_2]; exact Valuation.map_sub_eq_of_lt_left w h_j_bound_2
  have hP : w (∏ i, u i) = norm_sup w u ^ 4 := by
    rw [map_prod]; simp [hN]
  rw [h_pp_eq_pow 0 3, map_mul, map_pow, hP, h_weight_eq_4, mul_div_cancel_left₀ _ (pow_ne_zero 4 valuation_bound_submodule_2)]
  exact coord_pow_eq_m_sq

theorem valuation_order_from_pp_order {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hN : ∀ i, w (u i) = norm_sup w u) (hu : ∀ i, u i ≠ 0)
    (G : Γ) (h : pp D w u 0 1 * G < pp D w u 0 3 * G) :
    w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) < w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) := by
  have hn : norm_sup w u ≠ 0 := by
    rw [← hN 0]
    exact (map_ne_zero w).2 (hu 0)
  have key : ∀ j, pp D w u 0 j = w (derivative_ratio_valuation_dichotomy_main D (u 0 / u j)) ^ 7 := by
    intro j
    unfold pp
    rw [map_mul, map_mul, map_pow, hN 0, hN j]
    rw [show norm_sup w u * norm_sup w u * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u j)) ^ 7 =
        w (derivative_ratio_valuation_dichotomy_main D (u 0 / u j)) ^ 7 * norm_sup w u ^ 2 by rw [sq]; exact mul_comm _ _]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)
  have h' := lt_of_mul_lt_mul_right' h
  rw [key, key] at h'
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h'

end valuation_permutation_derivations

theorem valuation_equality_and_ratio_bound_placeholder : valuation_equality_and_ratio_bound := by
  intro h_local_analytic_frac K F _ _ _ _ _ D u hu w δ q exists_lift_with_decomposition hA hF morphism_evaluation_at_points sum_three_permuted_u_equals_one r1 h_morphism_2 h_decomp_3
  obtain ⟨⟨_, _, many_hyp_implies, _⟩, h_im_bound, _, h_nu_in_lattice, _, _⟩ := h_local_analytic_frac
  have term_anbrpi := valuation_permutation_derivations.neg_condition_permutation_invariance D w u morphism_evaluation_at_points
  obtain ⟨hM, hB⟩ := valuation_permutation_derivations.main_valuation_bound_with_derivations D u hu w δ q exists_lift_with_decomposition hA hF h_nu_in_lattice h_im_bound morphism_evaluation_at_points
  have kernel_nonzero_3 : ∀ i, u i ≠ 0 := hu.ne
  have hle : ∀ i, w (u i) ≤ norm_sup w u := fun i => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hep : pair_sup D w u ≤ valuation_permutation_derivations.valuation_max_of_derivations D w δ u := le_max_left _ _
  have hpp : ∀ i j, pp D w u i j ≤ valuation_permutation_derivations.valuation_max_of_derivations D w δ u := fun i j =>
    le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))) hep
  have hjk : ∀ k, product_weight D w δ (u ∘ Equiv.swap 0 k) ≤ valuation_permutation_derivations.valuation_max_of_derivations D w δ u := fun k =>
    le_trans (Finset.le_sup (f := fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k))
      (le_max_right _ _)
  have h_norm_convergence := valuation_permutation_derivations.max_valuation_permutation_invariance w u
  have ty1 : ∀ σ : Equiv.Perm (Fin 4), w (u (σ 0)) = norm_sup w u →
      solution_form D w δ q (u ∘ σ) (specific_cross_term D δ q (u ∘ σ) / u (σ 0)) := fun σ h =>
    Or.inr ⟨fun i => term_anbrpi (σ * Equiv.swap 1 i.succ : Equiv.Perm (Fin 4)), Or.inl ⟨by rw [h_norm_convergence]; exact h, rfl⟩⟩
  have lo : ∀ k : Fin 4, w (u k) = norm_sup w u → ¬ perm_invariant_valuation_property D w δ q u k → ∀ σ : Equiv.Perm (Fin 4), σ 0 = k →
      w ((∏ i, u i) ^ 2 * (specific_cross_term D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < valuation_permutation_derivations.valuation_max_of_derivations D w δ u ^ 2 := by
    intro k hk hr σ hσ
    subst hσ
    exact ((hB σ _ (ty1 σ hk)).2.2) hr
  have exists_padic_alg_cl : ∀ σ : Equiv.Perm (Fin 4), w (u (σ 0)) < norm_sup w u → w (u (σ 2)) = norm_sup w u →
      w (u (σ 3)) = norm_sup w u → perm_invariant_valuation_property D w δ q u (σ 0) →
      pp D w u (σ 0) (σ 1) = valuation_permutation_derivations.valuation_max_of_derivations D w δ u ∧
        w ((∏ i, u i) * weight_function_sum_of_ratios D (u ∘ σ) ^ 7) / norm_sup w u ^ 4 = valuation_permutation_derivations.valuation_max_of_derivations D w δ u := by
    intro σ h0 h2 h3 hr
    have hIs : solution_form D w δ q (u ∘ σ) ((u ∘ σ) 0 * specific_cross_term D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
        derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 1 / (u ∘ σ) 3) * weight_function_sum_of_ratios D (u ∘ σ) / (u ∘ σ) 2) :=
      Or.inr ⟨fun i => term_anbrpi (σ * Equiv.swap 1 i.succ : Equiv.Perm (Fin 4)), Or.inr ⟨by rw [h_norm_convergence]; exact h0,
        by rw [h_norm_convergence]; exact h2, by rw [h_norm_convergence]; exact h3, rfl⟩⟩
    have e2 : (σ * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) 0 = σ 2 := by simp [Equiv.Perm.mul_apply]
    have h_k_exists := (hB (σ * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) _ (ty1 (σ * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) (by rw [e2]; exact h2))).1
    rw [e2] at h_k_exists
    exact valuation_permutation_derivations.valuation_pairwise_equality_under_constraints D w δ q u kernel_nonzero_3 _ hM hpp σ h0 h2 h3 ((hB σ _ hIs).2.1 hr) h_k_exists
  have h_weight_split_bound : ∀ σ : Equiv.Perm (Fin 4), ∀ j, j ≠ σ 0 → j = σ 1 ∨ j = σ 2 ∨ j = σ 3 := by
    intro σ j hj
    obtain ⟨i, rfl⟩ := σ.surjective j
    fin_cases i
    · exact absurd rfl hj
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have sigma_tendsto_at_top : ∀ k : Fin 4, w (u k) < norm_sup w u → perm_invariant_valuation_property D w δ q u k → ∀ j, j ≠ k → w (u j) = norm_sup w u := by
    intro k hk hr j hj
    obtain ⟨σ, E, hσ, hIs, norm_sq_eq_x⟩ := hr
    subst hσ
    have hr' : perm_invariant_valuation_property D w δ q u (σ 0) := ⟨σ, E, rfl, hIs, norm_sq_eq_x⟩
    rcases hIs with ⟨hn, -⟩ | ⟨-, ⟨h1, -⟩ | ⟨-, h2, h3, -⟩⟩
    · exact absurd hn (term_anbrpi σ)
    · rw [h_norm_convergence] at h1; exact absurd h1 hk.ne
    · rw [h_norm_convergence] at h2 h3
      have hp := (exists_padic_alg_cl σ hk h2 h3 hr').1
      have h1 : w (u (σ 1)) = norm_sup w u := by
        refine le_antisymm (hle _) (not_lt.1 fun hlt => ?_)
        have hc := valuation_permutation_derivations.pairwise_valuation_strict_upper_bound D w u hu (σ 0) (σ 1) (σ.injective.ne (by decide)) hk hlt
        rw [hp] at hc
        exact absurd hc (not_lt.2 hep)
      rcases h_weight_split_bound σ j hj with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
  have hu0 : w (u 0) = norm_sup w u := by
    refine le_antisymm (hle 0) (not_lt.1 fun h0 => ?_)
    have hb := sigma_tendsto_at_top 0 h0 sum_three_permuted_u_equals_one
    have p := exists_padic_alg_cl 1 h0 (hb 2 (by decide)) (hb 3 (by decide)) sum_three_permuted_u_equals_one
    have p1 : pp D w u 0 1 = valuation_permutation_derivations.valuation_max_of_derivations D w δ u := p.1
    have p2 : w ((∏ i, u i) * weight_function_sum_of_ratios D u ^ 7) / norm_sup w u ^ 4 = valuation_permutation_derivations.valuation_max_of_derivations D w δ u := p.2
    have f := valuation_permutation_derivations.main_inequality_case_01 D u hu w δ q exists_lift_with_decomposition hA hF many_hyp_implies _ hM hpp hjk (hb 1 (by decide))
      (hb 2 (by decide)) (hb 3 (by decide)) (lo 2 (hb 2 (by decide)) h_morphism_2) (lo 3 (hb 3 (by decide)) h_decomp_3)
    rw [p1, p2, ← sq] at f
    exact lt_irrefl _ f
  have hu1 : w (u 1) = norm_sup w u := by
    refine le_antisymm (hle 1) (not_lt.1 fun h1 => ?_)
    have hb := sigma_tendsto_at_top 1 h1 r1
    have t0 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0 = 1 := by decide
    have t1 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 0 := by decide
    have t2 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 := by decide
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 := by decide
    have p := exists_padic_alg_cl (Equiv.swap 0 1 * Equiv.swap 2 3) (by rw [t0]; exact h1) (by rw [t2]; exact hb 3 (by decide))
      (by rw [bound_on_bind_one_pow_lie_lattice_entry_bounds]; exact hb 2 (by decide)) (by rw [t0]; exact r1)
    obtain ⟨p1, p2⟩ := p
    rw [t0, t1] at p1
    have g := valuation_permutation_derivations.main_inequality_case_10 D u hu w δ q exists_lift_with_decomposition hA hF many_hyp_implies _ hM hpp hjk hu0
      (hb 2 (by decide)) (hb 3 (by decide)) (lo 2 (hb 2 (by decide)) h_morphism_2) (lo 3 (hb 3 (by decide)) h_decomp_3)
    rw [p1, p2, ← sq] at g
    exact lt_irrefl _ g
  refine ⟨hu0, hu1, fun hu2 hu3 => ?_⟩
  have hN : ∀ i, w (u i) = norm_sup w u := by
    intro i; fin_cases i
    · exact hu0
    · exact hu1
    · exact hu2
    · exact hu3
  have f := valuation_permutation_derivations.main_inequality_case_01 D u hu w δ q exists_lift_with_decomposition hA hF many_hyp_implies _ hM hpp hjk hu1 hu2 hu3 (lo 2 hu2 h_morphism_2)
    (lo 3 hu3 h_decomp_3)
  have h := valuation_permutation_derivations.main_equality_case_03 D u hu w δ q exists_lift_with_decomposition hA hF many_hyp_implies _ hM hpp hjk hN
    (fun σ hσ => (hB σ _ (ty1 σ (by rw [hσ]; exact hu1))).2.1 (by rw [hσ]; exact r1)) (lo 2 hu2 h_morphism_2)
  exact valuation_permutation_derivations.valuation_order_from_pp_order D w u hN kernel_nonzero_3 _ (by rw [h]; exact f)

end bounded_height_framework.valuation_dichotomy_main
