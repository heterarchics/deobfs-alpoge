import Mathlib
import Proofs.coordinate_subspace_projection
import Proofs.period_lattice_independence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z Module

noncomputable section

variable {l : ℂ} (Λ : lattice_relation_data l)

theorem lattice_index_first_two_coords {i : Fin 4} (hi : (i : ℕ) < 2) : Λ.fromBlocks_2 i = Λ.L1 := by
  simp [lattice_relation_data.fromBlocks_2, hi]

theorem lattice_index_last_two_coords {i : Fin 4} (hi : ¬ (i : ℕ) < 2) : Λ.fromBlocks_2 i = Λ.L2 := by
  simp [lattice_relation_data.fromBlocks_2, hi]

theorem single_embeds_into_lattice (j : Fin 4) {t : ℂ} (ht : t ∈ (Λ.fromBlocks_2 j).lattice) :
    Pi.single j t ∈ Λ.transfer_structure_linear_algebra_transfer := by
  rw [lattice_relation_data.transfer_structure_linear_algebra_transfer, AddSubgroup.mem_pi]
  intro i _
  by_cases hij : i = j
  · subst hij; simpa using ht
  · simp [hij]

theorem product_set_component_in_lattice {J : Finset (Fin 4)} {x : Fin 4 → ℂ} (hx : x ∈ lattice_meet_coordinate Λ J) (i : Fin 4) :
    x i ∈ (Λ.fromBlocks_2 i).lattice := by
  have h1 : x ∈ Λ.transfer_structure_linear_algebra_transfer := (AddSubgroup.mem_inf.mp hx).1
  rw [lattice_relation_data.transfer_structure_linear_algebra_transfer, AddSubgroup.mem_pi] at h1
  exact h1 i (Set.mem_univ i)

theorem det_nonzero_one_point (hN : Λ.N ≠ 0) : (Λ.M.det : ℂ) ≠ 0 := by
  have : Λ.M.det ≠ 0 := fun h => hN (by simp [lattice_relation_data.N, h])
  exact_mod_cast this

theorem coordinate_product_cmm_eval (u : Fin 2 → ℂ) :
    Matrix.toLin' Λ.admissibility_condition_hensel_lift_isometry_admissibility u = ![(Λ.M 0 0 : ℂ) * u 0 + (Λ.M 0 1 : ℂ) * u 1,
      (Λ.M 1 0 : ℂ) * u 0 + (Λ.M 1 1 : ℂ) * u 1, u 0, u 1] := by
  funext k
  fin_cases k <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, lattice_relation_data.admissibility_condition_hensel_lift_isometry_admissibility, Fin.sum_univ_two]

theorem power_bound_implies_linear (m K s : ℕ) (hs : 1 ≤ s) (h : m * (K ^ 2 + 1) ^ s ≤ K ^ 3) : m ≤ K := by
  have h1 : K ^ 2 + 1 ≤ (K ^ 2 + 1) ^ s := Nat.le_self_pow (by omega) _
  have h2 : m * (K ^ 2 + 1) ≤ K ^ 3 := le_trans (Nat.mul_le_mul_left _ h1) h
  by_contra hc
  push Not at hc
  have : (K + 1) * (K ^ 2 + 1) ≤ m * (K ^ 2 + 1) := Nat.mul_le_mul_right _ hc
  nlinarith

theorem n_bound_via_vector_projection (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k)
    (v : Fin 4 → ℂ) (cons_le_sum_pairs : v ≠ 0) (h_t_sub : v ∈ Λ.period_range_submodule) (K : ℕ)
    (H : ∀ (J : Finset (Fin 4)) (h : IsCompl (recurrence_seq J) (ℂ ∙ v)) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.transfer_structure_linear_algebra_transfer, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ lattice_meet_coordinate Λ J → γ = γ') →
        Γ.card * (K ^ 2 + 1) ^ sig Λ h ≤ K ^ J.card) :
    Λ.N ≤ K ^ 2 := by
  classical
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  let f : Fin 4 → ℝ := fun k => if (k : ℕ) < 2 then ‖v k‖ ^ 2 else (Λ.N : ℝ) * ‖v k‖ ^ 2
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ f ⟨0, Finset.mem_univ 0⟩
  have rational_in_zmultiples_implies_zero : ∀ k, f k = 0 → v k = 0 := by
    intro k hk
    simp only [f] at hk
    split_ifs at hk
    · simpa using hk
    · have : ‖v k‖ ^ 2 = 0 := by
        rcases mul_eq_zero.mp hk with h | h
        · linarith
        · exact h
      simpa using this
  have f_nonneg : ∀ k, 0 ≤ f k := fun k => by
    simp only [f]; split_ifs <;> positivity
  have h_j_bound : v j ≠ 0 := by
    intro h_j_bound
    apply cons_le_sum_pairs
    funext k
    apply rational_in_zmultiples_implies_zero
    have h1 := hj k (Finset.mem_univ k)
    have h2 : f j = 0 := by simp [f, h_j_bound]
    linarith [f_nonneg k]
  set J := Finset.univ.erase j with left_kernel_of_one_minus_eps
  have witness_exists : j ∉ J := Finset.notMem_erase j _
  have h_mem_iff_3 : ∀ y : Fin 4 → ℂ, y j = 0 → y ∈ recurrence_seq J := by
    intro y hy k hk
    have : k = j := by
      by_contra hkj
      exact hk (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
    rw [this, hy]
  have hc : IsCompl (recurrence_seq J) (ℂ ∙ v) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hxv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxv
      have : a * v j = 0 := by simpa using hx j witness_exists
      rcases mul_eq_zero.mp this with h | h
      · rw [h, zero_smul]
      · exact absurd h h_j_bound
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      refine Submodule.mem_sup.mpr ⟨x - (x j / v j) • v, h_mem_iff_3 _ ?_, (x j / v j) • v,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v), by abel⟩
      simp [h_j_bound]
  have h_vf_bound : ∀ x, proj hc x = x - (x j / v j) • v := by
    intro x
    apply compl_proj_uniqueness hc (h_mem_iff_3 _ (by simp [h_j_bound]))
    rw [sub_sub_cancel]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  have hWV : ¬ Λ.period_range_submodule ≤ ℂ ∙ v := by
    intro hle
    have := Submodule.finrank_mono hle
    rw [finrank_eq_two_x, finrank_span_singleton cons_le_sum_pairs] at this
    omega
  have hs := sig_pos Λ hc hWV
  have height_sum_bound_6 : J.card = 3 := by
    rw [left_kernel_of_one_minus_eps, Finset.card_erase_of_mem (Finset.mem_univ j)]; rfl
  obtain ⟨m, hm1, h_abs_m_eq, main_conjunction_third_group_holds⟩ := finsupp_of_fin_function Λ hc _ _ (Nat.one_le_pow _ _ (by omega)) (H J hc)
  rw [height_sum_bound_6] at h_abs_m_eq
  have minpoly_nat_degree_ne_zero := power_bound_implies_linear m K _ hs h_abs_m_eq
  obtain ⟨u, hu⟩ := h_t_sub
  rw [coordinate_product_cmm_eval] at hu
  have eval_constant_coeff : v 0 = (Λ.M 0 0 : ℂ) * u 0 + (Λ.M 0 1 : ℂ) * u 1 := by rw [← hu]; rfl
  have eval_fst_map : v 1 = (Λ.M 1 0 : ℂ) * u 0 + (Λ.M 1 1 : ℂ) * u 1 := by rw [← hu]; rfl
  have eval_snd_map : v 2 = u 0 := by rw [← hu]; rfl
  have primes_exceed_three : v 3 = u 1 := by rw [← hu]; rfl
  have differentiability_of_matrix_determinant := det_nonzero_one_point Λ hN
  have pointwise_eq_hyp : ∃ i : Fin 4, ((i : ℕ) < 2 ↔ ¬ (j : ℕ) < 2) ∧ v i ≠ 0 := by
    by_cases h_j_lt_two : (j : ℕ) < 2
    · by_contra hno
      push Not at hno
      have h2 : v 2 = 0 := hno 2 (by simp <;> omega)
      have h3 : v 3 = 0 := hno 3 (by simp <;> omega)
      apply cons_le_sum_pairs
      rw [eval_snd_map] at h2
      rw [primes_exceed_three] at h3
      funext k
      fin_cases k
      · simp [eval_constant_coeff, h2, h3]
      · simp [eval_fst_map, h2, h3]
      · simp [eval_snd_map, h2]
      · simp [primes_exceed_three, h3]
    · by_contra hno
      push Not at hno
      have h0 : v 0 = 0 := hno 0 (by simp <;> omega)
      have h1 : v 1 = 0 := hno 1 (by simp <;> omega)
      apply cons_le_sum_pairs
      rw [eval_constant_coeff] at h0
      rw [eval_fst_map] at h1
      rw [Matrix.det_fin_two] at differentiability_of_matrix_determinant
      push_cast at differentiability_of_matrix_determinant
      have hu0 : u 0 = 0 := by
        have : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) * u 0 = 0 := by
          linear_combination (Λ.M 1 1 : ℂ) * h0 - (Λ.M 0 1 : ℂ) * h1
        exact (mul_eq_zero.mp this).resolve_left differentiability_of_matrix_determinant
      have hu1 : u 1 = 0 := by
        have : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) * u 1 = 0 := by
          linear_combination (Λ.M 0 0 : ℂ) * h1 - (Λ.M 1 0 : ℂ) * h0
        exact (mul_eq_zero.mp this).resolve_left differentiability_of_matrix_determinant
      funext k
      fin_cases k
      · simp [eval_constant_coeff, hu0, hu1]
      · simp [eval_fst_map, hu0, hu1]
      · simp [eval_snd_map, hu0]
      · simp [primes_exceed_three, hu1]
  obtain ⟨i, hib, tendsto_v⟩ := pointwise_eq_hyp
  have hij : i ≠ j := by
    rintro rfl
    tauto
  have hβ : ∀ t ∈ (Λ.fromBlocks_2 j).lattice, ((m : ℂ) * v i / v j) * t ∈ (Λ.fromBlocks_2 i).lattice := by
    intro t ht
    have := product_set_component_in_lattice Λ (main_conjunction_third_group_holds _ (single_embeds_into_lattice Λ j ht)) i
    rw [h_vf_bound] at this
    have e : (((m : ℂ) • ((Pi.single j t : Fin 4 → ℂ) - ((Pi.single j t : Fin 4 → ℂ) j / v j) • v) :
        Fin 4 → ℂ) i) =
        -(((m : ℂ) * v i / v j) * t) := by
      simp [Pi.single_apply, hij]
      ring
    rw [e] at this
    simpa using (Λ.fromBlocks_2 i).lattice.neg_mem this
  have kernel_nonzero : ((m : ℂ) * v i / v j) ≠ 0 := by
    have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_ne_zero (mul_ne_zero this tendsto_v) h_j_bound
  have hfi := hj i (Finset.mem_univ i)
  have hmm : m ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left minpoly_nat_degree_ne_zero 2
  by_cases h_j_lt_two : (j : ℕ) < 2
  · have not_lt_two : ¬ (i : ℕ) < 2 := fun h => (hib.mp h) h_j_lt_two
    rw [lattice_index_first_two_coords Λ h_j_lt_two, lattice_index_last_two_coords Λ not_lt_two] at hβ
    obtain ⟨k, hk⟩ := l2_to_l1_multiplier_is_integer Λ hN hE _ hβ
    have transition_matrix_existence : k ≠ 0 := by rintro rfl; exact kernel_nonzero (by rw [hk]; simp)
    simp only [f, if_pos h_j_lt_two, if_neg not_lt_two] at hfi
    exact le_trans (norm_bound_implies_degree_bound m Λ.N k _ _ h_j_bound hk.symm transition_matrix_existence hfi) hmm
  · have not_lt_two : (i : ℕ) < 2 := hib.mpr h_j_lt_two
    rw [lattice_index_last_two_coords Λ h_j_lt_two, lattice_index_first_two_coords Λ not_lt_two] at hβ
    obtain ⟨k, hk, h_cast_left⟩ := l2_to_l1_multiplier_integer_div_N Λ hE _ hβ
    have transition_matrix_existence : k ≠ 0 := by rintro rfl; exact kernel_nonzero (by rw [hk]; simp)
    simp only [f, if_neg h_j_lt_two, if_pos not_lt_two] at hfi
    exact le_trans (norm_bound_with_divisibility m Λ.N k _ _ h_j_bound hk.symm transition_matrix_existence h_cast_left (Nat.one_le_iff_ne_zero.mpr hN) hfi) hmm

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z Module

noncomputable section

variable {l : ℂ} (Λ : lattice_relation_data l)

theorem dual_single_scalar (ℓ : Module.Dual ℂ (Fin 4 → ℂ)) (k : Fin 4) (t : ℂ) :
    ℓ (Pi.single k t) = t * ℓ (Pi.single k 1) := by
  have : (Pi.single k t : Fin 4 → ℂ) = t • Pi.single k 1 := by
    funext i
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  rw [this, map_smul, smul_eq_mul]

theorem dual_expansion (ℓ : Module.Dual ℂ (Fin 4 → ℂ)) (x : Fin 4 → ℂ) :
    ℓ x = ∑ k, x k * ℓ (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => dual_single_scalar ℓ k (x k)

theorem n_bound_via_kernel_projection (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k)
    (ℓ : Module.Dual ℂ (Fin 4 → ℂ)) (hℓ : ℓ ≠ 0) (hW : Λ.period_range_submodule ≤ LinearMap.ker ℓ) (K : ℕ)
    (H : ∀ (J : Finset (Fin 4)) (h : IsCompl (recurrence_seq J) (LinearMap.ker ℓ)) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.transfer_structure_linear_algebra_transfer, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ lattice_meet_coordinate Λ J → γ = γ') →
        Γ.card * (K ^ 2 + 1) ^ sig Λ h ≤ K ^ J.card) :
    Λ.N ≤ K ^ 2 := by
  classical
  set c : Fin 4 → ℂ := fun k => ℓ (Pi.single k 1) with h_c_def_4
  have h_linear_expansion : ∀ x, ℓ x = ∑ k, x k * c k := dual_expansion ℓ
  let g : Fin 4 → ℝ := fun k => if (k : ℕ) < 2 then (Λ.N : ℝ) * ‖c k‖ ^ 2 else ‖c k‖ ^ 2
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ g ⟨0, Finset.mem_univ 0⟩
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  have hg0 : ∀ k, g k = 0 → c k = 0 := by
    intro k hk
    simp only [g] at hk
    split_ifs at hk
    · have : ‖c k‖ ^ 2 = 0 := by
        rcases mul_eq_zero.mp hk with h | h
        · linarith
        · exact h
      simpa using this
    · simpa using hk
  have h_g_nonneg : ∀ k, 0 ≤ g k := fun k => by
    simp only [g]; split_ifs <;> positivity
  have hci : c i ≠ 0 := by
    intro hci
    apply hℓ
    refine LinearMap.ext fun x => ?_
    rw [h_linear_expansion]
    simp only [LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h1 := hi k (Finset.mem_univ k)
    have h2 : g i = 0 := by simp [g, hci]
    rw [hg0 k (by linarith [h_g_nonneg k]), mul_zero]
  have hw1 := hW (LinearMap.mem_range_self (Matrix.toLin' Λ.admissibility_condition_hensel_lift_isometry_admissibility) ![1, 0])
  have exists_lift_with_decomposition := hW (LinearMap.mem_range_self (Matrix.toLin' Λ.admissibility_condition_hensel_lift_isometry_admissibility) ![0, 1])
  rw [LinearMap.mem_ker, h_linear_expansion, coordinate_product_cmm_eval] at hw1 exists_lift_with_decomposition
  simp [Fin.sum_univ_four] at hw1 exists_lift_with_decomposition
  have differentiability_of_matrix_determinant := det_nonzero_one_point Λ hN
  rw [Matrix.det_fin_two] at differentiability_of_matrix_determinant
  push_cast at differentiability_of_matrix_determinant
  have pointwise_eq_hyp : ∃ j : Fin 4, ((j : ℕ) < 2 ↔ ¬ (i : ℕ) < 2) ∧ c j ≠ 0 := by
    by_cases not_lt_two : (i : ℕ) < 2
    · by_contra hno
      push Not at hno
      have h2 : c 2 = 0 := hno 2 (by simp <;> omega)
      have h3 : c 3 = 0 := hno 3 (by simp <;> omega)
      rw [h2] at hw1
      rw [h3] at exists_lift_with_decomposition
      have hc0 : c 0 = 0 := by
        have : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) * c 0 = 0 := by
          linear_combination (Λ.M 1 1 : ℂ) * hw1 - (Λ.M 1 0 : ℂ) * exists_lift_with_decomposition
        exact (mul_eq_zero.mp this).resolve_left differentiability_of_matrix_determinant
      have hc1 : c 1 = 0 := by
        have : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) * c 1 = 0 := by
          linear_combination (Λ.M 0 0 : ℂ) * exists_lift_with_decomposition - (Λ.M 0 1 : ℂ) * hw1
        exact (mul_eq_zero.mp this).resolve_left differentiability_of_matrix_determinant
      apply hci
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact hc0
      · exact hc1
    · by_contra hno
      push Not at hno
      have h0 : c 0 = 0 := hno 0 (by simp <;> omega)
      have h1 : c 1 = 0 := hno 1 (by simp <;> omega)
      rw [h0, h1] at hw1 exists_lift_with_decomposition
      simp at hw1 exists_lift_with_decomposition
      apply hci
      have : i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl
      · exact hw1
      · exact exists_lift_with_decomposition
  obtain ⟨j, h_j_eq_comp, hcj⟩ := pointwise_eq_hyp
  have hij : j ≠ i := by
    rintro rfl
    tauto
  set J : Finset (Fin 4) := {i} with left_kernel_of_one_minus_eps
  have h_mem_iff_3 : ∀ y : Fin 4 → ℂ, (∀ k, k ≠ i → y k = 0) → y ∈ recurrence_seq J := by
    intro y hy k hk
    exact hy k (by simpa [left_kernel_of_one_minus_eps] using hk)
  have h_extra_22 : ∀ x : Fin 4 → ℂ, x ∈ recurrence_seq J → ℓ x = x i * c i := by
    intro x hx
    rw [h_linear_expansion, Finset.sum_eq_single i]
    · intro k _ hki
      rw [hx k (by simpa [left_kernel_of_one_minus_eps] using hki), zero_mul]
    · simp
  have hc : IsCompl (recurrence_seq J) (LinearMap.ker ℓ) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hxk
      rw [LinearMap.mem_ker, h_extra_22 x hx] at hxk
      have hxi : x i = 0 := (mul_eq_zero.mp hxk).resolve_right hci
      funext k
      by_cases hki : k = i
      · rw [hki, hxi]; rfl
      · exact hx k (by simpa [left_kernel_of_one_minus_eps] using hki)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      refine Submodule.mem_sup.mpr ⟨(ℓ x / c i) • Pi.single i 1, h_mem_iff_3 _ ?_,
        x - (ℓ x / c i) • Pi.single i 1, ?_, by abel⟩
      · intro k hk; simp [hk]
      · rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
        simp only [c] at hci ⊢
        field_simp
        ring
  have h_vf_bound : ∀ x, proj hc x = (ℓ x / c i) • Pi.single i 1 := by
    intro x
    apply compl_proj_uniqueness hc (h_mem_iff_3 _ (fun k hk => by simp [hk]))
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
    simp only [c] at hci ⊢
    field_simp
    ring
  have hs := sig_zero_if_contained Λ hc hW
  obtain ⟨m, hm1, h_abs_m_eq, main_conjunction_third_group_holds⟩ := finsupp_of_fin_function Λ hc _ _ (Nat.one_le_pow _ _ (by omega)) (H J hc)
  rw [hs, pow_zero, mul_one, left_kernel_of_one_minus_eps, Finset.card_singleton, pow_one] at h_abs_m_eq
  have hβ : ∀ t ∈ (Λ.fromBlocks_2 j).lattice, ((m : ℂ) * c j / c i) * t ∈ (Λ.fromBlocks_2 i).lattice := by
    intro t ht
    have := product_set_component_in_lattice Λ (main_conjunction_third_group_holds _ (single_embeds_into_lattice Λ j ht)) i
    rw [h_vf_bound, dual_single_scalar] at this
    have e : (((m : ℂ) • ((t * ℓ (Pi.single j 1) / c i) • (Pi.single i 1 : Fin 4 → ℂ)) :
        Fin 4 → ℂ) i) = ((m : ℂ) * c j / c i) * t := by
      simp [c]
      ring
    rwa [e] at this
  have kernel_nonzero : ((m : ℂ) * c j / c i) ≠ 0 := by
    have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_ne_zero (mul_ne_zero this hcj) hci
  have h_gj_eq_zero := hi j (Finset.mem_univ j)
  have hmm : m ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left h_abs_m_eq 2
  by_cases not_lt_two : (i : ℕ) < 2
  · have h_j_lt_two : ¬ (j : ℕ) < 2 := fun h => (h_j_eq_comp.mp h) not_lt_two
    rw [lattice_index_last_two_coords Λ h_j_lt_two, lattice_index_first_two_coords Λ not_lt_two] at hβ
    obtain ⟨k, hk, h_cast_left⟩ := l2_to_l1_multiplier_integer_div_N Λ hE _ hβ
    have transition_matrix_existence : k ≠ 0 := by rintro rfl; exact kernel_nonzero (by rw [hk]; simp)
    simp only [g, if_neg h_j_lt_two, if_pos not_lt_two] at h_gj_eq_zero
    exact le_trans (norm_bound_with_divisibility m Λ.N k _ _ hci hk.symm transition_matrix_existence h_cast_left (Nat.one_le_iff_ne_zero.mpr hN) h_gj_eq_zero) hmm
  · have h_j_lt_two : (j : ℕ) < 2 := h_j_eq_comp.mpr not_lt_two
    rw [lattice_index_first_two_coords Λ h_j_lt_two, lattice_index_last_two_coords Λ not_lt_two] at hβ
    obtain ⟨k, hk⟩ := l2_to_l1_multiplier_is_integer Λ hN hE _ hβ
    have transition_matrix_existence : k ≠ 0 := by rintro rfl; exact kernel_nonzero (by rw [hk]; simp)
    simp only [g, if_pos h_j_lt_two, if_neg not_lt_two] at h_gj_eq_zero
    exact le_trans (norm_bound_implies_degree_bound m Λ.N k _ _ hci hk.symm transition_matrix_existence h_gj_eq_zero) hmm

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z Module

noncomputable section

variable {l : ℂ} (Λ : lattice_relation_data l)

theorem det_divides_integer (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k)
    (m : ℕ) (x : ℤ) (hx : ∀ t ∈ Λ.L1.lattice, ((m : ℂ) * x / Λ.M.det) * t ∈ Λ.L2.lattice) :
    Λ.M.det ∣ (m : ℤ) * x := by
  obtain ⟨k, hk⟩ := l2_to_l1_multiplier_is_integer Λ hN hE _ hx
  have hd := det_nonzero_one_point Λ hN
  refine ⟨k, ?_⟩
  rw [div_eq_iff hd] at hk
  have : (((m : ℤ) * x : ℤ) : ℂ) = ((Λ.M.det * k : ℤ) : ℂ) := by
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, hk]; ring
  exact Int.cast_injective this

theorem n_bound_via_special_subspace (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k) (K : ℕ)
    (H : ∀ (J : Finset (Fin 4)) (h : IsCompl (recurrence_seq J) Λ.period_range_submodule) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.transfer_structure_linear_algebra_transfer, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ lattice_meet_coordinate Λ J → γ = γ') →
        Γ.card * (K ^ 2 + 1) ^ sig Λ h ≤ K ^ J.card) :
    Λ.N ≤ K ^ 2 := by
  classical
  have hd := det_nonzero_one_point Λ hN
  have iterated_deriv_eq : (Λ.M.det : ℂ) = (Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  set Δ : ℂ := (Λ.M.det : ℂ) with hΔ
  set a : ℂ := (Λ.M 0 0 : ℂ)
  set b : ℂ := (Λ.M 0 1 : ℂ)
  set c : ℂ := (Λ.M 1 0 : ℂ)
  set d : ℂ := (Λ.M 1 1 : ℂ)
  set J : Finset (Fin 4) := {2, 3} with left_kernel_of_one_minus_eps
  have h_mem_iff_3 : ∀ y : Fin 4 → ℂ, y 0 = 0 → y 1 = 0 → y ∈ recurrence_seq J := by
    intro y h0 h1 k hk
    fin_cases k
    · exact h0
    · exact h1
    · exact absurd (by simp [left_kernel_of_one_minus_eps]) hk
    · exact absurd (by simp [left_kernel_of_one_minus_eps]) hk
  have prod_pow_in_set : ∀ u : Fin 2 → ℂ, ![a * u 0 + b * u 1, c * u 0 + d * u 1, u 0, u 1] ∈ Λ.period_range_submodule := by
    intro u
    have := LinearMap.mem_range_self (Matrix.toLin' Λ.admissibility_condition_hensel_lift_isometry_admissibility) u
    rwa [coordinate_product_cmm_eval] at this
  have hc : IsCompl (recurrence_seq J) Λ.period_range_submodule := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hxW
      obtain ⟨u, hu⟩ := hxW
      rw [coordinate_product_cmm_eval] at hu
      have h0 : a * u 0 + b * u 1 = 0 := by rw [← hx 0 (by simp [left_kernel_of_one_minus_eps]), ← hu]; rfl
      have h1 : c * u 0 + d * u 1 = 0 := by rw [← hx 1 (by simp [left_kernel_of_one_minus_eps]), ← hu]; rfl
      have hu0 : u 0 = 0 := by
        have : Δ * u 0 = 0 := by rw [iterated_deriv_eq]; linear_combination d * h0 - b * h1
        exact (mul_eq_zero.mp this).resolve_left hd
      have hu1 : u 1 = 0 := by
        have : Δ * u 1 = 0 := by rw [iterated_deriv_eq]; linear_combination a * h1 - c * h0
        exact (mul_eq_zero.mp this).resolve_left hd
      rw [← hu]
      funext k
      fin_cases k <;> simp [hu0, hu1]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      set u : Fin 2 → ℂ := ![(d * x 0 - b * x 1) / Δ, (-(c * x 0) + a * x 1) / Δ]
      refine Submodule.mem_sup.mpr ⟨x - ![a * u 0 + b * u 1, c * u 0 + d * u 1, u 0, u 1],
        h_mem_iff_3 _ ?_ ?_, _, prod_pow_in_set u, by abel⟩
      · simp only [Pi.sub_apply, u]
        simp
        field_simp
        rw [iterated_deriv_eq]; ring
      · simp only [Pi.sub_apply, u]
        simp
        field_simp
        rw [iterated_deriv_eq]; ring
  have hs := sig_zero_if_contained Λ hc le_rfl
  obtain ⟨m, hm1, h_abs_m_eq, main_conjunction_third_group_holds⟩ := finsupp_of_fin_function Λ hc _ _ (Nat.one_le_pow _ _ (by omega)) (H J hc)
  have height_sum_bound_6 : J.card = 2 := by rw [left_kernel_of_one_minus_eps]; rfl
  rw [hs, pow_zero, mul_one, height_sum_bound_6] at h_abs_m_eq
  have complexification_tensor_lift_2 : ∀ t, t ∈ Λ.L1.lattice → t ∈ (Λ.fromBlocks_2 0).lattice := fun t ht => by
    rw [lattice_index_first_two_coords Λ (by decide)]; exact ht
  have lattice_membership : ∀ t, t ∈ Λ.L1.lattice → t ∈ (Λ.fromBlocks_2 1).lattice := fun t ht => by
    rw [lattice_index_first_two_coords Λ (by decide)]; exact ht
  have etale_lifting_3 : (Λ.fromBlocks_2 2) = Λ.L2 := lattice_index_last_two_coords Λ (by decide)
  have p_adic_instances : (Λ.fromBlocks_2 3) = Λ.L2 := lattice_index_last_two_coords Λ (by decide)
  have hp0 : ∀ t : ℂ, proj hc (Pi.single 0 t) = ![0, 0, -(d * t / Δ), c * t / Δ] := by
    intro t
    apply compl_proj_uniqueness hc (h_mem_iff_3 _ rfl rfl)
    have := prod_pow_in_set ![d * t / Δ, -(c * t / Δ)]
    convert this using 1
    funext k
    fin_cases k <;> simp <;> field_simp <;> rw [iterated_deriv_eq] <;> ring
  have hp1 : ∀ t : ℂ, proj hc (Pi.single 1 t) = ![0, 0, b * t / Δ, -(a * t / Δ)] := by
    intro t
    apply compl_proj_uniqueness hc (h_mem_iff_3 _ rfl rfl)
    have := prod_pow_in_set ![-(b * t / Δ), a * t / Δ]
    convert this using 1
    funext k
    fin_cases k <;> simp <;> field_simp <;> rw [iterated_deriv_eq] <;> ring
  have h_forall_k_j : ∀ i j, Λ.M.det ∣ (m : ℤ) * Λ.M i j := by
    intro i j
    apply det_divides_integer Λ hN hE m
    intro t ht
    have h0 := main_conjunction_third_group_holds _ (single_embeds_into_lattice Λ 0 (complexification_tensor_lift_2 t ht))
    have h1 := main_conjunction_third_group_holds _ (single_embeds_into_lattice Λ 1 (lattice_membership t ht))
    rw [hp0] at h0
    rw [hp1] at h1
    have h_in_lattice_2 := product_set_component_in_lattice Λ h0 2
    have h_product_set_component := product_set_component_in_lattice Λ h0 3
    have h_pow_le_22 := product_set_component_in_lattice Λ h1 2
    have h_lattice_component := product_set_component_in_lattice Λ h1 3
    rw [etale_lifting_3] at h_in_lattice_2 h_pow_le_22
    rw [p_adic_instances] at h_product_set_component h_lattice_component
    simp at h_in_lattice_2 h_product_set_component h_pow_le_22 h_lattice_component
    fin_cases i <;> fin_cases j
    · convert h_lattice_component using 1; simp only [a, Δ]; simp; ring
    · convert h_pow_le_22 using 1; simp only [b, Δ]; simp; ring
    · convert h_product_set_component using 1; simp only [c, Δ]; simp; ring
    · convert h_in_lattice_2 using 1; simp only [d, Δ]; simp; ring
  have h1 := coprime_divisibility Λ (m : ℤ) Λ.M.det h_forall_k_j
  have h2 : (Λ.N : ℤ) ∣ (m : ℤ) := Int.natAbs_dvd.mpr h1
  have h3 : Λ.N ∣ m := Int.natCast_dvd_natCast.mp h2
  exact le_trans (Nat.le_of_dvd (by omega) h3) h_abs_m_eq

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.Z

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations Module

theorem derivative_bound_implies_ball_amplification_taylor_shift_ideal_variety : primitive_element := by
  intro l Λ D V hV hE H
  classical
  by_cases hN : Λ.N = 0
  · rw [hN]; exact Nat.zero_le _
  set K := 144 * D with h_k_def_2
  have hK : 1 ≤ K := by
    by_contra hK0
    have h_k0_nonneg : K = 0 := by omega
    obtain ⟨eisenstein_lambert_series, h0⟩ := integer_module_complement_existence V
    have j_squared_eq_neg_one : eisenstein_lambert_series.card ≠ 0 := by
      intro hc
      rw [Finset.card_eq_zero] at hc
      subst hc
      apply hV
      have := h0.sup_eq_top
      rwa [coord_subspace_empty_is_bot, bot_sup_eq] at this
    have := H eisenstein_lambert_series h0 {0}
      (fun γ hγ => ⟨0, Λ.transfer_structure_linear_algebra_transfer.zero_mem, by rw [Finset.mem_singleton.mp hγ, map_zero]⟩)
      (fun γ hγ γ' hγ' _ => by rw [Finset.mem_singleton.mp hγ, Finset.mem_singleton.mp hγ'])
    rw [h_k0_nonneg] at this
    simp [zero_pow j_squared_eq_neg_one] at this
  suffices h2 : Λ.N ≤ K ^ 2 from le_trans h2 (Nat.pow_le_pow_right hK (by norm_num))
  by_cases hWV : Λ.period_range_submodule ≤ V
  · by_cases hVW : V ≤ Λ.period_range_submodule
    · obtain rfl : V = Λ.period_range_submodule := le_antisymm hVW hWV
      exact n_bound_via_special_subspace Λ hN hE K H
    · obtain ⟨ℓ, hℓ, hle⟩ := Submodule.exists_le_ker_of_lt_top V (lt_top_iff_ne_top.mpr hV)
      have hlt : Λ.period_range_submodule < V := lt_of_le_of_ne hWV (fun h => hVW (h ▸ le_rfl))
      have h3 : 3 ≤ finrank ℂ V := by
        have := Submodule.finrank_lt_finrank_of_lt hlt
        rw [finrank_eq_two_x] at this
        omega
      have existence_of_differentiable_determinant_function : LinearMap.ker ℓ ≠ ⊤ := fun h => hℓ (LinearMap.ker_eq_top.mp h)
      have h4 : finrank ℂ (LinearMap.ker ℓ) ≤ 3 := by
        have := Submodule.finrank_lt existence_of_differentiable_determinant_function
        simp at this
        omega
      have prime_spec : V = LinearMap.ker ℓ := Submodule.eq_of_le_of_finrank_le hle (by omega)
      subst prime_spec
      exact n_bound_via_kernel_projection Λ hN hE ℓ hℓ hWV K H
  · obtain ⟨eisenstein_lambert_series, h0⟩ := integer_module_complement_existence V
    have hs := sig_pos Λ h0 hWV
    have hb := H eisenstein_lambert_series h0 {0}
      (fun γ hγ => ⟨0, Λ.transfer_structure_linear_algebra_transfer.zero_mem, by rw [Finset.mem_singleton.mp hγ, map_zero]⟩)
      (fun γ hγ γ' hγ' _ => by rw [Finset.mem_singleton.mp hγ, Finset.mem_singleton.mp hγ'])
    rw [Finset.card_singleton, one_mul] at hb
    have modular_estimates_2 : 3 ≤ eisenstein_lambert_series.card := by
      by_contra hlt
      push Not at hlt
      have h1 : K ^ eisenstein_lambert_series.card ≤ K ^ 2 := Nat.pow_le_pow_right hK (by omega)
      have h2 : K ^ 2 + 1 ≤ (K ^ 2 + 1) ^ sig Λ h0 := Nat.le_self_pow (by omega) _
      omega
    have hdim := Submodule.finrank_add_eq_of_isCompl h0
    rw [coordinate_subspace_dimension, Module.finrank_fin_fun] at hdim
    have hV1 : finrank ℂ V ≤ 1 := by omega
    have h_ne_bot_2 : Λ.period_range_submodule ⊓ V ≠ ⊥ := by
      intro hbot
      rw [sig_eq_two_if_disjoint Λ h0 hbot] at hb
      have conjecture_main_3 : eisenstein_lambert_series.card ≤ 4 := by
        have := Finset.card_le_univ eisenstein_lambert_series
        simpa using this
      have h1 : K ^ eisenstein_lambert_series.card ≤ K ^ 4 := Nat.pow_le_pow_right hK conjecture_main_3
      nlinarith
    obtain ⟨v, h_ne_bot_3, cons_le_sum_pairs⟩ := (Submodule.ne_bot_iff _).mp h_ne_bot_2
    have h_v_exists : v ∈ V := (Submodule.mem_inf.mp h_ne_bot_3).2
    have h_t_sub : v ∈ Λ.period_range_submodule := (Submodule.mem_inf.mp h_ne_bot_3).1
    have prime_spec : V = ℂ ∙ v := by
      symm
      apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr h_v_exists)
      rw [finrank_span_singleton cons_le_sum_pairs]
      exact hV1
    subst prime_spec
    exact n_bound_via_vector_projection Λ hN hE v cons_le_sum_pairs h_t_sub K H

end elliptic_torsion_conjecture.weierstrass_period_bounds.Z
