module

public import Proofs.modular_correction_bounds

@[expose] public section

noncomputable section
open scoped BigOperators

namespace spectral_character_approximation.modular_action_structure.modular_frame_parameters.dense_data_structure

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.modular_action_structure.modular_frame_parameters

variable {S : parameter_structure_modular_frame_parameters} {D : Type} [Fintype D] [DecidableEq D] (L : local_data_modular_frame_parameters S D)

theorem mod_congruence (P j : ℕ) (a T T' : ℤ) (h : T % P = T' % P) : slice_function P j a T = slice_function P j a T' := by
  have h' : T ≡ T' [ZMOD P] := h
  unfold slice_function
  split_ifs
  · rw [(h'.add_right (a % P)).eq]
  · rw [(h'.sub_left (a % P)).eq]

theorem recursive_T_step_formula (j : ℕ) (ω : product_finite_type) (c : D) :
    (S.P : ℤ) * L.T (j + 1) ω c = L.T j ω c - slice_function S.P j (L.local_coefficient j ω c) (L.T j ω c) := by
  have hd : (S.P : ℤ) ∣ L.T j ω c - slice_function S.P j (L.local_coefficient j ω c) (L.T j ω c) := by
    refine Int.dvd_of_emod_eq_zero ?_
    rw [Int.sub_emod, submodule_matrix_relation.mod_P_independent_of_a, sub_self, Int.zero_emod]
  simp only [local_data_modular_frame_parameters.T]
  exact Int.mul_ediv_cancel' hd

theorem t_zero_relation_via_t_i (ω ω' : product_finite_type) (c : D) (i : ℕ)
    (h : ∀ l < i, slice_function S.P l (L.local_coefficient l ω c) (L.T l ω c) = slice_function S.P l (L.local_coefficient l ω' c) (L.T l ω' c)) :
    L.T 0 ω c - L.T 0 ω' c = (S.P : ℤ) ^ i * (L.T i ω c - L.T i ω' c) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e1 := recursive_T_step_formula L i ω c
    have e2 := recursive_T_step_formula L i ω' c
    rw [h i (by omega)] at e1
    rw [ih (fun l hl => h l (by omega))]
    linear_combination (-(S.P : ℤ) ^ i) * e1 + (S.P : ℤ) ^ i * e2

theorem v_equiv_iff_divisibility (k : ℕ) (ω ω' : product_finite_type) (c : D) :
    L.lift_to_power k ω c = L.lift_to_power k ω' c ↔ (S.P : ℤ) ^ k ∣ L.T 0 ω' c - L.T 0 ω c := by
  have e : ∀ h_orthogonal_nilpotent_2 : product_finite_type, L.lift_to_power k h_orthogonal_nilpotent_2 c = ((L.T 0 h_orthogonal_nilpotent_2 c : ℤ) : ZMod (S.P ^ k)) := fun h_orthogonal_nilpotent_2 => by
    simp [local_data_modular_frame_parameters.lift_to_power, reduce_mod_q, local_data_modular_frame_parameters.T]
  rw [e, e, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow]

theorem delta_eq_iff_mod_eq (l : ℕ) (ω ω' : product_finite_type) (c : D) (ha : L.local_coefficient l ω c = L.local_coefficient l ω' c) :
    L.δ l ω c = L.δ l ω' c ↔ L.T l ω c % S.P = L.T l ω' c % S.P := by
  have hs : prop_to_sign l * prop_to_sign l = 1 := by
    unfold prop_to_sign
    rw [← mul_pow]
    norm_num
  simp only [local_data_modular_frame_parameters.δ, ha]
  rw [ZMod.intCast_eq_intCast_iff']
  constructor
  · intro h
    have h1 := (Int.ModEq.add_left_cancel' (L.local_coefficient l ω' c) h).mul_left (prop_to_sign l)
    rw [← mul_assoc, ← mul_assoc, hs, one_mul, one_mul] at h1
    exact h1
  · intro h
    exact ((show L.T l ω c ≡ L.T l ω' c [ZMOD S.P] from h).mul_left (prop_to_sign l)).add_left (L.local_coefficient l ω' c)

theorem v_to_delta_bijection (j : ℕ) (hj : j < S.r) :
    measurable_wrt (fun ω => (L.lift_to_power (j + 1) ω, L.V ω, L.A ω))
      (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω)) := by
  intro ω ω' h
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨hδ, hV, hA⟩ := h
  refine ⟨?_, hV, hA⟩
  funext c
  have ha : ∀ l, L.local_coefficient l ω c = L.local_coefficient l ω' c := fun l => by simp only [local_data_modular_frame_parameters.local_coefficient, hV, hA]
  have hT : ∀ l ≤ j, L.T l ω c % S.P = L.T l ω' c % S.P := fun l hl =>
    (delta_eq_iff_mod_eq L l ω ω' c (ha l)).1 (congrFun (congrFun hδ ⟨l, by omega⟩) c)
  have h_bit_decode_eq : ∀ l < j + 1,
      slice_function S.P l (L.local_coefficient l ω' c) (L.T l ω' c) = slice_function S.P l (L.local_coefficient l ω c) (L.T l ω c) := by
    intro l hl
    rw [ha l]
    exact mod_congruence _ _ _ _ _ (hT l (by omega)).symm
  rw [v_equiv_iff_divisibility L, t_zero_relation_via_t_i L ω' ω c (j + 1) h_bit_decode_eq]
  exact dvd_mul_right _ _

theorem delta_to_v_bijection (j : ℕ) (hj : j < S.r) :
    measurable_wrt (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω))
      (fun ω => (L.lift_to_power (j + 1) ω, L.V ω, L.A ω)) := by
  intro ω ω' h
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨hres, hV, hA⟩ := h
  refine ⟨?_, hV, hA⟩
  funext i c
  have ha : ∀ l, L.local_coefficient l ω c = L.local_coefficient l ω' c := fun l => by simp only [local_data_modular_frame_parameters.local_coefficient, hV, hA]
  have hdvd : (S.P : ℤ) ^ (j + 1) ∣ L.T 0 ω' c - L.T 0 ω c :=
    (v_equiv_iff_divisibility L (j + 1) ω ω' c).1 (congrFun hres c)
  have hP : (S.P : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne S.P
  have key : ∀ m ≤ j + 1, ∀ l < m, L.T l ω c % S.P = L.T l ω' c % S.P := by
    intro m
    induction m with
    | zero => intro _ l hl; omega
    | succ m ih =>
      intro hm l hl
      have ih' := ih (by omega)
      by_cases hlm : l < m
      · exact ih' l hlm
      · have hl' : l = m := by omega
        rw [hl']
        have h_bit_decode_eq : ∀ l' < m,
            slice_function S.P l' (L.local_coefficient l' ω' c) (L.T l' ω' c) = slice_function S.P l' (L.local_coefficient l' ω c) (L.T l' ω c) := by
          intro l' linear_indep
          rw [ha l']
          exact mod_congruence _ _ _ _ _ (ih' l' linear_indep).symm
        rw [t_zero_relation_via_t_i L ω' ω c m h_bit_decode_eq] at hdvd
        have h1 : (S.P : ℤ) ^ m * S.P ∣ (S.P : ℤ) ^ m * (L.T m ω' c - L.T m ω c) := by
          rw [← pow_succ]
          exact (pow_dvd_pow _ hm).trans hdvd
        have h2 := (mul_dvd_mul_iff_left (pow_ne_zero m hP)).1 h1
        exact Int.modEq_iff_dvd.2 h2
  exact (delta_eq_iff_mod_eq L i ω ω' c (ha i)).2 (key (j + 1) le_rfl i i.isLt)

end spectral_character_approximation.modular_action_structure.modular_frame_parameters.dense_data_structure
