module

public import Proofs.span_composed_map_decomp
public import Proofs.triple_map_surjective
public import Proofs.independent_family_props
public import Proofs.independence_factorization

@[expose] public section

noncomputable section
open scoped BigOperators
namespace spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums.base_p_digit_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve additive_combinatorics_sieve.Field

theorem base_p_digit_injection {P : ℕ} (hP : 0 < P) : ∀ (n a b : ℕ), a < P ^ n → b < P ^ n →
    (∀ i < n, a / P ^ i % P = b / P ^ i % P) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | n + 1, a, b, ha, hb, h => by
    have h0 := h 0 (Nat.succ_pos n)
    simp only [pow_zero, Nat.div_one] at h0
    have hq : a / P = b / P := by
      refine base_p_digit_injection hP n (a / P) (b / P) ?_ ?_ fun i hi => ?_
      · rw [Nat.div_lt_iff_lt_mul hP]; rwa [pow_succ] at ha
      · rw [Nat.div_lt_iff_lt_mul hP]; rwa [pow_succ] at hb
      · have := h (i + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    rw [← Nat.div_add_mod a P, ← Nat.div_add_mod b P, hq, h0]

theorem base_p_digit_extraction {P n i : ℕ} (a : ℕ) (hi : i < n) : a % P ^ n / P ^ i % P = a / P ^ i % P := by
  have e : P ^ n = P ^ i * P ^ (n - i) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self P (by omega : n - i ≠ 0))]

variable {D : Type} [Fintype D] [DecidableEq D]

def digit_extraction_family (P r : ℕ) (x : vec_mod_q D (P ^ r)) : Fin r → vec_mod_q D P := fun i c => (((x c).val / P ^ (i : ℕ) : ℕ) : ZMod P)

theorem digit_decomposition_bijection (P r : ℕ) [NeZero P] : Function.Bijective (digit_extraction_family (D := D) P r) := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have : NeZero (P ^ r) := ⟨(pow_pos hP r).ne'⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => funext fun c => ZMod.val_injective _ ?_, ?_⟩
  · refine base_p_digit_injection hP r _ _ (ZMod.val_lt _) (ZMod.val_lt _) fun i hi => ?_
    have := congrFun (congrFun h ⟨i, hi⟩) c
    simp only [digit_extraction_family] at this
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
  · simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm]

theorem mod_pow_eq_iff_digitwise_eq {P : ℕ} (hP : 0 < P) (k a b : ℕ) :
    a % P ^ k = b % P ^ k ↔ ∀ i < k, a / P ^ i % P = b / P ^ i % P := by
  constructor
  · intro h i hi
    rw [← base_p_digit_extraction (P := P) a hi, ← base_p_digit_extraction (P := P) b hi, h]
  · intro h
    refine base_p_digit_injection hP k _ _ (Nat.mod_lt _ (pow_pos hP k)) (Nat.mod_lt _ (pow_pos hP k)) fun i hi => ?_
    rw [base_p_digit_extraction a hi, base_p_digit_extraction b hi]
    exact h i hi

end spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums.base_p_digit_decomposition

namespace spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums.base_p_digit_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : main_structure_spectral_character_approximation L}

def sup_value (F : E.filtration_data_diophantine_approximation_main_10) (i : Fin F.S.r) : product_finite_type → vec_mod_q E.w.D F.S.P :=
  fun ω => digit_extraction_family F.S.P F.S.r (F.X.lift_to_power F.S.r ω) i

theorem v_equiv_iff_divisibility (F : E.filtration_data_diophantine_approximation_main_10) (k : ℕ) (ω ω' : product_finite_type) :
    F.X.lift_to_power k ω = F.X.lift_to_power k ω' ↔ ∀ c, (F.X.select_vector ω c).val % F.S.P ^ k = (F.X.select_vector ω' c).val % F.S.P ^ k := by
  simp only [modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.lift_to_power, modular_action_structure.modular_frame_parameters.reduce_mod_q, funext_iff]
  exact forall_congr' fun c => ZMod.natCast_eq_natCast_iff' _ _ _

theorem digit_extraction_eq_iff_digit_congruence (F : E.filtration_data_diophantine_approximation_main_10) (i : Fin F.S.r) (ω ω' : product_finite_type) :
    sup_value F i ω = sup_value F i ω' ↔ ∀ c, (F.X.select_vector ω c).val / F.S.P ^ (i : ℕ) % F.S.P =
      (F.X.select_vector ω' c).val / F.S.P ^ (i : ℕ) % F.S.P := by
  simp only [sup_value, digit_extraction_family, modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.lift_to_power, modular_action_structure.modular_frame_parameters.reduce_mod_q, funext_iff, ZMod.val_natCast]
  refine forall_congr' fun c => ?_
  rw [ZMod.natCast_eq_natCast_iff', base_p_digit_extraction _ i.isLt, base_p_digit_extraction _ i.isLt]

theorem exists_filter_containing_truncations (F : E.filtration_data_diophantine_approximation_main_10) :
    ∃ 𝒦 : Set E.w.W.M.F, convex_hull_like_set 𝒦 ∧ (∀ j < F.S.r, kernel_quotient_path_construction E.w.W (F.X.lift_to_power (j + 1)) ∈ 𝒦) ∧
      kernel_quotient_path_construction E.w.W F.X.V ∈ 𝒦 ∧ kernel_quotient_path_construction E.w.W F.X.A ∈ 𝒦 := by
  classical
  have hP : 0 < F.S.P := Nat.pos_of_ne_zero (NeZero.ne _)
  let e := (Equiv.ofBijective _ (digit_decomposition_bijection (D := E.w.D) F.S.P F.S.r)).prodCongr
    (Equiv.refl (vec_mod_q E.w.D F.S.max_power_def × ((j : Fin F.S.r) → vec_mod_q E.w.D (F.S.N (j + 1)))))
  have h_bit_decode_eq : uniform_random_variable (fun ω => ((fun i => sup_value F i ω), F.X.V ω, F.X.A ω)) :=
    independent_family_measure.indep_equiv_map (modular_action_structure.modular_frame_parameters.approximation_data_structure_inner_product_convergence.full_measurable F.X) e
  let Γ : Option (Option (Fin F.S.r)) → Type := fun o => match o with
    | none => vec_mod_q E.w.D F.S.max_power_def
    | some none => ((j : Fin F.S.r) → vec_mod_q E.w.D (F.S.N (j + 1)))
    | some (some _) => vec_mod_q E.w.D F.S.P
  have : ∀ o, Fintype (Γ o) := fun o => match o with
    | none => inferInstanceAs (Fintype (vec_mod_q E.w.D F.S.max_power_def))
    | some none => inferInstanceAs (Fintype ((j : Fin F.S.r) → vec_mod_q E.w.D (F.S.N (j + 1))))
    | some (some _) => inferInstanceAs (Fintype (vec_mod_q E.w.D F.S.P))
  let X : ∀ o, product_finite_type → Γ o := fun o => match o with
    | none => F.X.V
    | some none => F.X.A
    | some (some i) => sup_value F i
  let e2 : ((Fin F.S.r → vec_mod_q E.w.D F.S.P) × vec_mod_q E.w.D F.S.max_power_def × ((j : Fin F.S.r) → vec_mod_q E.w.D (F.S.N (j + 1)))) ≃
      ∀ o, Γ o :=
    { toFun := fun t o => match o with
        | none => t.2.1
        | some none => t.2.2
        | some (some i) => t.1 i
      invFun := fun g => (fun i => g (some (some i)), g none, g (some none))
      left_inv := fun t => rfl
      right_inv := fun g => by funext o; rcases o with _ | _ | i <;> rfl }
  have hX : uniform_random_variable (fun ω o => X o ω) := by
    have h2 := independent_family_measure.indep_equiv_map h_bit_decode_eq e2
    convert h2 using 1
    funext ω o
    rcases o with _ | _ | i <;> rfl
  obtain ⟨𝒦, h, hmem⟩ := span_decomposition_of_composed_maps.existence_of_compact_family_containing_spans (E := E) hX
  have hV : kernel_quotient_path_construction E.w.W F.X.V ∈ 𝒦 := hmem none
  have hA : kernel_quotient_path_construction E.w.W F.X.A ∈ 𝒦 := hmem (some none)
  have hD : ∀ i, kernel_quotient_path_construction E.w.W (sup_value F i) ∈ 𝒦 := fun i => hmem (some (some i))
  have hE : uniform_random_variable (fun ω a => sup_value F a ω) :=
    ((indep_pair_iff_probabilistic_independence_bounds_3 (E := fun ω a => sup_value F a ω) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 h_bit_decode_eq).1
  have key : ∀ j, j ≤ F.S.r → kernel_quotient_path_construction E.w.W (F.X.lift_to_power j) ∈ 𝒦 := by
    intro j
    induction j with
    | zero =>
      intro _
      have e0 : kernel_quotient_path_construction E.w.W (F.X.lift_to_power 0) = kernel_quotient_path_construction E.w.W (fun _ : product_finite_type => ()) :=
        W_eq_of_mutual_equiv (fun ω ω' _ => (v_equiv_iff_divisibility F 0 ω ω').2 fun c => by simp [pow_zero, Nat.mod_one])
          (fun _ _ _ => rfl)
      rw [e0, W_const_eq_zero]
      exact h.zero
    | succ j ih =>
      intro hj
      have iterated_ratio_eq_g : j < F.S.r := hj
      let pair_element : Fin F.S.r := ⟨j, iterated_ratio_eq_g⟩
      have hI : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (F.X.lift_to_power j) (sup_value F pair_element) := by
        refine indep_from_predicate_partition hE (fun a : Fin F.S.r => (a : ℕ) < j) (fun ω ω' hω => ?_)
          (fun ω ω' hω => hω pair_element (lt_irrefl j))
        refine (v_equiv_iff_divisibility F j ω ω').2 fun c => (mod_pow_eq_iff_digitwise_eq hP j _ _).2 fun i hi => ?_
        exact (digit_extraction_eq_iff_digit_congruence F ⟨i, by omega⟩ ω ω').1 (hω ⟨i, by omega⟩ hi) c
      have nonvanishing_product_lambda_action_and_filtration : kernel_quotient_path_construction E.w.W (F.X.lift_to_power (j + 1)) = kernel_quotient_path_construction E.w.W (shifted_pair (F.X.lift_to_power j) (sup_value F pair_element)) := by
        refine W_eq_of_mutual_equiv (fun ω ω' hω => ?_) (fun ω ω' hω => ?_)
        · have h_omega_ge_half : (F.X.lift_to_power j ω, sup_value F pair_element ω) = (F.X.lift_to_power j ω', sup_value F pair_element ω') := hω
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h_omega_ge_half
          refine (v_equiv_iff_divisibility F (j + 1) ω ω').2 fun c => (mod_pow_eq_iff_digitwise_eq hP (j + 1) _ _).2 fun i hi => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact (mod_pow_eq_iff_digitwise_eq hP j _ _).1 ((v_equiv_iff_divisibility F j ω ω').1 h1 c) i hi
          · exact (digit_extraction_eq_iff_digit_congruence F pair_element ω ω').1 h2 c
        · have hm := (v_equiv_iff_divisibility F (j + 1) ω ω').1 hω
          show (F.X.lift_to_power j ω, sup_value F pair_element ω) = (F.X.lift_to_power j ω', sup_value F pair_element ω')
          refine Prod.ext ((v_equiv_iff_divisibility F j ω ω').2 fun c => ?_) ((digit_extraction_eq_iff_digit_congruence F pair_element ω ω').2 fun c => ?_)
          · exact (mod_pow_eq_iff_digitwise_eq hP j _ _).2 fun i hi => (mod_pow_eq_iff_digitwise_eq hP (j + 1) _ _).1 (hm c) i (by omega)
          · exact (mod_pow_eq_iff_digitwise_eq hP (j + 1) _ _).1 (hm c) j (by omega)
      rw [nonvanishing_product_lambda_action_and_filtration, (indep_pair_map_add_and_orthogonal hI).1]
      exact h.box _ (ih (by omega)) _ (hD pair_element)
  exact ⟨𝒦, h, fun j hj => key (j + 1) hj, hV, hA⟩

end spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums.base_p_digit_decomposition

end
