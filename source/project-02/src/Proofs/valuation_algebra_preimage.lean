import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

namespace argmin_valuation_identity

def fin_argmin {s : ℕ} (g : Fin s → ℝ) (i₀ : Fin s) : Fin s :=
  (Finset.univ.exists_min_image g ⟨i₀, Finset.mem_univ _⟩).choose

theorem fin_argmin_minimizes {s : ℕ} (g : Fin s → ℝ) (i₀ l : Fin s) : g (fin_argmin g i₀) ≤ g l :=
  (Finset.univ.exists_min_image g ⟨i₀, Finset.mem_univ _⟩).choose_spec.2 l (Finset.mem_univ _)

theorem infimum_achieved_at_index {s : ℕ} (g : Fin s → ℝ) (i₀ : Fin s) : ⨅ l, g l = g (fin_argmin g i₀) := by
  have : Nonempty (Fin s) := ⟨i₀⟩
  exact le_antisymm (ciInf_le (Set.finite_range g).bddBelow _) (le_ciInf fun l => fin_argmin_minimizes g i₀ l)

def pre (E : Type) [Field E] [Algebra E dual_algebraic_closure_Q] (a : dual_algebraic_closure_Q) : E :=
  if h : is_rational_over E a then h.choose else 0

theorem up_pre_eq_self {E : Type} [Field E] [Algebra E dual_algebraic_closure_Q] {a : dual_algebraic_closure_Q} (h : is_rational_over E a) :
    up (pre E a) = a := by
  unfold pre; rw [dif_pos h]; exact h.choose_spec

theorem algebraMap_pre_eq_self {E : Type} [Field E] [Algebra E dual_algebraic_closure_Q] {a : dual_algebraic_closure_Q} (h : is_rational_over E a) :
    algebraMap E dual_algebraic_closure_Q (pre E a) = a :=
  up_pre_eq_self h

section

variable {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K]

theorem field_valuation_mul (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) {n : ℤ} (c : dual_algebraic_closure_Q) {a : K} (h : P.upper_tail_sup n a) :
    P.upper_tail_sup n (algebraMap dual_algebraic_closure_Q K c * a) := by
  by_cases hc : c = 0
  · left; simp [hc]
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have hc' : algebraMap dual_algebraic_closure_Q K c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio dual_algebraic_closure_Q K P _ _ hc' ha, hC.trivial_on_base dual_algebraic_closure_Q K P c hc, zero_add]
  exact h

theorem val_one_eq (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) {a : K} {c : dual_algebraic_closure_Q}
    (h : P.upper_tail_sup 1 (a - algebraMap dual_algebraic_closure_Q K c)) : P.val a = c := by
  have hex : ∃ c : dual_algebraic_closure_Q, P.upper_tail_sup 1 (a - algebraMap dual_algebraic_closure_Q K c) := ⟨c, h⟩
  have h' := hex.choose_spec
  have frame_derivative_formula : P.val a = hex.choose := by unfold valuation_subring_data_reduced_basis_valuation.val; rw [dif_pos hex]
  rw [frame_derivative_formula]
  by_contra kernel_nonzero
  have hd : P.upper_tail_sup 1 (algebraMap dual_algebraic_closure_Q K (hex.choose - c)) := by
    have := hC.multiplicative_to_additive_valuation dual_algebraic_closure_Q K P 1 _ _ h (field_valuation_mul hC P (-1) h')
    convert this using 1
    simp only [map_sub, map_neg, map_one]
    ring
  have hne' : hex.choose - c ≠ 0 := sub_ne_zero.mpr kernel_nonzero
  rcases hd with hd | hd
  · exact hne' ((map_eq_zero _).mp hd)
  · rw [hC.trivial_on_base dual_algebraic_closure_Q K P _ hne'] at hd
    omega

theorem val_sum_on_A (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) {r : ℕ} (c : Fin r → dual_algebraic_closure_Q) (f : Fin r → K)
    (hf : ∀ j, P.upper_tail_sup 0 (f j)) : P.val (∑ j, c j • f j) = ∑ j, c j * P.val (f j) := by
  apply val_one_eq hC P
  have e : ∑ j, c j • f j - algebraMap dual_algebraic_closure_Q K (∑ j, c j * P.val (f j)) =
      ∑ j, algebraMap dual_algebraic_closure_Q K (c j) * (f j - algebraMap dual_algebraic_closure_Q K (P.val (f j))) := by
    simp only [map_sum, map_mul, Algebra.smul_def, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  exact Finset.sum_induction _ (P.upper_tail_sup 1) (fun x y hx hy => hC.multiplicative_to_additive_valuation dual_algebraic_closure_Q K P 1 x y hx hy)
    (Or.inl rfl) fun j _ => field_valuation_mul hC P (c j) (hC.val_residue_approx dual_algebraic_closure_Q K P (f j) (hf j))

end

section

variable {K E : Type} [Field K] [Algebra dual_algebraic_closure_Q K] [Field E] [Algebra E dual_algebraic_closure_Q] (v : E → ℝ)
  (X : Frame dual_algebraic_closure_Q K) {s N : ℕ} (b : Fin s → dual_algebraic_closure_Q) (w : ℕ) {r : ℕ} (f : Fin r → K)

def of_target (Q : {Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K // frame_point_condition X b N Q}) : Fin s :=
  fin_argmin (fun l => v (pre E (Q.1.val X.x) - pre E (b l))) Q.2.2.choose

def transition_coefficient_transition_coefficients (i : Fin r) (Q : {Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K // frame_point_condition X b N Q}) : E :=
  pre E (Q.1.val (f i)) * (pre E (Q.1.val X.x) - pre E (b (of_target v X b Q))) ^ w

theorem det_factorization_argmin_valuation_identity (Q : Fin r → {Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K // frame_point_condition X b N Q}) :
    (Matrix.of fun i j => transition_coefficient_transition_coefficients v X b w f i (Q j)).det =
      (∏ j, (pre E ((Q j).1.val X.x) - pre E (b (of_target v X b (Q j)))) ^ w) *
        (Matrix.of fun i j => pre E ((Q j).1.val (f i))).det := by
  rw [← Matrix.det_mul_row]
  congr 1
  ext i j
  simp [transition_coefficient_transition_coefficients, mul_comm]

theorem infimum_equals_val_at_argmin (v' : AbsoluteValue dual_algebraic_closure_Q ℝ) (hv' : ∀ a, v' (up a) = v a)
    (hb : ∀ l, is_rational_over E (b l)) (Q : {Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K // frame_point_condition X b N Q})
    (hx : is_rational_over E (Q.1.val X.x)) :
    ⨅ l, v' (Q.1.val X.x - b l) = v (pre E (Q.1.val X.x) - pre E (b (of_target v X b Q))) := by
  have hg : ∀ l, v' (Q.1.val X.x - b l) = v (pre E (Q.1.val X.x) - pre E (b l)) := fun l => by
    rw [← hv']
    congr 1
    simp only [up, map_sub]
    exact (congrArg₂ (· - ·) (up_pre_eq_self hx) (up_pre_eq_self (hb l))).symm
  simp only [hg]
  exact infimum_achieved_at_index _ _

theorem main_identity_argmin_valuation_identity (v : AbsoluteValue E ℝ) (v' : AbsoluteValue dual_algebraic_closure_Q ℝ) (hv' : ∀ a, v' (up a) = v a)
    (hb : ∀ l, is_rational_over E (b l)) (hx : ∀ Q : {Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K // frame_point_condition X b N Q}, is_rational_over E (Q.1.val X.x))
    (hfv : ∀ Q : {Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K // frame_point_condition X b N Q}, ∀ i, is_rational_over E (Q.1.val (f i)))
    (Q : Fin r → {Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K // frame_point_condition X b N Q}) :
    local_weight_scheme_height_bounds v' X b w f (fun j => (Q j).1) = v (Matrix.of fun i j => transition_coefficient_transition_coefficients v X b w f i (Q j)).det := by
  have hM : (Matrix.of fun i j => (Q j).1.val (f i)) =
      (algebraMap E dual_algebraic_closure_Q).mapMatrix (Matrix.of fun i j => pre E ((Q j).1.val (f i))) := by
    ext i j
    simp [up_pre_eq_self (hfv _ _)]
  unfold local_weight_scheme_height_bounds
  rw [det_factorization_argmin_valuation_identity, map_mul, map_prod, hM, ← RingHom.map_det, hv', mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, infimum_equals_val_at_argmin v X b v' hv' hb (Q j) (hx (Q j))]

end

end argmin_valuation_identity

theorem argmin_valuation_identity : prop_chain_to_diophantine_approximation_main_8_2 := by
  intro hC h_one_le_prod hG h_cond_3 N₀ N w K _ _ _ X s b hB total_coeff_degree hN hw r f hli hf
  obtain ⟨hfin, hsep⟩ := hG N₀ N w K X s b hB total_coeff_degree hN hw
  obtain ⟨Q₀, prod_monic, h_det_ne_zero_16⟩ := hsep r f hli hf
  have : Finite {Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K // frame_point_condition X b N Q} := hfin.to_subtype
  refine ⟨hfin.toFinset.biUnion
    (fun Q => insert (Q.val X.x) (Finset.univ.image fun i => Q.val (f i)))
    ∪ Finset.univ.image b, ?_⟩
  intro E _ _ _ morphism_evaluation_at_points
  have hb : ∀ l, is_rational_over E (b l) := fun l =>
    morphism_evaluation_at_points _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  have hx : ∀ Q : {Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K // frame_point_condition X b N Q}, is_rational_over E (Q.1.val X.x) := fun Q =>
    morphism_evaluation_at_points _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨Q.1, hfin.mem_toFinset.mpr Q.2, Finset.mem_insert_self _ _⟩))
  have hfv : ∀ Q : {Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K // frame_point_condition X b N Q}, ∀ i, is_rational_over E (Q.1.val (f i)) := fun Q i =>
    morphism_evaluation_at_points _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Q.1, hfin.mem_toFinset.mpr Q.2,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩))
  let Q₁ : Fin r → {Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K // frame_point_condition X b N Q} := fun j => ⟨Q₀ j, (prod_monic j).1⟩
  have norm_sum_eq_m : (Matrix.of fun i j => argmin_valuation_identity.pre E ((Q₁ j).1.val (f i))).det ≠ 0 := by
    intro h
    apply h_det_ne_zero_16
    have e : (Matrix.of fun i j => (Q₀ j).val (f i)) =
        (algebraMap E dual_algebraic_closure_Q).mapMatrix
          (Matrix.of fun i j => argmin_valuation_identity.pre E ((Q₁ j).1.val (f i))) := by
      ext i j
      exact (argmin_valuation_identity.algebraMap_pre_eq_self (hfv (Q₁ j) i)).symm
    rw [e, ← RingHom.map_det, h, map_zero]
  have hc : ∀ j l, argmin_valuation_identity.pre E ((Q₁ j).1.val X.x) - argmin_valuation_identity.pre E (b l) ≠ 0 := by
    intro j l h
    apply (prod_monic j).2
    refine ⟨l, ?_⟩
    have e := congrArg (algebraMap E dual_algebraic_closure_Q) h
    rw [map_sub, argmin_valuation_identity.algebraMap_pre_eq_self (hx _), argmin_valuation_identity.algebraMap_pre_eq_self (hb l), map_zero, sub_eq_zero] at e
    exact e.symm
  have hvol : ∀ v' : AbsoluteValue dual_algebraic_closure_Q ℝ, sup_weighted_function_def v' X b N w f =
      ⨆ Q : Fin r → {Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K // frame_point_condition X b N Q}, local_weight_scheme_height_bounds v' X b w f (fun j => (Q j).1) := by
    intro v'
    rw [← (Equiv.subtypePiEquivPi (p := fun _ Q => frame_point_condition X b N Q)).iSup_comp]
    rfl
  refine ⟨fun T => ?fin, fun v => ?inf⟩
  case inf =>
    have kernel_nonzero : (Matrix.of fun i j => argmin_valuation_identity.transition_coefficient_transition_coefficients v X b w f i (Q₁ j)).det ≠ 0 := by
      rw [argmin_valuation_identity.det_factorization_argmin_valuation_identity]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hc j _)) norm_sum_eq_m
    obtain ⟨γ, h_gamma_bound_6, bounded_shift_2⟩ :=
      h_cond_3 E {Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K // frame_point_condition X b N Q} v r (argmin_valuation_identity.transition_coefficient_transition_coefficients v X b w f) ⟨Q₁, kernel_nonzero⟩
    refine ⟨γ, fun v' hv' => ⟨?_, fun i => ?_⟩⟩
    · rw [hvol]
      simp only [argmin_valuation_identity.main_identity_argmin_valuation_identity X b w f v v' hv' hb hx hfv]
      exact h_gamma_bound_6
    · intro Q hQ
      by_cases hQb : Q.val X.x ∈ Set.range b
      · obtain ⟨l₀, hl₀⟩ := hQb
        have h0 : ⨅ l, v' (Q.val X.x - b l) = 0 := by
          have : Nonempty (Fin s) := ⟨l₀⟩
          refine le_antisymm ?_ (le_ciInf fun l => v'.nonneg _)
          refine (ciInf_le (Set.finite_range _).bddBelow l₀).trans ?_
          rw [hl₀, sub_self, map_zero]
        rw [h0, zero_pow hw.ne', mul_zero]
        exact zero_le_one
      · have independent_on_Z : ∀ j, Q.upper_tail_sup 0 (f j) := fun j =>
          (h_one_le_prod K X s b hB w (f j) (hf j) Q hQ.1 hQb).1
        rw [argmin_valuation_identity.val_sum_on_A hC Q _ f independent_on_Z, argmin_valuation_identity.infimum_equals_val_at_argmin v X b v' hv' hb ⟨Q, hQ⟩ (hx ⟨Q, hQ⟩)]
        have e1 : ∑ j, γ i j * argmin_valuation_identity.transition_coefficient_transition_coefficients v X b w f j ⟨Q, hQ⟩ =
            (∑ j, γ i j * argmin_valuation_identity.pre E (Q.val (f j))) *
              (argmin_valuation_identity.pre E (Q.val X.x) -
                argmin_valuation_identity.pre E (b (argmin_valuation_identity.of_target v X b ⟨Q, hQ⟩))) ^ w := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [argmin_valuation_identity.transition_coefficient_transition_coefficients]
          ring
        have e2 : v' (∑ j, up (γ i j) * Q.val (f j)) =
            v (∑ j, γ i j * argmin_valuation_identity.pre E (Q.val (f j))) := by
          rw [← hv']
          congr 1
          simp only [up, map_sum, map_mul, argmin_valuation_identity.algebraMap_pre_eq_self (hfv ⟨Q, hQ⟩ _)]
        rw [e2, ← map_pow, ← map_mul, ← e1]
        exact bounded_shift_2 i ⟨Q, hQ⟩
  case fin =>
    have key : ∀ e : E, {v : FinitePlace E | e ≠ 0 ∧ v e ≠ 1}.Finite := by
      intro e
      by_cases he : e = 0
      · simp [he]
      · have hs : (Function.mulSupport fun v : FinitePlace E => v e).Finite :=
          FinitePlace.hasFiniteMulSupport he
        exact hs.subset fun v frame_derivative_formula => frame_derivative_formula.2
    have ht_result : ((⋃ Q : Fin r → {Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K // frame_point_condition X b N Q},
        {v : FinitePlace E | (Matrix.of fun i j => argmin_valuation_identity.pre E ((Q j).1.val (f i))).det ≠ 0 ∧
          v (Matrix.of fun i j => argmin_valuation_identity.pre E ((Q j).1.val (f i))).det ≠ 1}) ∪
        ⋃ (Q : {Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K // frame_point_condition X b N Q}) (l : Fin s),
          {v : FinitePlace E | argmin_valuation_identity.pre E (Q.1.val X.x) - argmin_valuation_identity.pre E (b l) ≠ 0 ∧
            v (argmin_valuation_identity.pre E (Q.1.val X.x) - argmin_valuation_identity.pre E (b l)) ≠ 1}).Finite :=
      (Set.finite_iUnion fun Q => key _).union
        (Set.finite_iUnion fun Q => Set.finite_iUnion fun l => key _)
    refine ht_result.subset fun v frame_derivative_formula => ?_
    by_contra hnot
    apply frame_derivative_formula
    have h1 : ∀ Q : Fin r → {Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K // frame_point_condition X b N Q},
        (Matrix.of fun i j => argmin_valuation_identity.pre E ((Q j).1.val (f i))).det ≠ 0 →
          v.1 (Matrix.of fun i j => argmin_valuation_identity.pre E ((Q j).1.val (f i))).det = 1 := fun Q h => by
      by_contra h'
      exact hnot (Or.inl (Set.mem_iUnion.mpr ⟨Q, h, h'⟩))
    have h2 : ∀ (Q : {Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K // frame_point_condition X b N Q}) (l : Fin s),
        argmin_valuation_identity.pre E (Q.1.val X.x) - argmin_valuation_identity.pre E (b l) ≠ 0 →
          v.1 (argmin_valuation_identity.pre E (Q.1.val X.x) - argmin_valuation_identity.pre E (b l)) = 1 := fun Q l h => by
      by_contra h'
      exact hnot (Or.inr (Set.mem_iUnion₂.mpr ⟨Q, l, h, h'⟩))
    have hle : ∀ e : E, (e ≠ 0 → v.1 e = 1) → v.1 e ≤ 1 := fun e he => by
      by_cases h : e = 0
      · simp [h]
      · exact (he h).le
    rw [hvol]
    simp only [argmin_valuation_identity.main_identity_argmin_valuation_identity X b w f v.1 (T.fin v) (T.finite_homogeneous_polynomial_vanishing v) hb hx hfv,
      argmin_valuation_identity.det_factorization_argmin_valuation_identity, map_mul, map_prod, map_pow]
    have : Nonempty (Fin r → {Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K // frame_point_condition X b N Q}) := ⟨Q₁⟩
    apply le_antisymm
    · refine ciSup_le fun Q => ?_
      exact mul_le_one₀ (Finset.prod_le_one₀ (fun j _ => pow_nonneg (v.1.nonneg _) _)
        fun j _ => pow_le_one₀ (v.1.nonneg _) (hle _ (h2 _ _))) (v.1.nonneg _) (hle _ (h1 Q))
    · refine le_ciSup_of_le (Set.finite_range _).bddAbove Q₁ ?_
      rw [h1 Q₁ norm_sum_eq_m, Finset.prod_eq_one fun j _ => by rw [h2 _ _ (hc j _), one_pow], mul_one]

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
