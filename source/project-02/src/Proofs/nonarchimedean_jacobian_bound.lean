module
public import Proofs.trivial_index_gluing
public import Proofs.nonarchimedean_schwarz_bound
import Proofs.homogeneous_aeval_scaling_3
import Proofs.poly_representation_theta

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.schmidt_bunnell_jacobian
open NumberField MvPolynomial bounded_height_framework.V.algebraic_independence_bounding derivations_and_power_series_independence derivations_and_power_series_independence.schmidt_bunnell_jacobian

variable {k : Type} [Field k] {r : ℕ} {w_type : Type} {ρ : w_type → MvPolynomial (Fin (r + 1)) k}

theorem differential_operator_identity {F : Type} [Field F] [Algebra k F] (ω : gluing_data_structure_derivation_height_main ρ)
    (z : Fin (r + 1) → F) (o b : Fin (r + 1)) (h_cross_block : z o = 1) (ho : ω.Λ o = ∅) (hzb : z b ≠ 0)
    (y : Fin (r + 1) → F) (hy : bounded_height_framework.effective_nullstellensatz_projective.trivial_square_zero_spec ρ z y) (a : Fin ω.g) :
    ∑ l, aeval z (ω.c a o l) * y l =
      ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * (if l ∈ ω.Λ b then z b / z l else 1) *
        ((y l - z l / z b * y b) / z b) := by
  have hz : ∀ i, aeval z (ρ i) = 0 := fun i => (hy.2 i).1
  have hz_ne_zero : z o ≠ 0 := by rw [h_cross_block]; exact one_ne_zero
  have hint : has_empty_index ω.Λ z := ⟨o, ho, hz_ne_zero⟩
  have h_triangle_ineq := ω.glue F z y hy hint a o b hz_ne_zero hzb
  have delta_bound_hypothesis := ω.kind_one_indicator F z hz hint a b hzb
  simp only [ratio_expression, ho, Finset.notMem_empty, if_false, mul_one, h_cross_block, one_pow, div_one] at h_triangle_ineq
  rw [ratio_expression, div_eq_zero_iff, or_iff_left (pow_ne_zero _ hzb)] at delta_bound_hypothesis
  have hq : (fun j => z j / z b) = fun j => (z b)⁻¹ * z j := funext fun j => div_eq_inv_mul _ _
  have hR : ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * (if l ∈ ω.Λ b then z b / z l else 1) *
        ((y l - z l / z b * y b) / z b) =
      ((z b)⁻¹ ^ ω.M / z b) * ∑ l, aeval z (ω.c a b l) * (if l ∈ ω.Λ b then z b / z l else 1) * y l -
        ((z b)⁻¹ ^ ω.M / z b / z b * y b) *
          ∑ l, aeval z (ω.c a b l) * (if l ∈ ω.Λ b then z b / z l else 1) * z l := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, hq]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(ω.homogeneous a b l).aeval_homogeneous_scaling_aeval_scaling]
    ring
  rw [h_triangle_ineq, hR, delta_bound_hypothesis, mul_zero, sub_zero, inv_pow, pow_succ]
  field_simp

private lemma nonarchimedean_sum_bound_height_bounds_finite_places {F α : Type} [Field F] {abv : AbsoluteValue F ℝ}
    (h : IsNonarchimedean abv) (s : Finset α) (f : α → F) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, abv (f i) ≤ M) : abv (∑ i ∈ s, f i) ≤ M := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hM
  · exact (h.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ hf)

private lemma unit_adjustment_nonarchimedean {F : Type} [Field F] (abv : AbsoluteValue F ℝ) {q : F}
    (hq : abv q ≤ 1) :
    ∃ β : Bool, (bif β then 1 + q else q) ≠ 0 ∧ abv (bif β then 1 + q else q) ≤ 2 ∧
      (IsNonarchimedean abv → abv (bif β then 1 + q else q) = 1) := by
  by_cases h : abv q = 1
  · refine ⟨false, fun h0 => ?_, by norm_num [h], fun _ => h⟩
    simp only [Bool.cond_false] at h0
    simp [h0] at h
  · have hlt : abv q < 1 := hq.lt_of_ne h
    refine ⟨true, fun h0 => ?_, ?_, fun hna => ?_⟩
    · simp only [Bool.cond_true] at h0
      have integral_valued_implies_bounded_denominator : q = -1 := by linear_combination h0
      simp [integral_valued_implies_bounded_denominator] at h
    · simp only [Bool.cond_true]
      calc abv (1 + q) ≤ abv 1 + abv q := abv.add_le _ _
        _ ≤ 2 := by rw [map_one]; linarith
    · simp only [Bool.cond_true]
      refine le_antisymm ((hna 1 q).trans (by rw [map_one]; exact max_le le_rfl hq)) ?_
      refine le_of_not_gt fun hgt => ?_
      have h1 := hna (1 + q) (-q)
      rw [show 1 + q + -q = 1 by ring, map_one, map_neg_eq_map] at h1
      exact (max_lt hgt hlt).not_ge h1

private lemma bif_ratio_identity {ι F : Type} [Field F] (T : Finset ι) (x : ι → F)
    (z : Fin (r + 1) → F) (b l : Fin (r + 1)) (β : Bool) :
    eval_extended_assignment T x z (embed_aux_variable T b l β) = bif β then 1 + z l / z b else z l / z b := by
  cases β <;> rfl

private lemma division_step_formula {ι F : Type} [DecidableEq ι] [Field F] (T : Finset ι)
    (v : T → ι → F) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (z : Fin (r + 1) → F) (s : T) (b l : Fin (r + 1))
    (β : Bool) :
    jacobian_matrix_entry_schmidt_bunnell_jacobian T v witt_index_inr_inr_inr_inl z s (embed_aux_variable T b l β) = (v s (witt_index_inr_inr_inr_inl l) - z l / z b * v s (witt_index_inr_inr_inr_inl b)) / z b := by
  cases β <;> rfl

theorem main_bound_with_nonvanishing_determinant {g : ℕ} [NumberField k] {θ : k} [Fintype w_type] (ω : gluing_data_structure_derivation_height_main ρ)
    (hD : derivation_height_main.bounded_complexity_condition_derivation_height_main g θ ρ ω) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F)
    (o : Fin (r + 1)) (h_cross_block : z o = 1) (ho : ω.Λ o = ∅) (hz : ∀ i, aeval z (ρ i) = 0)
    {ι : Type} [DecidableEq ι] (T : Finset ι) (x : ι → F) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι)
    (v : T → ι → F) (h_intro_100 : ∀ s, bounded_height_framework.effective_nullstellensatz_projective.trivial_square_zero_spec ρ z (fun l => v s (witt_index_inr_inr_inr_inl l)))
    {n : ℕ} (ν : Fin n ≃ T) (I₀ : Fin n → Fin ω.g)
    (hI₀ : wronskian_determinant_schmidt_bunnell_jacobian ω.trivial_index_instantiation z o v witt_index_inr_inr_inr_inl ν I₀ ≠ 0) (abv : AbsoluteValue F ℝ) :
    ∃ J : T → T ⊕ extended_index_type_schmidt_bunnell_jacobian ι T r, cauchy_determinant (eval_extended_assignment T x z) (jacobian_matrix_entry_schmidt_bunnell_jacobian T v witt_index_inr_inr_inr_inl z) J ≠ 0 ∧
      (∀ t, eval_extended_assignment T x z (J t) ≠ 0) ∧ (IsNonarchimedean abv → (∃ t, abv (eval_extended_assignment T x z (J t)) ≠ 1) →
        ∀ o', ω.Λ o' = ∅ → ∃ j, abv (z o') < abv (z j)) ∧
      ∀ I : Fin n → Fin ω.g,
        abv (wronskian_determinant_schmidt_bunnell_jacobian ω.trivial_index_instantiation z o v witt_index_inr_inr_inr_inl ν I) ≤
            ((r + 1) * 2 ^ (g + 1) * max 1 (abv (algebraMap k F θ)) ^ g) ^ n *
              abv (cauchy_determinant (eval_extended_assignment T x z) (jacobian_matrix_entry_schmidt_bunnell_jacobian T v witt_index_inr_inr_inr_inl z) J) ∧
          (IsNonarchimedean abv → abv (wronskian_determinant_schmidt_bunnell_jacobian ω.trivial_index_instantiation z o v witt_index_inr_inr_inr_inl ν I) ≤
            max 1 (abv (algebraMap k F θ)) ^ (g * n) *
              abv (cauchy_determinant (eval_extended_assignment T x z) (jacobian_matrix_entry_schmidt_bunnell_jacobian T v witt_index_inr_inr_inr_inl z) J)) := by
  classical
  set R := max 1 (abv (algebraMap k F θ))
  have hR1 : 1 ≤ R := le_max_left _ _
  have r_nonneg : 0 ≤ R := zero_le_one.trans hR1
  obtain ⟨b, hb, h_max_with_property⟩ : ∃ b, (∀ l, abv (z l) ≤ abv (z b)) ∧
      (ω.Λ b ≠ ∅ → ∀ o', ω.Λ o' = ∅ → ∃ j, abv (z o') < abv (z j)) := by
    by_cases h : ∃ b, ω.Λ b = ∅ ∧ ∀ l, abv (z l) ≤ abv (z b)
    · obtain ⟨b, corollary_Q, hb⟩ := h
      exact ⟨b, hb, fun h' => (h' corollary_Q).elim⟩
    · obtain ⟨b, -, hb⟩ :=
        Finset.exists_max_image Finset.univ (fun l => abv (z l)) Finset.univ_nonempty
      refine ⟨b, fun l => hb l (Finset.mem_univ l), fun _ o' ho' => ?_⟩
      by_contra hc
      push_neg at hc
      exact h ⟨o', ho', hc⟩
  have one_le_w_val : 1 ≤ abv (z b) := by simpa [h_cross_block] using hb o
  have hzb : z b ≠ 0 := abv.pos_iff.mp (one_pos.trans_le one_le_w_val)
  have hint : has_empty_index ω.Λ z := ⟨o, ho, by rw [h_cross_block]; exact one_ne_zero⟩
  have hq (l) : abv (z l / z b) ≤ 1 := by
    rw [map_div₀, div_le_one (one_pos.trans_le one_le_w_val)]
    exact hb l
  have h_forall_j_2 (l) : ∃ β : Bool, (bif β then 1 + z l / z b else z l / z b) ≠ 0 ∧
      abv (bif β then 1 + z l / z b else z l / z b) ≤ 2 ∧
      (l ∉ ω.Λ b → IsNonarchimedean abv → abv (bif β then 1 + z l / z b else z l / z b) = 1) ∧
      (l ∈ ω.Λ b → β = false) := by
    by_cases hl : l ∈ ω.Λ b
    · refine ⟨false, ?_, ?_, fun h => (h hl).elim, fun _ => rfl⟩
      · simp only [Bool.cond_false]
        exact div_ne_zero (ω.unit F z hz hint b hzb l hl) hzb
      · simp only [Bool.cond_false]
        linarith [hq l]
    · obtain ⟨β, h1, h2, h3⟩ := unit_adjustment_nonarchimedean abv (hq l)
      exact ⟨β, h1, h2, fun _ => h3, fun h => (hl h).elim⟩
  choose β hβ using h_forall_j_2
  obtain ⟨U, hU⟩ : ∃ U : Fin (r + 1) → T ⊕ extended_index_type_schmidt_bunnell_jacobian ι T r, ∀ l, U l = embed_aux_variable T b l (β l) :=
    ⟨_, fun _ => rfl⟩
  have h_eval_eq_2 (l) : eval_extended_assignment T x z (U l) = bif β l then 1 + z l / z b else z l / z b := by
    rw [hU, bif_ratio_identity]
  have hUne (l) : eval_extended_assignment T x z (U l) ≠ 0 := by
    rw [h_eval_eq_2]
    exact (hβ l).1
  obtain ⟨frame, hframe⟩ : ∃ frame : (Fin n → Fin (r + 1)) → T → T ⊕ extended_index_type_schmidt_bunnell_jacobian ι T r,
      ∀ J t, frame J t = U (J (ν.symm t)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨jac, det_ratio_eq⟩ : ∃ jac : (Fin n → Fin (r + 1)) → F,
      ∀ J, jac J = cauchy_determinant (eval_extended_assignment T x z) (jacobian_matrix_entry_schmidt_bunnell_jacobian T v witt_index_inr_inr_inr_inl z) (frame J) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨coef, h_deg⟩ : ∃ coef : Fin ω.g → Fin (r + 1) → F, ∀ a l, coef a l =
      aeval (fun j => z j / z b) (ω.c a b l) * (if l ∈ ω.Λ b then 1 else eval_extended_assignment T x z (U l)) :=
    ⟨_, fun _ _ => rfl⟩
  have wronskian_recurrence (I) : wronskian_determinant_schmidt_bunnell_jacobian ω.trivial_index_instantiation z o v witt_index_inr_inr_inr_inl ν I =
      ∑ J : Fin n → Fin (r + 1), (∏ i, coef (I i) (J i)) * jac J := by
    obtain ⟨log_derivatives, h_unit_decomposition⟩ : ∃ log_derivatives : Fin (r + 1) → Fin n → F,
        ∀ l s, log_derivatives l s = jacobian_matrix_entry_schmidt_bunnell_jacobian T v witt_index_inr_inr_inr_inl z (ν s) (U l) / eval_extended_assignment T x z (U l) :=
      ⟨_, fun _ _ => rfl⟩
    have hentry : (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * v (ν s) (witt_index_inr_inr_inr_inl l)) =
        Matrix.of fun i s => ∑ l, coef (I i) l * log_derivatives l s := by
      ext i s
      simp only [Matrix.of_apply]
      rw [differential_operator_identity ω z o b h_cross_block ho hzb (fun l => v (ν s) (witt_index_inr_inr_inr_inl l)) (h_intro_100 (ν s)) (I i)]
      refine Finset.sum_congr rfl fun l _ => ?_
      have kernel_nonzero := hUne l
      rw [h_deg, h_unit_decomposition, hU l, division_step_formula, ← hU l]
      by_cases hl : l ∈ ω.Λ b
      · have h_eval_vanishes : z l ≠ 0 := ω.unit F z hz hint b hzb l hl
        rw [if_pos hl, if_pos hl, h_eval_eq_2 l, (hβ l).2.2.2 hl]
        simp only [Bool.cond_false]
        field_simp
      · rw [if_neg hl, if_neg hl]
        field_simp
    unfold wronskian_determinant_schmidt_bunnell_jacobian
    rw [show (ω.trivial_index_instantiation.c) = ω.c from rfl, hentry, cauchy_binet_det]
    refine Finset.sum_congr rfl fun J _ => ?_
    congr 1
    rw [det_ratio_eq, cauchy_determinant, ← Matrix.det_submatrix_equiv_self ν.symm, ← Matrix.det_transpose]
    congr 1
    ext s t
    simp [h_unit_decomposition, hframe]
  have h_abv_bound (a l) : abv (aeval (fun j => z j / z b) (ω.c a b l)) ≤ 2 ^ g * R ^ g ∧
      (IsNonarchimedean abv → abv (aeval (fun j => z j / z b) (ω.c a b l)) ≤ R ^ g) := by
    obtain ⟨p, hp, homogeneous_submodule_as_span⟩ := hD.trivial_index_instantiation.every_omega_c_is_represented a b l
    have hy (i : Option (Fin (r + 1))) :
        abv ((fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b)) i) ≤
          R := by
      rcases i with _ | j
      · exact le_max_right _ _
      · exact (hq j).trans hR1
    have he : aeval (fun j => z j / z b) (ω.c a b l) =
        aeval (fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b))
          p := by
      rw [show ω.c a b l = ω.trivial_index_instantiation.c a b l from rfl, ← homogeneous_submodule_as_span, aeval_option_elimination θ p
        (fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b)) rfl]
      rfl
    rw [he]
    exact ⟨aeval_bound_by_degree abv hp _ hR1 hy,
      fun hna => absval_mv_poly_eval_bound_nonarch abv hna hp _ hR1 hy⟩
  have h_coef_bound (a l) : abv (coef a l) ≤ 2 ^ (g + 1) * R ^ g ∧
      (IsNonarchimedean abv → abv (coef a l) ≤ R ^ g) := by
    have hc := h_abv_bound a l
    have h_g_le_n_2 : 0 ≤ 2 ^ g * R ^ g := by positivity
    rw [h_deg, map_mul]
    by_cases hl : l ∈ ω.Λ b
    · rw [if_pos hl, map_one, mul_one]
      refine ⟨hc.1.trans ?_, hc.2⟩
      rw [pow_succ]
      nlinarith
    · rw [if_neg hl]
      have hu := hβ l
      rw [← h_eval_eq_2] at hu
      refine ⟨?_, fun hna => ?_⟩
      · calc _ ≤ 2 ^ g * R ^ g * 2 :=
              mul_le_mul hc.1 hu.2.1 (abv.nonneg _) h_g_le_n_2
          _ = _ := by ring
      · rw [hu.2.2.1 hl hna, mul_one]
        exact hc.2 hna
  obtain ⟨h_witness_43, -, h_max_image_5⟩ :=
    Finset.exists_max_image Finset.univ (fun J => abv (jac J)) Finset.univ_nonempty
  have hbound (I : Fin n → Fin ω.g) :
      abv (wronskian_determinant_schmidt_bunnell_jacobian ω.trivial_index_instantiation z o v witt_index_inr_inr_inr_inl ν I) ≤
          ((r + 1) * 2 ^ (g + 1) * R ^ g) ^ n * abv (jac h_witness_43) ∧
        (IsNonarchimedean abv →
          abv (wronskian_determinant_schmidt_bunnell_jacobian ω.trivial_index_instantiation z o v witt_index_inr_inr_inr_inl ν I) ≤ R ^ (g * n) * abv (jac h_witness_43)) := by
    rw [wronskian_recurrence]
    refine ⟨?_, fun hna => ?_⟩
    · calc _ ≤ ∑ J : Fin n → Fin (r + 1), abv ((∏ i, coef (I i) (J i)) * jac J) :=
            abv.sum_le _ _
        _ ≤ ∑ _J : Fin n → Fin (r + 1), (2 ^ (g + 1) * R ^ g) ^ n * abv (jac h_witness_43) := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [map_mul, map_prod]
          refine mul_le_mul ?_ (h_max_image_5 J (Finset.mem_univ J)) (abv.nonneg _) (by positivity)
          calc _ ≤ ∏ _i : Fin n, 2 ^ (g + 1) * R ^ g :=
                Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) (fun _ _ => (h_coef_bound _ _).1)
            _ = _ := by simp
        _ = ((r + 1 : ℕ) : ℝ) ^ n * (2 ^ (g + 1) * R ^ g) ^ n * abv (jac h_witness_43) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_assoc]
        _ = _ := by
          rw [← mul_pow]
          congr 2
          push_cast
          ring
    · refine nonarchimedean_sum_bound_height_bounds_finite_places hna _ _ (by positivity) fun J _ => ?_
      rw [map_mul, map_prod, pow_mul]
      refine mul_le_mul ?_ (h_max_image_5 J (Finset.mem_univ J)) (abv.nonneg _) (by positivity)
      calc _ ≤ ∏ _i : Fin n, R ^ g :=
            Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) (fun _ _ => (h_coef_bound _ _).2 hna)
        _ = _ := by simp
  refine ⟨frame h_witness_43, fun h0 => ?_, fun t => ?_, fun hna ⟨t, ht⟩ o' ho' => ?_, fun I => ?_⟩
  · have h1 := (hbound I₀).1
    rw [det_ratio_eq, h0, map_zero, mul_zero] at h1
    exact hI₀ (abv.eq_zero.mp (le_antisymm h1 (abv.nonneg _)))
  · rw [hframe]
    exact hUne _
  · by_cases corollary_Q : ω.Λ b = ∅
    · refine (ht ?_).elim
      rw [hframe, h_eval_eq_2]
      exact (hβ _).2.2.1 (by rw [corollary_Q]; exact Finset.notMem_empty _) hna
    · exact h_max_with_property corollary_Q o' ho'
  · rw [← det_ratio_eq]
    exact hbound I

end valuation_height_bounds_3.derivation_height_main.schmidt_bunnell_jacobian
