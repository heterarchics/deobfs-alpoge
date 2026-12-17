import Proofs.valuation_tree_structure

noncomputable section
namespace bounded_height_framework.valuation_derivation_framework
open bounded_height_framework.derivation_valuation_complex Classical
namespace valuation_approximation_graph

theorem padic_small_nonzero_element (p : ℕ) [Fact p.Prime] (M : ℝ) (hM : M < 1) :
    ∃ x : PadicAlgCl p, x ≠ 0 ∧ M < ‖x‖ ∧ ‖x‖ < 1 := by
  obtain ⟨t, height_of_finite_family_nonneg, height_eq_one_when_in_ring⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have hM' : max M 0 < 1 := max_lt hM one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one height_of_finite_family_nonneg hM'
  have quadratic_form_real_part_nonnegativity : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [pow_zero] at hn
      linarith
    · exact h
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq t quadratic_form_real_part_nonnegativity
  have h_y_pow_ne_zero : ‖y‖ ^ n = ‖t‖ := by rw [← norm_pow, hy]
  have h1 : max M 0 < ‖y‖ := lt_of_pow_lt_pow_left₀ n (norm_nonneg y) (h_y_pow_ne_zero ▸ hn)
  have h2 : ‖y‖ < 1 := by
    by_contra h
    have := one_le_pow₀ (n := n) (not_lt.mp h)
    linarith
  exact ⟨y, norm_pos_iff.mp (lt_of_le_of_lt (le_max_right _ _) h1),
    lt_of_le_of_lt (le_max_left _ _) h1, h2⟩

theorem padic_two_elements_distinct_norms (p : ℕ) [Fact p.Prime] (M : ℝ) (hM : M < 1) :
    ∃ x y : PadicAlgCl p, x ≠ 0 ∧ y ≠ 0 ∧ M < ‖x‖ ∧ ‖x‖ < ‖y‖ ∧ ‖y‖ < 1 := by
  obtain ⟨x, hx, h_eval_eq_zero, hx1⟩ := padic_small_nonzero_element p M hM
  obtain ⟨y, hy, hxy, hy1⟩ := padic_small_nonzero_element p ‖x‖ hx1
  exact ⟨x, y, hx, hy, h_eval_eq_zero, hxy, hy1⟩

theorem padic_approximation_by_small_element {p : ℕ} [Fact p.Prime] {c x : PadicAlgCl p} (hx : x ≠ 0)
    (hcx : ‖c‖ < ‖x‖) (hx1 : ‖x‖ < 1) : good_sequence_properties c 0 x :=
  ⟨Or.inr rfl, hx, hx1, by rw [norm_zero, max_eq_right (norm_nonneg _)]; exact hcx⟩

theorem padic_approximation_by_quotient {p : ℕ} [Fact p.Prime] {c x : PadicAlgCl p} (hc : c ≠ 0) (hx : x ≠ 0)
    (hcx : ‖c‖ < ‖x‖) (hx1 : ‖x‖ < 1) : good_sequence_properties c 0 (c / x) := by
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
  refine ⟨Or.inr rfl, div_ne_zero hc hx, ?_, ?_⟩
  · rw [norm_div, div_lt_one hxp]
    exact hcx
  · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ hxp]
    exact mul_lt_of_lt_one_right hcp hx1

theorem gamma_eq_lex_decomposition (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (log_cubed_bound γ, -valuation_int_part γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem gamma_le_iff_real_int_parts (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    γ ≤ δ ↔ log_cubed_bound γ < log_cubed_bound δ ∨ (log_cubed_bound γ = log_cubed_bound δ ∧ valuation_int_part δ ≤ valuation_int_part γ) := by
  rw [gamma_eq_lex_decomposition γ hγ, gamma_eq_lex_decomposition δ hδ, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [neg_le_neg_iff]
  rw [← gamma_eq_lex_decomposition γ hγ, ← gamma_eq_lex_decomposition δ hδ]

theorem derivation_val_eq_algebra_map {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : extended_valuation_family l D z c) (ρ : PadicAlgCl p) (h : good_sequence_properties c 0 ρ) :
    H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have h1 := H.iterated_derivation_evaluation 0 ρ h Polynomial.X
  simp only [Polynomial.aeval_X, map_zero, sub_zero, Polynomial.support_X,
    Finset.sup_singleton, Polynomial.coeff_X_one, map_one, map_div₀] at h1
  have kernel_nonzero_3 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr h.2.1
  exact (div_eq_one_iff_eq kernel_nonzero_3).mp h1

theorem derivation_val_bounded_by_power {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : extended_valuation_family l D z c) (hs : H.valuation_level_and_approximation) :
    ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∀ ρ, good_sequence_properties c 0 ρ →
      H.v 0 ρ (D z) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ (if c = 0 then 0 else 1))) := by
  obtain ⟨κ, hκ, hst⟩ := hs
  refine ⟨κ, hκ, fun ρ hρ => ?_⟩
  have h1 := hst 0 ρ hρ
  set q := algebraMap (PadicAlgCl p) F κ * (if c = 0 then 1 else z) with hq
  have h_val_pos : H.v 0 ρ q =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ (if c = 0 then 0 else 1))) := by
    rw [hq, map_mul (algebraMap (PadicAlgCl p) F), (H.v 0 ρ).map_mul, (H.v 0 ρ).map_mul]
    congr 1
    split_ifs
    · simp
    · rw [pow_one, derivation_val_eq_algebra_map H ρ hρ]
  have h2 : H.v 0 ρ (D z / q) = 1 := by
    have := Valuation.map_add_eq_of_lt_right (H.v 0 ρ) (x := D z / q - 1) (y := 1)
      (by rwa [map_one])
    rwa [sub_add_cancel, map_one] at this
  have zero_character_bounded_denominator : H.v 0 ρ q ≠ 0 := by
    rw [h_val_pos, Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr
      (mul_ne_zero hκ (pow_ne_zero _ hρ.2.1))
  rw [map_div₀, div_eq_one_iff_eq zero_character_bounded_denominator] at h2
  rw [h2, h_val_pos]

theorem germ_int_part_of_monomial {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : extended_valuation_family l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g : F) (κ : PadicAlgCl p) (hκ : κ ≠ 0) (k : ℕ)
    (hg : ∀ ρ, good_sequence_properties c 0 ρ → H.v 0 ρ g = H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ k))) :
    valuation_int_part (w g) = if b then (k : ℤ) else -(k : ℤ) := by
  obtain ⟨hb, germ_eq_f⟩ := hw
  have hlg : ∀ ρ, good_sequence_properties c 0 ρ → log_cubed_bound (H.v 0 ρ g) = Real.log ‖κ‖ + k * Real.log ‖ρ‖ := by
    intro ρ hρ
    rw [hg ρ hρ, H.norm, norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.mpr hκ)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hρ.2.1)), Real.log_pow]
  obtain ⟨x0, hx0, single_gen_result, h_x_nonzero⟩ := padic_small_nonzero_element p ‖c‖ H.thin
  have hg0 : g ≠ 0 := by
    rintro rfl
    have := hg x0 (padic_approximation_by_small_element hx0 single_gen_result h_x_nonzero)
    rw [map_zero, eq_comm, Valuation.zero_iff] at this
    exact (mul_ne_zero hκ (pow_ne_zero _ hx0))
      ((map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mp this)
  obtain ⟨r, hr1, hr⟩ := germ_eq_f g hg0
  obtain ⟨x, y, hx, hy, h_eval_eq_zero, hxy, hy1⟩ := padic_two_elements_distinct_norms p (max r ‖c‖) (max_lt hr1 H.thin)
  have key : ∀ x : PadicAlgCl p, x ≠ 0 → max r ‖c‖ < ‖x‖ → ‖x‖ < 1 →
      log_cubed_bound (w g) + (valuation_int_part (w g) : ℝ) * Real.log ‖x‖ =
        Real.log ‖κ‖ + (if b then 0 else k * Real.log ‖c‖) +
          (((if b then (k : ℤ) else -(k : ℤ)) : ℤ) : ℝ) * Real.log ‖x‖ := by
    intro x hx h1 h2
    have hcx : ‖c‖ < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) h1
    have hrx : r < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) h1
    cases b
    · have hc := hb rfl
      have hadm := padic_approximation_by_quotient hc hx hcx h2
      have e := hr (c / x) hadm
        (by simp only [Bool.false_eq_true, ite_false, div_div_cancel₀ hc]; exact hrx)
      simp only [Bool.false_eq_true, ite_false, div_div_cancel₀ hc] at e ⊢
      rw [← e, hlg _ hadm, norm_div,
        Real.log_div (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hx)]
      push_cast
      ring
    · have hadm := padic_approximation_by_small_element hx hcx h2
      have e := hr x hadm (by simp only [ite_true]; exact hrx)
      simp only [ite_true] at e ⊢
      rw [← e, hlg _ hadm]
      simp
  have e1 := key x hx h_eval_eq_zero (hxy.trans hy1)
  have e2 := key y hy (h_eval_eq_zero.trans hxy) hy1
  have nonvanishing_log_representation : Real.log ‖x‖ < Real.log ‖y‖ := Real.log_lt_log (norm_pos_iff.mpr hx) hxy
  have h3 : ((valuation_int_part (w g) : ℝ) - (((if b then (k : ℤ) else -(k : ℤ)) : ℤ) : ℝ)) *
      (Real.log ‖x‖ - Real.log ‖y‖) = 0 := by linear_combination e1 - e2
  rcases mul_eq_zero.mp h3 with h | h
  · exact_mod_cast sub_eq_zero.mp h
  · exact absurd (sub_eq_zero.mp h) nonvanishing_log_representation.ne

theorem germ_monotone_of_val_ineq {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : extended_valuation_family l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g h : F) (hle : ∀ ρ, good_sequence_properties c 0 ρ → H.v 0 ρ g ≤ H.v 0 ρ h) : w g ≤ w h := by
  obtain ⟨hb, germ_eq_f⟩ := hw
  obtain ⟨x0, hx0, single_gen_result, h_x_nonzero⟩ := padic_small_nonzero_element p ‖c‖ H.thin
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_le
  by_cases hh : h = 0
  · exfalso
    have := hle x0 (padic_approximation_by_small_element hx0 single_gen_result h_x_nonzero)
    rw [hh, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hg this
  obtain ⟨m_theorem, witness_second, place_log_norm_eq⟩ := germ_eq_f g hg
  obtain ⟨residue_ring_hom_residue_ring_homomorphism, h_residue_map, r_exists⟩ := germ_eq_f h hh
  have hM1 : max (max m_theorem residue_ring_hom_residue_ring_homomorphism) ‖c‖ < 1 := max_lt (max_lt witness_second h_residue_map) H.thin
  have key : ∀ x : PadicAlgCl p, x ≠ 0 → max (max m_theorem residue_ring_hom_residue_ring_homomorphism) ‖c‖ < ‖x‖ → ‖x‖ < 1 →
      log_cubed_bound (w g) + (valuation_int_part (w g) : ℝ) * Real.log ‖x‖ ≤ log_cubed_bound (w h) + (valuation_int_part (w h) : ℝ) * Real.log ‖x‖ := by
    intro x hx h1 h2
    have hcx : ‖c‖ < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) h1
    have hgx : m_theorem < ‖x‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h1
    have hhx : residue_ring_hom_residue_ring_homomorphism < ‖x‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h1
    obtain ⟨ρ, hρ, h_aeval_zero_7⟩ : ∃ ρ, good_sequence_properties c 0 ρ ∧ (if b then ρ else c / ρ) = x := by
      cases b
      · refine ⟨c / x, padic_approximation_by_quotient (hb rfl) hx hcx h2, ?_⟩
        simp only [Bool.false_eq_true, ite_false]
        exact div_div_cancel₀ (hb rfl)
      · exact ⟨x, padic_approximation_by_small_element hx hcx h2, by simp⟩
    have eg := place_log_norm_eq ρ hρ (by rw [h_aeval_zero_7]; exact hgx)
    have algebra_extension_property_valuation_approximation_main := r_exists ρ hρ (by rw [h_aeval_zero_7]; exact hhx)
    rw [h_aeval_zero_7] at eg algebra_extension_property_valuation_approximation_main
    rw [← eg, ← algebra_extension_property_valuation_approximation_main]
    have injective_power_product : H.v 0 ρ g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have h_tensor_table_evaluate : H.v 0 ρ h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
    rcases (gamma_le_iff_real_int_parts _ _ injective_power_product h_tensor_table_evaluate).mp (hle ρ hρ) with h3 | ⟨h3, _⟩
    · exact h3.le
    · exact h3.le
  have h_weight_eq_4 : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have linear_map_diff : w h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rw [gamma_le_iff_real_int_parts _ _ h_weight_eq_4 linear_map_diff]
  rcases lt_trichotomy (log_cubed_bound (w g)) (log_cubed_bound (w h)) with h3 | h3 | h3
  · exact Or.inl h3
  · refine Or.inr ⟨h3, ?_⟩
    by_contra h4
    obtain ⟨x, hx, h_eval_eq_zero, hx1⟩ := padic_small_nonzero_element p _ hM1
    have hs : Real.log ‖x‖ < 0 := Real.log_neg (norm_pos_iff.mpr hx) hx1
    have h5 := key x hx h_eval_eq_zero hx1
    have reduction_coordinate_height_dichotomy : (0 : ℝ) < (valuation_int_part (w h) : ℝ) - valuation_int_part (w g) := by
      have : valuation_int_part (w g) < valuation_int_part (w h) := not_le.mp h4
      exact sub_pos.mpr (by exact_mod_cast this)
    have h7 := mul_neg_of_pos_of_neg reduction_coordinate_height_dichotomy hs
    rw [sub_mul] at h7
    linarith
  · exfalso
    set d := log_cubed_bound (w g) - log_cubed_bound (w h) with hd
    set e := |(valuation_int_part (w h) : ℝ) - valuation_int_part (w g)| with he
    have moller_character_formula : 0 < d := sub_pos.mpr h3
    have he0 : 0 ≤ e := abs_nonneg _
    have zero_character_bounded_denominator : 0 < d / (e + 1) := div_pos moller_character_formula (by linarith)
    have exp_nilpotent_intertiner : Real.exp (-(d / (e + 1))) < 1 := 
      (Real.exp_lt_exp.mpr (show -(d / (e + 1)) < 0 by linarith)).trans_eq Real.exp_zero
    obtain ⟨x, hx, h_eval_eq_zero, hx1⟩ := padic_small_nonzero_element p _ (max_lt hM1 exp_nilpotent_intertiner)
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hs : Real.log ‖x‖ < 0 := Real.log_neg hxp hx1
    have hs1 : -(d / (e + 1)) < Real.log ‖x‖ :=
      (Real.lt_log_iff_exp_lt hxp).mpr (lt_of_le_of_lt (le_max_right _ _) h_eval_eq_zero)
    have h5 := key x hx (lt_of_le_of_lt (le_max_left _ _) h_eval_eq_zero) hx1
    have reduction_coordinate_height_dichotomy : d ≤ ((valuation_int_part (w h) : ℝ) - valuation_int_part (w g)) * Real.log ‖x‖ := by
      rw [hd, sub_mul]
      linarith
    have h7 : ((valuation_int_part (w h) : ℝ) - valuation_int_part (w g)) * Real.log ‖x‖ ≤ e * -Real.log ‖x‖ := by
      rw [he, ← abs_of_neg hs, ← abs_mul]
      exact le_abs_self _
    have z_sub_x_ne_zero : e * -Real.log ‖x‖ ≤ e * (d / (e + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) he0
    have h_sub_ne_zero : e * (d / (e + 1)) < d := by
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

theorem approximation_drop_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : full_covering_structure l D)
    (i : A.I) (b : Bool) (w : Valuation F Γ) (hw : (A.H i).Germ b w) :
    A.dense_subspace_structure (i, 0) w ∧ A.drop (i, 0) w ≤ if A.c i = 0 then 1 else 0 := by
  have hz := germ_int_part_of_monomial (A.H i) b w hw (A.z i) 1 one_ne_zero 1
    (fun ρ hρ => by rw [derivation_val_eq_algebra_map _ ρ hρ, one_mul, pow_one])
  obtain ⟨κ, hκ, h_kappa_le_d⟩ := derivation_val_bounded_by_power (A.H i) (A.nondegeneracy_valuation i)
  have hDz := germ_int_part_of_monomial (A.H i) b w hw (D (A.z i)) κ hκ _ h_kappa_le_d
  refine ⟨⟨Or.inr rfl, ?_, fun g h hle => germ_monotone_of_val_ineq (A.H i) b w hw g h hle⟩, ?_⟩
  · simp only [map_zero, sub_zero]
    rw [hz]
    cases b
    · simp
    · simp
  · unfold full_covering_structure.drop
    simp only [map_zero, sub_zero]
    rw [hz, hDz]
    by_cases hc : A.c i = 0
    · cases b
      · exact absurd hc (hw.1 rfl)
      · simp [hc]
    · cases b <;> simp [hc]

theorem gamma_eq_lex_decomposition_alt (x : Γ) (hx : x ≠ 0) :
    x = ((Multiplicative.ofAdd (toLex (log_cubed_bound x, -valuation_int_part x)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  unfold log_cubed_bound valuation_int_part
  rw [dif_neg hx, dif_neg hx, neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero hx]
  rfl

theorem real_part_of_lex_construction (r : ℝ) (n : ℤ) :
    log_cubed_bound ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold log_cubed_bound
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem int_part_of_lex_construction (r : ℝ) (n : ℤ) :
    valuation_int_part ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold valuation_int_part
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem real_int_parts_mul_additive {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y ∧ valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  rw [gamma_eq_lex_decomposition_alt x hx, gamma_eq_lex_decomposition_alt y hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, real_part_of_lex_construction, int_part_of_lex_construction]
  exact ⟨trivial, by ring⟩

theorem gamma_le_iff_real_int_parts_alt {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ log_cubed_bound x < log_cubed_bound y ∨ (log_cubed_bound x = log_cubed_bound y ∧ valuation_int_part y ≤ valuation_int_part x) := by
  rw [gamma_eq_lex_decomposition_alt x hx, gamma_eq_lex_decomposition_alt y hy, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [real_part_of_lex_construction, int_part_of_lex_construction, neg_le_neg_iff]

theorem one_has_trivial_parts : log_cubed_bound 1 = 0 ∧ valuation_int_part 1 = 0 := by
  have h : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, real_part_of_lex_construction, int_part_of_lex_construction]
  simp

theorem zero_has_trivial_parts : log_cubed_bound 0 = 0 ∧ valuation_int_part 0 = 0 := by
  unfold log_cubed_bound valuation_int_part
  simp

theorem unit_bound_when_real_part_zero {x : Γ} (hx : x ≠ 0) (h0 : log_cubed_bound x = 0) : x ≤ 1 ↔ 0 ≤ valuation_int_part x := by
  rw [gamma_le_iff_real_int_parts_alt hx one_ne_zero, one_has_trivial_parts.1, one_has_trivial_parts.2, h0]
  simp

theorem eq_one_when_parts_zero {x : Γ} (hx : x ≠ 0) (h0 : log_cubed_bound x = 0) (h1 : valuation_int_part x = 0) : x = 1 := by
  rw [gamma_eq_lex_decomposition_alt x hx, h0, h1, neg_zero]
  rfl

theorem valuation_trivial_on_base_field_valuation_approximation_graph {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  refine eq_one_when_parts_zero ?_ (hu.1 _) (hu.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact hc

theorem valuation_one_near_one_valuation_approximation_graph {F : Type} [Field F] (v : Valuation F Γ) {x : F} (h : v (x - 1) < 1) :
    v x = 1 := by
  have e : x = (x - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right v (by rw [map_one]; exact h), map_one]

theorem valuation_multiset_prod_additive {F : Type} [Field F] (v : Valuation F Γ) (s : Multiset F)
    (hs : ∀ x ∈ s, v x ≠ 0) :
    v s.prod ≠ 0 ∧ log_cubed_bound (v s.prod) = (s.map fun x => log_cubed_bound (v x)).sum ∧
      valuation_int_part (v s.prod) = (s.map fun x => valuation_int_part (v x)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [one_has_trivial_parts]
  | cons a s ih =>
    obtain ⟨h0, h1, h2⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    have ha := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.prod_cons, map_mul, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.sum_cons, (real_int_parts_mul_additive ha h0).1, (real_int_parts_mul_additive ha h0).2, h1, h2]
    exact ⟨mul_ne_zero ha h0, rfl, rfl⟩

theorem aeval_root_factorization {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (z : F)
    (P : Polynomial K) : Polynomial.aeval z P =
      algebraMap K F P.leadingCoeff * (P.roots.map fun α => z - algebraMap K F α).prod := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun α _ => ?_
  simp

theorem multiset_indicator_sum_equals_count {K : Type} [DecidableEq K] (s : Multiset K) (a : K) :
    (s.map fun α => if α = a then (1 : ℤ) else 0).sum = s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : b = a
    · subst h; simp; ring
    · simp [h, Ne.symm h]

theorem derivation_u_linear_factor_valuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : valuation_family_structure D z c) {a : PadicAlgCl p} (ha : stabilized_up_to_n c a) (b : PadicAlgCl p) :
    H.u a (z - algebraMap (PadicAlgCl p) F b) ≠ 0 ∧
      valuation_int_part (H.u a (z - algebraMap (PadicAlgCl p) F b)) = if b = a then 1 else 0 := by
  obtain ⟨intertwining_structured_decomposition_partition_3, h1⟩ := H.place a ha
  have kernel_nonzero_3 : H.u a (z - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
    intro h0
    rw [h0, zero_has_trivial_parts.2] at h1
    exact absurd h1 (by norm_num)
  by_cases hb : b = a
  · subst hb
    simp [kernel_nonzero_3, h1]
  · have hlt : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
      refine lt_of_le_of_ne ((unit_bound_when_real_part_zero kernel_nonzero_3 (intertwining_structured_decomposition_partition_3.1 _)).2 (by rw [h1]; norm_num)) ?_
      intro h
      rw [h, one_has_trivial_parts.2] at h1
      exact absurd h1 (by norm_num)
    have hc : H.u a (algebraMap (PadicAlgCl p) F (a - b)) = 1 :=
      valuation_trivial_on_base_field_valuation_approximation_graph intertwining_structured_decomposition_partition_3 (sub_ne_zero.2 (Ne.symm hb))
    have e : z - algebraMap (PadicAlgCl p) F b =
        (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F (a - b) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact hlt), hc, if_neg hb]
    exact ⟨one_ne_zero, one_has_trivial_parts.2⟩

theorem derivation_u_polynomial_valuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : valuation_family_structure D z c) {a : PadicAlgCl p} (ha : stabilized_up_to_n c a) (P : Polynomial (PadicAlgCl p))
    (hP : P ≠ 0) :
    H.u a (Polynomial.aeval z P) ≠ 0 ∧ valuation_int_part (H.u a (Polynomial.aeval z P)) = P.roots.count a := by
  have intertwining_structured_decomposition_partition_3 := (H.place a ha).1
  have hl : H.u a (algebraMap (PadicAlgCl p) F P.leadingCoeff) = 1 :=
    valuation_trivial_on_base_field_valuation_approximation_graph intertwining_structured_decomposition_partition_3 (Polynomial.leadingCoeff_ne_zero.2 hP)
  obtain ⟨h0, -, h2⟩ := valuation_multiset_prod_additive (H.u a)
    (P.roots.map fun α => z - algebraMap (PadicAlgCl p) F α) (by
      intro x hx
      obtain ⟨α, -, rfl⟩ := Multiset.mem_map.1 hx
      exact (derivation_u_linear_factor_valuation H ha α).1)
  rw [aeval_root_factorization, map_mul, hl, one_mul]
  refine ⟨h0, ?_⟩
  rw [h2, Multiset.map_map, ← multiset_indicator_sum_equals_count]
  congr 1
  exact Multiset.map_congr rfl fun α _ => (derivation_u_linear_factor_valuation H ha α).2

theorem derivation_v_algebraMap_log_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : valuation_family_structure D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : t ≠ 0) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 ∧
      log_cubed_bound (H.v a ρ (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  refine ⟨?_, H.norm a ρ t⟩
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact ht

theorem derivation_v_monotone_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : valuation_family_structure D z c) (a ρ : PadicAlgCl p) {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact lt_of_le_of_ne zero_le' (derivation_v_algebraMap_log_norm H a ρ ht).1.symm
  rw [← not_le]
  intro hle
  rw [gamma_le_iff_real_int_parts_alt (derivation_v_algebraMap_log_norm H a ρ ht).1 (derivation_v_algebraMap_log_norm H a ρ hs).1,
    (derivation_v_algebraMap_log_norm H a ρ ht).2, (derivation_v_algebraMap_log_norm H a ρ hs).2] at hle
  have := Real.log_lt_log (norm_pos_iff.2 hs) h
  rcases hle with hle | ⟨hle, -⟩ <;> linarith

theorem derivation_v_zero_center_eval_at_rho {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : valuation_family_structure D z 0) {ρ : PadicAlgCl p} (hρ : good_sequence_properties 0 0 ρ) :
    H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have h := H.iterated_derivation_evaluation 0 ρ hρ Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_one, map_one, map_zero, sub_zero, map_div₀] at h
  have kernel_nonzero_3 := (derivation_v_algebraMap_log_norm H 0 ρ hρ.2.1).1
  exact (div_eq_one_iff_eq kernel_nonzero_3).1 h

theorem derivation_v_zero_center_shift_cases {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : valuation_family_structure D z 0) {ρ : PadicAlgCl p} (hρ : good_sequence_properties 0 0 ρ) (α : PadicAlgCl p) :
    (‖α‖ < ‖ρ‖ → H.v 0 ρ (z - algebraMap (PadicAlgCl p) F α) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ)) ∧
    (‖ρ‖ < ‖α‖ → H.v 0 ρ (z - algebraMap (PadicAlgCl p) F α) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F α)) := by
  have hz := derivation_v_zero_center_eval_at_rho H hρ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Valuation.map_sub_eq_of_lt_left _ (by rw [hz]; exact derivation_v_monotone_norm H 0 ρ h), hz]
  · rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hz]; exact derivation_v_monotone_norm H 0 ρ h)]

theorem derivation_v_multiset_prod_asymptotic {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : valuation_family_structure D z 0) (s : Multiset (PadicAlgCl p)) :
    ∃ R : ℝ, R < 1 ∧ ∃ A : ℝ, ∀ ρ, good_sequence_properties 0 0 ρ → R < ‖ρ‖ →
      H.v 0 ρ (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod ≠ 0 ∧
      log_cubed_bound (H.v 0 ρ (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod) =
        A + ((s.filter fun α => ‖α‖ < 1).card : ℝ) * Real.log ‖ρ‖ := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨0, by norm_num, 0, fun ρ _ _ => ?_⟩
    simp [one_has_trivial_parts]
  | cons α s ih =>
    obtain ⟨R, hR, A, h⟩ := ih
    by_cases hα : ‖α‖ < 1
    · refine ⟨max R ‖α‖, max_lt hR hα, A, fun ρ hρ hr => ?_⟩
      obtain ⟨h0, h1⟩ := h ρ hρ (lt_of_le_of_lt (le_max_left _ _) hr)
      have hf := (derivation_v_zero_center_shift_cases H hρ α).1 (lt_of_le_of_lt (le_max_right _ _) hr)
      have hc := derivation_v_algebraMap_log_norm H 0 ρ hρ.2.1
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, hf,
        Multiset.filter_cons_of_pos (p := fun α : PadicAlgCl p => ‖α‖ < 1) s hα,
        Multiset.card_cons, (real_int_parts_mul_additive hc.1 h0).1, hc.2, h1]
      refine ⟨mul_ne_zero hc.1 h0, ?_⟩
      push_cast
      ring
    · refine ⟨R, hR, A + Real.log ‖α‖, fun ρ hρ hr => ?_⟩
      obtain ⟨h0, h1⟩ := h ρ hρ hr
      have hlt : ‖ρ‖ < ‖α‖ := lt_of_lt_of_le hρ.2.2.1 (not_lt.1 hα)
      have hα0 : α ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hlt; exact absurd hlt (not_lt.2 (norm_nonneg ρ))
      have hf := (derivation_v_zero_center_shift_cases H hρ α).2 hlt
      have hc := derivation_v_algebraMap_log_norm H 0 ρ hα0
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, hf,
        Multiset.filter_cons_of_neg (p := fun α : PadicAlgCl p => ‖α‖ < 1) s hα,
        (real_int_parts_mul_additive hc.1 h0).1, hc.2, h1]
      refine ⟨mul_ne_zero hc.1 h0, ?_⟩
      ring

theorem derivation_v_polynomial_aeval_asymptotic {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : valuation_family_structure D z 0) (P : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) :
    ∃ R : ℝ, R < 1 ∧ ∃ A : ℝ, ∀ ρ, good_sequence_properties 0 0 ρ → R < ‖ρ‖ →
      H.v 0 ρ (Polynomial.aeval z P) ≠ 0 ∧
      log_cubed_bound (H.v 0 ρ (Polynomial.aeval z P)) =
        A + ((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) * Real.log ‖ρ‖ := by
  obtain ⟨R, hR, A, h⟩ := derivation_v_multiset_prod_asymptotic H P.roots
  refine ⟨R, hR, Real.log ‖P.leadingCoeff‖ + A, fun ρ hρ hr => ?_⟩
  obtain ⟨h0, h1⟩ := h ρ hρ hr
  have hc := derivation_v_algebraMap_log_norm H 0 ρ (Polynomial.leadingCoeff_ne_zero.2 hP)
  rw [aeval_root_factorization, map_mul, (real_int_parts_mul_additive hc.1 h0).1, hc.2, h1]
  exact ⟨mul_ne_zero hc.1 h0, by ring⟩

theorem padic_algcl_dense_below_one (p : ℕ) [Fact p.Prime] (R : ℝ) (hR : R < 1) :
    ∃ ρ σ : PadicAlgCl p, R < ‖ρ‖ ∧ ‖ρ‖ < ‖σ‖ ∧ ‖σ‖ < 1 ∧ ρ ≠ 0 := by
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have hM : max R 0 < 1 := max_lt hR one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 hM
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.succ_pos n)
  have h_neg_mem : ‖ρ‖ ^ (n + 1) = ‖x‖ := by rw [← norm_pow, hρ]
  have h_delta_bound_4 : ρ ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow (Nat.succ_ne_zero n)] at h_neg_mem; linarith
  have rho_pos : 0 < ‖ρ‖ := norm_pos_iff.2 h_delta_bound_4
  have rho_cont_diff : ‖ρ‖ < 1 := by
    by_contra h
    have : 1 ≤ ‖ρ‖ ^ (n + 1) := one_le_pow₀ (not_lt.1 h)
    linarith
  have h_rho_bound_3 : max R 0 < ‖ρ‖ := by
    by_contra h
    have h1 : ‖ρ‖ ^ (n + 1) ≤ (max R 0) ^ (n + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 h) _
    have h2 : (max R 0) ^ (n + 1) ≤ (max R 0) ^ n :=
      pow_le_pow_of_le_one (le_max_right _ _) hM.le (Nat.le_succ n)
    linarith
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ρ (n := 2) (by norm_num)
  have pow_two_bound : ‖σ‖ * ‖σ‖ = ‖ρ‖ := by rw [← norm_mul, ← pow_two, hσ]
  have pos_diff_sum : 0 < ‖σ‖ := by
    rcases (norm_nonneg σ).lt_or_eq with h | h
    · exact h
    · rw [← h] at pow_two_bound; linarith
  have hσ1 : ‖σ‖ < 1 := by nlinarith
  refine ⟨ρ, σ, lt_of_le_of_lt (le_max_left _ _) h_rho_bound_3, ?_, hσ1, h_delta_bound_4⟩
  nlinarith

theorem germ_valuation_nonneg {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : extended_valuation_family l D z c)
    (hc : c = 0) (w : Valuation F Γ) (hw : H.Germ true w) (g : F)
    (hg : ∀ a, stabilized_up_to_n c a → H.u a g ≤ 1) : 0 ≤ valuation_int_part (w g) := by
  subst hc
  by_cases permuted_u_nonzero : g = 0
  · rw [permuted_u_nonzero, map_zero, zero_has_trivial_parts.2]
  obtain ⟨P, Q, h1, h2⟩ := H.split g permuted_u_nonzero
  obtain ⟨r, hr1, hr⟩ := hw.2 g permuted_u_nonzero
  have hadm : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → good_sequence_properties 0 0 ρ := fun ρ h0 h1 =>
    ⟨Or.inr rfl, h0, h1, by rw [norm_zero, max_eq_right (norm_nonneg ρ)]; exact norm_pos_iff.2 h0⟩
  have boolean_component_weight : ∀ ρ, good_sequence_properties 0 0 ρ → Polynomial.aeval z P ≠ 0 ∧ Polynomial.aeval z Q ≠ 0 ∧
      H.v 0 ρ g * H.v 0 ρ (Polynomial.aeval z Q) = H.v 0 ρ (Polynomial.aeval z P) := by
    intro ρ hρ
    have e1 := valuation_one_near_one_valuation_approximation_graph _ (h1 0 ρ hρ)
    have hP0 : Polynomial.aeval z P ≠ 0 := by
      intro h0; rw [h0, div_zero, map_zero] at e1; exact zero_ne_one e1
    have h_log_height_nonneg_2 : Polynomial.aeval z Q ≠ 0 := by
      intro h0; rw [h0, mul_zero, zero_div, map_zero] at e1; exact zero_ne_one e1
    rw [map_div₀, map_mul, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hP0)] at e1
    exact ⟨hP0, h_log_height_nonneg_2, e1⟩
  obtain ⟨product_triple_homomorphism, h_prime_order, -, h_padic_dense, padic_dense_result, h_product_ne_zero⟩ := padic_algcl_dense_below_one p 0 one_pos
  obtain ⟨hPz, hQz, -⟩ := boolean_component_weight product_triple_homomorphism (hadm product_triple_homomorphism h_product_ne_zero (h_padic_dense.trans padic_dense_result))
  have hP : P ≠ 0 := by rintro rfl; exact hPz (map_zero _)
  have hQ : Q ≠ 0 := by rintro rfl; exact hQz (map_zero _)
  have hu : ∀ a, stabilized_up_to_n 0 a →
      valuation_int_part (H.u a (Polynomial.aeval z Q)) ≤ valuation_int_part (H.u a (Polynomial.aeval z P)) := by
    intro a ha
    obtain ⟨t, ht, ht'⟩ := h2 a ha
    have intertwining_structured_decomposition_partition_3 := (H.place a ha).1
    have h1t : (1 + t : PadicAlgCl p) ≠ 0 := by
      intro h0
      have : t = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one] at ht
      exact lt_irrefl _ ht
    have hc1 := valuation_trivial_on_base_field_valuation_approximation_graph intertwining_structured_decomposition_partition_3 h1t
    have e : g * Polynomial.aeval z Q / Polynomial.aeval z P =
        (g * Polynomial.aeval z Q / Polynomial.aeval z P - 1 - algebraMap (PadicAlgCl p) F t) +
          algebraMap (PadicAlgCl p) F (1 + t) := by
      rw [map_add, map_one]; ring
    have e1 : H.u a (g * Polynomial.aeval z Q / Polynomial.aeval z P) = 1 := by
      rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc1]; exact ht'), hc1]
    rw [map_div₀, map_mul, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hPz)] at e1
    have hg0 : H.u a g ≠ 0 := (Valuation.ne_zero_iff _).2 permuted_u_nonzero
    have h_log_height_nonneg_2 := (derivation_u_polynomial_valuation H.tovaluation_family_structure ha Q hQ).1
    have hs := (real_int_parts_mul_additive hg0 h_log_height_nonneg_2).2
    rw [e1] at hs
    have h_gen_bound := (unit_bound_when_real_part_zero hg0 (intertwining_structured_decomposition_partition_3.1 g)).1 (hg a ha)
    linarith
  have hle : (Q.roots.filter fun α => ‖α‖ < 1) ≤ (P.roots.filter fun α => ‖α‖ < 1) := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with ha
    · have ha' : stabilized_up_to_n 0 a := ⟨ha, Or.inl rfl⟩
      have := hu a ha'
      rw [(derivation_u_polynomial_valuation H.tovaluation_family_structure ha' Q hQ).2, (derivation_u_polynomial_valuation H.tovaluation_family_structure ha' P hP).2] at this
      exact_mod_cast this
    · exact le_rfl
  have hcard := Multiset.card_le_card hle
  obtain ⟨abelian_range_decomposition, algebra_map_injective, AP, hP'⟩ := derivation_v_polynomial_aeval_asymptotic H.tovaluation_family_structure P hP
  obtain ⟨rational_submodule_extension_property, rational_submodule_ext, integral_closure_with_rationals, hQ'⟩ := derivation_v_polynomial_aeval_asymptotic H.tovaluation_family_structure Q hQ
  have key : ∀ t : PadicAlgCl p, max r (max abelian_range_decomposition rational_submodule_extension_property) < ‖t‖ → ‖t‖ < 1 →
      t ≠ 0 → log_cubed_bound (w g) + valuation_int_part (w g) * Real.log ‖t‖ = AP - integral_closure_with_rationals +
        (((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) -
          ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ)) * Real.log ‖t‖ := by
    intro t ht height_eq_one_when_in_ring t0
    have hr' : r < ‖t‖ := lt_of_le_of_lt (le_max_left _ _) ht
    have h_decomp_lt : abelian_range_decomposition < ‖t‖ :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) ht
    have h_submodule_extension : rational_submodule_extension_property < ‖t‖ :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) ht
    have hypotheses_imply_all_satisfying := hadm t t0 height_eq_one_when_in_ring
    obtain ⟨-, -, e⟩ := boolean_component_weight t hypotheses_imply_all_satisfying
    obtain ⟨hp0, hp1⟩ := hP' t hypotheses_imply_all_satisfying h_decomp_lt
    obtain ⟨zero_character_bounded_denominator, integral_valued_implies_bounded_denominator⟩ := hQ' t hypotheses_imply_all_satisfying h_submodule_extension
    have hg0 : H.v 0 t g ≠ 0 := fun h0 => hp0 (by rw [← e, h0, zero_mul])
    have hm := (real_int_parts_mul_additive hg0 zero_character_bounded_denominator).1
    rw [e, hp1, integral_valued_implies_bounded_denominator] at hm
    have germ_eq_f := hr t hypotheses_imply_all_satisfying (by rw [if_pos rfl]; exact hr')
    rw [if_pos rfl] at germ_eq_f
    linarith
  obtain ⟨ρ, σ, hR, sigma_left_inverse, hσ1, h_delta_bound_4⟩ :=
    padic_algcl_dense_below_one p (max r (max abelian_range_decomposition rational_submodule_extension_property)) (max_lt hr1 (max_lt algebra_map_injective rational_submodule_ext))
  have h_sigma_exists : σ ≠ 0 := norm_pos_iff.1 ((norm_nonneg ρ).trans_lt sigma_left_inverse)
  have h_result_10 := key ρ hR (sigma_left_inverse.trans hσ1) h_delta_bound_4
  have h_main_hypothesis_4 := key σ (hR.trans sigma_left_inverse) hσ1 h_sigma_exists
  have nonvanishing_log_representation : Real.log ‖ρ‖ < Real.log ‖σ‖ := Real.log_lt_log (norm_pos_iff.2 h_delta_bound_4) sigma_left_inverse
  have H_product_rule : ((valuation_int_part (w g) : ℝ) - (((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) -
      ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ))) * (Real.log ‖σ‖ - Real.log ‖ρ‖) = 0 := by
    linear_combination h_main_hypothesis_4 - h_result_10
  rcases mul_eq_zero.1 H_product_rule with h | h
  · have hc' : ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ) ≤
        ((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) := by exact_mod_cast hcard
    have : (0 : ℝ) ≤ (valuation_int_part (w g) : ℝ) := by linarith
    exact_mod_cast this
  · linarith

theorem approximation_base_case_valuation_approximation_graph {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : full_covering_structure l D)
    (base : Set F) (i : A.I) (hc : A.c i = 0)
    (hz : ∀ a, stabilized_up_to_n (A.c i) a → ∀ g ∈ base, valuation_int_part ((A.H i).u a g) = 0) (w : Valuation F Γ)
    (hw : (A.H i).Germ true w) : A.is_valuation_derivation_framework_2 base (i, 0) w :=
  ⟨{a | stabilized_up_to_n (A.c i) a}, fun b hb => ⟨hb, fun g hg => hz b hb g hg⟩,
    fun g hg => germ_valuation_nonneg (A.H i) hc w hw g hg⟩

namespace derivation_structure_something

open Polynomial

def strict_dominant_coeff_at_k {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (k : ℕ) : Prop :=
  ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n < ‖P.coeff k‖ * r ^ k

def dominant_coeff_at_k {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (k : ℕ) : Prop :=
  P.coeff k ≠ 0 ∧ (∀ n, ‖P.coeff n‖ * r ^ n ≤ ‖P.coeff k‖ * r ^ k) ∧
    ∀ n, n < k → ‖P.coeff n‖ * r ^ n < ‖P.coeff k‖ * r ^ k

theorem val_zero_decomposition {γ : Γ} (h : γ ≠ 0) (ho : valuation_int_part γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex (log_cubed_bound γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by
    simp only [valuation_int_part, dif_neg h, WithZero.unzero_coe] at ho
    omega
  simp only [log_cubed_bound, dif_neg h, WithZero.unzero_coe]
  congr 1
  rw [← h2]
  rfl

theorem le_iff_unit_le_for_val_zero {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : valuation_int_part γ = 0) (h2 : valuation_int_part δ = 0) :
    γ ≤ δ ↔ log_cubed_bound γ ≤ log_cubed_bound δ := by
  have e1 := val_zero_decomposition hγ h1
  have e2 := val_zero_decomposition hδ h2
  constructor
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff] at h
    simp only [ofLex_toLex] at h
    rcases h with h | h
    · exact h.le
    · exact h.1.le
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff]
    simp only [ofLex_toLex, le_refl, and_true]
    exact lt_or_eq_of_le h

theorem derivation_val_le_iff_unit_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} (S : complex_structure_derivation_valuation_complex p (PadicAlgCl p) F D) (d : S.Dir) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) : S.base_valuation x ≤ S.base_valuation y ↔ log_cubed_bound (S.w d x) ≤ log_cubed_bound (S.w d y) := by
  rw [le_iff_unit_le_for_val_zero ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)
    (S.valuation_int_zero x) (S.valuation_int_zero y), ← S.size d x, ← S.size d y]

theorem coeff_x_deriv_minus_c_mul {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (m : ℕ) :
    (X * derivative F - C e * F).coeff m = ((m : PadicAlgCl p) - e) * F.coeff m := by
  rcases m with _ | m
  · simp
  · rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
    push_cast
    ring

theorem x_deriv_minus_c_mul_product_rule {p : ℕ} [Fact p.Prime] (F G : (PadicAlgCl p)[X])
    (e f : PadicAlgCl p) :
    X * derivative (F * G) - C (e + f) * (F * G) =
      (X * derivative F - C e * F) * G + F * (X * derivative G - C f * G) := by
  rw [derivative_mul, C_add]
  ring

theorem x_deriv_minus_c_mul_power {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (n : ℕ) :
    X * derivative (F ^ (n + 1)) - C (((n : PadicAlgCl p) + 1) * e) * F ^ (n + 1) =
      C ((n : PadicAlgCl p) + 1) * F ^ n * (X * derivative F - C e * F) := by
  rw [derivative_pow_succ, C_mul]
  ring

theorem x_deriv_minus_c_mul_monomial_power_zero {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k j : ℕ) :
    X * derivative ((C c * X ^ k) ^ j) -
      C ((j : PadicAlgCl p) * k) * (C c * X ^ k) ^ j = 0 := by
  ext m
  rw [coeff_x_deriv_minus_c_mul, mul_pow, ← C_pow, ← pow_mul, coeff_C_mul_X_pow, coeff_zero]
  split_ifs with h
  · subst h
    push_cast
    ring
  · ring

theorem monomial_power_expand {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k M : ℕ) :
    (C c * X ^ k) ^ M = C (c ^ M) * X ^ (k * M) := by
  rw [mul_pow, ← C_pow, ← pow_mul]

theorem coeff_mul_monomial_shift {p : ℕ} [Fact p.Prime] (T : (PadicAlgCl p)[X]) (a : PadicAlgCl p)
    (e m : ℕ) : (T * (C a * X ^ e)).coeff (m + e) = T.coeff m * a := by
  rw [← mul_assoc, coeff_mul_X_pow, coeff_mul_C]

theorem coeff_of_sum_term_vanishes {p : ℕ} [Fact p.Prime] (B : (PadicAlgCl p)[X]) (c : PadicAlgCl p)
    (k M j : ℕ) (hj : j < M) :
    (B ^ j * (X * derivative B - C (k : PadicAlgCl p) * B) *
      (C c * X ^ k) ^ (M - 1 - j)).coeff (k * M) = 0 := by
  have key := x_deriv_minus_c_mul_product_rule (B ^ (j + 1)) ((C c * X ^ k) ^ (M - 1 - j))
    (((j : PadicAlgCl p) + 1) * k) (((M - 1 - j : ℕ) : PadicAlgCl p) * k)
  rw [x_deriv_minus_c_mul_power, x_deriv_minus_c_mul_monomial_power_zero, mul_zero, add_zero] at key
  have hsum : ((j : PadicAlgCl p) + 1) * k + ((M - 1 - j : ℕ) : PadicAlgCl p) * k =
      ((k * M : ℕ) : PadicAlgCl p) := by
    have h1 : (M - 1 - j : ℕ) + (j + 1) = M := by omega
    have h2 : ((M - 1 - j : ℕ) : PadicAlgCl p) + ((j : PadicAlgCl p) + 1) = (M : PadicAlgCl p) := by
      exact_mod_cast h1
    push_cast
    linear_combination (k : PadicAlgCl p) * h2
  rw [hsum] at key
  have h0 := congrArg (fun F => F.coeff (k * M)) key
  rw [coeff_x_deriv_minus_c_mul, sub_self, zero_mul] at h0
  have e2 : C ((j : PadicAlgCl p) + 1) * B ^ j * (X * derivative B - C (k : PadicAlgCl p) * B) *
      (C c * X ^ k) ^ (M - 1 - j) = C ((j : PadicAlgCl p) + 1) * (B ^ j *
        (X * derivative B - C (k : PadicAlgCl p) * B) * (C c * X ^ k) ^ (M - 1 - j)) := by ring
  rw [e2, coeff_C_mul] at h0
  have kernel_nonzero_3 : ((j : PadicAlgCl p) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  exact (mul_eq_zero.1 h0.symm).resolve_left kernel_nonzero_3

theorem neg_t_times_G_coeff_zero {p : ℕ} [Fact p.Prime] (B t G : (PadicAlgCl p)[X]) (c : PadicAlgCl p)
    (k M : ℕ) (ht : t = X * derivative B - C (k : PadicAlgCl p) * B)
    (hG : G = ∑ i ∈ Finset.range M, B ^ i * (C c * X ^ k) ^ (M - 1 - i)) :
    (-t * G).coeff (k * M) = 0 := by
  rw [hG, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h := coeff_of_sum_term_vanishes B c k M i (Finset.mem_range.1 hi)
  have e : -t * (B ^ i * (C c * X ^ k) ^ (M - 1 - i)) =
      -(B ^ i * (X * derivative B - C (k : PadicAlgCl p) * B) * (C c * X ^ k) ^ (M - 1 - i)) := by
    rw [ht]
    ring
  rw [e, coeff_neg, h, neg_zero]

theorem x_deriv_P_identity {p : ℕ} [Fact p.Prime] (P D B t G : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (M : ℕ) (hD : X * derivative D - C e * D = 0) (hB : B = D - P)
    (ht : t = X * derivative B - C e * B)
    (hG : G = ∑ i ∈ Finset.range M, B ^ i * D ^ (M - 1 - i)) :
    (X * derivative P - C e * P) * D ^ M = P * (-t * G) - t * B ^ M := by
  have hg := geom_sum₂_mul B D M
  rw [← hG] at hg
  have h_log_height_bound_2 : t = -(X * derivative P - C e * P) := by
    rw [ht, hB, derivative_sub]
    linear_combination hD
  rw [h_log_height_bound_2]
  linear_combination (X * derivative P - C e * P) * hg - ((X * derivative P - C e * P) * G) * hB

theorem norm_sum_le_of_le_polynomial_coefficient_dominance {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (m : ℝ) (hm : 0 ≤ m) (h : ∀ i ∈ s, ‖f i‖ ≤ m) :
    ‖∑ i ∈ s, f i‖ ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_sum_lt_of_lt {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (m : ℝ) (hm : 0 < m) (h : ∀ i ∈ s, ‖f i‖ < m) :
    ‖∑ i ∈ s, f i‖ < m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem coeff_norm_mul_bound_product {p : ℕ} [Fact p.Prime] (F G : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ a)
    (hG : ∀ n, ‖G.coeff n‖ * r ^ n ≤ b) : ∀ n, ‖(F * G).coeff n‖ * r ^ n ≤ a * b := by
  intro n
  rw [coeff_mul, ← le_div_iff₀ (pow_pos hr n)]
  refine norm_sum_le_of_le_polynomial_coefficient_dominance _ _ _ (div_nonneg (mul_nonneg ha hb) (pow_pos hr n).le) ?_
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [le_div_iff₀ (pow_pos hr n), norm_mul, ← hx, pow_add]
  calc ‖F.coeff x.1‖ * ‖G.coeff x.2‖ * (r ^ x.1 * r ^ x.2)
      = (‖F.coeff x.1‖ * r ^ x.1) * (‖G.coeff x.2‖ * r ^ x.2) := by ring
    _ ≤ a * b := mul_le_mul (hF _) (hG _) (by positivity) ha

theorem coeff_norm_mul_bound_pow {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (a : ℝ) (ha : 0 ≤ a) (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ a) (m : ℕ) :
    ∀ n, ‖(F ^ m).coeff n‖ * r ^ n ≤ a ^ m := by
  induction m with
  | zero =>
    intro n
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs with h
    · subst h
      simp
    · simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact coeff_norm_mul_bound_product _ _ r hr _ _ (pow_nonneg ha m) ha ih hF

theorem coeff_norm_mul_bound_monomial {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k : ℕ) (r : ℝ)
    (hr : 0 < r) : ∀ n, ‖(C c * X ^ k).coeff n‖ * r ^ n ≤ ‖c‖ * r ^ k := by
  intro n
  rw [coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    exact le_rfl
  · rw [norm_zero, zero_mul]
    positivity

theorem coeff_norm_mul_attains_max {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r) :
    ∃ j, ∀ n, ‖F.coeff n‖ * r ^ n ≤ ‖F.coeff j‖ * r ^ j := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.range (F.natDegree + 1))
    (fun n => ‖F.coeff n‖ * r ^ n) ⟨0, by simp⟩
  refine ⟨j, fun n => ?_⟩
  by_cases hn : n < F.natDegree + 1
  · exact hj n (Finset.mem_range.2 hn)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
    positivity

theorem dominant_coeff_positive_and_maximal {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : strict_dominant_coeff_at_k P r k) :
    0 < ‖P.coeff k‖ * r ^ k ∧ ∀ n, ‖P.coeff n‖ * r ^ n ≤ ‖P.coeff k‖ * r ^ k := by
  refine ⟨lt_of_le_of_lt (by positivity) (hP (k + 1) (by omega)), fun n => ?_⟩
  rcases eq_or_ne n k with rfl | h
  · exact le_rfl
  · exact (hP n h).le

theorem dominant_coeff_product_factorization {p : ℕ} [Fact p.Prime] (P F : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (k j : ℕ) (hP : strict_dominant_coeff_at_k P r k)
    (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ ‖F.coeff j‖ * r ^ j) :
    (∀ n, ‖(P * F).coeff n‖ * r ^ n ≤ ‖(P * F).coeff (k + j)‖ * r ^ (k + j)) ∧
      ‖(P * F).coeff (k + j)‖ * r ^ (k + j) = (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
  obtain ⟨hπ, hle⟩ := dominant_coeff_positive_and_maximal P r hr k hP
  have select_local_pick_structure := coeff_norm_mul_bound_product P F r hr _ _ hπ.le (by positivity) hle hF
  have heq : ‖(P * F).coeff (k + j)‖ * r ^ (k + j) =
      (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
    rcases (show (0 : ℝ) ≤ ‖F.coeff j‖ * r ^ j by positivity).eq_or_lt with h0 | hμ
    · rw [← h0, mul_zero]
      exact le_antisymm (by simpa [← h0] using select_local_pick_structure (k + j)) (by positivity)
    have hrk : 0 < r ^ (k + j) := pow_pos hr _
    have hmem : (k, j) ∈ Finset.HasAntidiagonal.antidiagonal (k + j) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have log_bound : ‖P.coeff k * F.coeff j‖ * r ^ (k + j) =
        (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
      rw [norm_mul, pow_add]
      ring
    have h_prod_bound : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (k + j)).erase (k, j),
        P.coeff x.1 * F.coeff x.2‖ < ‖P.coeff k * F.coeff j‖ := by
      have hpos : 0 < ‖P.coeff k * F.coeff j‖ := by
        rw [← mul_lt_mul_iff_of_pos_right hrk, zero_mul, log_bound]
        positivity
      refine norm_sum_lt_of_lt _ _ _ hpos fun x hx => ?_
      obtain ⟨coord_ne_zero, hx⟩ := Finset.mem_erase.1 hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h1 : x.1 ≠ k := by
        intro h
        apply coord_ne_zero
        ext
        · exact h
        · simp only
          omega
      rw [← mul_lt_mul_iff_of_pos_right hrk, log_bound, norm_mul, ← hx, pow_add]
      calc ‖P.coeff x.1‖ * ‖F.coeff x.2‖ * (r ^ x.1 * r ^ x.2)
          = (‖P.coeff x.1‖ * r ^ x.1) * (‖F.coeff x.2‖ * r ^ x.2) := by ring
        _ ≤ (‖P.coeff x.1‖ * r ^ x.1) * (‖F.coeff j‖ * r ^ j) :=
          mul_le_mul_of_nonneg_left (hF _) (by positivity)
        _ < (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) :=
          mul_lt_mul_of_pos_right (hP _ h1) hμ
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h_prod_bound.ne', max_eq_left h_prod_bound.le, log_bound]
  exact ⟨fun n => heq ▸ select_local_pick_structure n, heq⟩

theorem non_dominant_coeff_strictly_smaller {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : strict_dominant_coeff_at_k P r k) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧
      ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k) := by
  have hπ := (dominant_coeff_positive_and_maximal P r hr k hP).1
  by_cases hs : ((Finset.range (P.natDegree + 1)).erase k).Nonempty
  · obtain ⟨n0, quadratic_form_real_part_nonnegativity, hmax⟩ := Finset.exists_max_image _ (fun n => ‖P.coeff n‖ * r ^ n) hs
    have h_n0_ne_k : n0 ≠ k := Finset.ne_of_mem_erase quadratic_form_real_part_nonnegativity
    refine ⟨(‖P.coeff n0‖ * r ^ n0) / (‖P.coeff k‖ * r ^ k), by positivity,
      (div_lt_one hπ).2 (hP n0 h_n0_ne_k), fun n hn => ?_⟩
    rw [div_mul_cancel₀ _ hπ.ne']
    by_cases hn' : n < P.natDegree + 1
    · exact hmax n (Finset.mem_erase.2 ⟨hn, Finset.mem_range.2 hn'⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
      positivity
  · refine ⟨0, le_refl _, one_pos, fun n hn => ?_⟩
    rw [zero_mul]
    by_cases hn' : n < P.natDegree + 1
    · exact absurd ⟨n, Finset.mem_erase.2 ⟨hn, Finset.mem_range.2 hn'⟩⟩ hs
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]

theorem truncated_poly_and_derivative_bound {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k)) :
    (∀ n, ‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k)) ∧
      ∀ n, ‖(X * derivative (C (P.coeff k) * X ^ k - P) -
        C (k : PadicAlgCl p) * (C (P.coeff k) * X ^ k - P)).coeff n‖ * r ^ n ≤
          δ * (‖P.coeff k‖ * r ^ k) := by
  have h1 : ∀ n, ‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n ≤
      δ * (‖P.coeff k‖ * r ^ k) := by
    intro n
    rw [coeff_sub, coeff_C_mul_X_pow]
    split_ifs with hn
    · subst hn
      rw [sub_self, norm_zero, zero_mul]
      positivity
    · rw [zero_sub, norm_neg]
      exact h n hn
  refine ⟨h1, fun n => ?_⟩
  rw [coeff_x_deriv_minus_c_mul, norm_mul]
  have hn1 : ‖(n : PadicAlgCl p) - (k : PadicAlgCl p)‖ ≤ 1 := by
    have e : (n : PadicAlgCl p) - (k : PadicAlgCl p) = (((n : ℤ) - k : ℤ) : PadicAlgCl p) := by
      push_cast
      ring
    rw [e]
    exact IsUltrametricDist.norm_intCast_le_one _ _
  calc _ = ‖(n : PadicAlgCl p) - (k : PadicAlgCl p)‖ *
        (‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n) := by ring
    _ ≤ 1 * (‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n) := by gcongr
    _ ≤ _ := by
      rw [one_mul]
      exact h1 n

theorem wronskian_coefficient_lower_bound {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k k' : ℕ) (hP : strict_dominant_coeff_at_k P r k) (hQ : strict_dominant_coeff_at_k Q r k') (τ : PadicAlgCl p) :
    ∃ n, ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ * (‖P.coeff k‖ * r ^ k) *
        (‖Q.coeff k'‖ * r ^ k') ≤
      ‖(X * derivative P * Q - X * derivative Q * P - C τ * P * Q).coeff n‖ * r ^ n := by
  obtain ⟨σ, hσ⟩ : ∃ σ : PadicAlgCl p, σ = (k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ :=
    ⟨_, rfl⟩
  rw [← hσ]
  rcases eq_or_ne σ 0 with h_sigma_exists | h_sigma_exists
  · refine ⟨0, ?_⟩
    rw [h_sigma_exists, norm_zero, zero_mul, zero_mul]
    positivity
  have pos_diff_sum : 0 < ‖σ‖ := norm_pos_iff.2 h_sigma_exists
  obtain ⟨h_log_norm_eq, h_mem_colon_submodule⟩ := dominant_coeff_positive_and_maximal P r hr k hP
  obtain ⟨h_pi_2, h_comap_le_q⟩ := dominant_coeff_positive_and_maximal Q r hr k' hQ
  obtain ⟨intermediate_field_witness, hδ1, delta_le_one_2, hdP⟩ := non_dominant_coeff_strictly_smaller P r hr k hP
  obtain ⟨extended_derivation_on, hδ2, coeff_strictly_smaller, const_in_ideal⟩ := non_dominant_coeff_strictly_smaller Q r hr k' hQ
  have max_lt_bound : max intermediate_field_witness extended_derivation_on < 1 := max_lt delta_le_one_2 coeff_strictly_smaller
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one pos_diff_sum max_lt_bound
  have h_delta_nonneg : 0 ≤ max intermediate_field_witness extended_derivation_on := le_max_of_le_left hδ1
  obtain ⟨h_poly_eval, htP⟩ := truncated_poly_and_derivative_bound P r hr k _ h_delta_nonneg fun n hn =>
    (hdP n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_log_norm_eq.le)
  obtain ⟨h_b_ne_zero, h_subalgebra_incl⟩ := truncated_poly_and_derivative_bound Q r hr k' _ h_delta_nonneg fun n hn =>
    (const_in_ideal n hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h_pi_2.le)
  obtain ⟨δ, h_delta_pow_le_bound⟩ : ∃ x : ℝ, x = max intermediate_field_witness extended_derivation_on := ⟨_, rfl⟩
  rw [← h_delta_pow_le_bound] at hM h_delta_nonneg max_lt_bound h_poly_eval htP h_b_ne_zero h_subalgebra_incl
  obtain ⟨h_pi_in_p, h_coeff_norm⟩ : ∃ x : ℝ, x = ‖P.coeff k‖ * r ^ k := ⟨_, rfl⟩
  rw [← h_coeff_norm] at h_log_norm_eq h_mem_colon_submodule h_poly_eval htP ⊢
  obtain ⟨πQ, h_pi_q_def⟩ : ∃ x : ℝ, x = ‖Q.coeff k'‖ * r ^ k' := ⟨_, rfl⟩
  rw [← h_pi_q_def] at h_pi_2 h_comap_le_q h_b_ne_zero h_subalgebra_incl ⊢
  obtain ⟨mv_poly_with_list_vars_type, h_divisor⟩ : ∃ D, D = C (P.coeff k) * X ^ k := ⟨_, rfl⟩
  obtain ⟨galois_descent_criterion_number_theoretic_transfer, h_diff_on_aeval⟩ : ∃ D, D = C (Q.coeff k') * X ^ k' := ⟨_, rfl⟩
  rw [← h_divisor] at h_poly_eval htP
  rw [← h_diff_on_aeval] at h_b_ne_zero h_subalgebra_incl
  obtain ⟨rational_lattice_existence_and_zero_locus, h_matrix_action⟩ : ∃ B, B = mv_poly_with_list_vars_type - P := ⟨_, rfl⟩
  obtain ⟨local_basis, h_common_denom_2⟩ : ∃ B, B = galois_descent_criterion_number_theoretic_transfer - Q := ⟨_, rfl⟩
  rw [← h_matrix_action] at h_poly_eval htP
  rw [← h_common_denom_2] at h_b_ne_zero h_subalgebra_incl
  obtain ⟨eval_zero_iff, eval_zero_witness⟩ : ∃ t, t = X * derivative rational_lattice_existence_and_zero_locus - C (k : PadicAlgCl p) * rational_lattice_existence_and_zero_locus := ⟨_, rfl⟩
  obtain ⟨scaled_x_squared, h_scaled_x_sq⟩ : ∃ t, t = X * derivative local_basis - C (k' : PadicAlgCl p) * local_basis := ⟨_, rfl⟩
  rw [← eval_zero_witness] at htP
  rw [← h_scaled_x_sq] at h_subalgebra_incl
  obtain ⟨GP, all_evals_vanish⟩ : ∃ G, G = ∑ i ∈ Finset.range M, rational_lattice_existence_and_zero_locus ^ i * mv_poly_with_list_vars_type ^ (M - 1 - i) := ⟨_, rfl⟩
  obtain ⟨degree_bound_transfer, canonical_in_open⟩ : ∃ G, G = ∑ i ∈ Finset.range M, local_basis ^ i * galois_descent_criterion_number_theoretic_transfer ^ (M - 1 - i) := ⟨_, rfl⟩
  have build_W_prime_M_F_from_E : X * derivative mv_poly_with_list_vars_type - C (k : PadicAlgCl p) * mv_poly_with_list_vars_type = 0 := by
    have h := x_deriv_minus_c_mul_monomial_power_zero (P.coeff k) k 1
    simp only [pow_one, Nat.cast_one, one_mul] at h
    rw [h_divisor]
    exact h
  have h_int_approx_bound : X * derivative galois_descent_criterion_number_theoretic_transfer - C (k' : PadicAlgCl p) * galois_descent_criterion_number_theoretic_transfer = 0 := by
    have h := x_deriv_minus_c_mul_monomial_power_zero (Q.coeff k') k' 1
    simp only [pow_one, Nat.cast_one, one_mul] at h
    rw [h_diff_on_aeval]
    exact h
  have deriv_p_identity := x_deriv_P_identity P mv_poly_with_list_vars_type rational_lattice_existence_and_zero_locus eval_zero_iff GP (k : PadicAlgCl p) M build_W_prime_M_F_from_E h_matrix_action eval_zero_witness all_evals_vanish
  have deriv_identity := x_deriv_P_identity Q galois_descent_criterion_number_theoretic_transfer local_basis scaled_x_squared degree_bound_transfer (k' : PadicAlgCl p) M h_int_approx_bound h_common_denom_2 h_scaled_x_sq canonical_in_open
  have h_coeff_zero_4 : (-eval_zero_iff * GP).coeff (k * M) = 0 :=
    neg_t_times_G_coeff_zero rational_lattice_existence_and_zero_locus eval_zero_iff GP (P.coeff k) k M eval_zero_witness (by rw [all_evals_vanish, h_divisor])
  have h_coeff_vanishes : (-scaled_x_squared * degree_bound_transfer).coeff (k' * M) = 0 :=
    neg_t_times_G_coeff_zero local_basis scaled_x_squared degree_bound_transfer (Q.coeff k') k' M h_scaled_x_sq (by rw [canonical_in_open, h_diff_on_aeval])
  obtain ⟨Z, morphism_evaluation_at_points⟩ : ∃ Z, Z = (-eval_zero_iff * GP) * galois_descent_criterion_number_theoretic_transfer ^ M - (-scaled_x_squared * degree_bound_transfer) * mv_poly_with_list_vars_type ^ M +
      C σ * (mv_poly_with_list_vars_type ^ M * galois_descent_criterion_number_theoretic_transfer ^ M) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = -(Q * galois_descent_criterion_number_theoretic_transfer ^ M * (eval_zero_iff * rational_lattice_existence_and_zero_locus ^ M)) + P * mv_poly_with_list_vars_type ^ M * (scaled_x_squared * local_basis ^ M) :=
    ⟨_, rfl⟩
  have hN : (X * derivative P * Q - X * derivative Q * P - C τ * P * Q) * (mv_poly_with_list_vars_type ^ M * galois_descent_criterion_number_theoretic_transfer ^ M) =
      P * (Q * Z) + E := by
    have witt_vector_prop_2 : C τ = C (k : PadicAlgCl p) - C (k' : PadicAlgCl p) - C σ := by
      rw [hσ, C_sub, C_sub]
      ring
    rw [morphism_evaluation_at_points, hE, witt_vector_prop_2]
    linear_combination (Q * galois_descent_criterion_number_theoretic_transfer ^ M) * deriv_p_identity - (P * mv_poly_with_list_vars_type ^ M) * deriv_identity
  have h_mv_poly_pow : mv_poly_with_list_vars_type ^ M = C (P.coeff k ^ M) * X ^ (k * M) := by
    rw [h_divisor, monomial_power_expand]
  have h_galois_descent_pow : galois_descent_criterion_number_theoretic_transfer ^ M = C (Q.coeff k' ^ M) * X ^ (k' * M) := by
    rw [h_diff_on_aeval, monomial_power_expand]
  have h_coeff_bounded_2 : Z.coeff (k * M + k' * M) = σ * (P.coeff k ^ M * Q.coeff k' ^ M) := by
    have ratio_bilinear_derivation_difference : C σ * (mv_poly_with_list_vars_type ^ M * galois_descent_criterion_number_theoretic_transfer ^ M) =
        C (σ * (P.coeff k ^ M * Q.coeff k' ^ M)) * X ^ (k * M + k' * M) := by
      rw [h_mv_poly_pow, h_galois_descent_pow, pow_add, C_mul, C_mul]
      ring
    rw [morphism_evaluation_at_points, coeff_add, coeff_sub, ratio_bilinear_derivation_difference, coeff_C_mul_X_pow, if_pos rfl, h_galois_descent_pow,
      coeff_mul_monomial_shift, h_coeff_zero_4, zero_mul, h_mv_poly_pow, add_comm (k * M) (k' * M),
      coeff_mul_monomial_shift, h_coeff_vanishes, zero_mul, sub_zero, zero_add]
  obtain ⟨ring_int_embedding, hj0⟩ := coeff_norm_mul_attains_max Z r hr
  have hμ : ‖σ‖ * (h_pi_in_p ^ M * πQ ^ M) ≤ ‖Z.coeff ring_int_embedding‖ * r ^ ring_int_embedding := by
    refine le_trans (le_of_eq ?_) (hj0 (k * M + k' * M))
    rw [h_coeff_bounded_2, h_coeff_norm, h_pi_q_def, norm_mul, norm_mul, norm_pow, norm_pow, pow_add, pow_mul, pow_mul]
    ring
  have m_pos_x : 0 < h_pi_in_p ^ M * πQ ^ M := mul_pos (pow_pos h_log_norm_eq M) (pow_pos h_pi_2 M)
  have mu_pos : 0 < ‖Z.coeff ring_int_embedding‖ * r ^ ring_int_embedding := lt_of_lt_of_le (mul_pos pos_diff_sum m_pos_x) hμ
  have h_weighted_eq := dominant_coeff_product_factorization Q Z r hr k' ring_int_embedding hQ hj0
  have dominant_coeff_factorization := dominant_coeff_product_factorization P (Q * Z) r hr k (k' + ring_int_embedding) hP h_weighted_eq.1
  have h_det_norm_lower_bound : ‖(P * (Q * Z)).coeff (k + (k' + ring_int_embedding))‖ * r ^ (k + (k' + ring_int_embedding)) =
      h_pi_in_p * (πQ * (‖Z.coeff ring_int_embedding‖ * r ^ ring_int_embedding)) := by
    rw [dominant_coeff_factorization.2, h_weighted_eq.2, h_coeff_norm, h_pi_q_def]
  have h_coeff_norm_bound : ∀ n, ‖(mv_poly_with_list_vars_type ^ M).coeff n‖ * r ^ n ≤ h_pi_in_p ^ M :=
    coeff_norm_mul_bound_pow mv_poly_with_list_vars_type r hr _ h_log_norm_eq.le (by rw [h_divisor, h_coeff_norm]; exact coeff_norm_mul_bound_monomial _ _ r hr) M
  have coeff_norm_bound_2 : ∀ n, ‖(galois_descent_criterion_number_theoretic_transfer ^ M).coeff n‖ * r ^ n ≤ πQ ^ M :=
    coeff_norm_mul_bound_pow galois_descent_criterion_number_theoretic_transfer r hr _ h_pi_2.le (by rw [h_diff_on_aeval, h_pi_q_def]; exact coeff_norm_mul_bound_monomial _ _ r hr) M
  have hsP : 0 ≤ δ * h_pi_in_p := mul_nonneg h_delta_nonneg h_log_norm_eq.le
  have h_s_q_le_eta : 0 ≤ δ * πQ := mul_nonneg h_delta_nonneg h_pi_2.le
  have h_coeff_norm_bound_2 := coeff_norm_mul_bound_pow rational_lattice_existence_and_zero_locus r hr _ hsP h_poly_eval M
  have coeff_norm_pow_bound := coeff_norm_mul_bound_pow local_basis r hr _ h_s_q_le_eta h_b_ne_zero M
  have h1 := coeff_norm_mul_bound_product _ _ r hr _ _ (mul_nonneg h_pi_2.le (pow_nonneg h_pi_2.le M))
    (mul_nonneg hsP (pow_nonneg hsP M))
    (coeff_norm_mul_bound_product Q (galois_descent_criterion_number_theoretic_transfer ^ M) r hr _ _ h_pi_2.le (pow_nonneg h_pi_2.le M) h_comap_le_q coeff_norm_bound_2)
    (coeff_norm_mul_bound_product eval_zero_iff (rational_lattice_existence_and_zero_locus ^ M) r hr _ _ hsP (pow_nonneg hsP M) htP h_coeff_norm_bound_2)
  have h2 := coeff_norm_mul_bound_product _ _ r hr _ _ (mul_nonneg h_log_norm_eq.le (pow_nonneg h_log_norm_eq.le M))
    (mul_nonneg h_s_q_le_eta (pow_nonneg h_s_q_le_eta M))
    (coeff_norm_mul_bound_product P (mv_poly_with_list_vars_type ^ M) r hr _ _ h_log_norm_eq.le (pow_nonneg h_log_norm_eq.le M) h_mem_colon_submodule h_coeff_norm_bound)
    (coeff_norm_mul_bound_product scaled_x_squared (local_basis ^ M) r hr _ _ h_s_q_le_eta (pow_nonneg h_s_q_le_eta M) h_subalgebra_incl coeff_norm_pow_bound)
  have h_sum_elim_comp : ∀ n, ‖E.coeff n‖ * r ^ n ≤ δ ^ (M + 1) * (h_pi_in_p * πQ) ^ (M + 1) := by
    intro n
    have e1 : πQ * πQ ^ M * (δ * h_pi_in_p * (δ * h_pi_in_p) ^ M) = δ ^ (M + 1) * (h_pi_in_p * πQ) ^ (M + 1) := by
      ring
    have e2 : h_pi_in_p * h_pi_in_p ^ M * (δ * πQ * (δ * πQ) ^ M) = δ ^ (M + 1) * (h_pi_in_p * πQ) ^ (M + 1) := by
      ring
    have hr' := pow_pos hr n
    rw [hE, coeff_add, coeff_neg, ← le_div_iff₀ hr']
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
    · rw [norm_neg, le_div_iff₀ hr', ← e1]
      exact h1 n
    · rw [le_div_iff₀ hr', ← e2]
      exact h2 n
  have hpq : 0 < h_pi_in_p * πQ := mul_pos h_log_norm_eq h_pi_2
  have hgt : ‖E.coeff (k + (k' + ring_int_embedding))‖ * r ^ (k + (k' + ring_int_embedding)) <
      ‖(P * (Q * Z)).coeff (k + (k' + ring_int_embedding))‖ * r ^ (k + (k' + ring_int_embedding)) := by
    rw [h_det_norm_lower_bound]
    calc ‖E.coeff (k + (k' + ring_int_embedding))‖ * r ^ (k + (k' + ring_int_embedding))
        ≤ δ ^ (M + 1) * (h_pi_in_p * πQ) ^ (M + 1) := h_sum_elim_comp _
      _ ≤ δ ^ M * (h_pi_in_p * πQ) ^ (M + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h_delta_nonneg max_lt_bound.le (Nat.le_succ M))
            (pow_pos hpq _).le
      _ < ‖σ‖ * (h_pi_in_p * πQ) ^ (M + 1) := mul_lt_mul_of_pos_right hM (pow_pos hpq _)
      _ = h_pi_in_p * (πQ * (‖σ‖ * (h_pi_in_p ^ M * πQ ^ M))) := by ring
      _ ≤ h_pi_in_p * (πQ * (‖Z.coeff ring_int_embedding‖ * r ^ ring_int_embedding)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ h_pi_2.le) h_log_norm_eq.le
  have hlt : ‖E.coeff (k + (k' + ring_int_embedding))‖ < ‖(P * (Q * Z)).coeff (k + (k' + ring_int_embedding))‖ :=
    lt_of_mul_lt_mul_right hgt (pow_pos hr _).le
  have norm_wronskian_bound : ‖((X * derivative P * Q - X * derivative Q * P - C τ * P * Q) *
      (mv_poly_with_list_vars_type ^ M * galois_descent_criterion_number_theoretic_transfer ^ M)).coeff (k + (k' + ring_int_embedding))‖ = ‖(P * (Q * Z)).coeff (k + (k' + ring_int_embedding))‖ := by
    rw [hN, coeff_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
      max_eq_left hlt.le]
  have h_d_mul_d_inv : mv_poly_with_list_vars_type ^ M * galois_descent_criterion_number_theoretic_transfer ^ M =
      C (P.coeff k ^ M * Q.coeff k' ^ M) * X ^ (k * M + k' * M) := by
    rw [h_mv_poly_pow, h_galois_descent_pow, pow_add, C_mul]
    ring
  rw [h_d_mul_d_inv, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C] at norm_wronskian_bound
  split_ifs at norm_wronskian_bound with hle
  · refine ⟨k + (k' + ring_int_embedding) - (k * M + k' * M), ?_⟩
    have ha : ‖P.coeff k ^ M * Q.coeff k' ^ M‖ * r ^ (k * M + k' * M) = h_pi_in_p ^ M * πQ ^ M := by
      rw [h_coeff_norm, h_pi_q_def, norm_mul, norm_pow, norm_pow, pow_add, pow_mul, pow_mul]
      ring
    have hsplit : r ^ (k + (k' + ring_int_embedding)) =
        r ^ (k + (k' + ring_int_embedding) - (k * M + k' * M)) * r ^ (k * M + k' * M) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    refine le_of_mul_le_mul_right ?_ m_pos_x
    calc ‖σ‖ * h_pi_in_p * πQ * (h_pi_in_p ^ M * πQ ^ M) = h_pi_in_p * (πQ * (‖σ‖ * (h_pi_in_p ^ M * πQ ^ M))) := by ring
      _ ≤ h_pi_in_p * (πQ * (‖Z.coeff ring_int_embedding‖ * r ^ ring_int_embedding)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ h_pi_2.le) h_log_norm_eq.le
      _ = ‖(P * (Q * Z)).coeff (k + (k' + ring_int_embedding))‖ * r ^ (k + (k' + ring_int_embedding)) := h_det_norm_lower_bound.symm
      _ = _ := by
          rw [← norm_wronskian_bound, norm_mul, hsplit, ← ha]
          ring
  · exfalso
    rw [norm_zero] at norm_wronskian_bound
    have hpos : 0 < ‖(P * (Q * Z)).coeff (k + (k' + ring_int_embedding))‖ * r ^ (k + (k' + ring_int_embedding)) := by
      rw [h_det_norm_lower_bound]
      exact mul_pos h_log_norm_eq (mul_pos h_pi_2 mu_pos)
    rw [← norm_wronskian_bound, zero_mul] at hpos
    exact lt_irrefl _ hpos

theorem dominant_coeff_persists_nearby {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : dominant_coeff_at_k P r k) : ∀ᶠ r' in nhdsWithin r (Set.Iio r),
      strict_dominant_coeff_at_k P r' k := by
  obtain ⟨hk, hmax, ideal_restriction_norm_bound⟩ := hP
  have h_k_pos : 0 < ‖P.coeff k‖ := norm_pos_iff.2 hk
  have witness_exists_3 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' :=
    nhdsWithin_le_nhds (eventually_gt_nhds hr)
  have h1 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' ∧ r' < r :=
    witness_exists_3.and self_mem_nhdsWithin
  have h2 : ∀ᶠ r' in nhdsWithin r (Set.Iio r),
      ∀ n ∈ Finset.range k, ‖P.coeff n‖ * r' ^ n < ‖P.coeff k‖ * r' ^ k := by
    rw [Filter.eventually_all_finset]
    intro n hn
    apply nhdsWithin_le_nhds
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
      (ideal_restriction_norm_bound n (Finset.mem_range.1 hn))
  filter_upwards [h1, h2] with r' h1 h2 n hn
  obtain ⟨h0, hlt⟩ := h1
  rcases lt_trichotomy n k with h | h | h
  · exact h2 n (Finset.mem_range.2 h)
  · exact absurd h hn
  · have zero_character_bounded_denominator : 0 < r' / r := div_pos h0 hr
    have integral_valued_implies_bounded_denominator : r' / r < 1 := (div_lt_one hr).2 hlt
    have e : ∀ m : ℕ, r' ^ m = r ^ m * (r' / r) ^ m := fun m => by
      rw [← mul_pow]
      congr 1
      field_simp
    have h_eq_q : (r' / r) ^ n < (r' / r) ^ k := pow_lt_pow_right_of_lt_one₀ zero_character_bounded_denominator integral_valued_implies_bounded_denominator h
    rw [e n, e k, ← mul_assoc, ← mul_assoc]
    calc ‖P.coeff n‖ * r ^ n * (r' / r) ^ n ≤ ‖P.coeff k‖ * r ^ k * (r' / r) ^ n :=
          mul_le_mul_of_nonneg_right (hmax n) (by positivity)
      _ < ‖P.coeff k‖ * r ^ k * (r' / r) ^ k := mul_lt_mul_of_pos_left h_eq_q (by positivity)

theorem wronskian_lower_bound_strict_dominant {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k k' : ℕ) (hP : dominant_coeff_at_k P r k) (hQ : dominant_coeff_at_k Q r k') (τ : PadicAlgCl p) :
    ∃ n, ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ * (‖P.coeff k‖ * r ^ k) *
        (‖Q.coeff k'‖ * r ^ k') ≤
      ‖(X * derivative P * Q - X * derivative Q * P - C τ * P * Q).coeff n‖ * r ^ n := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  generalize hN : X * derivative P * Q - X * derivative Q * P - C τ * P * Q = N at hcon
  have build_W_prime_M_F_from_E : 0 < ‖P.coeff k‖ := norm_pos_iff.2 hP.1
  have h_int_approx_bound : 0 < ‖Q.coeff k'‖ := norm_pos_iff.2 hQ.1
  have hpos := lt_of_le_of_lt (by positivity) (hcon 0)
  have hc : 0 < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ := by
    rcases (norm_nonneg ((k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ)).lt_or_eq with h | h
    · exact h
    · rw [← h] at hpos
      simp at hpos
  have h1 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' :=
    nhdsWithin_le_nhds (eventually_gt_nhds hr)
  have h2 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), ∀ n ∈ Finset.range (N.natDegree + 1),
      ‖N.coeff n‖ * r' ^ n < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ *
        (‖P.coeff k‖ * r' ^ k) * (‖Q.coeff k'‖ * r' ^ k') := by
    rw [Filter.eventually_all_finset]
    intro n _
    apply nhdsWithin_le_nhds
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (hcon n)
  obtain ⟨r', h0, h2, moller_column_decomposition, modular_difference_expression_derivative⟩ :=
    (h1.and (h2.and ((dominant_coeff_persists_nearby P r hr k hP).and
      (dominant_coeff_persists_nearby Q r hr k' hQ)))).exists
  obtain ⟨n, hn⟩ := wronskian_coefficient_lower_bound P Q r' h0 k k' moller_column_decomposition modular_difference_expression_derivative τ
  rw [hN] at hn
  by_cases hnd : n ≤ N.natDegree
  · exact absurd hn (not_le.2 (h2 n (Finset.mem_range.2 (by omega))))
  · rw [coeff_eq_zero_of_natDegree_lt (p := N) (by omega), norm_zero, zero_mul] at hn
    have : 0 < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ *
        (‖P.coeff k‖ * r' ^ k) * (‖Q.coeff k'‖ * r' ^ k') := by positivity
    linarith

theorem exists_strictly_dominant_coeff {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (hP : P ≠ 0)
    {r : ℝ} (hr : 0 < r) : ∃ k, dominant_coeff_at_k P r k := by
  obtain ⟨n0, quadratic_form_real_part_nonnegativity, hmax⟩ := P.support.exists_max_image (fun n => ‖P.coeff n‖ * r ^ n)
    (Polynomial.nonempty_support_iff.2 hP)
  have hpos : 0 < ‖P.coeff n0‖ * r ^ n0 :=
    mul_pos (norm_pos_iff.2 (Polynomial.mem_support_iff.1 quadratic_form_real_part_nonnegativity)) (pow_pos hr _)
  have cubic_diophantine_bound_for_helper_fn : ∀ m, ‖P.coeff m‖ * r ^ m ≤ ‖P.coeff n0‖ * r ^ n0 := by
    intro m
    by_cases hm : P.coeff m = 0
    · rw [hm, norm_zero, zero_mul]
      exact hpos.le
    · exact hmax m (Polynomial.mem_support_iff.2 hm)
  have hex : ∃ n, ∀ m, ‖P.coeff m‖ * r ^ m ≤ ‖P.coeff n‖ * r ^ n := ⟨n0, cubic_diophantine_bound_for_helper_fn⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun n hn => ?_⟩
  · intro h0
    have h1 := Nat.find_spec hex n0
    rw [h0, norm_zero, zero_mul] at h1
    exact absurd h1 (not_le.2 hpos)
  · by_contra hlt
    push_neg at hlt
    exact absurd (Nat.find_min' hex fun m => (Nat.find_spec hex m).trans hlt) (not_le.2 hn)

theorem strictly_dominant_index_unique {p : ℕ} [Fact p.Prime] {P : (PadicAlgCl p)[X]} {r : ℝ} {a b : ℕ}
    (ha : dominant_coeff_at_k P r a) (hb : dominant_coeff_at_k P r b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd (hb.2.2 a h) (not_lt.2 (ha.2.1 b))
  · exact h
  · exact absurd (ha.2.2 b h) (not_lt.2 (hb.2.1 a))

theorem dominant_implies_strictly_dominant {p : ℕ} [Fact p.Prime] {P : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {k : ℕ} (h : strict_dominant_coeff_at_k P r k) : dominant_coeff_at_k P r k := by
  have hpos : 0 < ‖P.coeff k‖ * r ^ k :=
    lt_of_le_of_lt (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)) (h (k + 1) (by omega))
  refine ⟨fun h0 => ?_, fun n => ?_, fun n hn => h n (by omega)⟩
  · rw [h0, norm_zero, zero_mul] at hpos
    exact lt_irrefl _ hpos
  · rcases eq_or_ne n k with rfl | hn
    · exact le_rfl
    · exact (h n hn).le

theorem norm_sum_mul_strict_bound {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) (h : ∀ x ∈ s, ‖f x‖ * t < c) :
    ‖∑ x ∈ s, f x‖ * t < c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  · obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle ht) (h x hx)

theorem norm_sum_mul_nonstrict_bound {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) (h : ∀ x ∈ s, ‖f x‖ * t ≤ c) :
    ‖∑ x ∈ s, f x‖ * t ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  · obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact le_trans (mul_le_mul_of_nonneg_right hle ht) (h x hx)

theorem coeff_product_norm_power_split {p : ℕ} [Fact p.Prime] (A B : (PadicAlgCl p)[X]) (r : ℝ) (n : ℕ)
    (x : ℕ × ℕ) (hx : x ∈ Finset.HasAntidiagonal.antidiagonal n) :
    ‖A.coeff x.1 * B.coeff x.2‖ * r ^ n =
      (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2) := by
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, norm_mul, pow_add]
  ring

theorem weighted_degree_mul_polynomial_coefficient_dominance {p : ℕ} [Fact p.Prime] {A B : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {a b : ℕ} (hA : dominant_coeff_at_k A r a) (hB : dominant_coeff_at_k B r b) :
    dominant_coeff_at_k (A * B) r (a + b) ∧
      ‖(A * B).coeff (a + b)‖ * r ^ (a + b) = (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
  classical
  have h_in_z_a : 0 < ‖A.coeff a‖ * r ^ a := mul_pos (norm_pos_iff.2 hA.1) (pow_pos hr _)
  have ps_val_galois : 0 < ‖B.coeff b‖ * r ^ b := mul_pos (norm_pos_iff.2 hB.1) (pow_pos hr _)
  have hnA : ∀ i, 0 ≤ ‖A.coeff i‖ * r ^ i := fun i =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hnB : ∀ i, 0 ≤ ‖B.coeff i‖ * r ^ i := fun i =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hlt : ∀ x : ℕ × ℕ, (x.1 < a ∨ x.2 < b) →
      (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2) <
        (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
    rintro x (h | h)
    · calc (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2)
          ≤ (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff b‖ * r ^ b) :=
            mul_le_mul_of_nonneg_left (hB.2.1 _) (hnA _)
        _ < _ := mul_lt_mul_of_pos_right (hA.2.2 _ h) ps_val_galois
    · calc (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2)
          ≤ (‖A.coeff a‖ * r ^ a) * (‖B.coeff x.2‖ * r ^ x.2) :=
            mul_le_mul_of_nonneg_right (hA.2.1 _) (hnB _)
        _ < _ := mul_lt_mul_of_pos_left (hB.2.2 _ h) h_in_z_a
  have htop : ‖(A * B).coeff (a + b)‖ * r ^ (a + b) =
      (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
    have hmem : ((a, b) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal (a + b) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have h_prod_bound : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (a + b)).erase (a, b),
        A.coeff x.1 * B.coeff x.2‖ *
        r ^ (a + b) < (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
      refine norm_sum_mul_strict_bound _ _ (pow_nonneg hr.le _) (mul_pos h_in_z_a ps_val_galois) fun x hx => ?_
      obtain ⟨kernel_nonzero_3, hx⟩ := Finset.mem_erase.1 hx
      rw [coeff_product_norm_power_split A B r _ x hx]
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      refine hlt x ?_
      by_contra hc
      push_neg at hc
      exact kernel_nonzero_3 (Prod.ext (by omega) (by omega))
    have log_bound : ‖A.coeff a * B.coeff b‖ * r ^ (a + b) =
        (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := coeff_product_norm_power_split A B r _ (a, b) hmem
    have house_pow_le_pow_house : 0 < r ^ (a + b) := pow_pos hr _
    have kernel_nonzero_3 : ‖A.coeff a * B.coeff b‖ ≠
        ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (a + b)).erase (a, b),
          A.coeff x.1 * B.coeff x.2‖ := by
      intro he
      rw [he] at log_bound
      rw [log_bound] at h_prod_bound
      exact lt_irrefl _ h_prod_bound
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm kernel_nonzero_3, max_eq_left]
    · exact log_bound
    · rw [← log_bound] at h_prod_bound
      exact (lt_of_mul_lt_mul_right h_prod_bound house_pow_le_pow_house.le).le
  refine ⟨⟨fun h0 => ?_, fun n => ?_, fun n hn => ?_⟩, htop⟩
  · rw [h0, norm_zero, zero_mul] at htop
    exact absurd htop (ne_of_lt (mul_pos h_in_z_a ps_val_galois))
  · rw [htop, Polynomial.coeff_mul]
    refine norm_sum_mul_nonstrict_bound _ _ (pow_nonneg hr.le _) (mul_pos h_in_z_a ps_val_galois).le fun x hx => ?_
    rw [coeff_product_norm_power_split A B r _ x hx]
    exact mul_le_mul (hA.2.1 _) (hB.2.1 _) (hnB _) h_in_z_a.le
  · rw [htop, Polynomial.coeff_mul]
    refine norm_sum_mul_strict_bound _ _ (pow_nonneg hr.le _) (mul_pos h_in_z_a ps_val_galois) fun x hx => ?_
    rw [coeff_product_norm_power_split A B r _ x hx]
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    refine hlt x ?_
    by_contra hc
    push_neg at hc
    omega

theorem weighted_degree_add_perturbation {p : ℕ} [Fact p.Prime] {A E : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {m : ℕ} (hA : dominant_coeff_at_k A r m) (hE : ∀ n, ‖E.coeff n‖ * r ^ n < ‖A.coeff m‖ * r ^ m) :
    dominant_coeff_at_k (A + E) r m := by
  have house_pow_le_pow_house : ∀ n, 0 ≤ r ^ n := fun n => pow_nonneg hr.le n
  have hM : 0 < ‖A.coeff m‖ * r ^ m := mul_pos (norm_pos_iff.2 hA.1) (pow_pos hr _)
  have hbound : ∀ n, ‖(A + E).coeff n‖ * r ^ n ≤
      max (‖A.coeff n‖ * r ^ n) (‖E.coeff n‖ * r ^ n) := by
    intro n
    rw [Polynomial.coeff_add, ← max_mul_of_nonneg _ _ (house_pow_le_pow_house n)]
    exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (house_pow_le_pow_house n)
  have he_exists : ‖E.coeff m‖ < ‖A.coeff m‖ := lt_of_mul_lt_mul_right (hE m) (house_pow_le_pow_house m)
  have htop : ‖(A + E).coeff m‖ = ‖A.coeff m‖ := by
    rw [Polynomial.coeff_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt he_exists),
      max_eq_left he_exists.le]
  refine ⟨fun h0 => ?_, fun n => ?_, fun n hn => ?_⟩
  · rw [h0, norm_zero] at htop
    exact hA.1 (norm_eq_zero.1 htop.symm)
  · rw [htop]
    exact (hbound n).trans (max_le (hA.2.1 n) (hE n).le)
  · rw [htop]
    exact (hbound n).trans_lt (max_lt (hA.2.2 n hn) (hE n))

theorem degree_difference_from_product_approx {p : ℕ} [Fact p.Prime] (P0 vandermonde_and_nonvanishing P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (drop_first_var_aeval n_drop_first_var : ℕ) (hP0 : strict_dominant_coeff_at_k P0 r drop_first_var_aeval) (h_log_height_nonneg_2 : strict_dominant_coeff_at_k vandermonde_and_nonvanishing r n_drop_first_var)
    (h_approx_bound_6 : ∃ j, ∀ n, ‖(P * vandermonde_and_nonvanishing - P0 * Q).coeff n‖ * r ^ n < ‖(P0 * Q).coeff j‖ * r ^ j) :
    ∃ k k', dominant_coeff_at_k P r k ∧ dominant_coeff_at_k Q r k' ∧ (k : ℤ) - k' = (drop_first_var_aeval : ℤ) - n_drop_first_var := by
  obtain ⟨j, hj⟩ := h_approx_bound_6
  have hQ : Q ≠ 0 := by
    rintro rfl
    have h0 := hj 0
    rw [mul_zero, Polynomial.coeff_zero, norm_zero, zero_mul] at h0
    exact absurd h0 (not_lt.2 (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)))
  have h_ideal_neq : P ≠ 0 := by
    rintro rfl
    have h0 := hj j
    rw [zero_mul, zero_sub, Polynomial.coeff_neg, norm_neg] at h0
    exact lt_irrefl _ h0
  obtain ⟨k', hk'⟩ := exists_strictly_dominant_coeff Q hQ hr
  obtain ⟨k, hk⟩ := exists_strictly_dominant_coeff P h_ideal_neq hr
  have h1 := (weighted_degree_mul_polynomial_coefficient_dominance hr (dominant_implies_strictly_dominant hr hP0) hk').1
  have h2 := weighted_degree_add_perturbation hr h1 fun n => (hj n).trans_le (h1.2.1 j)
  rw [show P0 * Q + (P * vandermonde_and_nonvanishing - P0 * Q) = P * vandermonde_and_nonvanishing by ring] at h2
  have h3 := (weighted_degree_mul_polynomial_coefficient_dominance hr hk (dominant_implies_strictly_dominant hr h_log_height_nonneg_2)).1
  have he := strictly_dominant_index_unique h2 h3
  exact ⟨k, k', hk, hk', by omega⟩

theorem valuation_of_polynomial_eval_min_attained {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    (ρ : PadicAlgCl p) (hρ : good_sequence_properties c 0 ρ) (P : (PadicAlgCl p)[X]) :
    (∀ n, H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) ≤ H.v 0 ρ (aeval z P)) ∧
      ∃ n, H.v 0 ρ (aeval z P) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) := by
  have h_delta_bound_4 : ρ ≠ 0 := hρ.2.1
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]; exact h_delta_bound_4
  have h_deg : ∀ n, (P.comp (C ρ * X)).coeff n = P.coeff n * ρ ^ n := fun n =>
    comp_C_mul_X_coeff
  have heval : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
      (P.comp (C ρ * X)) = aeval z P := by
    rw [aeval_comp]
    congr 1
    simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    field_simp
  have hg := H.iterated_derivation_evaluation 0 ρ hρ (P.comp (C ρ * X))
  rw [heval] at hg
  refine ⟨fun n => ?_, ?_⟩
  · rw [hg, ← h_deg n]
    by_cases hn : n ∈ (P.comp (C ρ * X)).support
    · exact Finset.le_sup (f := fun n => H.v 0 ρ
        (algebraMap (PadicAlgCl p) F ((P.comp (C ρ * X)).coeff n))) hn
    · rw [notMem_support_iff.mp hn]
      simp
  · rcases (P.comp (C ρ * X)).support.eq_empty_or_nonempty with he | kernel_nonzero_3
    · refine ⟨0, ?_⟩
      have h0 : P.comp (C ρ * X) = 0 := support_eq_empty.mp he
      rw [hg, he, Finset.sup_empty, ← h_deg 0, h0]
      simp
    · obtain ⟨n, -, he⟩ := Finset.exists_mem_eq_sup _ kernel_nonzero_3 (fun n => H.v 0 ρ
        (algebraMap (PadicAlgCl p) F ((P.comp (C ρ * X)).coeff n)))
      exact ⟨n, by rw [hg, he, h_deg]⟩

theorem valuation_const_order_iff_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    (ρ s t : PadicAlgCl p) :
    H.v 0 ρ (algebraMap (PadicAlgCl p) F s) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ↔
      ‖s‖ ≤ ‖t‖ := by
  by_cases hs : s = 0
  · simp [hs]
  by_cases ht : t = 0
  · simp [ht, hs]
  have hs' : algebraMap (PadicAlgCl p) F s ≠ 0 := by simpa using hs
  have ht' : algebraMap (PadicAlgCl p) F t ≠ 0 := by simpa using ht
  rw [le_iff_unit_le_for_val_zero ((Valuation.ne_zero_iff _).2 hs') ((Valuation.ne_zero_iff _).2 ht')
    (H.real _ _ _) (H.real _ _ _), H.norm, H.norm]
  exact Real.log_le_log_iff (norm_pos_iff.2 hs) (norm_pos_iff.2 ht)

theorem wronskian_valuation_log_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    (ρ : PadicAlgCl p) (hρ : good_sequence_properties c 0 ρ) (P0 vandermonde_and_nonvanishing P Q : (PadicAlgCl p)[X]) (k k' : ℕ)
    (hP0 : strict_dominant_coeff_at_k P0 ‖ρ‖ k) (h_log_height_nonneg_2 : strict_dominant_coeff_at_k vandermonde_and_nonvanishing ‖ρ‖ k') (hP : aeval z P ≠ 0)
    (hQ : aeval z Q ≠ 0)
    (h_approx_bound_6 : H.v 0 ρ (aeval z P * aeval z vandermonde_and_nonvanishing / (aeval z Q * aeval z P0) - 1) < 1)
    (τ : PadicAlgCl p) (hτ : (((k : ℤ) - k' : ℤ) : PadicAlgCl p) ≠ τ) :
    aeval z (X * derivative P * Q - X * derivative Q * P) / (aeval z P * aeval z Q) -
        algebraMap (PadicAlgCl p) F τ ≠ 0 ∧
      Real.log ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ‖ ≤
        log_cubed_bound (H.v 0 ρ (aeval z (X * derivative P * Q - X * derivative Q * P) /
          (aeval z P * aeval z Q) - algebraMap (PadicAlgCl p) F τ)) := by
  have hr : 0 < ‖ρ‖ := norm_pos_iff.2 hρ.2.1
  have h_aeval_ne_zero_2 : aeval z vandermonde_and_nonvanishing ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_div, zero_sub, Valuation.map_neg, Valuation.map_one] at h_approx_bound_6
    exact lt_irrefl _ h_approx_bound_6
  have h_aeval_ne_zero_5 : aeval z P0 ≠ 0 := by
    intro h
    rw [h, mul_zero, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at h_approx_bound_6
    exact lt_irrefl _ h_approx_bound_6
  have hlt : H.v 0 ρ (aeval z (P * vandermonde_and_nonvanishing - P0 * Q)) < H.v 0 ρ (aeval z (P0 * Q)) := by
    have e : aeval z P * aeval z vandermonde_and_nonvanishing / (aeval z Q * aeval z P0) - 1 =
        aeval z (P * vandermonde_and_nonvanishing - P0 * Q) / aeval z (P0 * Q) := by
      simp only [map_sub, map_mul]
      field_simp
    rw [e, Valuation.map_div] at h_approx_bound_6
    have hpos : 0 < H.v 0 ρ (aeval z (P0 * Q)) := by
      rw [Valuation.pos_iff, map_mul]
      exact mul_ne_zero h_aeval_ne_zero_5 hQ
    exact (div_lt_one₀ hpos).1 h_approx_bound_6
  have intro_hypothesis_4 : ∃ j, ∀ n, ‖(P * vandermonde_and_nonvanishing - P0 * Q).coeff n‖ * ‖ρ‖ ^ n <
      ‖(P0 * Q).coeff j‖ * ‖ρ‖ ^ j := by
    obtain ⟨j, hj⟩ := (valuation_of_polynomial_eval_min_attained H ρ hρ (P0 * Q)).2
    refine ⟨j, fun n => ?_⟩
    have h2 := lt_of_le_of_lt ((valuation_of_polynomial_eval_min_attained H ρ hρ (P * vandermonde_and_nonvanishing - P0 * Q)).1 n) (hj ▸ hlt)
    have h3 := not_le.2 h2
    rw [valuation_const_order_iff_norm] at h3
    have h4 := not_le.1 h3
    simpa only [norm_mul, norm_pow] using h4
  obtain ⟨kl, uniform_deriv_bound, hLP, finrank_mul_eq, degree_le_x⟩ := degree_difference_from_product_approx P0 vandermonde_and_nonvanishing P Q ‖ρ‖ hr k k' hP0 h_log_height_nonneg_2 intro_hypothesis_4
  obtain ⟨n, hn⟩ := wronskian_lower_bound_strict_dominant P Q ‖ρ‖ hr kl uniform_deriv_bound hLP finrank_mul_eq τ
  have main_approximation_existence_e7_padic_matrix_and_dense_action : (kl : PadicAlgCl p) - (uniform_deriv_bound : PadicAlgCl p) - τ =
      (((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ := by
    rw [← degree_le_x]
    push_cast
    ring
  rw [main_approximation_existence_e7_padic_matrix_and_dense_action] at hn
  obtain ⟨t, ht⟩ : ∃ t, t = (((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ := ⟨_, rfl⟩
  rw [← ht] at hn ⊢
  have height_of_finite_family_nonneg : t ≠ 0 := by rw [ht]; exact sub_ne_zero.2 hτ
  obtain ⟨N, hN⟩ : ∃ N : (PadicAlgCl p)[X],
      N = X * derivative P * Q - X * derivative Q * P - C τ * P * Q := ⟨_, rfl⟩
  rw [← hN] at hn
  have hE : aeval z (X * derivative P * Q - X * derivative Q * P) / (aeval z P * aeval z Q) -
      algebraMap (PadicAlgCl p) F τ = aeval z N / (aeval z P * aeval z Q) := by
    rw [hN]
    simp only [map_sub, map_mul, aeval_C]
    field_simp
  rw [hE]
  have neg_j_matrix_linear_form : H.v 0 ρ (aeval z P) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff kl * ρ ^ kl)) := by
    obtain ⟨m, hm⟩ := (valuation_of_polynomial_eval_min_attained H ρ hρ P).2
    rw [hm, valuation_const_order_iff_norm, norm_mul, norm_mul, norm_pow, norm_pow]
    exact hLP.2.1 m
  have h_zmod2 : H.v 0 ρ (aeval z Q) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (Q.coeff uniform_deriv_bound * ρ ^ uniform_deriv_bound)) := by
    obtain ⟨m, hm⟩ := (valuation_of_polynomial_eval_min_attained H ρ hρ Q).2
    rw [hm, valuation_const_order_iff_norm, norm_mul, norm_mul, norm_pow, norm_pow]
    exact finrank_mul_eq.2.1 m
  have h_weight_cond_3 : H.v 0 ρ (algebraMap (PadicAlgCl p) F
      (t * (P.coeff kl * ρ ^ kl) * (Q.coeff uniform_deriv_bound * ρ ^ uniform_deriv_bound))) ≤ H.v 0 ρ (aeval z N) := by
    refine le_trans ?_ ((valuation_of_polynomial_eval_min_attained H ρ hρ N).1 n)
    rw [valuation_const_order_iff_norm]
    simp only [norm_mul, norm_pow]
    exact hn
  have hpq : 0 < H.v 0 ρ (aeval z P * aeval z Q) := (Valuation.pos_iff _).2 (mul_ne_zero hP hQ)
  have hle : H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≤
      H.v 0 ρ (aeval z N / (aeval z P * aeval z Q)) := by
    rw [Valuation.map_div, le_div_iff₀ hpq]
    calc H.v 0 ρ (algebraMap (PadicAlgCl p) F t) * H.v 0 ρ (aeval z P * aeval z Q)
        = H.v 0 ρ (algebraMap (PadicAlgCl p) F t) *
          (H.v 0 ρ (aeval z P) * H.v 0 ρ (aeval z Q)) := by rw [Valuation.map_mul]
      _ ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F t) *
          (H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff kl * ρ ^ kl)) *
            H.v 0 ρ (algebraMap (PadicAlgCl p) F (Q.coeff uniform_deriv_bound * ρ ^ uniform_deriv_bound))) :=
        mul_le_mul' le_rfl (mul_le_mul' neg_j_matrix_linear_form h_zmod2)
      _ = H.v 0 ρ (algebraMap (PadicAlgCl p) F
          (t * (P.coeff kl * ρ ^ kl) * (Q.coeff uniform_deriv_bound * ρ ^ uniform_deriv_bound))) := by
        rw [map_mul (algebraMap (PadicAlgCl p) F) (t * _), map_mul (algebraMap (PadicAlgCl p) F) t,
          Valuation.map_mul, Valuation.map_mul, mul_assoc]
      _ ≤ H.v 0 ρ (aeval z N) := h_weight_cond_3
  have kernel_nonzero_3 : H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (by simpa using height_of_finite_family_nonneg)
  have h_e4_nonzero : aeval z N / (aeval z P * aeval z Q) ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hle
    exact kernel_nonzero_3 (le_antisymm hle zero_le)
  refine ⟨h_e4_nonzero, ?_⟩
  rw [← H.norm 0 ρ t]
  exact (le_iff_unit_le_for_val_zero kernel_nonzero_3 ((Valuation.ne_zero_iff _).2 h_e4_nonzero) (H.real _ _ _)
    (H.real _ _ _)).1 hle

theorem valuation_const_monotone {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    (a ρ s t : PadicAlgCl p) (h : ‖s‖ ≤ ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) ≤ H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact zero_le'
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact hs (norm_le_zero_iff.mp h)
  rw [le_iff_unit_le_for_val_zero ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hs))
    ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ht)) (H.real _ _ _) (H.real _ _ _),
    H.norm, H.norm]
  exact Real.log_le_log (norm_pos_iff.2 hs) h

theorem valuation_const_strict {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    (a ρ s t : PadicAlgCl p) (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact absurd h (not_lt.2 (norm_nonneg _))
  have hvt := (Valuation.ne_zero_iff (H.v a ρ)).2 ((_root_.map_ne_zero (algebraMap _ F)).2 ht)
  refine lt_of_not_ge fun h' => ?_
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero] at h'
    exact hvt (le_antisymm h' zero_le')
  rw [le_iff_unit_le_for_val_zero hvt ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hs)) (H.real _ _ _)
    (H.real _ _ _), H.norm, H.norm] at h'
  exact absurd ((Real.log_le_log_iff (norm_pos_iff.2 ht) (norm_pos_iff.2 hs)).1 h') (not_le.2 h)


theorem derivation_log_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    (kappa_witness : PadicAlgCl p) (h_nonneg_expression : kappa_witness ≠ 0)
    (hst : ∀ a ρ, good_sequence_properties c a ρ → H.v a ρ (D z / (algebraMap (PadicAlgCl p) F kappa_witness * z) - 1) < 1)
    (ρ : PadicAlgCl p) (hρ : good_sequence_properties c 0 ρ) (g : F) (hg : g ≠ 0) (P0 vandermonde_and_nonvanishing : (PadicAlgCl p)[X])
    (hs : H.v 0 ρ (g * aeval z vandermonde_and_nonvanishing / aeval z P0 - 1) < 1) (k k' : ℕ)
    (hP : strict_dominant_coeff_at_k P0 ‖ρ‖ k) (hQ : strict_dominant_coeff_at_k vandermonde_and_nonvanishing ‖ρ‖ k') (τ : PadicAlgCl p)
    (hτ : ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p)‖ ≠ ‖τ‖) :
    D g / g - algebraMap (PadicAlgCl p) F (kappa_witness * τ) ≠ 0 ∧
      Real.log (‖kappa_witness‖ * max ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p)‖ ‖τ‖) ≤
        log_cubed_bound (H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (kappa_witness * τ))) := by
  classical
  have hι : ∀ x : PadicAlgCl p, x ≠ 0 → algebraMap (PadicAlgCl p) F x ≠ 0 :=
    fun x hx => (_root_.map_ne_zero _).2 hx
  have cons_le_sum_pairs : ∀ x : F, x ≠ 0 → H.v 0 ρ x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
  have hv1 : ∀ x : F, H.v 0 ρ x < 1 → H.v 0 ρ (1 + x) = 1 := fun x hx => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  obtain ⟨m, hm⟩ : ∃ m : PadicAlgCl p, m = (((k : ℤ) - k' : ℤ) : PadicAlgCl p) := ⟨_, rfl⟩
  rw [← hm] at hτ ⊢
  have hmt : ‖m - τ‖ = max ‖m‖ ‖τ‖ := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rwa [norm_neg]),
      norm_neg]
  have hμ : 0 < ‖m - τ‖ := by
    rw [hmt]
    rcases lt_or_gt_of_ne hτ with h | h
    · exact lt_max_of_lt_right ((norm_nonneg _).trans_lt h)
    · exact lt_max_of_lt_left ((norm_nonneg _).trans_lt h)
  have h_degree_bound_2 : m - τ ≠ 0 := norm_pos_iff.1 hμ
  have h_delta_bound_4 : ρ ≠ 0 := hρ.2.1
  have hzρ : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    have h1 := H.iterated_derivation_evaluation 0 ρ hρ X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_one, map_zero,
      sub_zero, map_div₀, div_eq_one_iff_eq (cons_le_sum_pairs _ (hι _ h_delta_bound_4))] at h1
    exact h1
  have norm_nonneg_z : z ≠ 0 := fun h0 =>
    cons_le_sum_pairs _ (hι _ h_delta_bound_4) (hzρ.symm.trans ((congrArg (H.v 0 ρ) h0).trans (map_zero _)))
  have h_card_le := hι kappa_witness h_nonneg_expression
  obtain ⟨ε, hε⟩ : ∃ ε : F, ε = D z / (algebraMap (PadicAlgCl p) F kappa_witness * z) - 1 := ⟨_, rfl⟩
  have epsilon_minus_one_mem : H.v 0 ρ ε < 1 := hε ▸ hst 0 ρ hρ
  have hDz : D z = algebraMap (PadicAlgCl p) F kappa_witness * z * (1 + ε) := by
    rw [hε]
    field_simp
    ring
  have eval_mul_decomp : H.v 0 ρ (D z) = H.v 0 ρ (algebraMap (PadicAlgCl p) F kappa_witness) *
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    rw [hDz, map_mul, map_mul, hv1 ε epsilon_minus_one_mem, mul_one, hzρ]
  have height_bound_with_discriminant_height_and_lattice_definitions : H.v 0 ρ (g * aeval z vandermonde_and_nonvanishing / aeval z P0) = 1 := by
    have e : g * aeval z vandermonde_and_nonvanishing / aeval z P0 = 1 + (g * aeval z vandermonde_and_nonvanishing / aeval z P0 - 1) := by ring
    rw [e]
    exact hv1 _ hs
  have p0_ne_zero : aeval z P0 ≠ 0 := fun h0 => by
    rw [h0, div_zero, map_zero] at height_bound_with_discriminant_height_and_lattice_definitions
    exact zero_ne_one height_bound_with_discriminant_height_and_lattice_definitions
  have h_nonneg_10 : aeval z vandermonde_and_nonvanishing ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_div, map_zero] at height_bound_with_discriminant_height_and_lattice_definitions
    exact zero_ne_one height_bound_with_discriminant_height_and_lattice_definitions
  obtain ⟨n, hn⟩ := (valuation_of_polynomial_eval_min_attained H ρ hρ P0).2
  obtain ⟨n', hn'⟩ := (valuation_of_polynomial_eval_min_attained H ρ hρ vandermonde_and_nonvanishing).2
  obtain ⟨cg, hcg⟩ : ∃ cg : PadicAlgCl p, cg = (P0.coeff n * ρ ^ n) / (vandermonde_and_nonvanishing.coeff n' * ρ ^ n') :=
    ⟨_, rfl⟩
  have alg_elem_in_bot_over_alg_closed : H.v 0 ρ g = H.v 0 ρ (algebraMap (PadicAlgCl p) F cg) := by
    rw [hcg, map_div₀, map_div₀ (H.v 0 ρ), ← hn, ← hn']
    rw [map_div₀, map_mul, div_eq_one_iff_eq (cons_le_sum_pairs _ p0_ne_zero)] at height_bound_with_discriminant_height_and_lattice_definitions
    rw [eq_div_iff (cons_le_sum_pairs _ h_nonneg_10), height_bound_with_discriminant_height_and_lattice_definitions]
  have hg0 : H.v 0 ρ g ≠ 0 := cons_le_sum_pairs g hg
  have h_cg_j_nonneg : cg ≠ 0 := fun h0 => hg0 (by rw [alg_elem_in_bot_over_alg_closed, h0, map_zero, map_zero])
  obtain ⟨t0, h_t0_pos, h_last_4⟩ := NormedField.exists_norm_lt (PadicAlgCl p) (lt_min one_pos hμ)
  have height_of_finite_family_nonneg : t0 ≠ 0 := norm_pos_iff.1 h_t0_pos
  have h_val_lt_one_17 : H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) < 1 := by
    have := valuation_const_strict H 0 ρ t0 1 (by rw [norm_one]; exact h_last_4.trans_le (min_le_left _ _))
    rwa [map_one, map_one] at this
  have t0_bound : H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) :=
    valuation_const_strict H 0 ρ _ _ (h_last_4.trans_le (min_le_right _ _))
  obtain ⟨P, Q, hPQ⟩ := H.dense 0 ρ hρ g (cg * t0) (mul_ne_zero h_cg_j_nonneg height_of_finite_family_nonneg)
  rw [map_mul, map_mul, ← alg_elem_in_bot_over_alg_closed] at hPQ
  obtain ⟨r, hr⟩ : ∃ r : F, r = aeval z P / aeval z Q := ⟨_, rfl⟩
  rw [← hr] at hPQ
  have hlt : H.v 0 ρ (g - r) < H.v 0 ρ g :=
    hPQ.trans (by simpa using mul_lt_mul_of_pos_left h_val_lt_one_17 (zero_lt_iff.2 hg0))
  have place_log_norm_eq : H.v 0 ρ r = H.v 0 ρ g := by
    have e : r = g - (g - r) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ hlt]
  have hr0 : r ≠ 0 := fun h0 => hg0 (by rw [← place_log_norm_eq, h0, map_zero])
  have hPz : aeval z P ≠ 0 := fun h0 => hr0 (by rw [hr, h0, zero_div])
  have hQz : aeval z Q ≠ 0 := fun h0 => hr0 (by rw [hr, h0, div_zero])
  obtain ⟨β, hβ⟩ : ∃ β : F, β = g / r - 1 := ⟨_, rfl⟩
  have beta_is_root : β * r = g - r := by
    rw [hβ]
    field_simp
  have h_bound_g2_j : H.v 0 ρ β < H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) := by
    rw [← beta_is_root, map_mul, ← place_log_norm_eq, mul_comm (H.v 0 ρ r)] at hPQ
    exact lt_of_mul_lt_mul_right' hPQ
  have one_le_exp_beta : H.v 0 ρ β < 1 := h_bound_g2_j.trans h_val_lt_one_17
  have h_beta_in_span : H.v 0 ρ β < H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) := h_bound_g2_j.trans t0_bound
  have h_v_zero_eq_one : H.v 0 ρ (1 + β) = 1 := hv1 β one_le_exp_beta
  have h1b : 1 + β = g / r := by
    rw [hβ]
    ring
  have h_approx_bound_6 : H.v 0 ρ (aeval z P * aeval z vandermonde_and_nonvanishing / (aeval z Q * aeval z P0) - 1) < 1 := by
    have e : aeval z P * aeval z vandermonde_and_nonvanishing / (aeval z Q * aeval z P0) - 1 =
        ((g * aeval z vandermonde_and_nonvanishing / aeval z P0 - 1) - β) / (1 + β) := by
      rw [h1b, hβ, hr]
      field_simp
      ring
    rw [e, map_div₀, h_v_zero_eq_one, div_one]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs one_le_exp_beta)
  have hτ' : m ≠ τ := fun h0 => hτ (by rw [h0])
  obtain ⟨h_log_height_nonneg_3, h_witness_32⟩ := wronskian_valuation_log_bound H ρ hρ P0 vandermonde_and_nonvanishing P Q k k' hP hQ hPz hQz h_approx_bound_6 τ (hm ▸ hτ')
  rw [← hm] at h_witness_32
  obtain ⟨continuous_x, h_analytic_at_2⟩ : ∃ continuous_x : F, continuous_x = aeval z (X * derivative P * Q - X * derivative Q * P) /
      (aeval z P * aeval z Q) := ⟨_, rfl⟩
  rw [← h_analytic_at_2] at h_log_height_nonneg_3 h_witness_32
  have hXm : H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) ≤
      H.v 0 ρ (continuous_x - algebraMap (PadicAlgCl p) F τ) := by
    rw [le_iff_unit_le_for_val_zero (cons_le_sum_pairs _ (hι _ h_degree_bound_2)) (cons_le_sum_pairs _ h_log_height_nonneg_3) (H.real _ _ _) (H.real _ _ _), H.norm]
    exact h_witness_32
  have result_component : H.v 0 ρ (algebraMap (PadicAlgCl p) F τ) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) :=
    valuation_const_monotone H 0 ρ _ _ (by rw [hmt]; exact le_max_right _ _)
  have h_idempotent_eq : H.v 0 ρ continuous_x ≤ H.v 0 ρ (continuous_x - algebraMap (PadicAlgCl p) F τ) := by
    calc H.v 0 ρ continuous_x = H.v 0 ρ ((continuous_x - algebraMap (PadicAlgCl p) F τ) +
          algebraMap (PadicAlgCl p) F τ) := by rw [sub_add_cancel]
      _ ≤ max (H.v 0 ρ (continuous_x - algebraMap (PadicAlgCl p) F τ))
          (H.v 0 ρ (algebraMap (PadicAlgCl p) F τ)) := Valuation.map_add _ _ _
      _ ≤ _ := max_le le_rfl (result_component.trans hXm)
  have norm_quotient_ge_one : D r / r = algebraMap (PadicAlgCl p) F kappa_witness * (1 + ε) * continuous_x := by
    rw [hr, h_analytic_at_2, Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval, hDz]
    simp only [smul_eq_mul, map_sub, map_mul, aeval_X]
    field_simp
  have hg' : g = r * (1 + β) := by
    rw [h1b]
    field_simp
  have one_add_beta_ne_zero : (1 : F) + β ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h_v_zero_eq_one
    exact zero_ne_one h_v_zero_eq_one
  have h_valuation_bound_7 : D g / g = D r / r + D β / (1 + β) := by
    rw [hg', Derivation.leibniz, map_add, Derivation.map_one_eq_zero, zero_add, smul_eq_mul,
      smul_eq_mul]
    field_simp
    ring
  have hE : D g / g - algebraMap (PadicAlgCl p) F (kappa_witness * τ) =
      algebraMap (PadicAlgCl p) F kappa_witness * (continuous_x - algebraMap (PadicAlgCl p) F τ) +
        (algebraMap (PadicAlgCl p) F kappa_witness * ε * continuous_x + D β / (1 + β)) := by
    rw [h_valuation_bound_7, norm_quotient_ge_one, map_mul]
    ring
  have v_ne_zero : H.v 0 ρ (continuous_x - algebraMap (PadicAlgCl p) F τ) ≠ 0 := cons_le_sum_pairs _ h_log_height_nonneg_3
  have h_extra_bound_3 : 0 < H.v 0 ρ (algebraMap (PadicAlgCl p) F kappa_witness) := zero_lt_iff.2 (cons_le_sum_pairs _ h_card_le)
  have hR1 : H.v 0 ρ (algebraMap (PadicAlgCl p) F kappa_witness * ε * continuous_x) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F kappa_witness * (continuous_x - algebraMap (PadicAlgCl p) F τ)) := by
    rw [map_mul, map_mul, map_mul, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ h_extra_bound_3
    calc H.v 0 ρ ε * H.v 0 ρ continuous_x ≤ H.v 0 ρ ε * H.v 0 ρ (continuous_x - algebraMap (PadicAlgCl p) F τ) :=
          mul_le_mul_of_nonneg_left h_idempotent_eq zero_le'
      _ < 1 * H.v 0 ρ (continuous_x - algebraMap (PadicAlgCl p) F τ) :=
          mul_lt_mul_of_pos_right epsilon_minus_one_mem (zero_lt_iff.2 v_ne_zero)
      _ = _ := one_mul _
  have valuation_compat : H.v 0 ρ (D β / (1 + β)) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F kappa_witness * (continuous_x - algebraMap (PadicAlgCl p) F τ)) := by
    rw [map_div₀, h_v_zero_eq_one, div_one, map_mul]
    have hlip := H.realized_L_lipschitz 0 ρ hρ β
    rw [map_mul, eval_mul_decomp] at hlip
    have h_scaled_variance : 0 < H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := zero_lt_iff.2 (cons_le_sum_pairs _ (hι _ h_delta_bound_4))
    refine lt_of_mul_lt_mul_right' (a := H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ)) ?_
    refine lt_of_le_of_lt hlip ?_
    rw [← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ h_scaled_variance
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (h_beta_in_span.trans_le hXm) h_extra_bound_3
  have hR : H.v 0 ρ (algebraMap (PadicAlgCl p) F kappa_witness * ε * continuous_x + D β / (1 + β)) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F kappa_witness * (continuous_x - algebraMap (PadicAlgCl p) F τ)) :=
    lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hR1 valuation_compat)
  have h_theta_transformations : H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (kappa_witness * τ)) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F kappa_witness * (continuous_x - algebraMap (PadicAlgCl p) F τ)) := by
    rw [hE, Valuation.map_add_eq_of_lt_left _ hR]
  have h_e_eq_zero : D g / g - algebraMap (PadicAlgCl p) F (kappa_witness * τ) ≠ 0 := fun h0 => by
    rw [h0, map_zero, map_mul] at h_theta_transformations
    exact mul_ne_zero (cons_le_sum_pairs _ h_card_le) v_ne_zero h_theta_transformations.symm
  refine ⟨h_e_eq_zero, ?_⟩
  have hfin : H.v 0 ρ (algebraMap (PadicAlgCl p) F (kappa_witness * (m - τ))) ≤
      H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (kappa_witness * τ)) := by
    rw [h_theta_transformations, map_mul, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_left hXm zero_le'
  rw [le_iff_unit_le_for_val_zero (cons_le_sum_pairs _ (hι _ (mul_ne_zero h_nonneg_expression h_degree_bound_2))) (cons_le_sum_pairs _ h_e_eq_zero) (H.real _ _ _)
    (H.real _ _ _), H.norm, norm_mul, hmt] at hfin
  exact hfin

theorem padic_norm_of_prime (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  simp

theorem pow_lt_iff_log_lt (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    t ^ q.den < (p : ℝ) ^ q.num ↔ Real.log t < q * Real.log p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (pow_pos ht _) (zpow_pos hp _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem pow_gt_iff_log_gt (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    (p : ℝ) ^ q.num < t ^ q.den ↔ q * Real.log p < Real.log t := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (zpow_pos hp _) (pow_pos ht _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, div_lt_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem padic_norm_dense (p : ℕ) [Fact p.Prime] (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    ∃ ρ : PadicAlgCl p, x < ‖ρ‖ ∧ ‖ρ‖ < y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ring_equiv_mul_div_identity : 0 < Real.log p := Real.log_pos hp1
  have hy : 0 < y := hx.trans hxy
  obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right ring_equiv_mul_div_identity).2 (Real.log_lt_log hx hxy))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (((p : PadicAlgCl p)⁻¹) ^ q.num) q.den_pos
  have hnorm : ‖ρ‖ ^ q.den = (p : ℝ) ^ q.num := by
    rw [← norm_pow, hρ, norm_zpow, norm_inv, padic_norm_of_prime, inv_inv]
  refine ⟨ρ, lt_of_pow_lt_pow_left₀ q.den (norm_nonneg _) ?_,
    lt_of_pow_lt_pow_left₀ q.den hy.le ?_⟩
  · rw [hnorm, pow_lt_iff_log_lt p q x hx]
    exact (div_lt_iff₀ ring_equiv_mul_div_identity).1 integral_valued_implies_bounded_denominator
  · rw [hnorm, pow_gt_iff_log_gt p q y hy]
    exact (lt_div_iff₀ ring_equiv_mul_div_identity).1 norm_inv_two_rat_le_one

theorem power_factor_ratio (x r s : ℝ) (hs : s ≠ 0) (n : ℕ) :
    x * r ^ n = x * s ^ n * (r / s) ^ n := by
  rw [div_pow]
  field_simp

theorem weighted_degree_locally_constant {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) (s : ℝ)
    (hs : 0 < s) : ∃ ε : ℝ, 0 < ε ∧ ε < s ∧ ∃ k k₂ : ℕ,
      (∀ r, s < r → r < s + ε → strict_dominant_coeff_at_k P r k) ∧
      (∀ r, s - ε < r → r < s → strict_dominant_coeff_at_k P r k₂) := by
  classical
  set f : ℕ → ℝ → ℝ := fun n r => ‖P.coeff n‖ * r ^ n with hf
  have kernel_nonzero_3 : P.support.Nonempty := Polynomial.nonempty_support_iff.mpr hP
  set M := P.support.sup' kernel_nonzero_3 (fun n => f n s) with hM
  set algebraic_structure_data_centralizer_adjoin_approximation := P.support.filter (fun n => f n s = M) with h_eval_eq_zero
  have centralizer_nonempty : algebraic_structure_data_centralizer_adjoin_approximation.Nonempty := by
    obtain ⟨n, hn, hm_root⟩ := Finset.exists_mem_eq_sup' kernel_nonzero_3 (fun n => f n s)
    exact ⟨n, Finset.mem_filter.mpr ⟨hn, hm_root.symm⟩⟩
  set k := algebraic_structure_data_centralizer_adjoin_approximation.max' centralizer_nonempty with k_def
  set k₂ := algebraic_structure_data_centralizer_adjoin_approximation.min' centralizer_nonempty with h_k2_def
  have k_in_set : k ∈ algebraic_structure_data_centralizer_adjoin_approximation := Finset.max'_mem _ _
  have h_min_mem : k₂ ∈ algebraic_structure_data_centralizer_adjoin_approximation := Finset.min'_mem _ _
  have h_local_property : k ∈ P.support := (Finset.mem_filter.mp k_in_set).1
  have h_k2_in_support : k₂ ∈ P.support := (Finset.mem_filter.mp h_min_mem).1
  have h_degree_bound_14 : f k s = M := (Finset.mem_filter.mp k_in_set).2
  have f_k2_s_eq_m : f k₂ s = M := (Finset.mem_filter.mp h_min_mem).2
  have hle : ∀ n ∈ P.support, f n s ≤ M := fun n hn => Finset.le_sup' (fun n => f n s) hn
  have hpos : ∀ n ∈ P.support, ∀ r : ℝ, 0 < r → 0 < f n r := by
    intro n hn r hr
    have hc : P.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
    exact mul_pos (norm_pos_iff.mpr hc) (pow_pos hr n)
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ n, n ∉ P.support → ∀ r, f n r = 0 := by
    intro n hn r
    simp [hf, Polynomial.notMem_support_iff.mp hn]
  have m_pos_x : 0 < M := h_degree_bound_14 ▸ hpos k h_local_property s hs
  have hcont : ∀ n, Continuous (f n) := fun n => continuous_const.mul (continuous_pow n)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ r in nhds s, ∀ n ∈ P.support.filter (fun n => f n s < M),
      f n r < f k r ∧ f n r < f k₂ r := by
    rw [Filter.eventually_all_finset]
    intro n hn
    have hlt : f n s < M := (Finset.mem_filter.mp hn).2
    exact ((hcont n).continuousAt.eventually_lt (hcont k).continuousAt (by rw [h_degree_bound_14]; exact hlt)).and
      ((hcont n).continuousAt.eventually_lt (hcont k₂).continuousAt (by rw [f_k2_s_eq_m]; exact hlt))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp homogeneous_form_eval_diophantine_approximation_main_2
  have hs0 : s ≠ 0 := hs.ne'
  refine ⟨min δ (s / 2), lt_min hδ (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith),
    k, k₂, ?_, ?_⟩
  · intro r hr1 norm_inv_two_real_le_one n hnk
    show f n r < f k r
    have hr0 : 0 < r := by linarith
    have hdist : dist r s < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left δ (s / 2)]
    by_cases hn : n ∈ P.support
    · by_cases hm_root : f n s = M
      · have n_le_h_times_k : n < k := lt_of_le_of_ne
          (Finset.le_max' algebraic_structure_data_centralizer_adjoin_approximation n (Finset.mem_filter.mpr ⟨hn, hm_root⟩)) hnk
        have h1 : 1 < r / s := (one_lt_div hs).mpr hr1
        have e1 := power_factor_ratio ‖P.coeff n‖ r s hs0 n
        have e2 := power_factor_ratio ‖P.coeff k‖ r s hs0 k
        change f n r = f n s * (r / s) ^ n at e1
        change f k r = f k s * (r / s) ^ k at e2
        rw [e1, e2, hm_root, h_degree_bound_14]
        exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ h1 n_le_h_times_k) m_pos_x
      · have hlt : f n s < M := lt_of_le_of_ne (hle n hn) hm_root
        exact (hball hdist n (Finset.mem_filter.mpr ⟨hn, hlt⟩)).1
    · rw [house_zero_eq_zero_house_function_and_theta_polynomials n hn r]
      exact hpos k h_local_property r hr0
  · intro r hr1 norm_inv_two_real_le_one n hnk
    show f n r < f k₂ r
    have hr0 : 0 < r := by linarith [min_le_right δ (s / 2)]
    have hdist : dist r s < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left δ (s / 2)]
    by_cases hn : n ∈ P.support
    · by_cases hm_root : f n s = M
      · have n_le_h_times_k : k₂ < n := lt_of_le_of_ne
          (Finset.min'_le algebraic_structure_data_centralizer_adjoin_approximation n (Finset.mem_filter.mpr ⟨hn, hm_root⟩)) (Ne.symm hnk)
        have h0 : 0 < r / s := div_pos hr0 hs
        have h1 : r / s < 1 := (div_lt_one hs).mpr norm_inv_two_real_le_one
        have e1 := power_factor_ratio ‖P.coeff n‖ r s hs0 n
        have e2 := power_factor_ratio ‖P.coeff k₂‖ r s hs0 k₂
        change f n r = f n s * (r / s) ^ n at e1
        change f k₂ r = f k₂ s * (r / s) ^ k₂ at e2
        rw [e1, e2, hm_root, f_k2_s_eq_m]
        exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ h0 h1 n_le_h_times_k) m_pos_x
      · have hlt : f n s < M := lt_of_le_of_ne (hle n hn) hm_root
        exact (hball hdist n (Finset.mem_filter.mpr ⟨hn, hlt⟩)).2
    · rw [house_zero_eq_zero_house_function_and_theta_polynomials n hn r]
      exact hpos k₂ h_k2_in_support r hr0

theorem log_val_mul_polynomial_coefficient_dominance {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : log_cubed_bound (γ * δ) = log_cubed_bound γ + log_cubed_bound δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  rw [← WithZero.coe_mul]
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem aeval_ratio_close_to_one_nonzero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (z g : F) (P0 vandermonde_and_nonvanishing : (PadicAlgCl p)[X])
    (hs : v (g * aeval z vandermonde_and_nonvanishing / aeval z P0 - 1) < 1) : aeval z P0 ≠ 0 ∧ aeval z vandermonde_and_nonvanishing ≠ 0 := by
  constructor
  · intro h
    rw [h, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at hs
    exact lt_irrefl _ hs
  · intro h
    rw [h, mul_zero, zero_div, zero_sub, Valuation.map_neg, Valuation.map_one] at hs
    exact lt_irrefl _ hs

theorem germ_val_of_polynomial_coeff {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    (ρ : PadicAlgCl p) (hρ : good_sequence_properties c 0 ρ) (P : (PadicAlgCl p)[X]) (k : ℕ)
    (hP : strict_dominant_coeff_at_k P ‖ρ‖ k) :
    aeval z P ≠ 0 ∧ log_cubed_bound (H.v 0 ρ (aeval z P)) = Real.log ‖P.coeff k‖ + k * Real.log ‖ρ‖ := by
  have h_delta_bound_4 : ρ ≠ 0 := hρ.2.1
  have hk : P.coeff k ≠ 0 := by
    intro h0
    have h1 := hP (k + 1) (by omega)
    rw [h0, norm_zero, zero_mul] at h1
    exact (not_lt.2 (by positivity)) h1
  have hak : P.coeff k * ρ ^ k ≠ 0 := mul_ne_zero hk (pow_ne_zero _ h_delta_bound_4)
  obtain ⟨hle, n, hn⟩ := valuation_of_polynomial_eval_min_attained H ρ hρ P
  have h_val_lt_one_5 : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff k * ρ ^ k)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hak)
  have hnk : n = k := by
    by_contra kernel_nonzero_3
    have h1 := hle k
    rw [hn] at h1
    have han : P.coeff n * ρ ^ n ≠ 0 := by
      intro h0
      rw [h0, map_zero, Valuation.map_zero] at h1
      exact h_val_lt_one_5 (le_antisymm h1 zero_le')
    have v_none_eq_x : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 han)
    rw [le_iff_unit_le_for_val_zero h_val_lt_one_5 v_none_eq_x (H.real _ _ _) (H.real _ _ _), H.norm, H.norm,
      Real.log_le_log_iff (norm_pos_iff.2 hak) (norm_pos_iff.2 han), norm_mul, norm_mul,
      norm_pow, norm_pow] at h1
    exact absurd (hP n kernel_nonzero_3) (not_lt.2 h1)
  subst hnk
  refine ⟨fun h0 => h_val_lt_one_5 (by rw [← hn, h0, Valuation.map_zero]), ?_⟩
  rw [hn, H.norm, norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 hk)
    (pow_ne_zero _ (norm_ne_zero_iff.2 h_delta_bound_4)), Real.log_pow]

theorem germ_val_of_ratio_polynomials {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    (ρ : PadicAlgCl p) (hρ : good_sequence_properties c 0 ρ) (g : F) (P0 vandermonde_and_nonvanishing : (PadicAlgCl p)[X])
    (hs : H.v 0 ρ (g * aeval z vandermonde_and_nonvanishing / aeval z P0 - 1) < 1) (k k' : ℕ)
    (hP : strict_dominant_coeff_at_k P0 ‖ρ‖ k) (hQ : strict_dominant_coeff_at_k vandermonde_and_nonvanishing ‖ρ‖ k') :
    log_cubed_bound (H.v 0 ρ g) = Real.log ‖P0.coeff k‖ - Real.log ‖vandermonde_and_nonvanishing.coeff k'‖ +
      ((k : ℝ) - k') * Real.log ‖ρ‖ := by
  obtain ⟨hP0, hPl⟩ := germ_val_of_polynomial_coeff H ρ hρ P0 k hP
  obtain ⟨h_log_height_nonneg_2, hQl⟩ := germ_val_of_polynomial_coeff H ρ hρ vandermonde_and_nonvanishing k' hQ
  have h1 : H.v 0 ρ (g * aeval z vandermonde_and_nonvanishing / aeval z P0) = 1 := by
    have h2 := Valuation.map_eq_of_sub_lt (H.v 0 ρ) (x := 1)
      (y := g * aeval z vandermonde_and_nonvanishing / aeval z P0) (by rw [Valuation.map_one]; exact hs)
    rwa [Valuation.map_one] at h2
  have neg_j_matrix_linear_form : H.v 0 ρ (aeval z P0) ≠ 0 := (Valuation.ne_zero_iff _).2 hP0
  have h_zmod2 : H.v 0 ρ (aeval z vandermonde_and_nonvanishing) ≠ 0 := (Valuation.ne_zero_iff _).2 h_log_height_nonneg_2
  rw [map_div₀, map_mul, div_eq_one_iff_eq neg_j_matrix_linear_form] at h1
  have injective_power_product : H.v 0 ρ g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact neg_j_matrix_linear_form h1.symm
  have h3 := congrArg log_cubed_bound h1
  rw [log_val_mul_polynomial_coefficient_dominance injective_power_product h_zmod2] at h3
  rw [hPl] at h3
  rw [hQl] at h3
  linarith

theorem exists_good_rho_with_degree_bounds {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (hc1 : ‖c‖ < 1) (b : Bool)
    (hb : b = false → c ≠ 0) (P0 vandermonde_and_nonvanishing : (PadicAlgCl p)[X]) (hP : P0 ≠ 0) (hQ : vandermonde_and_nonvanishing ≠ 0) :
    ∃ k k' : ℕ, ∀ θ : ℝ, θ < 1 → ∃ ρ : PadicAlgCl p, good_sequence_properties c 0 ρ ∧
      θ < ‖if b then ρ else c / ρ‖ ∧ ‖if b then ρ else c / ρ‖ < 1 ∧
      strict_dominant_coeff_at_k P0 ‖ρ‖ k ∧ strict_dominant_coeff_at_k vandermonde_and_nonvanishing ‖ρ‖ k' := by
  cases b
  · have hc : c ≠ 0 := hb rfl
    have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
    obtain ⟨h_radius, he1, -, product_le_c_m_sq_both_le_m, -, from_membership, -⟩ := weighted_degree_locally_constant P0 hP ‖c‖ hc0
    obtain ⟨h_eps_prop, e2_intertwining, -, product_le_c_m_sq_one_le_cm, -, transfer_prop_a, -⟩ := weighted_degree_locally_constant vandermonde_and_nonvanishing hQ ‖c‖ hc0
    refine ⟨product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, fun θ hθ => ?_⟩
    have h_coeff_zero_2 : (0 : ℝ) < max θ (1 / 2) := lt_max_of_lt_right (by norm_num)
    have h_theta_degree : max θ (1 / 2) < 1 := max_lt hθ (by norm_num)
    have h_cont_diff_3 : ‖c‖ < ‖c‖ / max θ (1 / 2) := by
      rw [lt_div_iff₀ h_coeff_zero_2]
      nlinarith
    have hy : ‖c‖ < min (min (‖c‖ + h_radius) (‖c‖ + h_eps_prop)) (min 1 (‖c‖ / max θ (1 / 2))) :=
      lt_min (lt_min (by linarith) (by linarith)) (lt_min hc1 h_cont_diff_3)
    obtain ⟨ρ, h1, h2⟩ := padic_norm_dense p ‖c‖ _ hc0 hy
    simp only [lt_min_iff] at h2
    obtain ⟨⟨ha, hb'⟩, h_coeff_eq_9, h_rho_lower_bound⟩ := h2
    have h_delta_bound_4 : 0 < ‖ρ‖ := hc0.trans h1
    refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 h_delta_bound_4, h_coeff_eq_9, ?_⟩, ?_, ?_, from_membership _ h1 ha, transfer_prop_a _ h1 hb'⟩
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      exact h1
    · simp only [Bool.false_eq_true, if_false, norm_div]
      rw [lt_div_iff₀ h_delta_bound_4]
      rw [lt_div_iff₀ h_coeff_zero_2] at h_rho_lower_bound
      nlinarith [le_max_left θ (1 / 2)]
    · simp only [Bool.false_eq_true, if_false, norm_div]
      rw [div_lt_one h_delta_bound_4]
      exact h1
  · obtain ⟨h_radius, he1, one_lt_e, -, product_le_c_m_sq_both_le_m, -, from_membership⟩ := weighted_degree_locally_constant P0 hP 1 one_pos
    obtain ⟨h_eps_prop, e2_intertwining, valuation_witness, -, product_le_c_m_sq_one_le_cm, -, transfer_prop_a⟩ := weighted_degree_locally_constant vandermonde_and_nonvanishing hQ 1 one_pos
    refine ⟨product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, fun θ hθ => ?_⟩
    have hx0 : (0 : ℝ) < max (max θ ‖c‖) (max (1 - h_radius) (1 - h_eps_prop)) :=
      lt_max_of_lt_right (lt_max_of_lt_left (by linarith))
    have hx1 : max (max θ ‖c‖) (max (1 - h_radius) (1 - h_eps_prop)) < 1 :=
      max_lt (max_lt hθ hc1) (max_lt (by linarith) (by linarith))
    obtain ⟨ρ, h1, h2⟩ := padic_norm_dense p _ 1 hx0 hx1
    rw [max_lt_iff, max_lt_iff, max_lt_iff] at h1
    obtain ⟨⟨h_theta_rho_pos, h_rho_lower_bound⟩, ha, hb'⟩ := h1
    have h_delta_bound_4 : 0 < ‖ρ‖ := (norm_nonneg c).trans_lt h_rho_lower_bound
    refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 h_delta_bound_4, h2, ?_⟩, ?_, ?_,
      from_membership _ (by linarith) h2, transfer_prop_a _ (by linarith) h2⟩
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      exact h_rho_lower_bound
    · simpa using h_theta_rho_pos
    · simpa using h2

theorem germ_val_lower_bound_from_degree {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : extended_valuation_family l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g : F) (hg : g ≠ 0) (P0 vandermonde_and_nonvanishing : (PadicAlgCl p)[X])
    (hs : ∀ ρ, good_sequence_properties c 0 ρ → H.v 0 ρ (g * aeval z vandermonde_and_nonvanishing / aeval z P0 - 1) < 1) (x : F)
    (q : ℤ → Prop) (L : ℤ → ℝ)
    (hL : ∀ ρ, good_sequence_properties c 0 ρ → ∀ k k' : ℕ, strict_dominant_coeff_at_k P0 ‖ρ‖ k → strict_dominant_coeff_at_k vandermonde_and_nonvanishing ‖ρ‖ k' →
      q ((k : ℤ) - k') → x ≠ 0 ∧ L ((k : ℤ) - k') ≤ log_cubed_bound (H.v 0 ρ x))
    (hq : q (if b then valuation_int_part (w g) else -valuation_int_part (w g))) :
    x ≠ 0 ∧ L (if b then valuation_int_part (w g) else -valuation_int_part (w g)) ≤ log_cubed_bound (w x) := by
  classical
  have hc1 : ‖c‖ < 1 := H.thin
  obtain ⟨product_triple_homomorphism, h_delta_bound_4⟩ : ∃ ρ : PadicAlgCl p, good_sequence_properties c 0 ρ := by
    obtain ⟨ρ, h1, h2⟩ := padic_norm_dense p (max ‖c‖ (1 / 2)) 1 (lt_max_of_lt_right (by norm_num))
      (max_lt hc1 (by norm_num))
    rw [max_lt_iff] at h1
    refine ⟨ρ, Or.inr rfl, norm_pos_iff.1 (by linarith [h1.2]), h2, ?_⟩
    rw [norm_zero, max_eq_right (norm_nonneg _)]
    exact h1.1
  obtain ⟨aeval_nonzero_2, h_aeval_nonzero⟩ := aeval_ratio_close_to_one_nonzero (H.v 0 product_triple_homomorphism) z g P0 vandermonde_and_nonvanishing (hs product_triple_homomorphism h_delta_bound_4)
  have hP0 : P0 ≠ 0 := fun h => aeval_nonzero_2 (by rw [h, map_zero])
  have h_log_height_nonneg_2 : vandermonde_and_nonvanishing ≠ 0 := fun h => h_aeval_nonzero (by rw [h, map_zero])
  obtain ⟨k, k', delta_bound_hypothesis⟩ := exists_good_rho_with_degree_bounds c hc1 b hw.1 P0 vandermonde_and_nonvanishing hP0 h_log_height_nonneg_2
  obtain ⟨r, hr1, place_log_norm_eq⟩ := hw.2 g hg
  obtain ⟨product_triple_le, hA1, he1, one_lt_e, hP1, h_q_plus_one_bound⟩ := delta_bound_hypothesis r hr1
  obtain ⟨rho_eq_s_on_G2, hA2, e2_intertwining, valuation_witness, hP2, card_lower_bound⟩ := delta_bound_hypothesis _ one_lt_e
  have wronskian_valuation_bounds := place_log_norm_eq product_triple_le hA1 he1
  have G2 := place_log_norm_eq rho_eq_s_on_G2 hA2 (he1.trans e2_intertwining)
  have L1 := germ_val_of_ratio_polynomials H.tovaluation_family_structure product_triple_le hA1 g P0 vandermonde_and_nonvanishing (hs product_triple_le hA1) k k' hP1 h_q_plus_one_bound
  have L2 := germ_val_of_ratio_polynomials H.tovaluation_family_structure rho_eq_s_on_G2 hA2 g P0 vandermonde_and_nonvanishing (hs rho_eq_s_on_G2 hA2) k k' hP2 card_lower_bound
  have eventually_near_zero_2 : ((k : ℤ) - k') = (if b then valuation_int_part (w g) else -valuation_int_part (w g)) := by
    have hp1 : 0 < ‖product_triple_le‖ := norm_pos_iff.2 hA1.2.1
    have hp2 : 0 < ‖rho_eq_s_on_G2‖ := norm_pos_iff.2 hA2.2.1
    cases b
    · have hc : c ≠ 0 := hw.1 rfl
      simp only [Bool.false_eq_true, if_false, norm_div] at wronskian_valuation_bounds G2 e2_intertwining ⊢
      rw [Real.log_div (norm_ne_zero_iff.2 hc) hp1.ne'] at wronskian_valuation_bounds
      rw [Real.log_div (norm_ne_zero_iff.2 hc) hp2.ne'] at G2
      have hlt : ‖rho_eq_s_on_G2‖ < ‖product_triple_le‖ := by
        rwa [div_lt_div_iff_of_pos_left (norm_pos_iff.2 hc) hp1 hp2] at e2_intertwining
      have hl : Real.log ‖rho_eq_s_on_G2‖ < Real.log ‖product_triple_le‖ := Real.log_lt_log hp2 hlt
      have h0 : ((k : ℝ) - k' + valuation_int_part (w g)) * (Real.log ‖product_triple_le‖ - Real.log ‖rho_eq_s_on_G2‖) = 0 := by
        linear_combination (wronskian_valuation_bounds - L1) - (G2 - L2)
      rcases mul_eq_zero.1 h0 with h | h
      · exact_mod_cast (by linarith : ((k : ℝ) - k') = -(valuation_int_part (w g) : ℝ))
      · linarith
    · simp only [if_true] at wronskian_valuation_bounds G2 e2_intertwining ⊢
      have hl : Real.log ‖product_triple_le‖ < Real.log ‖rho_eq_s_on_G2‖ := Real.log_lt_log hp1 e2_intertwining
      have h0 : ((k : ℝ) - k' - valuation_int_part (w g)) * (Real.log ‖product_triple_le‖ - Real.log ‖rho_eq_s_on_G2‖) = 0 := by
        linear_combination (wronskian_valuation_bounds - L1) - (G2 - L2)
      rcases mul_eq_zero.1 h0 with h | h
      · exact_mod_cast (by linarith : ((k : ℝ) - k') = (valuation_int_part (w g) : ℝ))
      · linarith
  have hq' : q ((k : ℤ) - k') := by rw [eventually_near_zero_2]; exact hq
  have hx0 : x ≠ 0 := (hL product_triple_le hA1 k k' hP1 h_q_plus_one_bound hq').1
  refine ⟨hx0, ?_⟩
  rw [← eventually_near_zero_2]
  obtain ⟨rho_x_equals_T, h_bound_57, h_rho_bound⟩ := hw.2 x hx0
  by_contra hlt
  push_neg at hlt
  set B : ℝ := (valuation_int_part (w x) : ℝ) with hB
  set δ : ℝ := L ((k : ℤ) - k') - log_cubed_bound (w x) with hδ
  have h_delta_nonneg : 0 < δ := by rw [hδ]; linarith
  have hB1 : 0 < |B| + 1 := by positivity
  have exp_nilpotent_intertiner : Real.exp (-(δ / (|B| + 1))) < 1 :=
    Real.exp_lt_one_iff.2 (by rw [neg_lt_zero]; positivity)
  obtain ⟨ρ, hA, he, coroot_commutes_with_other_e, hP, hQ⟩ := delta_bound_hypothesis (max rho_x_equals_T (Real.exp (-(δ / (|B| + 1)))))
    (max_lt h_bound_57 exp_nilpotent_intertiner)
  rw [max_lt_iff] at he
  have h_exp_pos : 0 < ‖if b then ρ else c / ρ‖ := (Real.exp_pos _).trans he.2
  have h_log_nonneg_9 : Real.log ‖if b then ρ else c / ρ‖ < 0 := Real.log_neg h_exp_pos coroot_commutes_with_other_e
  have h_log_nonneg_4 : -(δ / (|B| + 1)) < Real.log ‖if b then ρ else c / ρ‖ :=
    (Real.lt_log_iff_exp_lt h_exp_pos).2 he.2
  have scaled_denominator_result := h_rho_bound ρ hA he.1
  have l_x_prime_eq := (hL ρ hA k k' hP hQ hq').2
  rw [scaled_denominator_result] at l_x_prime_eq
  have h1 : B * Real.log ‖if b then ρ else c / ρ‖ ≤
      |B| * (-Real.log ‖if b then ρ else c / ρ‖) := by
    rw [← abs_of_neg h_log_nonneg_9, ← abs_mul]
    exact le_abs_self _
  have h2 : |B| * (-Real.log ‖if b then ρ else c / ρ‖) ≤ |B| * (δ / (|B| + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h3 : |B| * (δ / (|B| + 1)) < δ := by
    rw [mul_div_assoc', div_lt_iff₀ hB1]
    nlinarith [abs_nonneg B]
  have h4 : L ((k : ℤ) - k') ≤ log_cubed_bound (w x) + B * Real.log ‖if b then ρ else c / ρ‖ := by
    rw [hB]; exact l_x_prime_eq
  linarith

theorem valuation_of_algebra_map_eq_log_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : extended_valuation_family l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (hc : ∀ t : PadicAlgCl p, valuation_int_part (w (algebraMap (PadicAlgCl p) F t)) = 0) (t : PadicAlgCl p)
    (ht : t ≠ 0) : log_cubed_bound (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  have kernel_nonzero_3 : algebraMap (PadicAlgCl p) F t ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).2 ht
  obtain ⟨r, hr1, hρ⟩ := hw.2 _ kernel_nonzero_3
  have volume_real_thin_eq : ‖c‖ < 1 := H.thin
  have key : ∃ ρ : PadicAlgCl p, good_sequence_properties c 0 ρ ∧ r < ‖if b then ρ else c / ρ‖ := by
    cases b with
    | true =>
      obtain ⟨ρ, h1, h2⟩ := padic_norm_dense p (max (max r ‖c‖) (1 / 2)) 1
        (lt_max_of_lt_right (by norm_num)) (max_lt (max_lt hr1 volume_real_thin_eq) (by norm_num))
      have hh : (1 / 2 : ℝ) < ‖ρ‖ := lt_of_le_of_lt (le_max_right _ _) h1
      refine ⟨ρ, ⟨Or.inr rfl, ?_, h2, ?_⟩, ?_⟩
      · intro h0
        rw [h0, norm_zero] at hh
        linarith
      · rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h1
      · rw [if_pos rfl]
        exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h1
    | false =>
      have hc0 : c ≠ 0 := hw.1 rfl
      have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
      have floor_log_pos : 0 < max r ‖c‖ := lt_of_lt_of_le hcpos (le_max_right _ _)
      have hm1 : max r ‖c‖ < 1 := max_lt hr1 volume_real_thin_eq
      have hy : ‖c‖ < min 1 (‖c‖ / max r ‖c‖) :=
        lt_min volume_real_thin_eq (by rw [lt_div_iff₀ floor_log_pos]; nlinarith)
      obtain ⟨ρ, h1, h2⟩ := padic_norm_dense p ‖c‖ (min 1 (‖c‖ / max r ‖c‖)) hcpos hy
      have rho_pos : 0 < ‖ρ‖ := hcpos.trans h1
      refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 rho_pos, lt_of_lt_of_le h2 (min_le_left _ _), ?_⟩, ?_⟩
      · rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact h1
      · have h3 : ‖ρ‖ < ‖c‖ / max r ‖c‖ := lt_of_lt_of_le h2 (min_le_right _ _)
        rw [lt_div_iff₀ floor_log_pos] at h3
        rw [if_neg (by decide), norm_div, lt_div_iff₀ rho_pos]
        nlinarith [le_max_left r ‖c‖]
  obtain ⟨ρ, hA, hgt⟩ := key
  have h := hρ ρ hA hgt
  rw [H.norm, hc t] at h
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  linarith

end derivation_structure_something
theorem derivation_structure_something {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : full_covering_structure l D)
    (e : Σ x, (A.S x).Dir) (hc : A.c (A.mk_valuation_data_entropy_decomposition_determinant e).1 ≠ 0) : approximation_data_structure_inner_product_convergence (A.S e.1) e.2 := by
  classical
  obtain ⟨i, b, hib⟩ : ∃ i b, A.mk_valuation_data_entropy_decomposition_determinant e = (i, b) := ⟨_, _, rfl⟩
  have hci : A.c i ≠ 0 := by rw [hib] at hc; exact hc
  have hW : (A.H i).Germ b ((A.S e.1).w e.2) := by
    have h := (A.germ e).1
    rw [hib] at h
    exact h
  obtain ⟨kappa_witness, h_nonneg_expression, hst⟩ := A.nondegeneracy_valuation i
  have hst' : ∀ a ρ, good_sequence_properties (A.c i) a ρ → (A.H i).v a ρ
      (D (A.z i) / (algebraMap (PadicAlgCl p) F kappa_witness * A.z i) - 1) < 1 := by
    intro a ρ h
    have h1 := hst a ρ h
    rwa [if_neg hci] at h1
  have hconst : ∀ t : PadicAlgCl p, t ≠ 0 →
      log_cubed_bound ((A.S e.1).w e.2 (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ :=
    fun t ht => derivation_structure_something.valuation_of_algebra_map_eq_log_norm (A.H i) b _ hW (fun t => (A.S e.1).const e.2 t) t ht
  have hbound : ∀ g : F, g ≠ 0 → ∀ τ : PadicAlgCl p,
      ‖((valuation_int_part ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ≠ ‖τ‖ →
      D g / g - algebraMap (PadicAlgCl p) F (kappa_witness * τ) ≠ 0 ∧
      Real.log (‖kappa_witness‖ * max ‖((valuation_int_part ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ‖τ‖) ≤
        log_cubed_bound ((A.S e.1).w e.2 (D g / g - algebraMap (PadicAlgCl p) F (kappa_witness * τ))) := by
    intro g hg τ hτ
    obtain ⟨P0, vandermonde_and_nonvanishing, hs, -⟩ := (A.H i).split g hg
    have hn : ‖(((if b then valuation_int_part ((A.S e.1).w e.2 g) else -valuation_int_part ((A.S e.1).w e.2 g)) : ℤ) :
        PadicAlgCl p)‖ = ‖((valuation_int_part ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ := by
      split_ifs <;> simp
    have key := derivation_structure_something.germ_val_lower_bound_from_degree (A.H i) b _ hW g hg P0 vandermonde_and_nonvanishing (fun ρ hρ => hs 0 ρ hρ)
      (D g / g - algebraMap (PadicAlgCl p) F (kappa_witness * τ))
      (fun n : ℤ => ‖(n : PadicAlgCl p)‖ ≠ ‖τ‖)
      (fun n : ℤ => Real.log (‖kappa_witness‖ * max ‖(n : PadicAlgCl p)‖ ‖τ‖))
      (fun ρ hρ k k' hP hQ hq => derivation_structure_something.derivation_log_bound (A.H i).tovaluation_family_structure kappa_witness h_nonneg_expression hst' ρ hρ g hg
        P0 vandermonde_and_nonvanishing (hs 0 ρ hρ) k k' hP hQ τ hq)
      (by rw [hn]; exact hτ)
    beta_reduce at key
    rw [hn] at key
    exact key
  refine ⟨kappa_witness, h_nonneg_expression, fun g hg => ⟨?_, ?_⟩⟩
  · by_cases hm : valuation_int_part ((A.S e.1).w e.2 g) = 0
    · rw [hm]
      simp
    have minpoly_nat_degree_ne_zero : ((valuation_int_part ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) ≠ 0 := Int.cast_ne_zero.2 hm
    have h0 : ‖((valuation_int_part ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ≠ ‖(0 : PadicAlgCl p)‖ := by
      rw [norm_zero]
      exact norm_ne_zero_iff.2 minpoly_nat_degree_ne_zero
    obtain ⟨kernel_nonzero_3, hle⟩ := hbound g hg 0 h0
    simp only [mul_zero, map_zero, sub_zero, norm_zero] at kernel_nonzero_3 hle
    have e1 : ((valuation_int_part ((A.S e.1).w e.2 g) : ℤ) : F) * algebraMap (PadicAlgCl p) F kappa_witness =
        algebraMap (PadicAlgCl p) F (((valuation_int_part ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * kappa_witness) := by
      rw [map_mul, map_intCast]
    have main_conjunction_third_group_holds : ((valuation_int_part ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * kappa_witness ≠ 0 := mul_ne_zero minpoly_nat_degree_ne_zero h_nonneg_expression
    rw [e1, derivation_structure_something.derivation_val_le_iff_unit_le (A.S e.1) e.2
      ((_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).2 main_conjunction_third_group_holds) kernel_nonzero_3, hconst _ main_conjunction_third_group_holds, norm_mul]
    rw [max_eq_left (norm_nonneg _)] at hle
    rwa [mul_comm]
  · intro κ hκ
    have hκ' : κ ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.map_zero] at hκ
      exact absurd hκ (not_lt.2 zero_le)
    have comp_algebra_map : algebraMap (PadicAlgCl p) F κ ≠ 0 := (_root_.map_ne_zero _).2 hκ'
    have h_forall_z : ‖((valuation_int_part ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ = ‖κ / kappa_witness‖ := by
      by_contra kernel_nonzero_3
      obtain ⟨hx, hle⟩ := hbound g hg (κ / kappa_witness) kernel_nonzero_3
      rw [mul_div_cancel₀ _ h_nonneg_expression] at hx hle
      have hle' : (A.S e.1).base_valuation (algebraMap (PadicAlgCl p) F κ) ≤
          (A.S e.1).base_valuation (D g / g - algebraMap (PadicAlgCl p) F κ) := by
        rw [derivation_structure_something.derivation_val_le_iff_unit_le (A.S e.1) e.2 comp_algebra_map hx, hconst κ hκ']
        refine le_trans ?_ hle
        apply Real.log_le_log (norm_pos_iff.2 hκ')
        have h2 : ‖κ‖ = ‖kappa_witness‖ * ‖κ / kappa_witness‖ := by
          rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 h_nonneg_expression)]
        rw [h2]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
      exact absurd hκ (not_lt.2 hle')
    have minpoly_nat_degree_ne_zero : ((valuation_int_part ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) ≠ 0 := by
      intro h
      rw [h, norm_zero, eq_comm, norm_eq_zero] at h_forall_z
      exact div_ne_zero hκ' h_nonneg_expression h_forall_z
    have main_conjunction_third_group_holds : ((valuation_int_part ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * kappa_witness ≠ 0 := mul_ne_zero minpoly_nat_degree_ne_zero h_nonneg_expression
    have hnorm : ‖((valuation_int_part ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * kappa_witness‖ = ‖κ‖ := by
      rw [norm_mul, h_forall_z, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 h_nonneg_expression)]
    have e1 : ((valuation_int_part ((A.S e.1).w e.2 g) : ℤ) : F) * algebraMap (PadicAlgCl p) F kappa_witness =
        algebraMap (PadicAlgCl p) F (((valuation_int_part ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * kappa_witness) := by
      rw [map_mul, map_intCast]
    have hm0 : algebraMap (PadicAlgCl p) F (((valuation_int_part ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * kappa_witness)
        ≠ 0 := (_root_.map_ne_zero _).2 main_conjunction_third_group_holds
    rw [e1]
    apply le_antisymm
    · rw [derivation_structure_something.derivation_val_le_iff_unit_le (A.S e.1) e.2 hm0 comp_algebra_map, hconst _ main_conjunction_third_group_holds, hconst _ hκ', hnorm]
    · rw [derivation_structure_something.derivation_val_le_iff_unit_le (A.S e.1) e.2 comp_algebra_map hm0, hconst _ main_conjunction_third_group_holds, hconst _ hκ', hnorm]

theorem log_val_div_valuation_approximation_graph (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) : valuation_int_part (x / y) = valuation_int_part x - valuation_int_part y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_div]
  simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [toAdd_div]
  change -((Multiplicative.toAdd a).2 - (Multiplicative.toAdd b).2) =
    -(Multiplicative.toAdd a).2 - -(Multiplicative.toAdd b).2
  ring

theorem log_val_neg_for_large (x : Γ) (h0 : log_cubed_bound x = 0) (h1 : 1 < x) : valuation_int_part x < 0 := by
  have hx : x ≠ 0 := by rintro rfl; exact absurd h1 (by simp)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0
  simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one] at h1
  have h2 := Prod.Lex.lt_iff.mp h1
  change (Multiplicative.toAdd a).1 = 0 at h0
  change -(Multiplicative.toAdd a).2 < 0
  rcases h2 with h2 | ⟨_, h2⟩
  · exact absurd h2 (by change ¬ (0:ℝ) < (Multiplicative.toAdd a).1; rw [h0]; exact lt_irrefl 0)
  · change (0:ℤ) < (Multiplicative.toAdd a).2 at h2
    omega

theorem derivation_quotient_nonzero_exists_index {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : full_covering_structure l D)
    (hF : derivation_kernel_condition D) (g h : F) (hD : D (g / h) ≠ 0) :
    ∃ i a, stabilized_up_to_n (A.c i) a ∧ 0 < valuation_int_part ((A.H i).u a (g / h)) ∧
      (valuation_int_part ((A.H i).u a g) ≠ 0 ∨ valuation_int_part ((A.H i).u a h) ≠ 0) := by
  have hg : g ≠ 0 := by rintro rfl; simp at hD
  have hh : h ≠ 0 := by rintro rfl; simp at hD
  have hex : ∃ u, theory_with_continuous_lub (PadicAlgCl p) u ∧ ¬ u (h / g) ≤ 1 := by
    by_contra hn
    push Not at hn
    obtain ⟨c, hc⟩ := hF.const (h / g) hn
    apply hD
    have hq : g / h = algebraMap (PadicAlgCl p) F c⁻¹ := by
      rw [map_inv₀, ← hc, inv_div]
    rw [hq, Derivation.map_algebraMap]
  obtain ⟨u, hu, hu1⟩ := hex
  have specialized_chart_implication : valuation_int_part (u (h / g)) ≠ 0 := (log_val_neg_for_large _ (hu.1 _) (not_le.mp hu1)).ne
  obtain ⟨i, a, ha, hiff⟩ := A.all u hu ⟨_, specialized_chart_implication⟩
  refine ⟨i, a, ha, ?_⟩
  have boolean_component_weight := ((A.H i).place a ha).1
  have hv1 : 1 < (A.H i).u a (h / g) := not_le.mp (fun hle => hu1 ((hiff _).mpr hle))
  have hneg := log_val_neg_for_large _ (boolean_component_weight.1 _) hv1
  have hg0 : (A.H i).u a g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have height_bound_with_discriminant_height_and_lattice_definitions : (A.H i).u a h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rw [map_div₀, log_val_div_valuation_approximation_graph _ _ height_bound_with_discriminant_height_and_lattice_definitions hg0] at hneg
  rw [map_div₀, log_val_div_valuation_approximation_graph _ _ hg0 height_bound_with_discriminant_height_and_lattice_definitions]
  refine ⟨by omega, ?_⟩
  by_contra hc
  push Not at hc
  omega

theorem finite_set_nonzero_coeff_or_valuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : full_covering_structure l D)
    (base : Set F) (hb : base.Finite) :
    {j | A.c j ≠ 0 ∨ ∃ a, stabilized_up_to_n (A.c j) a ∧ ∃ g ∈ base, valuation_int_part ((A.H j).u a g) ≠ 0}.Finite := by
  classical
  have := A.finite
  have h1 : {j | A.c j ≠ 0}.Finite := by
    refine (Set.finite_range fun weighted_assignment_eval : A.V × Bool =>
      (A.mk_valuation_data_entropy_decomposition_determinant ⟨weighted_assignment_eval.1, (A.two weighted_assignment_eval.1).choose weighted_assignment_eval.2⟩).1).subset ?_
    intro j hj
    obtain ⟨e, he⟩ := A.surjective_cover j true (fun h => absurd h (by simp))
    obtain ⟨b, hb'⟩ := (A.two e.1).choose_spec e.2 (by
      rw [show (⟨e.1, e.2⟩ : Σ x, (A.S x).Dir) = e from rfl, he]; exact hj)
    refine ⟨(e.1, b), ?_⟩
    show (A.mk_valuation_data_entropy_decomposition_determinant ⟨e.1, (A.two e.1).choose b⟩).1 = j
    rw [← hb']
    rw [show (⟨e.1, e.2⟩ : Σ x, (A.S x).Dir) = e from rfl, he]
  have h2 : (⋃ g ∈ base, {i | ∃ a, stabilized_up_to_n (A.c i) a ∧ valuation_int_part ((A.H i).u a g) ≠ 0}).Finite :=
    hb.biUnion fun g _ => A.lower_bound_on_true_count g
  refine (h1.union h2).subset ?_
  rintro j (hj | ⟨a, ha, g, hg, hga⟩)
  · exact Or.inl hj
  · exact Or.inr (Set.mem_biUnion hg ⟨a, ha, hga⟩)


end valuation_approximation_graph

end bounded_height_framework.valuation_derivation_framework
