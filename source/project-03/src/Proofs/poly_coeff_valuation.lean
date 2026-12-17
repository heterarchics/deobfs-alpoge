module
public import Proofs.hasse_derivative_valuation
public import Proofs.twisted_derivation_eval

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial

namespace valuation_lt_one_polynomials

private lemma coeff_add' {R : Type} [CommRing R] {c : ℕ} (F G : MvPolynomial (Fin c) R)
    (α : Fin c →₀ ℕ) : (F + G).coeff α = F.coeff α + G.coeff α := by
  simp

section Small

variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {c : ℕ}

private def choice_admissibility (F : MvPolynomial (Fin c) Ω) : Prop := ∀ α, O.valuation (F.coeff α) < 1

private def Integral (F : MvPolynomial (Fin c) Ω) : Prop := ∀ α, F.coeff α ∈ O

private lemma finite_sum_val_lt_one {ι : Type} (s : Finset ι) (f : ι → Ω)
    (h : ∀ i ∈ s, O.valuation (f i) < 1) :
    O.valuation (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Valuation.map_add_lt _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma val_lt_one_add {F G : MvPolynomial (Fin c) Ω} (hF : choice_admissibility O F) (hG : choice_admissibility O G) :
    choice_admissibility O (F + G) := fun α => by
  have : (F + G).coeff α = F.coeff α + G.coeff α := by simp
  rw [this]
  exact Valuation.map_add_lt _ (hF α) (hG α)

private lemma val_lt_one_sub {F G : MvPolynomial (Fin c) Ω} (hF : choice_admissibility O F) (hG : choice_admissibility O G) :
    choice_admissibility O (F - G) := fun α => by
  have : (F - G).coeff α = F.coeff α + -G.coeff α := by simp [sub_eq_add_neg]
  rw [this]
  exact Valuation.map_add_lt _ (hF α) (by rw [Valuation.map_neg]; exact hG α)

private lemma val_lt_one_finset_sum {ι : Type} (s : Finset ι) (F : ι → MvPolynomial (Fin c) Ω)
    (h : ∀ i ∈ s, choice_admissibility O (F i)) : choice_admissibility O (∑ i ∈ s, F i) := fun α => by
  rw [coeff_sum]
  exact finite_sum_val_lt_one O _ _ fun i hi => h i hi α

private lemma val_lt_one_mul_integral {F G : MvPolynomial (Fin c) Ω} (hF : choice_admissibility O F) (hG : Integral O G) :
    choice_admissibility O (F * G) := fun α => by
  classical
  rw [coeff_mul]
  refine finite_sum_val_lt_one O _ _ fun x _ => ?_
  rw [mul_comm]
  exact valuation_mul_lt_one_height_bound_roth_theorem O ((O.valuation_le_one_iff _).2 (hG _)) (hF _)

private lemma map_subtype_integral (G : MvPolynomial (Fin c) O) : Integral O (map O.subtype G) :=
    fun α => by
  rw [coeff_map]
  exact (G.coeff α).2

private lemma val_lt_one_x (b₀ : Ω) (b : Fin c → Ω) (h₀ : O.valuation b₀ < 1)
    (hb : ∀ j, O.valuation (b j) < 1) : choice_admissibility O (affine_linear_poly b₀ b) := by
  classical
  refine val_lt_one_add O (fun α => ?_) (val_lt_one_finset_sum O _ _ fun j _ α => ?_)
  · rw [coeff_C]
    split_ifs
    · exact h₀
    · simp
  · rw [coeff_C_mul, mul_comm]
    refine valuation_mul_lt_one_height_bound_roth_theorem O ?_ (hb j)
    rw [X, coeff_monomial]
    split_ifs <;> simp

private lemma residue_map_zero_of_val_lt_one (G : MvPolynomial (Fin c) O) (h : choice_admissibility O (map O.subtype G)) :
    map (IsLocalRing.residue O) G = 0 := by
  ext α
  rw [coeff_map, show (0 : MvPolynomial (Fin c) (IsLocalRing.ResidueField O)).coeff α = 0 by simp]
  have := h α
  rw [coeff_map] at this
  exact (valuation_lt_one_iff_residue_zero_valuation_lt_one_polynomials O _).1 this

end Small

private lemma aeval_scaled_coeff {Ω : Type} [Field Ω] {c : ℕ} (s : Fin c → Ω) (F : MvPolynomial (Fin c) Ω)
    (α : Fin c →₀ ℕ) :
    (aeval (fun j => C (s j) * X j) F).coeff α = (∏ j, s j ^ α j) * F.coeff α := by
  classical
  refine MvPolynomial.induction_on' F (fun β x => ?_) (fun p q hp hq => ?_)
  · have h : aeval (fun j => C (s j) * X j) (monomial β x) = monomial β ((∏ j, s j ^ β j) * x) := by
      rw [aeval_monomial, monomial_eq, algebraMap_eq]
      simp only [mul_pow, Finsupp.prod_mul, ← map_pow]
      rw [← map_finsuppProd, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_mul]
      ring
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with hβ
    · subst hβ; rfl
    · simp
  · rw [map_add, coeff_add', coeff_add', hp, hq, mul_add]

private lemma valuation_sum_lt_one_complex {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {n c : ℕ}
    (S : Finset (Fin n))
    (j₀ : Fin c) (w_fn_to_o : Fin n → O) (full_witness_property option_sign_int : Fin n → Fin c → O) (option_elim_type : Fin c → O)
    (h_map_sum : map (IsLocalRing.residue O) (∑ l, affine_linear_poly 0 (fun j => full_witness_property l j * option_sign_int l j) *
      ∏ k ∈ Finset.univ.erase l, affine_linear_poly (w_fn_to_o k) (full_witness_property k)) = 0)
    (hκ : O.valuation (option_elim_type j₀ : Ω) = 1)
    (local_smoothness : ∀ l ∈ S, w_fn_to_o l = 1 ∧ ∀ j, O.valuation ((full_witness_property l j : Ω) - option_elim_type j) < 1)
    (hTm : ∀ l ∉ S, (w_fn_to_o l = 1 ∧ ¬ ∀ j, O.valuation ((full_witness_property l j : Ω) - option_elim_type j) < 1) ∨
      (O.valuation (w_fn_to_o l : Ω) < 1 ∧ ∃ j, full_witness_property l j = -1)) :
    O.valuation (∑ l ∈ S, (option_sign_int l j₀ : Ω)) < 1 := by
  have hres : ∀ x y : O, IsLocalRing.residue O x = IsLocalRing.residue O y ↔
      O.valuation ((x : Ω) - y) < 1 := fun x y => by
    rw [← sub_eq_zero, ← map_sub, ← valuation_lt_one_iff_residue_zero_valuation_lt_one_polynomials]
    exact Iff.rfl
  have hκ' : IsLocalRing.residue O (option_elim_type j₀) ≠ 0 := fun h => by
    have h1 := (valuation_lt_one_iff_residue_zero_valuation_lt_one_polynomials O _).2 h
    rw [hκ] at h1
    exact lt_irrefl _ h1
  have hS' : ∀ l ∈ S, map (IsLocalRing.residue O) (affine_linear_poly (w_fn_to_o l) (full_witness_property l)) =
      affine_linear_poly 1 (fun j => IsLocalRing.residue O (option_elim_type j)) := fun l hl => by
    rw [affine_linear_poly_map, (local_smoothness l hl).1, map_one]
    congr 1
    funext j
    exact (hres _ _).2 ((local_smoothness l hl).2 j)
  have hT' : ∀ l ∉ S, ∃ b₀ b, map (IsLocalRing.residue O) (affine_linear_poly (w_fn_to_o l) (full_witness_property l)) = affine_linear_poly b₀ b ∧
      ¬ ∀ j, b j = b₀ * IsLocalRing.residue O (option_elim_type j) := by
    intro l hl
    refine ⟨IsLocalRing.residue O (w_fn_to_o l), fun j => IsLocalRing.residue O (full_witness_property l j), affine_linear_poly_map _ _ _,
      fun cubic_diophantine_bound_for_helper_fn => ?_⟩
    rcases hTm l hl with ⟨h1, h2⟩ | ⟨h1, valuation_ratio_of_bases, h2⟩
    · refine h2 fun j => ?_
      have h3 := cubic_diophantine_bound_for_helper_fn j
      rw [h1, map_one, one_mul] at h3
      exact (hres _ _).1 h3
    · have h3 := cubic_diophantine_bound_for_helper_fn valuation_ratio_of_bases
      rw [(valuation_lt_one_iff_residue_zero_valuation_lt_one_polynomials O _).1 h1, zero_mul] at h3
      dsimp only at h3
      rw [h2, map_neg, map_one, neg_eq_zero] at h3
      exact one_ne_zero h3
  have hsum : ∑ l, affine_linear_poly 0 (fun j => IsLocalRing.residue O (full_witness_property l j * option_sign_int l j)) *
      ∏ k ∈ Finset.univ.erase l, map (IsLocalRing.residue O) (affine_linear_poly (w_fn_to_o k) (full_witness_property k)) = 0 := by
    rw [← h_map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_prod, affine_linear_poly_map, map_zero]
  have key := dependent_linear_forms_sum_zero (fun l => map (IsLocalRing.residue O) (affine_linear_poly (w_fn_to_o l) (full_witness_property l)))
    (fun l j => IsLocalRing.residue O (full_witness_property l j * option_sign_int l j)) S _ j₀ hκ' hS' hT' hsum
  have F_a_relation : IsLocalRing.residue O (option_elim_type j₀) * IsLocalRing.residue O (∑ l ∈ S, option_sign_int l j₀) = 0 := by
    rw [← key, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [map_mul, (hres _ _).2 ((local_smoothness l hl).2 j₀)]
  have h := (valuation_lt_one_iff_residue_zero_valuation_lt_one_polynomials O _).2 ((mul_eq_zero.1 F_a_relation).resolve_left hκ')
  rwa [show ((∑ l ∈ S, option_sign_int l j₀ : O) : Ω) = ∑ l ∈ S, (option_sign_int l j₀ : Ω) from map_sum O.subtype _ _] at h

section Main

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {N : ℕ} (𝒲 : valuation_subring_structure O N)
  (D : Derivation ℚ Ω Ω)

private lemma valuation_sum_ch_bound {n c : ℕ} (p : Fin n → Fin c → Ω) (r : Fin c → Ω) (i : Fin n) (j₀ : Fin c)
    (S : Finset (Fin n))
    (hp : ∀ l j, p l j = 0 ∨ p l j ∈ 𝒲.H ∧ D (p l j) / p l j ∈ O)
    (hr : ∀ j, r j ∈ 𝒲.H ∧ p i j / r j ∈ O) (hi : O.valuation (p i j₀ / r j₀) = 1)
    (box_extension_bound : ∀ α, 𝒲.witt_congruence_pair D ((∏ l, (1 - ∑ j, X j * C (p l j)) : MvPolynomial (Fin c) Ω).coeff α))
    (hS : ∀ l, l ∈ S ↔ ∀ j, O.valuation ((p l j - p i j) / r j) < 1) :
    O.valuation (∑ l ∈ S, (D (p l j₀) / p l j₀ - 𝒲.ch (p l j₀))) < 1 := by
  classical
  have hr0 : ∀ j, r j ≠ 0 := fun j => H_elements_nonzero 𝒲 (hr j).1
  have h_inv_in_w : ∀ j, (r j)⁻¹ ∈ 𝒲.H := fun j => (H_inv_neg_residue 𝒲 (hr j).1).1
  obtain ⟨q, hq⟩ : ∃ q : Fin n → Fin c → Ω, q = fun l j => p l j * (r j)⁻¹ := ⟨_, rfl⟩
  have hqv : ∀ l j, q l j = p l j * (r j)⁻¹ := fun l j => by rw [hq]
  have h_inv_ge_one : ∀ j, q i j ∈ O := fun j => by rw [hqv, ← div_eq_mul_inv]; exact (hr j).2
  have h_remainder_bound : ∀ l j, p l j ≠ 0 → q l j ∈ 𝒲.H := fun l j h => by
    rw [hqv]; exact (H_mul_additive 𝒲 ((hp l j).resolve_left h).1 (h_inv_in_w j)).1
  have h_bilinear_bound_2 : ∀ l ∈ S, ∀ j, O.valuation (q l j - q i j) < 1 := fun l hl j => by
    have := (hS l).1 hl j
    rwa [div_eq_mul_inv, sub_mul, ← hqv, ← hqv] at this
  have comap_witness : ∀ l ∈ S, ∀ j, q l j ∈ O := fun l hl j => by
    have h1 : q l j - q i j ∈ O := (O.valuation_le_one_iff _).1 (h_bilinear_bound_2 l hl j).le
    simpa using O.add_mem _ _ h1 (h_inv_ge_one j)
  have is_homogeneous_3 : ∀ l, ∃ μ : Ω, μ ∈ 𝒲.H ∧ μ⁻¹ ∈ O ∧ (∀ j, q l j * μ⁻¹ ∈ O) ∧
      ((∀ j, q l j ∈ O) → μ = 1) ∧ (μ = 1 ∨ O.valuation μ⁻¹ < 1 ∧ ∃ j, q l j * μ⁻¹ = 1) := by
    intro l
    by_cases h : ∀ j, q l j ∈ O
    · exact ⟨1, (one_mem' 𝒲).1, by simp, fun j => by simpa using h j,
        fun _ => rfl, Or.inl rfl⟩
    · push Not at h
      obtain ⟨j₁, hj₁⟩ := h
      obtain ⟨valuation_ratio_of_bases, -, hjm⟩ := Finset.exists_max_image Finset.univ (fun j => O.valuation (q l j))
        ⟨j₁, Finset.mem_univ _⟩
      have h1 : 1 < O.valuation (q l j₁) := not_le.1 fun h' => hj₁ ((O.valuation_le_one_iff _).1 h')
      have hgt : 1 < O.valuation (q l valuation_ratio_of_bases) := lt_of_lt_of_le h1 (hjm j₁ (Finset.mem_univ _))
      have kernel_nonzero : q l valuation_ratio_of_bases ≠ 0 := fun h0 => by rw [h0, map_zero] at hgt; simp at hgt
      have hp0 : p l valuation_ratio_of_bases ≠ 0 := fun h0 => kernel_nonzero (by rw [hqv, h0, zero_mul])
      have hpos : 0 < O.valuation (q l valuation_ratio_of_bases) := lt_trans zero_lt_one hgt
      refine ⟨q l valuation_ratio_of_bases, h_remainder_bound l valuation_ratio_of_bases hp0, (O.valuation_le_one_iff _).1 ?_,
        fun j => (O.valuation_le_one_iff _).1 ?_, fun h' => absurd (h' j₁) hj₁,
        Or.inr ⟨?_, valuation_ratio_of_bases, mul_inv_cancel₀ kernel_nonzero⟩⟩
      · rw [map_inv₀]; exact inv_le_one_of_one_le₀ hgt.le
      · rw [map_mul, map_inv₀, ← div_eq_mul_inv]
        exact (div_le_one₀ hpos).2 (hjm j (Finset.mem_univ _))
      · rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
  choose lam h_lam h_aux_witness h_lambda_bound_2 sigmoid_lt_one_x chosen_bound using is_homogeneous_3
  have h_lam_nonneg : ∀ l, lam l ≠ 0 := fun l => H_elements_nonzero 𝒲 (h_lam l)
  have h_lambda_eq_one : ∀ l ∈ S, lam l = 1 := fun l hl => sigmoid_lt_one_x l (comap_witness l hl)
  obtain ⟨a, ha⟩ : ∃ a : Fin n → Fin c → Ω,
      a = fun l j => if p l j = 0 then 0 else D (p l j) / p l j - 𝒲.ch (p l j) := ⟨_, rfl⟩
  have h_aeval_integral : ∀ l j, a l j ∈ O := fun l j => by
    rw [ha]
    dsimp only
    split_ifs with h
    · exact O.zero_mem
    · exact sub_mem ((hp l j).resolve_left h).2 (𝒲.integral _ ((hp l j).resolve_left h).1)
  obtain ⟨tower_function_growth_tower_construction, h_place_height_2⟩ : ∃ tower_function_growth_tower_construction : Fin n → Fin c → Ω, tower_function_growth_tower_construction = fun l j => -(q l j * (lam l)⁻¹) := ⟨_, rfl⟩
  have tower_func_growth_eq : ∀ l j, tower_function_growth_tower_construction l j = -(q l j * (lam l)⁻¹) := fun l j => by rw [h_place_height_2]
  have tower_growth_in_o : ∀ l j, tower_function_growth_tower_construction l j ∈ O := fun l j => by rw [tower_func_growth_eq]; exact O.neg_mem _ (h_lambda_bound_2 l j)
  let ge_pow_two : Fin n → MvPolynomial (Fin c) O :=
    fun l => affine_linear_poly ⟨(lam l)⁻¹, h_aux_witness l⟩ (fun j => ⟨tower_function_growth_tower_construction l j, tower_growth_in_o l j⟩)
  let analytic_approximation_on_closed_ball : Fin n → MvPolynomial (Fin c) O :=
    fun l => affine_linear_poly 0 (fun j => ⟨tower_function_growth_tower_construction l j, tower_growth_in_o l j⟩ * ⟨a l j, h_aeval_integral l j⟩)
  have h_subtype_map_eq : ∀ l, map O.subtype (ge_pow_two l) = affine_linear_poly (lam l)⁻¹ (tower_function_growth_tower_construction l) := fun l => by
    simp only [ge_pow_two, affine_linear_poly_map]; rfl
  have h_8 : ∀ l, map O.subtype (analytic_approximation_on_closed_ball l) = affine_linear_poly 0 (fun j => tower_function_growth_tower_construction l j * a l j) := fun l => by
    simp only [analytic_approximation_on_closed_ball, affine_linear_poly_map, map_zero, map_mul]; rfl
  have integral_product_lift : ∀ s : Finset (Fin n), Integral O (∏ k ∈ s, affine_linear_poly (lam k)⁻¹ (tower_function_growth_tower_construction k)) := fun s => by
    have : ∏ k ∈ s, affine_linear_poly (lam k)⁻¹ (tower_function_growth_tower_construction k) = map O.subtype (∏ k ∈ s, ge_pow_two k) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun k _ => (h_subtype_map_eq k).symm
    rw [this]; exact map_subtype_integral O _
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin c → Ω, ρ = fun j => D (r j) / r j - 𝒲.ch (r j) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin n → Ω, κ = fun l => D (lam l) / lam l - 𝒲.ch (lam l) := ⟨_, rfl⟩
  have hA : ∀ l, choice_admissibility O (scale_lattice_mod_M D ρ (affine_linear_poly (lam l)⁻¹ (tower_function_growth_tower_construction l)) +
      C (κ l) * affine_linear_poly (lam l)⁻¹ (tower_function_growth_tower_construction l) -
      affine_linear_poly 0 (fun j => tower_function_growth_tower_construction l j * a l j)) := by
    intro l
    rw [twisted_derivation_affine_linear, affine_linearity_valuation_lt_one_polynomials]
    refine val_lt_one_x O _ _ ?_ fun j => ?_
    · have term_azxmrx := H_inv_neg_residue 𝒲 (h_lam l)
      have e : D (lam l)⁻¹ + κ l * (lam l)⁻¹ - 0 = (lam l)⁻¹ * ((-lift_char_to_subring 𝒲 (lam l) : O) : Ω) := by
        rw [hκ]
        push_cast
        rw [lift_char_eq_on_H 𝒲 (h_lam l), Derivation.leibniz_inv, smul_eq_mul]
        field_simp [h_lam_nonneg l]
        ring
      rw [e]
      refine b_times_T_valuation_lt_one 𝒲 (h_aux_witness l) term_azxmrx.1 _ ?_
      rw [map_neg, term_azxmrx.2]
      rfl
    · by_cases h0 : p l j = 0
      · have corollary_Q : tower_function_growth_tower_construction l j = 0 := by rw [tower_func_growth_eq, hqv, h0]; simp
        simp [corollary_Q]
      · have p_le_h := ((hp l j).resolve_left h0).1
        have h1 := H_mul_additive 𝒲 p_le_h (H_inv_neg_residue 𝒲 (hr j).1).1
        have h2 := H_mul_additive 𝒲 h1.1 (H_inv_neg_residue 𝒲 (h_lam l)).1
        have h3 := H_mul_additive 𝒲 (neg_one_in_H 𝒲).1 h2.1
        have hbe : tower_function_growth_tower_construction l j = -1 * (p l j * (r j)⁻¹ * (lam l)⁻¹) := by rw [tower_func_growth_eq, hqv]; ring
        have h_b_dvd_h : tower_function_growth_tower_construction l j ∈ 𝒲.H ∧
            residue_map_valuation_lt_one_polynomials 𝒲 (tower_function_growth_tower_construction l j) =
              residue_map_valuation_lt_one_polynomials 𝒲 (p l j) - residue_map_valuation_lt_one_polynomials 𝒲 (r j) - residue_map_valuation_lt_one_polynomials 𝒲 (lam l) := by
          rw [hbe]
          refine ⟨h3.1, ?_⟩
          rw [h3.2, h2.2, h1.2, (neg_one_in_H 𝒲).2, (H_inv_neg_residue 𝒲 (hr j).1).2,
            (H_inv_neg_residue 𝒲 (h_lam l)).2]
          ring
        have e : D (tower_function_growth_tower_construction l j) + ρ j * tower_function_growth_tower_construction l j + κ l * tower_function_growth_tower_construction l j - tower_function_growth_tower_construction l j * a l j =
            tower_function_growth_tower_construction l j * ((lift_char_to_subring 𝒲 (p l j) - lift_char_to_subring 𝒲 (r j) - lift_char_to_subring 𝒲 (lam l) : O) : Ω) := by
          push_cast
          rw [lift_char_eq_on_H 𝒲 p_le_h, lift_char_eq_on_H 𝒲 (hr j).1, lift_char_eq_on_H 𝒲 (h_lam l), hbe, hρ, hκ, ha]
          simp only [h0, ↓reduceIte]
          rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_inv,
            Derivation.leibniz_inv]
          simp only [smul_eq_mul, map_neg, Derivation.map_one_eq_zero]
          field_simp [h0, hr0 j, h_lam_nonneg l]
          ring
        rw [e]
        refine b_times_T_valuation_lt_one 𝒲 (tower_growth_in_o l j) h_b_dvd_h.1 _ ?_
        rw [map_sub, map_sub, h_b_dvd_h.2]
        rfl
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin c) Ω, P = ∏ l, (1 - ∑ j, X j * C (p l j)) := ⟨_, rfl⟩
  have hensel_lift_eq : ∀ l, affine_linear_poly (lam l)⁻¹ (tower_function_growth_tower_construction l) =
      C (lam l)⁻¹ * aeval (fun j => C (r j)⁻¹ * X j) (1 - ∑ j, X j * C (p l j)) := by
    intro l
    rw [map_sub, map_one, map_sum, affine_linear_poly, mul_sub, mul_one, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, aeval_X, aeval_C, algebraMap_eq, tower_func_growth_eq, hqv, map_neg]
    ring
  have hQ : ∏ l, affine_linear_poly (lam l)⁻¹ (tower_function_growth_tower_construction l) =
      C (∏ l, (lam l)⁻¹) * aeval (fun j => C (r j)⁻¹ * X j) P := by
    rw [hP, map_prod, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => hensel_lift_eq l
  have hB : choice_admissibility O (scale_lattice_mod_M D ρ (∏ l, affine_linear_poly (lam l)⁻¹ (tower_function_growth_tower_construction l)) +
      C (∑ l, κ l) * ∏ l, affine_linear_poly (lam l)⁻¹ (tower_function_growth_tower_construction l)) := by
    intro α
    have c_choice_2 := integral_product_lift Finset.univ α
    have hcoeff : (∏ l, affine_linear_poly (lam l)⁻¹ (tower_function_growth_tower_construction l)).coeff α =
        (∏ l, (lam l)⁻¹) * ((∏ j, (r j)⁻¹ ^ α j) * P.coeff α) := by
      rw [hQ, coeff_C_mul, aeval_scaled_coeff]
    rw [coeff_add', twisted_derivation_coeff, coeff_C_mul, hcoeff]
    rw [hcoeff] at c_choice_2
    have hnα := box_extension_bound α
    rw [← hP] at hnα
    rcases hnα with he | ⟨heH, he_bound⟩
    · rw [he]; simp
    have hu := H_finset_prod_residue_sum 𝒲 Finset.univ (fun l => (lam l)⁻¹) fun l _ => (H_inv_neg_residue 𝒲 (h_lam l)).1
    have hs := H_finset_prod_residue_sum 𝒲 Finset.univ (fun j => (r j)⁻¹ ^ α j)
      fun j _ => (H_pow_residue_linear 𝒲 (h_inv_in_w j) _).1
    have orthogonal_bracket_yields_scalar := H_mul_additive 𝒲 hs.1 heH
    have hc := H_mul_additive 𝒲 hu.1 orthogonal_bracket_yields_scalar.1
    have hu0 := H_elements_nonzero 𝒲 hu.1
    have hs0 := H_elements_nonzero 𝒲 hs.1
    have he0 := H_elements_nonzero 𝒲 heH
    have hc0 := H_elements_nonzero 𝒲 hc.1
    have h_dual_deriv_2 : D (∏ l, (lam l)⁻¹) / ∏ l, (lam l)⁻¹ = -∑ l, D (lam l) / lam l := by
      rw [log_deriv_finprod D _ _ fun l _ => inv_ne_zero (h_lam_nonneg l), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => log_deriv_inv D (h_lam_nonneg l)
    have hDs : D (∏ j, (r j)⁻¹ ^ α j) / ∏ j, (r j)⁻¹ ^ α j =
        -∑ j, (α j : Ω) * (D (r j) / r j) := by
      rw [log_deriv_finprod D _ _ fun j _ => pow_ne_zero _ (inv_ne_zero (hr0 j)), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [log_deriv_pow D (inv_ne_zero (hr0 j)), log_deriv_inv D (hr0 j)]
      ring
    have hdc_2 := log_deriv_mul_valuation_lt_one_polynomials D hu0 (mul_ne_zero hs0 he0)
    rw [log_deriv_mul_valuation_lt_one_polynomials D hs0 he0, h_dual_deriv_2, hDs] at hdc_2
    set cc := (∏ l, (lam l)⁻¹) * ((∏ j, (r j)⁻¹ ^ α j) * P.coeff α) with hcc
    have h_coeff_zero_5 : D cc = cc * (-∑ l, D (lam l) / lam l + (-∑ j, (α j : Ω) * (D (r j) / r j) +
        D (P.coeff α) / P.coeff α)) := by
      rw [← hdc_2]; field_simp
    have hwt : linear_form_eval_valuation_lt_one_polynomials ρ α = ∑ j, (α j : Ω) * (D (r j) / r j) - ∑ j, (α j : Ω) * 𝒲.ch (r j) := by
      simp only [linear_form_eval_valuation_lt_one_polynomials, hρ, mul_sub, Finset.sum_sub_distrib]
    have hκs : ∑ l, κ l = ∑ l, D (lam l) / lam l - ∑ l, 𝒲.ch (lam l) := by
      simp only [hκ, Finset.sum_sub_distrib]
    let embedding_conditions : O := lift_char_to_subring 𝒲 (P.coeff α) - ∑ j, (α j : O) * lift_char_to_subring 𝒲 (r j) - ∑ l, lift_char_to_subring 𝒲 (lam l)
    have h_is_open_t : (embedding_conditions : Ω) = 𝒲.ch (P.coeff α) - ∑ j, (α j : Ω) * 𝒲.ch (r j) - ∑ l, 𝒲.ch (lam l) := by
      simp only [embedding_conditions]
      push_cast
      rw [lift_char_eq_on_H 𝒲 heH]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [lift_char_eq_on_H 𝒲 (hr j).1]
      · exact Finset.sum_congr rfl fun l _ => lift_char_eq_on_H 𝒲 (h_lam l)
    have e : D cc + linear_form_eval_valuation_lt_one_polynomials ρ α * cc + (∑ l, κ l) * cc =
        cc * (D (P.coeff α) / P.coeff α - 𝒲.ch (P.coeff α)) + cc * embedding_conditions := by
      rw [h_coeff_zero_5, hwt, hκs, h_is_open_t]
      ring
    rw [e]
    refine Valuation.map_add_lt _ (valuation_mul_lt_one_height_bound_roth_theorem O ((O.valuation_le_one_iff _).2 c_choice_2) he_bound) ?_
    refine b_times_T_valuation_lt_one 𝒲 c_choice_2 hc.1 embedding_conditions ?_
    rw [hc.2, orthogonal_bracket_yields_scalar.2, hu.2, hs.2]
    simp only [embedding_conditions, map_sub, map_sum, map_mul, map_natCast]
    have h1 : ∑ l, residue_map_valuation_lt_one_polynomials 𝒲 (lam l)⁻¹ = -∑ l, residue_map_valuation_lt_one_polynomials 𝒲 (lam l) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => (H_inv_neg_residue 𝒲 (h_lam l)).2
    have h2 : ∑ j, residue_map_valuation_lt_one_polynomials 𝒲 ((r j)⁻¹ ^ α j) =
        -∑ j, (α j : IsLocalRing.ResidueField O) * residue_map_valuation_lt_one_polynomials 𝒲 (r j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(H_pow_residue_linear 𝒲 (h_inv_in_w j) _).2, (H_inv_neg_residue 𝒲 (hr j).1).2]
      ring
    rw [h1, h2]
    simp only [residue_map_valuation_lt_one_polynomials]
    ring
  have hF : choice_admissibility O (∑ l, affine_linear_poly 0 (fun j => tower_function_growth_tower_construction l j * a l j) *
      ∏ k ∈ Finset.univ.erase l, affine_linear_poly (lam k)⁻¹ (tower_function_growth_tower_construction k)) := by
    have twisted_finprod_bound := twisted_derivation_finprod D ρ Finset.univ (fun l => affine_linear_poly (lam l)⁻¹ (tower_function_growth_tower_construction l))
    have h_product_eq : C (∑ l, κ l) * ∏ l, affine_linear_poly (lam l)⁻¹ (tower_function_growth_tower_construction l) =
        ∑ l, (C (κ l) * affine_linear_poly (lam l)⁻¹ (tower_function_growth_tower_construction l)) *
        ∏ k ∈ Finset.univ.erase l, affine_linear_poly (lam k)⁻¹ (tower_function_growth_tower_construction k) := by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by
        rw [mul_assoc, Finset.mul_prod_erase Finset.univ (fun k => affine_linear_poly (lam k)⁻¹ (tower_function_growth_tower_construction k))
          (Finset.mem_univ l)]
    have e : ∑ l, affine_linear_poly 0 (fun j => tower_function_growth_tower_construction l j * a l j) *
        ∏ k ∈ Finset.univ.erase l, affine_linear_poly (lam k)⁻¹ (tower_function_growth_tower_construction k) =
        (scale_lattice_mod_M D ρ (∏ l, affine_linear_poly (lam l)⁻¹ (tower_function_growth_tower_construction l)) + C (∑ l, κ l) * ∏ l, affine_linear_poly (lam l)⁻¹ (tower_function_growth_tower_construction l)) -
        ∑ l, (scale_lattice_mod_M D ρ (affine_linear_poly (lam l)⁻¹ (tower_function_growth_tower_construction l)) + C (κ l) * affine_linear_poly (lam l)⁻¹ (tower_function_growth_tower_construction l) -
          affine_linear_poly 0 (fun j => tower_function_growth_tower_construction l j * a l j)) *
            ∏ k ∈ Finset.univ.erase l, affine_linear_poly (lam k)⁻¹ (tower_function_growth_tower_construction k) := by
      rw [twisted_finprod_bound, h_product_eq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    exact val_lt_one_sub O hB (val_lt_one_finset_sum O _ _ fun l _ => val_lt_one_mul_integral O (hA l) (integral_product_lift _))
  have h_map_sum : map (IsLocalRing.residue O) (∑ l, analytic_approximation_on_closed_ball l * ∏ k ∈ Finset.univ.erase l, ge_pow_two k) = 0 := by
    refine residue_map_zero_of_val_lt_one O _ ?_
    have : map O.subtype (∑ l, analytic_approximation_on_closed_ball l * ∏ k ∈ Finset.univ.erase l, ge_pow_two k) =
        ∑ l, affine_linear_poly 0 (fun j => tower_function_growth_tower_construction l j * a l j) *
          ∏ k ∈ Finset.univ.erase l, affine_linear_poly (lam k)⁻¹ (tower_function_growth_tower_construction k) := by
      simp only [map_sum, map_mul, map_prod, h_subtype_map_eq, h_8]
    rw [this]
    exact hF
  have hfin := valuation_sum_lt_one_complex S j₀ (fun l => ⟨(lam l)⁻¹, h_aux_witness l⟩) (fun l j => ⟨tower_function_growth_tower_construction l j, tower_growth_in_o l j⟩)
    (fun l j => ⟨a l j, h_aeval_integral l j⟩) (fun j => ⟨-(q i j), O.neg_mem _ (h_inv_ge_one j)⟩) h_map_sum ?_ ?_ ?_
  · have e : ∑ l ∈ S, (D (p l j₀) / p l j₀ - 𝒲.ch (p l j₀)) = ∑ l ∈ S, a l j₀ := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hp0 : p l j₀ ≠ 0 := by
        intro h0
        have h1 := h_bilinear_bound_2 l hl j₀
        rw [hqv l j₀, h0, zero_mul, zero_sub, Valuation.map_neg, hqv, ← div_eq_mul_inv, hi] at h1
        exact lt_irrefl _ h1
      rw [ha]
      simp only [hp0, ↓reduceIte]
    rw [e]
    exact hfin
  · change O.valuation (-(q i j₀)) = 1
    rw [Valuation.map_neg, hqv, ← div_eq_mul_inv, hi]
  · intro l hl
    refine ⟨Subtype.ext (by simp [h_lambda_eq_one l hl]), fun j => ?_⟩
    change O.valuation (tower_function_growth_tower_construction l j - -(q i j)) < 1
    rw [tower_func_growth_eq, h_lambda_eq_one l hl, inv_one, mul_one, show -q l j - -q i j = -(q l j - q i j) by ring,
      Valuation.map_neg]
    exact h_bilinear_bound_2 l hl j
  · intro l hl
    rcases chosen_bound l with h1 | ⟨aeval_homogeneous_scaling_span_integrality_transcendence, valuation_ratio_of_bases, hjm⟩
    · left
      refine ⟨Subtype.ext (by simp [h1]), fun cubic_diophantine_bound_for_helper_fn => hl ((hS l).2 fun j => ?_)⟩
      have h2 := cubic_diophantine_bound_for_helper_fn j
      change O.valuation (tower_function_growth_tower_construction l j - -(q i j)) < 1 at h2
      rw [tower_func_growth_eq, h1, inv_one, mul_one, hqv, hqv,
        show -(p l j * (r j)⁻¹) - -(p i j * (r j)⁻¹) = -((p l j - p i j) / r j) by ring,
        Valuation.map_neg] at h2
      exact h2
    · right
      exact ⟨aeval_homogeneous_scaling_span_integrality_transcendence, valuation_ratio_of_bases, Subtype.ext (by change tower_function_growth_tower_construction l valuation_ratio_of_bases = -1; rw [tower_func_growth_eq, hjm])⟩

end Main

end valuation_lt_one_polynomials

open valuation_lt_one_polynomials in
theorem valuation_ratio_bound_instance : valuation_lt_one_polynomials := by
  intro _ Ω _ _ _ O N n c 𝒲 D p r i j₀ hp hr hi box_extension_bound
  exact valuation_sum_ch_bound 𝒲 D p r i j₀ _ hp hr hi box_extension_bound fun l => by simp

end bounded_height_framework.V.height_bound_roth_theorem
