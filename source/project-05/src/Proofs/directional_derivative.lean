module
public import Proofs.valuation_decomposition_cells

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.conditional_derivative_property
open MvPolynomial bounded_height_framework.effective_nullstellensatz_projective
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem aeval_homogeneous_scaling_valuation_decomposition_conditions {R A σ : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : A) (x : σ → A) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private def directional_derivative_form_valuation_decomposition_conditions {σ : Type} [Fintype σ] {L : Type} [Field L] [Algebra k L] (x y : σ → L)
    (P : MvPolynomial σ k) : L :=
  ∑ j, y j * aeval x (pderiv j P)

section directional_derivative_form_valuation_decomposition_conditions
variable {σ τ : Type} [Fintype σ] [Fintype τ] {L : Type} [Field L] [Algebra k L]

private theorem directional_derivative_additive_valuation_decomposition_conditions (x y : σ → L) (P Q : MvPolynomial σ k) :
    directional_derivative_form_valuation_decomposition_conditions x y (P + Q) = directional_derivative_form_valuation_decomposition_conditions x y P + directional_derivative_form_valuation_decomposition_conditions x y Q := by
  simp [directional_derivative_form_valuation_decomposition_conditions, mul_add, Finset.sum_add_distrib]

private theorem directional_derivative_subtractive_valuation_decomposition_conditions (x y : σ → L) (P Q : MvPolynomial σ k) :
    directional_derivative_form_valuation_decomposition_conditions x y (P - Q) = directional_derivative_form_valuation_decomposition_conditions x y P - directional_derivative_form_valuation_decomposition_conditions x y Q := by
  simp [directional_derivative_form_valuation_decomposition_conditions, mul_sub, Finset.sum_sub_distrib]

private theorem derivation_leibniz_rule_valuation_decomposition_conditions (x y : σ → L) (P Q : MvPolynomial σ k) :
    directional_derivative_form_valuation_decomposition_conditions x y (P * Q) = aeval x P * directional_derivative_form_valuation_decomposition_conditions x y Q + aeval x Q * directional_derivative_form_valuation_decomposition_conditions x y P := by
  simp only [directional_derivative_form_valuation_decomposition_conditions, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring

private theorem derivation_variable_valuation_decomposition_conditions [DecidableEq σ] (x y : σ → L) (i : σ) :
    directional_derivative_form_valuation_decomposition_conditions x y (X i : MvPolynomial σ k) = y i := by
  simp only [directional_derivative_form_valuation_decomposition_conditions, pderiv_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, Ne.symm hj]
  · simp

private theorem derivation_constant_valuation_decomposition_conditions (x y : σ → L) (c : k) : directional_derivative_form_valuation_decomposition_conditions x y (C c : MvPolynomial σ k) = 0 := by
  simp [directional_derivative_form_valuation_decomposition_conditions]

private theorem derivation_rename [DecidableEq σ] [DecidableEq τ] (f : σ → τ) (x y : τ → L)
    (P : MvPolynomial σ k) : directional_derivative_form_valuation_decomposition_conditions x y (rename f P) = directional_derivative_form_valuation_decomposition_conditions (x ∘ f) (y ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [rename_C, derivation_constant_valuation_decomposition_conditions, derivation_constant_valuation_decomposition_conditions]
  | add p q hp hq => rw [map_add, directional_derivative_additive_valuation_decomposition_conditions, directional_derivative_additive_valuation_decomposition_conditions, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, rename_X, derivation_leibniz_rule_valuation_decomposition_conditions, derivation_leibniz_rule_valuation_decomposition_conditions, derivation_variable_valuation_decomposition_conditions, derivation_variable_valuation_decomposition_conditions, hp, aeval_rename]
    simp

end directional_derivative_form_valuation_decomposition_conditions

section Point
variable {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}

private theorem sum_reindex_pairing {M : Type} [AddCommMonoid M] (F : Fin (dim S r + 1) → M) :
    ∑ j, F j = ∑ l, ∑ κ, F (stab_sup_pi S r (l, κ)) := by
  rw [← (stab_sup_pi S r).sum_comp, Fintype.sum_prod_type]

private theorem membership_in_image_set {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {l b : Fin (r + 1)} {κ κ' : cell_type_valuation_decomposition_conditions S} :
    stab_sup_pi S r (l, κ') ∈ neighborhood_filter_valuation_decomposition_conditions Λ (stab_sup_pi S r (b, κ)) ↔ (l ∈ Λ b ∧ κ' = κ) ∨ (κ ≠ none ∧ l = b) := by
  simp only [neighborhood_filter_valuation_decomposition_conditions, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]

private theorem empty_preimage_nonvanishing {Λ : Fin (r + 1) → Finset (Fin (r + 1))} (h : has_empty_index (neighborhood_filter_valuation_decomposition_conditions (S := S) Λ) x) :
    ∃ o, Λ o = ∅ ∧ x (stab_sup_pi S r (o, none)) ≠ 0 := by
  obtain ⟨j, hj, hx⟩ := h
  obtain ⟨⟨o, κ⟩, rfl⟩ := (stab_sup_pi S r).surjective j
  have hκ : κ = none := by
    by_contra hκ
    have : stab_sup_pi S r (o, κ) ∈ neighborhood_filter_valuation_decomposition_conditions (S := S) Λ (stab_sup_pi S r (o, κ)) := membership_in_image_set.2 (Or.inr ⟨hκ, rfl⟩)
    simp [hj] at this
  subst hκ
  refine ⟨o, ?_, hx⟩
  by_contra kernel_nonzero
  obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 kernel_nonzero
  have : stab_sup_pi S r (l, none) ∈ neighborhood_filter_valuation_decomposition_conditions (S := S) Λ (stab_sup_pi S r (o, none)) := membership_in_image_set.2 (Or.inl ⟨hl, rfl⟩)
  simp [hj] at this

variable (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0)
include hx

private theorem cross_product_symmetry (l : Fin (r + 1)) (κ : cell_type_valuation_decomposition_conditions S) (l' : Fin (r + 1)) (κ' : cell_type_valuation_decomposition_conditions S) :
    x (stab_sup_pi S r (l, κ)) * x (stab_sup_pi S r (l', κ')) = x (stab_sup_pi S r (l, κ')) * x (stab_sup_pi S r (l', κ)) := by
  have := hx (.inl ((l, κ), (l', κ')))
  simp only [eqns, Y, map_sub, map_mul, aeval_X] at this
  exact sub_eq_zero.1 this

private theorem aeval_vanishing_on_slice (i : ι) (κ : cell_type_valuation_decomposition_conditions S) : aeval (fun m => x (stab_sup_pi S r (m, κ))) (ρ i) = 0 := by
  have := hx (.inr (.inl (i, κ)))
  simpa [eqns, aeval_rename, Function.comp_def] using this

private theorem slice_product_identity (b : Fin (r + 1)) (s : S) (t : Fin 2) :
    x (stab_sup_pi S r (b, color_count s t)) * x (stab_sup_pi S r (b, den s t)) = x (stab_sup_pi S r (b, none)) ^ 2 := by
  fin_cases t
  · simpa [eqns, constraint_vector, Y, color_count, den, sub_eq_zero] using hx (.inr (.inr (b, s, 0)))
  · simpa [eqns, constraint_vector, Y, color_count, den, sub_eq_zero] using hx (.inr (.inr (b, s, 2)))

private theorem generator_pair_nonzero {b : Fin (r + 1)} (hb : x (stab_sup_pi S r (b, none)) ≠ 0) (κ : cell_type_valuation_decomposition_conditions S) :
    x (stab_sup_pi S r (b, κ)) ≠ 0 := by
  rcases κ with _ | ⟨s, t⟩
  · exact hb
  · have h0 : x (stab_sup_pi S r (b, some (s, 0))) * x (stab_sup_pi S r (b, some (s, 1))) ≠ 0 := by
      have := slice_product_identity hx b s 0
      simp only [color_count, den, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
      rw [this]; exact pow_ne_zero 2 hb
    have h2 : x (stab_sup_pi S r (b, some (s, 2))) * x (stab_sup_pi S r (b, some (s, 3))) ≠ 0 := by
      have := slice_product_identity hx b s 1
      simp only [color_count, den, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
      rw [this]; exact pow_ne_zero 2 hb
    fin_cases t
    · exact left_ne_zero_of_mul h0
    · exact right_ne_zero_of_mul h0
    · exact left_ne_zero_of_mul h2
    · exact right_ne_zero_of_mul h2

private theorem nonvanishing_cross_block {o : Fin (r + 1)} (ho : x (stab_sup_pi S r (o, none)) ≠ 0) {b : Fin (r + 1)} {κ : cell_type_valuation_decomposition_conditions S}
    (hb : x (stab_sup_pi S r (b, κ)) ≠ 0) : x (stab_sup_pi S r (b, none)) ≠ 0 := by
  intro h
  have := cross_product_symmetry hx b κ o none
  rw [h, zero_mul] at this
  exact mul_ne_zero hb ho this

end Point

section Values
variable {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}

private theorem cross_term_cancellation {y : Fin (dim S r + 1) → L} (hxy : trivial_square_zero_spec (eqns (S := S) ρ) x y) (l : Fin (r + 1))
    (κ : cell_type_valuation_decomposition_conditions S) (l' : Fin (r + 1)) (κ' : cell_type_valuation_decomposition_conditions S) :
    y (stab_sup_pi S r (l, κ)) * x (stab_sup_pi S r (l', κ')) + x (stab_sup_pi S r (l, κ)) * y (stab_sup_pi S r (l', κ')) -
      y (stab_sup_pi S r (l, κ')) * x (stab_sup_pi S r (l', κ)) - x (stab_sup_pi S r (l, κ')) * y (stab_sup_pi S r (l', κ)) = 0 := by
  have := (hxy.2 (.inl ((l, κ), (l', κ')))).2
  change directional_derivative_form_valuation_decomposition_conditions x y _ = 0 at this
  simp only [eqns, Y, directional_derivative_subtractive_valuation_decomposition_conditions, derivation_leibniz_rule_valuation_decomposition_conditions, derivation_variable_valuation_decomposition_conditions, aeval_X] at this
  linear_combination this

private theorem base_slice_solution {y : Fin (dim S r + 1) → L} (hxy : trivial_square_zero_spec (eqns (S := S) ρ) x y) {o : Fin (r + 1)}
    (ho : x (stab_sup_pi S r (o, none)) ≠ 0) :
    trivial_square_zero_spec ρ (fun m => x (stab_sup_pi S r (m, none))) (fun m => y (stab_sup_pi S r (m, none))) := by
  refine ⟨fun h => ho (congrFun h o), fun i => ⟨aeval_vanishing_on_slice (fun i => (hxy.2 i).1) i none, ?_⟩⟩
  have := (hxy.2 (.inr (.inl (i, none)))).2
  change directional_derivative_form_valuation_decomposition_conditions x y _ = 0 at this
  simp only [eqns] at this
  rw [derivation_rename] at this
  exact this

private theorem linear_shift_identity (M : ℕ) (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1)) (X W : Fin (r + 1) → L) (t : L) :
    ratio_expression M c Λ b X (fun m => W m + t * X m) = ratio_expression M c Λ b X W + t * ratio_expression M c Λ b X X := by
  simp only [ratio_expression]
  rw [mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem coefficient_evaluation_bridge (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) (ω : gluing_data_structure_derivation_height_main ρ) {o : Fin (r + 1)}
    (h_nonvanishing_2 : ω.Λ o = ∅) (ho : x (stab_sup_pi S r (o, none)) ≠ 0) (a : Fin ω.g) {b : Fin (r + 1)} {κ : cell_type_valuation_decomposition_conditions S}
    (hj : x (stab_sup_pi S r (b, κ)) ≠ 0) (y : Fin (dim S r + 1) → L) :
    ratio_expression (ω.M + 1) (coeff ω (sum_equiv_fin S ω.g (.inl a)) (stab_sup_pi S r (b, κ))) (neighborhood_filter_valuation_decomposition_conditions ω.Λ (stab_sup_pi S r (b, κ)))
      (stab_sup_pi S r (b, κ)) x y =
    ratio_expression ω.M (ω.c a b) (ω.Λ b) b (fun m => x (stab_sup_pi S r (m, none)))
      (fun m => y (stab_sup_pi S r (m, κ)) * x (stab_sup_pi S r (b, none)) / x (stab_sup_pi S r (b, κ))) := by
  have h_witness_65 := nonvanishing_cross_block hx ho hj
  have hunit : ∀ l ∈ ω.Λ b, x (stab_sup_pi S r (l, none)) ≠ 0 :=
    ω.unit L _ (fun i => aeval_vanishing_on_slice hx i none) ⟨o, h_nonvanishing_2, ho⟩ b h_witness_65
  have hcol : (x ∘ fun m => stab_sup_pi S r (m, κ)) =
      (x (stab_sup_pi S r (b, κ)) / x (stab_sup_pi S r (b, none))) • fun m => x (stab_sup_pi S r (m, none)) := by
    funext m
    have := cross_product_symmetry hx m κ b none
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  have hf : ∀ l, (if stab_sup_pi S r (l, κ) ∈ neighborhood_filter_valuation_decomposition_conditions ω.Λ (stab_sup_pi S r (b, κ)) then
      x (stab_sup_pi S r (b, κ)) / x (stab_sup_pi S r (l, κ)) else 1) =
      (if l ∈ ω.Λ b then x (stab_sup_pi S r (b, none)) / x (stab_sup_pi S r (l, none)) else 1) := by
    intro l
    by_cases hl : l ∈ ω.Λ b
    · rw [if_pos (membership_in_image_set.2 (Or.inl ⟨hl, rfl⟩)), if_pos hl]
      have := cross_product_symmetry hx l κ b none
      have h_last_bound := hunit l hl
      have h_gen_nonzero := generator_pair_nonzero hx h_last_bound κ
      rw [div_eq_div_iff h_gen_nonzero h_last_bound]
      linear_combination -this
    · rw [if_neg hl]
      split_ifs with h
      · rcases membership_in_image_set.1 h with ⟨h', -⟩ | ⟨-, rfl⟩
        · exact absurd h' hl
        · exact div_self hj
      · rfl
  have key : ∀ l, ∑ κ', aeval x (coeff ω (sum_equiv_fin S ω.g (.inl a)) (stab_sup_pi S r (b, κ)) (stab_sup_pi S r (l, κ'))) *
      (if stab_sup_pi S r (l, κ') ∈ neighborhood_filter_valuation_decomposition_conditions ω.Λ (stab_sup_pi S r (b, κ)) then x (stab_sup_pi S r (b, κ)) / x (stab_sup_pi S r (l, κ')) else 1) *
      y (stab_sup_pi S r (l, κ')) = x (stab_sup_pi S r (b, κ)) ^ (ω.M + 2) / x (stab_sup_pi S r (b, none)) ^ (ω.M + 1) *
      (aeval (fun m => x (stab_sup_pi S r (m, none))) (ω.c a b l) *
        (if l ∈ ω.Λ b then x (stab_sup_pi S r (b, none)) / x (stab_sup_pi S r (l, none)) else 1) *
        (y (stab_sup_pi S r (l, κ)) * x (stab_sup_pi S r (b, none)) / x (stab_sup_pi S r (b, κ)))) := by
    intro l
    rw [Finset.sum_eq_single κ (fun κ' _ h => by simp [coeff, linear_coefficient, h]) (by simp), hf l]
    simp only [coeff, Equiv.symm_apply_apply, linear_coefficient, if_true, map_mul, Y, aeval_X, aeval_rename, hcol,
      aeval_homogeneous_scaling_valuation_decomposition_conditions (ω.homogeneous a b l), div_pow]
    field_simp
    ring
  simp only [ratio_expression]
  rw [sum_reindex_pairing, Finset.sum_congr rfl fun l _ => key l, ← Finset.mul_sum,
    div_eq_div_iff (pow_ne_zero _ hj) (pow_ne_zero _ h_witness_65), div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_iff (pow_ne_zero _ h_witness_65)]
  ring

private theorem divided_difference_ratio_identity (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) (ω : gluing_data_structure_derivation_height_main ρ) (s : S) (t : Fin 2)
    {b : Fin (r + 1)} (height_bound_bilinear : ∀ κ, x (stab_sup_pi S r (b, κ)) ≠ 0) (κ : cell_type_valuation_decomposition_conditions S) (y : Fin (dim S r + 1) → L) :
    ratio_expression (ω.M + 1) (coeff ω (sum_equiv_fin S ω.g (.inr (s, t))) (stab_sup_pi S r (b, κ))) (neighborhood_filter_valuation_decomposition_conditions ω.Λ (stab_sup_pi S r (b, κ)))
      (stab_sup_pi S r (b, κ)) x y =
    y (stab_sup_pi S r (b, color_count s t)) / x (stab_sup_pi S r (b, color_count s t)) - y (stab_sup_pi S r (b, none)) / x (stab_sup_pi S r (b, none)) := by
  have kernel_nonzero : (b, (none : cell_type_valuation_decomposition_conditions S)) ≠ (b, color_count s t) := by simp [color_count]
  simp only [ratio_expression]
  rw [Fintype.sum_eq_add (stab_sup_pi S r (b, none)) (stab_sup_pi S r (b, color_count s t)) ((stab_sup_pi S r).injective.ne kernel_nonzero) ?_]
  · have hnd := slice_product_identity hx b s t
    have h0 := height_bound_bilinear none
    have hn := height_bound_bilinear (color_count s t)
    have hj := height_bound_bilinear κ
    rcases κ with _ | kappa_witness_2
    · have e1 : (if stab_sup_pi S r (b, none) ∈ neighborhood_filter_valuation_decomposition_conditions ω.Λ (stab_sup_pi S r (b, none)) then
          x (stab_sup_pi S r (b, none)) / x (stab_sup_pi S r (b, none)) else 1) = 1 := by
        split_ifs <;> simp [h0]
      have e2 : stab_sup_pi S r (b, color_count s t) ∉ neighborhood_filter_valuation_decomposition_conditions ω.Λ (stab_sup_pi S r (b, none)) := by
        rw [membership_in_image_set]; simp [color_count]
      have hd : x (stab_sup_pi S r (b, den s t)) = x (stab_sup_pi S r (b, none)) ^ 2 / x (stab_sup_pi S r (b, color_count s t)) := by
        rw [eq_div_iff hn, ← hnd, mul_comm]
      rw [e1, if_neg e2]
      simp only [coeff, Equiv.symm_apply_apply, special_coefficient, if_true, Ne.symm kernel_nonzero, if_false, map_neg, map_pow,
        map_mul, Y, aeval_X, hd]
      field_simp
      ring
    · have e1 : stab_sup_pi S r (b, none) ∈ neighborhood_filter_valuation_decomposition_conditions ω.Λ (stab_sup_pi S r (b, some kappa_witness_2)) := membership_in_image_set.2 (Or.inr ⟨by simp, rfl⟩)
      have e2 : stab_sup_pi S r (b, color_count s t) ∈ neighborhood_filter_valuation_decomposition_conditions ω.Λ (stab_sup_pi S r (b, some kappa_witness_2)) := membership_in_image_set.2 (Or.inr ⟨by simp, rfl⟩)
      rw [if_pos e1, if_pos e2]
      simp only [coeff, Equiv.symm_apply_apply, special_coefficient, if_true, Ne.symm kernel_nonzero, if_false, map_neg, map_pow,
        map_mul, Y, aeval_X, reduceCtorEq]
      field_simp
      ring
  · intro j ⟨h1, h2⟩
    obtain ⟨q, rfl⟩ := (stab_sup_pi S r).surjective j
    have h_coeff_eq_11 : q ≠ (b, none) := fun h => h1 (by rw [h])
    have h2' : q ≠ (b, color_count s t) := fun h => h2 (by rw [h])
    simp [coeff, special_coefficient, h_coeff_eq_11, h2']

private theorem linear_interpolation_ratio_formula {y : Fin (dim S r + 1) → L} (hxy : trivial_square_zero_spec (eqns (S := S) ρ) x y) {b : Fin (r + 1)}
    {κ : cell_type_valuation_decomposition_conditions S} (h_witness_65 : x (stab_sup_pi S r (b, none)) ≠ 0) (hj : x (stab_sup_pi S r (b, κ)) ≠ 0) :
    (fun m => y (stab_sup_pi S r (m, κ)) * x (stab_sup_pi S r (b, none)) / x (stab_sup_pi S r (b, κ))) =
      fun m => y (stab_sup_pi S r (m, none)) + (y (stab_sup_pi S r (b, κ)) / x (stab_sup_pi S r (b, κ)) -
        y (stab_sup_pi S r (b, none)) / x (stab_sup_pi S r (b, none))) * x (stab_sup_pi S r (m, none)) := by
  funext m
  have Mi := cross_product_symmetry (fun i => (hxy.2 i).1) m κ b none
  have D := cross_term_cancellation hxy m κ b none
  have key : y (stab_sup_pi S r (m, κ)) * x (stab_sup_pi S r (b, none)) * x (stab_sup_pi S r (b, none)) =
      y (stab_sup_pi S r (m, none)) * x (stab_sup_pi S r (b, none)) * x (stab_sup_pi S r (b, κ)) +
      (y (stab_sup_pi S r (b, κ)) * x (stab_sup_pi S r (b, none)) - x (stab_sup_pi S r (b, κ)) * y (stab_sup_pi S r (b, none))) *
        x (stab_sup_pi S r (m, none)) := by
    linear_combination x (stab_sup_pi S r (b, none)) * D - y (stab_sup_pi S r (b, none)) * Mi
  rw [← mul_div_mul_right _ _ h_witness_65, key]
  field_simp

end Values

theorem coeff_of_homogeneous_via_fin_succ (ω : gluing_data_structure_derivation_height_main ρ) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (j j' : Fin (dim S r + 1)) : (coeff ω a j j').IsHomogeneous (ω.M + 1) := by
  have hp : ∀ (i : Fin (dim S r + 1)) (n : ℕ), ((X i : MvPolynomial _ k) ^ n).IsHomogeneous n :=
    fun i n => by simpa using (isHomogeneous_X k i).pow n
  obtain ⟨a, rfl⟩ := (sum_equiv_fin S ω.g).surjective a
  rcases a with a | ⟨s, t⟩
  · simp only [coeff, Equiv.symm_apply_apply, linear_coefficient]
    split_ifs
    · have h := (isHomogeneous_X k (stab_sup_pi S r (((stab_sup_pi S r).symm j).1, ((stab_sup_pi S r).symm j).2))).mul
        ((ω.homogeneous a ((stab_sup_pi S r).symm j).1 ((stab_sup_pi S r).symm j').1).rename_isHomogeneous
          (f := fun m => stab_sup_pi S r (m, ((stab_sup_pi S r).symm j).2)))
      rw [show 1 + ω.M = ω.M + 1 from Nat.add_comm _ _] at h
      exact h
    · exact isHomogeneous_zero _ _ _
  · simp only [coeff, Equiv.symm_apply_apply, special_coefficient]
    split_ifs
    · exact (hp _ _).neg
    · exact (hp _ _).mul (isHomogeneous_X _ _)
    · exact hp _ _
    · exact isHomogeneous_zero _ _ _

theorem nonvanishing_on_support_valuation_decomposition_conditions (ω : gluing_data_structure_derivation_height_main ρ) (L : Type) [Field L] [Algebra k L] (x : Fin (dim S r + 1) → L)
    (hx : ∀ i, aeval x (eqns ρ i) = 0) (hint : has_empty_index (neighborhood_filter_valuation_decomposition_conditions ω.Λ) x) (b : Fin (dim S r + 1)) (hb : x b ≠ 0) :
    ∀ l ∈ neighborhood_filter_valuation_decomposition_conditions ω.Λ b, x l ≠ 0 := by
  obtain ⟨o, h_nonvanishing_2, ho⟩ := empty_preimage_nonvanishing hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (stab_sup_pi S r).surjective b
  have h_witness_65 := nonvanishing_cross_block hx ho hb
  intro l hl
  obtain ⟨⟨l, κ'⟩, rfl⟩ := (stab_sup_pi S r).surjective l
  rcases membership_in_image_set.1 hl with ⟨hl, -⟩ | ⟨-, rfl⟩
  · exact generator_pair_nonzero hx (ω.unit L _ (fun i => aeval_vanishing_on_slice hx i none) ⟨o, h_nonvanishing_2, ho⟩ b h_witness_65 l hl) κ'
  · exact generator_pair_nonzero hx h_witness_65 κ'

theorem divided_diff_self_vanishes (ω : gluing_data_structure_derivation_height_main ρ) (L : Type) [Field L] [Algebra k L] (x : Fin (dim S r + 1) → L)
    (hx : ∀ i, aeval x (eqns ρ i) = 0) (hint : has_empty_index (neighborhood_filter_valuation_decomposition_conditions ω.Λ) x) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (b : Fin (dim S r + 1)) (hb : x b ≠ 0) :
    ratio_expression (ω.M + 1) (coeff ω a b) (neighborhood_filter_valuation_decomposition_conditions ω.Λ b) b x x = 0 := by
  obtain ⟨o, h_nonvanishing_2, ho⟩ := empty_preimage_nonvanishing hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (stab_sup_pi S r).surjective b
  obtain ⟨a, rfl⟩ := (sum_equiv_fin S ω.g).surjective a
  have h_witness_65 := nonvanishing_cross_block hx ho hb
  rcases a with a | ⟨s, t⟩
  · rw [coefficient_evaluation_bridge hx ω h_nonvanishing_2 ho a hb]
    have : (fun m => x (stab_sup_pi S r (m, κ)) * x (stab_sup_pi S r (b, none)) / x (stab_sup_pi S r (b, κ))) =
        fun m => x (stab_sup_pi S r (m, none)) := by
      funext m
      rw [div_eq_iff hb]
      exact cross_product_symmetry hx m κ b none
    rw [this]
    exact ω.kind_one_indicator L _ (fun i => aeval_vanishing_on_slice hx i none) ⟨o, h_nonvanishing_2, ho⟩ a b h_witness_65
  · rw [divided_difference_ratio_identity hx ω s t (generator_pair_nonzero hx h_witness_65), div_self (generator_pair_nonzero hx h_witness_65 _), div_self h_witness_65, sub_self]

theorem divided_diff_base_independent (ω : gluing_data_structure_derivation_height_main ρ) (L : Type) [Field L] [Algebra k L] (x y : Fin (dim S r + 1) → L)
    (hxy : trivial_square_zero_spec (eqns (S := S) ρ) x y) (hint : has_empty_index (neighborhood_filter_valuation_decomposition_conditions ω.Λ) x) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (b b' : Fin (dim S r + 1)) (hb : x b ≠ 0) (hb' : x b' ≠ 0) :
    ratio_expression (ω.M + 1) (coeff ω a b) (neighborhood_filter_valuation_decomposition_conditions ω.Λ b) b x y = ratio_expression (ω.M + 1) (coeff ω a b') (neighborhood_filter_valuation_decomposition_conditions ω.Λ b') b' x y := by
  have hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0 := fun i => (hxy.2 i).1
  obtain ⟨o, h_nonvanishing_2, ho⟩ := empty_preimage_nonvanishing hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (stab_sup_pi S r).surjective b
  obtain ⟨⟨b', κ'⟩, rfl⟩ := (stab_sup_pi S r).surjective b'
  obtain ⟨a, rfl⟩ := (sum_equiv_fin S ω.g).surjective a
  have h_witness_65 := nonvanishing_cross_block hx ho hb
  have constant_term_nonzero := nonvanishing_cross_block hx ho hb'
  have hX : ∀ i, aeval (fun m => x (stab_sup_pi S r (m, none))) (ρ i) = 0 := fun i => aeval_vanishing_on_slice hx i none
  rcases a with a | ⟨s, t⟩
  · rw [coefficient_evaluation_bridge hx ω h_nonvanishing_2 ho a hb, coefficient_evaluation_bridge hx ω h_nonvanishing_2 ho a hb', linear_interpolation_ratio_formula hxy h_witness_65 hb, linear_interpolation_ratio_formula hxy constant_term_nonzero hb',
      linear_shift_identity, linear_shift_identity, ω.kind_one_indicator L _ hX ⟨o, h_nonvanishing_2, ho⟩ a b h_witness_65,
      ω.kind_one_indicator L _ hX ⟨o, h_nonvanishing_2, ho⟩ a b' constant_term_nonzero, mul_zero, mul_zero, add_zero, add_zero]
    exact ω.glue L _ _ (base_slice_solution hxy ho) ⟨o, h_nonvanishing_2, ho⟩ a b b' h_witness_65 constant_term_nonzero
  · rw [divided_difference_ratio_identity hx ω s t (generator_pair_nonzero hx h_witness_65), divided_difference_ratio_identity hx ω s t (generator_pair_nonzero hx constant_term_nonzero)]
    have Mi := cross_product_symmetry hx b (color_count s t) b' none
    have D := cross_term_cancellation hxy b (color_count s t) b' none
    rw [div_sub_div _ _ (generator_pair_nonzero hx h_witness_65 _) h_witness_65, div_sub_div _ _ (generator_pair_nonzero hx constant_term_nonzero _) constant_term_nonzero,
      div_eq_div_iff (mul_ne_zero (generator_pair_nonzero hx h_witness_65 _) h_witness_65) (mul_ne_zero (generator_pair_nonzero hx constant_term_nonzero _) constant_term_nonzero)]
    linear_combination x (stab_sup_pi S r (b, none)) * x (stab_sup_pi S r (b', color_count s t)) * D -
      (y (stab_sup_pi S r (b, none)) * x (stab_sup_pi S r (b', color_count s t)) + y (stab_sup_pi S r (b', color_count s t)) * x (stab_sup_pi S r (b, none))) * Mi

end valuation_height_bounds_4.derivation_height_main.conditional_derivative_property
