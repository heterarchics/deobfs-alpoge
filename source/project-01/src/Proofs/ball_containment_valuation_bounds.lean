module
public import Proofs.log_height_bound_main
public import Proofs.degree_bound_monotonicity
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.main_log_height_bound_2
open MvPolynomial bounded_height_framework_2.V.primcodable_structure Fintype

namespace main_prop_without_aux_data

section approximation_condition_weighted_triple_approximation
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem coeff_bound_variable_coefficient_bound_shift (i : σ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 i

private theorem coeff_bound_mul_coefficient_bound_shift (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g' Q) : bounded_height_number_field_conditions (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem height_rename_height_degree_bounds_2 (f : σ → τ) (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (rename f P) :=
  (bounded_poly_closure_properties_holds σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem order_bound_sum (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, bounded_height_number_field_conditions g (f i)) :
    bounded_height_number_field_conditions (g + s.card) (∑ i ∈ s, f i) :=
  ((bounded_poly_closure_properties_holds σ τ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

private theorem height_matrix_det_bound [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, bounded_height_number_field_conditions g (M i j)) : bounded_height_number_field_conditions (card τ * (g + card τ)) M.det :=
  (bounded_poly_closure_properties_holds σ τ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end approximation_condition_weighted_triple_approximation

variable {𝒞 : Cone} {g : ℕ} (𝓗 : cone_polynomial_data 𝒞 g) {τ : Type}

private def linear_entry_poly (a₀ : 𝒞.θ) (c : 𝓗.E) (q : τ × 𝓗.E) :
    MvPolynomial ((𝒞.θ ⊕ 𝒞.η) ⊕ τ × (𝒞.θ ⊕ 𝒞.η)) ℤ :=
  ∑ c', rename Sum.inl (𝓗.R a₀ c q.2 c') * X (Sum.inr (q.1, Sum.inl c'))

private def determinant_matrix_poly (a₀ : 𝒞.θ) {k : ℕ} (col : Fin k → τ × 𝓗.E) (row : Fin k → 𝓗.E) :
    MvPolynomial ((𝒞.θ ⊕ 𝒞.η) ⊕ τ × (𝒞.θ ⊕ 𝒞.η)) ℤ :=
  (Matrix.of fun i j => linear_entry_poly 𝓗 a₀ (row i) (col j)).det

private theorem aeval_determinant_eq {S : Type} [CommRing S] (a₀ : 𝒞.θ) (x : 𝒞.θ ⊕ 𝒞.η → S)
    (v : τ → 𝒞.θ ⊕ 𝒞.η → S) {k : ℕ} (col : Fin k → τ × 𝓗.E) (row : Fin k → 𝓗.E) :
    aeval (Sum.elim x fun q : τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) (determinant_matrix_poly 𝓗 a₀ col row) =
      submatrix_det (fun c q => 𝓗.swap_properties x a₀ (v q.1) c q.2) col row := by
  rw [determinant_matrix_poly, AlgHom.map_det]
  unfold submatrix_det
  congr 1
  ext i j
  simp [linear_entry_poly, cone_polynomial_data.swap_properties, aeval_rename]

private theorem valuation_determinant_poly_bound {s : ℕ} (hS : 𝓗.conditions s) (a₀ : 𝒞.θ) {k : ℕ} (col : Fin k → τ × 𝓗.E)
    (row : Fin k → 𝓗.E) : bounded_height_number_field_conditions (k * (s + 1 + card 𝒞.θ + k)) (determinant_matrix_poly 𝓗 a₀ col row) := by
  have hp : ∀ c (q : τ × 𝓗.E), bounded_height_number_field_conditions (s + 1 + card 𝒞.θ) (linear_entry_poly 𝓗 a₀ c q) := fun c q =>
    order_bound_sum Finset.univ _ fun c' _ =>
      coeff_bound_mul_coefficient_bound_shift (height_rename_height_degree_bounds_2 Sum.inl (hS.triple_from_pair.2.2.1 a₀ c q.2 c')) (coeff_bound_variable_coefficient_bound_shift _)
  have h := height_matrix_det_bound (Matrix.of fun i j => linear_entry_poly 𝓗 a₀ (row i) (col j)) fun i j => hp (row i) (col j)
  rw [Fintype.card_fin] at h
  exact h

private theorem determinant_zero_when_underdetermined {ε κ S : Type} [Fintype ε] [CommRing S] (N : ε → κ → S) {k : ℕ}
    (hk : card ε < k) (col : Fin k → κ) : submatrix_det N col = 0 := by
  funext row
  have height_bound_bilinear : ¬ Function.Injective row := fun h => by
    have := Fintype.card_le_of_injective row h
    simp at this
    omega
  obtain ⟨i, j, hij, kernel_nonzero⟩ := Function.not_injective_iff.mp height_bound_bilinear
  show (Matrix.of fun i j => N (row i) (col j)).det = 0
  exact Matrix.det_zero_of_row_eq kernel_nonzero (by funext l; simp [hij])

private theorem determinant_zero_cols_nonzero {ε κ S : Type} [CommRing S] [Nontrivial S] (N : ε → κ → S)
    (col : Fin 0 → κ) : submatrix_det N col ≠ 0 := fun h => by
  have := congrFun h Fin.elim0
  simp [submatrix_det, Matrix.det_isEmpty] at this

end main_prop_without_aux_data

open main_prop_without_aux_data in
public theorem main_theorem_main_log_height_bound : main_prop_without_aux_data := by
  intro G hG hT s e g 𝒞 𝓗 E _ F _ _ w a₀ T shift_deriv x v hS orthogonal_bracket_yields_scalar hgen
  classical
  obtain ⟨⟨hL, -⟩, -⟩ := hT
  have h_extra_40 : size_bound_class.inverse_and_integer_relation_preservation G := hL.1
  have derivation_bound : size_bound_class.derivation_preserves_bound G := hL.2.2.2.2.2.2.2.1
  have h_valuation_norm : size_bound_class.commutator_in_span G := hL.2.2.2.2.2.2.2.2.1
  set padic_definable_families := fun c (q : E.τ × 𝓗.E) => 𝓗.swap_properties w a₀ (fun l => shift_deriv q.1 (w l)) c q.2
  set bounded_integer_matrix_independent_structure := fun c (q : E.τ × 𝓗.E) => 𝓗.swap_properties x a₀ (v q.1) c q.2
  let bounded_matrix_structure : ℕ → Prop := fun k => ∃ col : Fin k → E.τ × 𝓗.E, submatrix_det padic_definable_families col ≠ 0
  set k := Nat.findGreatest bounded_matrix_structure (card 𝓗.E)
  have h_k_le_card : k ≤ card 𝓗.E := Nat.findGreatest_le _
  obtain ⟨col, hcol⟩ : bounded_matrix_structure k := Nat.findGreatest_spec (Nat.zero_le _) ⟨Fin.elim0, determinant_zero_cols_nonzero padic_definable_families _⟩
  have hw1 : ∀ col' : Fin (k + 1) → E.τ × 𝓗.E, submatrix_det padic_definable_families col' = 0 := by
    intro col'
    by_cases h : k + 1 ≤ card 𝓗.E
    · by_contra kernel_nonzero
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) h ⟨col', kernel_nonzero⟩
    · exact determinant_zero_when_underdetermined padic_definable_families (by omega) col'
  have hx1 : ∀ col' : Fin (k + 1) → E.τ × 𝓗.E, submatrix_det bounded_integer_matrix_independent_structure col' = 0 := by
    intro col'
    funext row
    exact (aeval_determinant_eq 𝓗 a₀ x v col' row).symm.trans (hgen.evaluation_ratio_identity _
      ((aeval_determinant_eq 𝓗 a₀ w (fun t l => shift_deriv t (w l)) col' row).trans (congrFun (hw1 col') row)))
  obtain ⟨h_ne_pair, h_ne_iff⟩ := Function.ne_iff.mp hcol
  by_cases hx0 : submatrix_det bounded_integer_matrix_independent_structure col h_ne_pair = 0
  · left
    have hnum := hS.main_conjunction_of_bounds
    have he1 : e ≤ G e := (hG.B_lt_C e).le
    have e2_intertwining : e ≤ G^[2] e := hG.iterate_G_ge_b 2 e
    have h_iterate_grow : G e ≤ G^[2] e := hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl
    have hz : ∀ l, bounded_dependence_with_constant (G^[2] e) E.y
        ((Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => shift_deriv q.1 (w q.2)) l) := by
      rintro (l | ⟨t, l⟩)
      · exact bounded_algebraic_dependence_degree_monotone e2_intertwining (hgen.fg_implies_finite_span.2.2 l)
      · have hc := (h_extra_40 E e (w (.inl a₀)) (w (.inl a₀)) (hgen.fg_implies_finite_span.2.2 _) (hgen.fg_implies_finite_span.2.2 _)).2.2.2.2.2
        have weighted_monomial_function : E.smooth_nonvanishing_theta_structure (G e) fun i => shift_deriv t (E.y i) := by
          refine ⟨hgen.fg_implies_finite_span.1.trans he1, hgen.fg_implies_finite_span.1.trans he1, fun i => ?_⟩
          show bounded_dependence_with_constant (G e) E.y (shift_deriv t (E.y i))
          rw [hgen.dual t i]
          split_ifs
          · simpa using hc 1 (by simp [Nat.one_le_two_pow])
          · simpa using hc 0 (by simp)
        exact derivation_bound E (G e) (shift_deriv t) (w l) weighted_monomial_function (bounded_algebraic_dependence_degree_monotone he1 (hgen.fg_implies_finite_span.2.2 l))
    have hcard : card 𝒞.θ ≤ s := by
      have : card 𝒞.θ ≤ card (𝒞.θ ⊕ 𝒞.η) := by simp [Fintype.card_sum]
      omega
    have h_det_norm_lower_bound : 3 * e + 1 ≤ G e := by
      have h1 := hG.2 e
      have h2 : (e + 2) ^ 2 ≤ (e + 2) ^ (e + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have hsize : k * (s + 1 + card 𝒞.θ + k) ≤ G^[2] e :=
      hG.valuation_mul_mono (i := 1) (x := k) (y := s + 1 + card 𝒞.θ + k) (by show k ≤ G e; omega)
        (by show s + 1 + card 𝒞.θ + k ≤ G e; omega)
    have hb := poly_degree_monotone_algebraic_independence_bounding hsize (valuation_determinant_poly_bound 𝓗 hS a₀ col h_ne_pair)
    have kernel_nonzero : aeval (Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => shift_deriv q.1 (w q.2)) (determinant_matrix_poly 𝓗 a₀ col h_ne_pair) ≠ 0 := by
      exact (aeval_determinant_eq 𝓗 a₀ w (fun t l => shift_deriv t (w l)) col h_ne_pair).trans_ne h_ne_iff
    obtain ⟨H, h_alg_indep_apply, h_second_component_25, h_coeff_degree_3⟩ := h_valuation_norm E (G^[2] e) _ (Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => shift_deriv q.1 (w q.2))
      (Sum.inl ∘ Sum.inl ∘ T) _
      (funext fun t => congrFun hgen.free t) hz hb kernel_nonzero
    have field_descent_to_valuation : G (G^[2] e) ≤ G^[9] e := by
      rw [← Function.iterate_succ_apply' G 2 e]
      exact hG.lift_iterate_monotone (by norm_num) le_rfl
    refine ⟨H, h_alg_indep_apply, poly_degree_monotone_algebraic_independence_bounding field_descent_to_valuation h_second_component_25, ?_⟩
    have house_zero_eq_zero_house_function_and_theta_polynomials : aeval (Sum.elim x fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) (determinant_matrix_poly 𝓗 a₀ col h_ne_pair) = 0 :=
      (aeval_determinant_eq 𝓗 a₀ x v col h_ne_pair).trans hx0
    have hH := h_coeff_degree_3 F (Sum.elim x fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) hgen.evaluation_ratio_identity house_zero_eq_zero_house_function_and_theta_polynomials
    simpa only [Function.comp_def, Sum.elim_inl] using hH
  · exact Or.inr ⟨k, col, ⟨hcol, hw1⟩, ⟨fun h => hx0 (congrFun h h_ne_pair), hx1⟩⟩

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.main_log_height_bound_2
