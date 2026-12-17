module
public import Proofs.good_point_height_bounds
public import Proofs.derivation_wronskian_bound
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.V.extended_scheme_height_properties.degree_bound_rational_evaluation diophantine_approximation_height_bounds
open bounded_height_framework.height_bound_valuation_framework bounded_height_framework.height_bound_valuation_framework.derivation_wronskian_height

namespace shifted_error_bound

theorem base_case_schanuel_main_existence {τ K : Type} [CommRing K] (y : τ → K) : bounded_dependence_with_constant 2 y (1 : K) := by
  obtain ⟨-, -, hX, hC, -, bound_add_diophantine_approximation_bounds_7, -⟩ := bounded_poly_closure_properties_holds (Option τ) τ 1 1 (X none) (C (-1))
  refine ⟨X none + C (-1), fun h => ?_, bound_add_diophantine_approximation_bounds_7 (hX none) (hC (-1) (by norm_num)), by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

open Classical in
def mv_poly_selector {ι K : Type} [Fintype ι] [Zero K] (w : ι → K) (i : ι) :
    MvPolynomial (Fin (Nat.card (support_subtype w) + 1)) ℤ :=
  if h : w i = 0 then 0 else X (support_index_succ w i h)

theorem mv_poly_selector_eval {ι K : Type} [Fintype ι] [Field K] (w : ι → K) (i : ι) :
    aeval (pad_with_one w w) (mv_poly_selector w i) = w i := by
  unfold mv_poly_selector
  split_ifs with h
  · rw [map_zero, h]
  · rw [aeval_X, pad_with_one_at_support]

theorem mv_poly_degree_and_eval {ι K : Type} [Fintype ι] [Field K] (w : ι → K) {g : ℕ}
    {p : MvPolynomial ι ℤ} (hp : bounded_height_number_field_structure g p) :
    bounded_height_number_field_structure (2 * g) (aeval (mv_poly_selector w) p) ∧ aeval (pad_with_one w w) (aeval (mv_poly_selector w) p) = aeval w p := by
  obtain ⟨-, h0, hX, -, -, -, -, -, -, -, -, homogeneous_form_eval_diophantine_approximation_main_2, -⟩ :=
    bounded_poly_closure_properties_holds ι (Fin (Nat.card (support_subtype w) + 1)) g 1 p 0
  obtain ⟨-, k_nonneg, hX', -⟩ := bounded_poly_closure_properties_holds (Fin (Nat.card (support_subtype w) + 1)) ι 1 1 0 0
  refine ⟨?_, ?_⟩
  · have hb := homogeneous_form_eval_diophantine_approximation_main_2 hp (mv_poly_selector w) fun i => by
      unfold mv_poly_selector
      split_ifs
      · exact k_nonneg
      · exact hX' _
    rwa [mul_one, ← two_mul] at hb
  · rw [aeval_eq_bind₁, aeval_bind₁]
    exact congrArg (fun v => aeval v p) (funext (mv_poly_selector_eval w))

theorem iterated_grow_function_height_bound {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]
    (h_eval_eq_15 : property_v_evaluation_determinant) (h_intro_var2 : distance_completeness.geometric_height_bound_statements.number_field_valuation_subring_maps) {A : ℕ → ℕ} {e : ℕ → ℕ → ℕ}
    {err : ℕ → ℕ → ℝ → ℝ} (h_log_le : height_bound_counting_lift.height_bound_with_linear_coefficient (fun _ P m f => ∀ i, valuation_ring_condition_height_bound_valuation_framework P m 0 (f i)) A e err)
    {ι : Type} [Fintype ι] (w : ι → K) (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι)
    (ht : AlgebraicIndependent ℚ fun l => w (T l)) (hw : ∀ o, bounded_dependence_with_constant g (fun l => w (T l)) (w o))
    (f : Fin (n + 1) → K) (hf : ∀ i, bounded_rational_expression g w (f i)) (h_det_norm_lower_bound : tensor_valuation_condition k m (fun l => w (T l)) f)
    (product_valuation_bound_relation_valuation_construction : IsTranscendenceBasis ℚ fun l => w (T l)) (shift_deriv : Basis (Fin n) K (Derivation ℚ K K))
    (hι : Fintype.card ι ≤ g + 2) (hmn : m + n ≤ g + 1) (F : Type) [Field F] [NumberField F] (w' : ι → F)
    (hspec : zero_preserving_map w w') :
    bounded_algebraic_dependence (e ((g + 2) ^ 2) (finrank ℚ F)) (fun l => w' (T l)) ∨
      Height.logHeight (pad_with_one w w') / finrank ℚ F ≤
        err ((g + 2) ^ 2) (finrank ℚ F) (Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l)
  have j_plus_one_le_t : derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv t ≠ 0 := wronskian_nonzero_for_transcendence_basis_degree_bound_rational_evaluation shift_deriv t product_valuation_bound_relation_valuation_construction
  set P := pair_instance_from_basis w hgen shift_deriv
  set f' : Fin (P.n + 1) → P.K := fun i => f i * derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv t ^ m
  set s := (g + 2) ^ 2 with hs
  have hg3 : g + 3 ≤ s := by rw [hs]; nlinarith
  have h_shift_two : 2 * g + m * n ≤ s := by
    have h1 : m * n ≤ (g + 1) * (g + 1) := (Nat.mul_le_mul (by omega) (by omega) : m * n ≤ _)
    rw [hs]; nlinarith
  have eq_inv_right : P.M ≤ Fintype.card ι := pair_M_bounded_by_card w hgen shift_deriv
  have hPx : ∀ l, bounded_dependence_with_constant s t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · rw [P.x_zero]
      exact evaluation_divisibility_monotone (base_case_schanuel_main_existence t) (by omega)
    · exact evaluation_divisibility_monotone (hw _) (by omega)
  have htne : ∀ l, w (T l) ≠ 0 := fun l => ht.ne_zero l
  obtain ⟨T', h_aux_surj, h_injective_15⟩ : ∃ T' : Fin n → Fin (P.M + 1), (∀ l, pad_with_one w w (T' l) = t l) ∧
      ∀ (F : Type) [One F] (w' : ι → F) (l : Fin n), pad_with_one w w' (T' l) = w' (T l) :=
    ⟨fun l => support_index_succ w (T l) (htne l), fun l => pad_with_one_at_support w w _ (htne l),
      fun _ _ w' l => pad_with_one_at_support w w' _ (htne l)⟩
  have wronskian_vanishing_membership : (P.x ∘ T' : Fin P.n → P.K) = t := funext h_aux_surj
  have group_convolution_form : ∀ i, f' i / P.determinant_ratio (P.x ∘ T') ^ m = f i * (∏ l, t l) ^ m := by
    intro i
    rw [eq_D, show derivation_wronskian_determinant_degree_bound_rational_evaluation P.shift_deriv (P.x ∘ T') = derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv t from
      congrArg (derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv) wronskian_vanishing_membership]
    change f i * derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv t ^ m / (derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv t / ∏ l, pad_with_one w w (T' l)) ^ m = _
    simp only [h_aux_surj]
    exact field_power_division_simplify j_plus_one_le_t
  have bounded_expr : ∀ i, bounded_rational_expression s P.x (f' i / P.determinant_ratio (P.x ∘ T') ^ m) := by
    intro i
    rw [group_convolution_form i]
    obtain ⟨a, b', ha, hb', corollary_Q, hab⟩ := hf i
    obtain ⟨main_implication_one_holds_number_theoretic_transfer, hae⟩ := mv_poly_degree_and_eval w ha
    obtain ⟨hb2, hbe⟩ := mv_poly_degree_and_eval w hb'
    let T'' : Fin n → Fin (Nat.card (support_subtype w) + 1) := fun l => support_index_succ w (T l) (htne l)
    refine ⟨aeval (mv_poly_selector w) a * (∏ l, X (T'' l)) ^ m, aeval (mv_poly_selector w) b',
      poly_degree_monotone_algebraic_independence_bounding (degree_bound_after_monomial_multiplication main_implication_one_holds_number_theoretic_transfer T'' m) h_shift_two, poly_degree_monotone_algebraic_independence_bounding hb2 (by omega), ?_, ?_⟩
    · exact fun h => corollary_Q (hbe.symm.trans h)
    · have e1 : aeval (pad_with_one w w) (aeval (mv_poly_selector w) b') * (f i * (∏ l, t l) ^ m) =
          aeval (pad_with_one w w) (aeval (mv_poly_selector w) a * (∏ l, X (T'' l)) ^ m) := by
        rw [hbe, map_mul, map_pow, map_prod, hae]
        simp only [aeval_X, T'', pad_with_one_at_support]
        rw [← mul_assoc, hab]
      exact e1
  have h_witness_117 : height_bound_counting_lift.good_index_and_degree_bound s P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => constant_one_genericity _⟩, ?_, bounded_expr⟩
    · change P.M + 1 ≤ s
      omega
    · rw [wronskian_vanishing_membership]
      exact ht
    · intro l
      rw [wronskian_vanishing_membership]
      exact hPx l
    · change m + 0 + (n + 1) ≤ s
      omega
  have gauss_valuation_on_polynomials : ∀ i, valuation_ring_condition_height_bound_valuation_framework P m 0 (f' i) :=
    derivation_wronskian_vanishing h_eval_eq_15 h_intro_var2 w hgen shift_deriv t htne j_plus_one_le_t f h_det_norm_lower_bound
  have h_ratio_in_oval : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    algebraic_independence_of_scaled_ratios h_det_norm_lower_bound (pow_ne_zero m j_plus_one_le_t)
  rcases h_log_le s P T' m f' h_witness_117 gauss_valuation_on_polynomials h_ratio_in_oval F (pad_with_one w w') (preserved_under_padding hspec) with hE | hH
  · exact Or.inl (property_preserved_under_pointwise_equality (fun l => h_injective_15 F w' l) hE)
  · right
    have h0 : P.height_from_valuations (pad_with_one w w') = 0 := pair_vanishes w hgen shift_deriv _
    rw [h0, mul_zero, zero_add] at hH
    exact hH

end shifted_error_bound

open shifted_error_bound in
theorem shifted_error_bound_holds : shifted_error_bound := by
  intro h_symplectic_invariance h_theta_transform h_eval_eq_15 h_intro_var2 A e err h_log_le g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_det_norm_lower_bound F _ _ _ x hx hxb
  have hgen : gen w = ⊤ := adjoin_element_generates V θ hb hθ
  have h_finite_type_8 : has_transcendence_basis k V.adjoin_y_gamma n := generation_bound_from_relations t w ht hw hgen
  have product_valuation_bound_relation_valuation_construction : IsTranscendenceBasis ℚ t := transcendence_basis_from_generating_algebraic_independent t w ht hw hgen
  obtain ⟨shift_deriv⟩ := h_theta_transform _ n (h_symplectic_invariance k _ n h_finite_type_8)
  have h_injective_21 : Function.Injective T := fun l l' h => ht.injective (by simp only [t, h])
  have hm_root : n ≤ V.M + 1 := by simpa using Fintype.card_le_of_injective T h_injective_21
  obtain ⟨project_shifted_filter, h_aeval_eq_map⟩ : ∃ project_shifted_filter : Option (Fin (V.M + 1)) → F,
      project_shifted_filter = fun o => o.elim (algebraMap k F θ) fun i => x i / x b := ⟨_, rfl⟩
  have hspec : zero_preserving_map w project_shifted_filter := h_aeval_eq_map ▸ divided_difference_is_regular_at_point V θ hb x hx hxb
  rcases iterated_grow_function_height_bound h_eval_eq_15 h_intro_var2 h_log_le w hgen (fun l => some (T l)) ht hw f hf h_det_norm_lower_bound product_valuation_bound_relation_valuation_construction shift_deriv
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega) F project_shifted_filter hspec with hE | hH
  · left
    have hyT : (fun l => project_shifted_filter (some (T l))) = fun l => x (T l) / x b := by subst h_aeval_eq_map; rfl
    rw [hyT] at hE
    exact hE
  · right
    have finrank_pos_3 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hxy : Height.logHeight x ≤ Height.logHeight (pad_with_one w project_shifted_filter) := by
      rw [← Height.logHeight_smul_eq_logHeight x (inv_ne_zero hxb)]
      refine log_height_bound_by_padded w project_shifted_filter _ fun l hl => ⟨some l, ?_, ?_⟩
      · rw [Ne, quotient_var_vanishes_iff_in_ideal]
        intro hI
        apply hl
        have := hx.2 (X l) hI
        simp only [aeval_X] at this
        simp [this]
      · simp [h_aeval_eq_map, div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right hxy finrank_pos_3.le).trans hH

end bounded_height_framework.transcendence_degree_height_bounds
