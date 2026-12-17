module
public import Proofs.arithmetic_equidistribution_2
public import Proofs.stalk_definedness_generic_point
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open AlgebraicGeometry NumberField Polynomial Finset proper_integral_group_object_etale_derivations_galois_spectrum bounded_height_framework.V.extended_scheme_height_properties

namespace norm_bounds_and_valuation_specialization

section Norms
variable (hL : product_formula_axiom) {F : Type} [Field F] [NumberField F] (w : theory_with_continuous_lub F)
include hL

private theorem bound_monotone_in_divisibility_height_bound_valuation_framework {N M : ℕ+} (h : N ∣ M) : w.bound N ≤ w.bound M := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := (hL F).2.1 w N c
  obtain ⟨h3, -⟩ := (hL F).2.1 w c c
  rw [h2]
  exact le_mul_of_one_le_right (zero_le_one.trans h1) h3

private theorem bound_mul_pow_two_ideal_sheaf_norm_bounds_and_valuation (N : ℕ+) (n : ℕ) : w.bound 2 ^ n * w.bound N = w.bound (2 ^ n *
    N) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, ← ((hL F).2.1 w 2 _).2.1, pow_succ', mul_assoc]

private theorem weight_norm_one : w.norm 1 = 1 := by
  obtain ⟨hm, -, -, hz, -⟩ := (hL F).1 w 1 1
  have kernel_nonzero : w.norm 1 ≠ 0 := fun h => one_ne_zero (hz.1 h)
  rw [mul_one] at hm
  exact (mul_eq_left₀ kernel_nonzero).1 hm.symm

private theorem pow_norm_eq_list_norm (y : F) (n : ℕ) : w.norm (y ^ n) = w.norm y ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, weight_norm_one hL]
  | succ n ih => rw [pow_succ, ((hL F).1 w _ _).1, ih, pow_succ]

private theorem weight_norm_sum_bound (x : ℕ → F) (M : ℝ) (hM : 0 ≤ M) (n : ℕ) (hx : ∀ m < n, w.norm (x m)
    ≤ M) :
    w.norm (∑ m ∈ range n, x m) ≤ w.bound 2 ^ n * M := by
  induction n with
  | zero => simpa using ((hL F).1 w 0 0).2.2.2.1.2 rfl ▸ hM
  | succ n ih =>
    have hb := ((hL F).2.1 w 2 2).1
    rw [sum_range_succ]
    calc w.norm (∑ m ∈ range n, x m + x n)
        ≤ w.bound 2 * max (w.norm (∑ m ∈ range n, x m)) (w.norm (x n)) := ((hL F).1 w _ _).2.2.2.2
      _ ≤ w.bound 2 * (w.bound 2 ^ n * M) :=
          mul_le_mul_of_nonneg_left (max_le (ih fun m hm => hx m (hm.trans n.lt_succ_self))
            ((hx n n.lt_succ_self).trans (le_mul_of_one_le_left hM (one_le_pow₀ hb))))
            (zero_le_one.trans hb)
      _ = w.bound 2 ^ (n + 1) * M := by ring

private theorem norm_element_bound_from_polynomial (n : ℕ) (hn : 0 < n) (y : F) (d : ℕ → F) (A : ℝ) (hA : 1 ≤ A)
    (hd : ∀ m < n, w.norm (d m) ≤ A) (h : y ^ n = ∑ m ∈ range n, d m * y ^ m) :
    w.norm y ≤ w.bound 2 ^ n * A := by
  have hb := ((hL F).2.1 w 2 2).1
  have h1 : 1 ≤ w.bound 2 ^ n * A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) hA
  by_cases hr : w.norm y ≤ 1
  · exact hr.trans h1
  rw [not_le] at hr
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hsum := weight_norm_sum_bound hL w (fun m => d m * y ^ m) (A * w.norm y ^ n)
    (mul_nonneg (zero_le_one.trans hA) (pow_nonneg (zero_le_one.trans hr.le) _)) (n + 1) fun m hm
        => by
      rw [((hL F).1 w _ _).1, pow_norm_eq_list_norm hL]
      exact mul_le_mul (hd m hm) (pow_le_pow_right₀ hr.le (Nat.lt_succ_iff.1 hm))
        (pow_nonneg (zero_le_one.trans hr.le) _) (zero_le_one.trans hA)
  rw [← h, pow_norm_eq_list_norm hL] at hsum
  have key : w.norm y * w.norm y ^ n ≤ (w.bound 2 ^ (n + 1) * A) * w.norm y ^ n := by
    calc w.norm y * w.norm y ^ n = w.norm y ^ (n + 1) := by ring
      _ ≤ w.bound 2 ^ (n + 1) * (A * w.norm y ^ n) := hsum
      _ = (w.bound 2 ^ (n + 1) * A) * w.norm y ^ n := by ring
  exact le_of_mul_le_mul_right key (pow_pos (one_pos.trans hr) _)

end Norms

section Integral
variable {k : Type} [Field k] {K : Type} [Field K] [Algebra k K]

private theorem integral_element_polynomial_relation_norm_bounds_and_valuation_specialization {ι : Type} (T : ι → K) (g : K)
    (hg : ∀ O : ValuationSubring K, (∀ j, T j ∈ O) → (∀ c, algebraMap k K c ∈ O) → g ∈ O) :
    ∃ (n : ℕ) (d : ℕ → K), 0 < n ∧ (∀ m, d m ∈ Algebra.adjoin k (Set.range T)) ∧
      g ^ n = ∑ m ∈ range n, d m * g ^ m := by
  set S := Set.range T ∪ Set.range (algebraMap k K)
  have hint : IsIntegral (Subring.closure S) g := by
    have h : g ∈ (integralClosure (Subring.closure S) K).toSubring := by
      rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
      rintro ⟨O, hO⟩
      exact hg O (fun j => hO (Or.inl ⟨j, rfl⟩)) fun c => hO (Or.inr ⟨c, rfl⟩)
    exact h
  obtain ⟨p, hp, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hint
  have hle : Subring.closure S ≤ (Algebra.adjoin k (Set.range T)).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨j, rfl⟩ | ⟨c, rfl⟩)
    · exact Algebra.subset_adjoin ⟨j, rfl⟩
    · exact Subalgebra.algebraMap_mem _ c
  have hn : 0 < p.natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [Polynomial.Monic.natDegree_eq_zero hp] at h0
    rw [h0, eval₂_one] at homogeneous_form_eval_diophantine_approximation_main_2
    exact one_ne_zero homogeneous_form_eval_diophantine_approximation_main_2
  refine ⟨p.natDegree, fun m => -((p.coeff m : Subring.closure S) : K), hn,
    fun m => neg_mem (hle (p.coeff m).2), ?_⟩
  rw [eval₂_eq_sum_range, sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at homogeneous_form_eval_diophantine_approximation_main_2
  simp only [neg_mul, sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_right homogeneous_form_eval_diophantine_approximation_main_2

end Integral

section chart_data_matrix_quadratic_forms
variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}

private theorem affine_open_tuple_generates {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht :
    valuation_structure_polynomial_separation_degree U t)
    (j : Fin s) {x : V.X} (hx : x ∈ U.1) : formally_rational_at_point x (t j) :=
  (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hx

private theorem common_point_valuation_subring (hC : valuation_subring_stalk_existence) (hU : stalk_valuation_morphisms) {U U' :
    V.X.affineOpens} {s s' : ℕ}
    {t : Fin s → V.K} {t' : Fin s' → V.K} (ht : valuation_structure_polynomial_separation_degree U t) (ht' : valuation_structure_polynomial_separation_degree U' t')
    (kernel_nonzero : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1) (O : ValuationSubring V.K)
    (hO : ∀ j, Sum.elim t t' j ∈ O) (hk : ∀ c, algebraMap k V.K c ∈ O) :
    ∃ x ∈ U.1, x ∈ U'.1 ∧ ∀ g, formally_rational_at_point x g → g ∈ O := by
  have hadj : ∀ {r : ℕ} (u : Fin r → V.K), (∀ j, u j ∈ O) → ∀ f ∈ Algebra.adjoin k (Set.range u),
      f ∈ O := by
    intro r u hu f hf
    induction hf using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hu j
    | algebraMap c => exact hk c
    | add _ _ _ _ ha hb => exact O.add_mem _ _ ha hb
    | mul _ _ _ _ ha hb => exact O.mul_mem _ _ ha hb
  obtain ⟨x, hx, hdx⟩ := hC k V U O kernel_nonzero fun f hf =>
    hadj t (fun j => hO (Sum.inl j)) f ((ht f).1 hf)
  obtain ⟨y, hy, hdy⟩ := hC k V U' O hne' fun f hf =>
    hadj t' (fun j => hO (Sum.inr j)) f ((ht' f).1 hf)
  obtain rfl := hU k V O x y hdx hdy
  exact ⟨x, hx, hy, fun g ⟨a, ha⟩ => ha ▸ hdx.1 a⟩

private theorem quotient_of_regular_functions {D : V.divisor_data} {U U' : V.X.affineOpens} {f f' : V.K} (hf :
    D.ratio_regular_on_affine U f)
    (hf' : D.ratio_regular_on_affine U' f') {x : V.X} (hx : x ∈ U.1) (hx' : x ∈ U'.1) : regular_and_invertible x (f' / f)
        := by
  have h := (hf' x hx').mul (hf x hx).mem_inv_x
  have he := D.divisor_eqn_nonzero x
  convert h using 1
  rw [inv_div, div_mul_div_cancel₀ he]

end chart_data_matrix_quadratic_forms

section Values
variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {F : Type} [Field F] [Algebra k F]

private theorem norm_pow_nat (P : V.pointed_stalk_hom F) {g : V.K} (hg : formally_rational_at_point P.pt g) (n : ℕ) :
    P.gen_element_of_index_schanuel_main_existence (g ^ n) = P.gen_element_of_index_schanuel_main_existence g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), pointed_stalk_hom.evaluation_on_constants, map_one]
  | succ n ih =>
    rw [pow_succ, P.evaluation_multiplicative_quadratic_form_evaluation_properties ((stalk_image_subring P.pt).pow_mem hg n) hg, ih, pow_succ]

private theorem valuation_additive_on_ideal (P : V.pointed_stalk_hom F) {ι : Type} (S : Finset ι) {u : ι → V.K}
    (hu : ∀ i, formally_rational_at_point P.pt (u i)) : P.gen_element_of_index_schanuel_main_existence (∑ i ∈ S, u i) = ∑ i ∈ S, P.gen_element_of_index_schanuel_main_existence (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ← map_zero (algebraMap k V.K), pointed_stalk_hom.evaluation_on_constants, map_zero]
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha, P.derivation_map_add (hu a) ((stalk_image_subring P.pt).sum_mem fun i _ => hu
        i), ih]

private theorem specialization_preserves_polynomial_relation (P : V.pointed_stalk_hom F) {g : V.K} {d : ℕ → V.K} {n : ℕ} (hg : formally_rational_at_point P.pt g)
    (hd : ∀ m, formally_rational_at_point P.pt (d m)) (h : g ^ n = ∑ m ∈ range n, d m * g ^ m) :
    P.gen_element_of_index_schanuel_main_existence g ^ n = ∑ m ∈ range n, P.gen_element_of_index_schanuel_main_existence (d m) * P.gen_element_of_index_schanuel_main_existence g ^ m := by
  have hm : ∀ m, formally_rational_at_point P.pt (d m * g ^ m) := fun m =>
    (stalk_image_subring P.pt).mul_mem (hd m) ((stalk_image_subring P.pt).pow_mem hg m)
  have := congrArg P.gen_element_of_index_schanuel_main_existence h
  rw [norm_pow_nat P hg, valuation_additive_on_ideal P _ hm] at this
  rw [this]
  exact sum_congr rfl fun m _ => by rw [P.evaluation_multiplicative_quadratic_form_evaluation_properties (hd m) ((stalk_image_subring P.pt).pow_mem hg m),
      norm_pow_nat P hg]

end Values

private theorem uniform_bound_ratio_of_regular_functions (hL : product_formula_axiom) (theta_in_nonunits : adjoin_element_norm_bound_valuation_wronskian_derivation_main_2) (hC : valuation_subring_stalk_existence) (hU
    : stalk_valuation_morphisms)
    {k : Type} [Field k] [NumberField k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {U U' : V.X.affineOpens} {s s' : ℕ} {t :
        Fin s → V.K}
    {t' : Fin s' → V.K} (ht : valuation_structure_polynomial_separation_degree U t) (ht' : valuation_structure_polynomial_separation_degree U' t') (hne' : ∃ x, x ∈ U'.1)
    {D : V.divisor_data} {f f' : V.K} (hf : D.ratio_regular_on_affine U f) (hf' : D.ratio_regular_on_affine U' f') (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : theory_with_continuous_lub F),
      P.pt ∈ U.1 → P.pt ∈ U'.1 → (∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (t j)) ≤ w.bound N) →
        (∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (t' j)) ≤ w.bound N) →
          w.norm (P.gen_element_of_index_schanuel_main_existence (f' / f)) ≤ w.bound M ∧ w.norm (P.gen_element_of_index_schanuel_main_existence (f / f')) ≤ w.bound M := by
  by_cases kernel_nonzero : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ kernel_nonzero⟩
  set T : Fin s ⊕ Fin s' → V.K := Sum.elim t t'
  have hmem : ∀ g, (∀ x ∈ U.1, x ∈ U'.1 → formally_rational_at_point x g) →
      ∀ O : ValuationSubring V.K, (∀ j, T j ∈ O) → (∀ c, algebraMap k V.K c ∈ O) → g ∈ O := by
    intro g hg O hO hk
    obtain ⟨x, hx, hx', h_x_ne_zero⟩ := common_point_valuation_subring hC hU ht ht' kernel_nonzero hne' O hO hk
    exact h_x_ne_zero g (hg x hx hx')
  have house_one_le_one_house_function_and_theta_polynomials : ∀ g, (∀ x ∈ U.1, x ∈ U'.1 → formally_rational_at_point x g) → ∃ M : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : theory_with_continuous_lub F),
        (∀ j, formally_rational_at_point P.pt (T j)) → (∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (T j)) ≤ w.bound N) → formally_rational_at_point
            P.pt g →
          w.norm (P.gen_element_of_index_schanuel_main_existence g) ≤ w.bound M := by
    intro g hg
    obtain ⟨n, d, hn, hd, heq⟩ := integral_element_polynomial_relation_norm_bounds_and_valuation_specialization (k := k) T g (hmem g hg)
    choose state_type_bounded_approximation_arrays h_det_nonzero using fun m => theta_in_nonunits k V _ T (d m) (hd m) N
    refine ⟨2 ^ n * ∏ m ∈ range n, state_type_bounded_approximation_arrays m, fun F _ _ _ P w hreg homogeneous_poly_eval_bound_galois_valuation_analytic_structure integer_primitive => ?_⟩
    have complex_sign_to_zmod2 := specialization_preserves_polynomial_relation P integer_primitive (fun m => (h_det_nonzero m F P w hreg homogeneous_poly_eval_bound_galois_valuation_analytic_structure).1) heq
    rw [← bound_mul_pow_two_ideal_sheaf_norm_bounds_and_valuation hL]
    refine norm_element_bound_from_polynomial hL w n hn _ _ _ ((hL F).2.1 w _ 1).1 (fun m hm => ?_) complex_sign_to_zmod2
    exact (h_det_nonzero m F P w hreg homogeneous_poly_eval_bound_galois_valuation_analytic_structure).2.trans (bound_monotone_in_divisibility_height_bound_valuation_framework hL w (dvd_prod_of_mem _ (mem_range.2 hm)))
  obtain ⟨M₁, hM₁⟩ := house_one_le_one_house_function_and_theta_polynomials (f' / f) fun x hx hx' => (quotient_of_regular_functions hf hf' hx hx').2.1
  obtain ⟨M₂, hM₂⟩ := house_one_le_one_house_function_and_theta_polynomials (f / f') fun x hx hx' => (quotient_of_regular_functions hf' hf hx' hx).2.1
  refine ⟨M₁ * M₂, fun F _ _ _ P w hP hP' hb hb' => ?_⟩
  have hreg : ∀ j, formally_rational_at_point P.pt (T j) := by
    rintro (j | j)
    · exact affine_open_tuple_generates ht j hP
    · exact affine_open_tuple_generates ht' j hP'
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (T j)) ≤ w.bound N := by
    rintro (j | j)
    · exact hb j
    · exact hb' j
  exact ⟨(hM₁ F P w hreg homogeneous_poly_eval_bound_galois_valuation_analytic_structure (quotient_of_regular_functions hf hf' hP hP').2.1).trans
      (bound_monotone_in_divisibility_height_bound_valuation_framework hL w (dvd_mul_right _ _)),
    (hM₂ F P w hreg homogeneous_poly_eval_bound_galois_valuation_analytic_structure (quotient_of_regular_functions hf' hf hP' hP).2.1).trans (bound_monotone_in_divisibility_height_bound_valuation_framework hL w
        (dvd_mul_left _ _))⟩

end norm_bounds_and_valuation_specialization

open norm_bounds_and_valuation_specialization in
theorem main_implication_chain_1_holds_valuation_wronskian_derivation_main : norm_bounds_and_valuation_specialization := by
  intro hL theta_in_nonunits hC hU k _ _ V q s 𝒜 D f l hf h_w_lt_one x
  obtain ⟨i₀, hx⟩ := 𝒜.covers x
  refine ⟨𝒜.U i₀, f i₀, s, 𝒜.t i₀, hx, hf i₀, 𝒜.psi_eval_dense_set_cover_map i₀, fun N => ?_⟩
  choose M hM using fun i => uniform_bound_ratio_of_regular_functions hL theta_in_nonunits hC hU (𝒜.psi_eval_dense_set_cover_map i) (𝒜.psi_eval_dense_set_cover_map i₀)
      ⟨x, hx⟩
    (hf i) (hf i₀) N
  refine ⟨∏ i, M i, fun F _ _ _ P w hP hsupp homogeneous_poly_eval_bound_galois_valuation_analytic_structure => ?_⟩
  obtain ⟨i, hi, hl⟩ := h_w_lt_one F P w
  have hti : ∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (𝒜.t i j)) ≤ w.bound N :=
    hi.2 i₀ hP _ ((hL F).2.1 w N 1).1 homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  obtain ⟨h₁, h₂⟩ := hM i F P w hi.1 hP hti homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have hdvd := bound_monotone_in_divisibility_height_bound_valuation_framework hL w (dvd_prod_of_mem M (mem_univ i))
  have h_ramification_bound : regular_and_invertible P.pt (D.eqn P.pt) := by
    by_contra h
    exact hsupp h
  have hui : regular_and_invertible P.pt (f i) := by
    have := (hf i P.pt hi.1).mul h_ramification_bound
    rwa [div_mul_cancel₀ _ (D.divisor_eqn_nonzero _)] at this
  have hg := quotient_of_regular_functions (hf i) (hf i₀) hi.1 hP
  have complex_sign_to_zmod2 : P.gen_element_of_index_schanuel_main_existence (f i₀) = P.gen_element_of_index_schanuel_main_existence (f i₀ / f i) * P.gen_element_of_index_schanuel_main_existence (f i) := by
    rw [← P.evaluation_multiplicative_quadratic_form_evaluation_properties hg.2.1 hui.2.1, div_mul_cancel₀ _ hui.1]
  have hinv : P.gen_element_of_index_schanuel_main_existence (f i / f i₀) = (P.gen_element_of_index_schanuel_main_existence (f i₀ / f i))⁻¹ := by
    rw [← P.evaluation_inv hg, inv_div]
  have analyticity_hyp := (hL F).1 w
  have hpos : 0 < w.norm (P.gen_element_of_index_schanuel_main_existence (f i₀ / f i)) :=
    lt_of_le_of_ne (analyticity_hyp _ 0).2.2.1 fun h => (P.evaluation_nonzero_iff_valuation.2 hg) ((analyticity_hyp _ 0).2.2.2.1.1
        h.symm)
  have h_norm_positive : 0 < w.norm (P.gen_element_of_index_schanuel_main_existence (f i)) :=
    lt_of_le_of_ne (analyticity_hyp _ 0).2.2.1 fun h => (P.evaluation_nonzero_iff_valuation.2 hui) ((analyticity_hyp _ 0).2.2.2.1.1
        h.symm)
  rw [hl, complex_sign_to_zmod2, (analyticity_hyp _ _).1, Real.log_mul hpos.ne' h_norm_positive.ne',
    show ∀ a b : ℝ, -a + (b + a) = b from fun a b => by ring]
  rw [hinv, (analyticity_hyp _ 0).2.1] at h₂
  rw [abs_le]
  constructor
  · rw [neg_le, ← Real.log_inv]
    exact Real.log_le_log (inv_pos.2 hpos) (h₂.trans hdvd)
  · exact Real.log_le_log hpos (h₁.trans hdvd)

end bounded_height_framework.distance_completeness
