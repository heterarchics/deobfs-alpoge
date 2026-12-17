import Proofs.mv_poly_eval_subring

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open Polynomial

variable {L : Type} [Field L] [CharZero L] {n : ℕ} {T : Fin (n + 1) → L} {O : ValuationSubring L}

theorem unit_valuation_is_one_transcendence_valuation_bounds {V : ValuationSubring L} {w : L} (h0 : w ≠ 0) (h : w ∈ V) (h' : w⁻¹ ∈ V) : V.valuation w = 1 :=
  ((V.valuation_le_one_iff _).2 h).eq_or_lt.resolve_right fun l =>
    (V.mem_nonunits_iff_or.1 (V.mem_nonunits_iff.2 l)).elim h0 fun e => e h'

theorem multivar_poly_valuation_bound {σ : Type} {x : σ → L} {V : ValuationSubring L} {γ : V.ValueGroup} (hγ : 1 ≤ γ)
    (h : ∀ i, V.valuation (x i) ≤ γ) {J : MvPolynomial σ ℤ} {C : ℕ} (left_kernel_of_one_minus_eps : J.totalDegree ≤ C) :
    V.valuation (eval_ring_hom_transcendence_valuation_bounds_3 x J) ≤ γ ^ C := by
  conv_lhs => rw [J.as_sum, map_sum]
  refine V.valuation.map_sum_le fun μ hμ => ?_
  rw [adjoin_aeval_eq, MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  refine (mul_le_of_le_one_left' (valuation_int_le_one_transcendence_valuation_bounds _ _)).trans ((Finset.prod_le_prod' (g := fun i => γ ^ μ i) fun i _ => by
    rw [map_pow]; exact pow_le_pow_left' (h i) _).trans ?_)
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ hγ ((MvPolynomial.le_totalDegree hμ).trans left_kernel_of_one_minus_eps)

def integral_dependence_pred (T : Fin (n + 1) → L) (w a : L) : Prop :=
  ∀ V : ValuationSubring L, (∀ i, T i ∈ V) → (∀ q : ℚ, (q : L) ∈ V) → w⁻¹ ∈ V → a ∈ V

variable (δ : Derivation ℤ L L)

theorem derivative_preserves_valuation_subring {V : ValuationSubring L} (h1 : ∀ i, T i ∈ V) (h2 : ∀ q : ℚ, (q : L) ∈ V) (h3 : ∀ i, δ (T i) ∈ V)
    (x : MvPolynomial (Fin (n + 1)) ℚ) : δ (mvPolynomial_eval_ring_hom T x) ∈ V := by
  induction x using MvPolynomial.induction_on with
  | C a => simp [delta_rational_is_zero]
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, δ.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (mvPolynomial_eval_mem_subring V h1 h2 p) (by simpa using h3 i)) (mul_mem (mvPolynomial_eval_mem_subring V h1 h2 _) hp)

variable [IsAlgClosed L] [Algebra.IsAlgebraic (kernel_sub T) L]

theorem integral_dependence_pred.gamma_in_level3_implies_L_property {w a : L} (hw : w ∈ kernel_sub T) (h : integral_dependence_pred T w a) (g : L ≃ₐ[kernel_sub T] L) : integral_dependence_pred T w (g a) := fun V h1 h2 h3 =>
  ValuationSubring.mem_comap.1 (h (V.comap (g : L →+* L)) (fun i => mem_comap_of_mem_valuation_subring g (mem_adjoin_range_T T i) (h1 i))
    (fun q => mem_comap_of_mem_valuation_subring g (SubfieldClass.ratCast_mem _ q) (h2 q)) (mem_comap_of_mem_valuation_subring g (inv_mem hw) h3))

theorem derivative_minpoly_factorization {K : Type} [Field K] [CharZero K] [Algebra K L] [Algebra.IsAlgebraic K L] (b : L) :
    ∃ s : Multiset L, aeval b (derivative (minpoly K b)) = (s.map (b - ·)).prod ∧
      ∀ x, x ∈ s ↔ x ≠ b ∧ ∃ g : L ≃ₐ[K] L, g b = x := by
  classical
  have := extension_is_normal (K := K) (L := L)
  have hi : IsIntegral K b := Algebra.IsIntegral.isIntegral b
  have hm := (minpoly.monic hi).map (algebraMap K L)
  have hr : ∀ x, x ∈ ((minpoly K b).map (algebraMap K L)).roots ↔ ∃ g : L ≃ₐ[K] L, g b = x := fun x => by
    rw [mem_roots hm.ne_zero, IsRoot, eval_map_algebraMap]
    exact ⟨minpoly.exists_algEquiv_of_root' hi.isAlgebraic, by
      rintro ⟨g, rfl⟩; rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have e := (IsAlgClosed.splits _).eval_root_derivative hm ((hr b).2 ⟨1, rfl⟩)
  rw [derivative_map, eval_map_algebraMap] at e
  exact ⟨_, e, fun x => by
    rw [(nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable K b))).mem_erase_iff, hr]⟩

theorem integral_dependence_pred.shift_deriv (hT : AlgebraicIndependent ℚ T) (hδ : ∀ i, δ (T i) ∈ over_element_in_subring T) {W : MvPolynomial (Fin (n + 1)) ℚ}
    (hW : W ≠ 0) {units_subgroup : IntermediateField (kernel_sub T) L} [FiniteDimensional (kernel_sub T) units_subgroup] (hS : good_element_structure_valuation_integral_closure_convergence T units_subgroup (mvPolynomial_eval_ring_hom T W))
    (a : units_subgroup) (ha : integral_dependence_pred T (mvPolynomial_eval_ring_hom T W) a) : integral_dependence_pred T (mvPolynomial_eval_ring_hom T W) (δ a) := by
  classical
  intro V h1 h2 h3
  have hF := algebraic_independent_consequence (y := T) hT fun _ => .inl rfl
  have hw : mvPolynomial_eval_ring_hom T W ∈ kernel_sub T := mvPolynomial_eval_mem_subring _ (mem_adjoin_range_T T) (SubfieldClass.ratCast_mem _) W
  have u := unit_valuation_is_one_transcendence_valuation_bounds (hF.spectrum_ncard hW) (mvPolynomial_eval_mem_subring V h1 h2 W) h3
  have disjoint_complement_and_subgroup := derivative_preserves_valuation_subring δ h1 h2 fun i => mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 (hδ i) V h1
  have iterated_shift_composition : ∀ c : kernel_sub T, integral_dependence_pred T (mvPolynomial_eval_ring_hom T W) c → δ c ∈ V := fun c hc => by
    obtain ⟨m, hm⟩ := hF.clear nat_is_unit_in_mvPolynomial (a := (c : L)) hW fun π hπ d => by
      obtain ⟨V', hV⟩ := local_open_set_approximation_transcendence_valuation_bounds _ L _ π hF.inj hπ
      refine ⟨V', hV, fun g => hc.gamma_in_level3_implies_L_property hw g V' (fun i => by simpa using (hV (MvPolynomial.X i)).1)
        (fun q => by simpa using (hV (MvPolynomial.C q)).1) ?_⟩
      rw [← V'.valuation_le_one_iff, map_inv₀, hV.lift_mul_invariance d, inv_one]
    obtain ⟨x, hx⟩ := hF.integral_element_in_image_transcendence_valuation_bounds (b := ⟨_, mul_mem (pow_mem hw m) c.2⟩) hm
    change _ = mvPolynomial_eval_ring_hom T W ^ m * (c : L) at hx
    have := sub_mem (disjoint_complement_and_subgroup x) (mul_mem (hc V h1 h2 h3) (disjoint_complement_and_subgroup (W ^ m)))
    rw [hx, δ.leibniz, map_pow (mvPolynomial_eval_ring_hom T), smul_eq_mul, smul_eq_mul, add_sub_cancel_right] at this
    exact ratfunc_membership (by rw [map_pow, u, one_pow]) this
  have key : ∀ b : units_subgroup, integral_dependence_pred T (mvPolynomial_eval_ring_hom T W) b → (∀ ι ∈ Finset.univ.erase units_subgroup.val, V.valuation (b - ι b) = 1) → δ b ∈ V := by
    intro b hb hs
    obtain ⟨s, e, hs'⟩ := derivative_minpoly_factorization (K := kernel_sub T) (b : L)
    have u' : V.valuation (aeval (b : L) (derivative (minpoly (kernel_sub T) (b : L)))) = 1 := by
      rw [e, map_multiset_prod, Multiset.map_map]
      refine Multiset.prod_eq_one fun x hx => ?_
      obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨ne, g, rfl⟩ := (hs' ρ).1 hρ
      exact hs (real_span_lie units_subgroup g) (Finset.mem_erase.2 ⟨fun e => ne (AlgHom.congr_fun e b), Finset.mem_univ _⟩)
    rw [← V.valuation_le_one_iff, derivation_formula_via_minpoly (K := kernel_sub T) δ, map_div₀, u', div_one, Valuation.map_neg]
    exact valuation_polynomial_sum_le_one _ (fun c => δ (algebraMap (kernel_sub T) L c)) ((V.valuation_le_one_iff _).2 (hb V h1 h2 h3)) fun i =>
      (V.valuation_le_one_iff _).2 (iterated_shift_composition _ fun V' a1 a2 a3 => finsupp_eval_mem_submodule V'.toSubring (fun g => hb.gamma_in_level3_implies_L_property hw g V' a1 a2 a3) i)
  have cl : ∀ (x y : units_subgroup) (m : ℕ), integral_dependence_pred T (mvPolynomial_eval_ring_hom T W) x → integral_dependence_pred T (mvPolynomial_eval_ring_hom T W) y → integral_dependence_pred T (mvPolynomial_eval_ring_hom T W) (x - m * y : units_subgroup) :=
    fun x y m hx hy V' a1 a2 a3 => by
      simpa using sub_mem (hx V' a1 a2 a3) (mul_mem (natCast_mem V' m) (hy V' a1 a2 a3))
  obtain ⟨y, hy, one_le_y_x, y2⟩ := multiset_product_of_family (v := V.valuation) (fun m hm => unit_valuation_is_one_transcendence_valuation_bounds (Nat.cast_ne_zero.2 hm) (natCast_mem V m)
      (by simpa using h2 (m : ℚ)⁻¹)) (fun x : units_subgroup => integral_dependence_pred T (mvPolynomial_eval_ring_hom T W) x) (fun V' _ _ _ => zero_mem V') cl
    (fun (ι : units_subgroup →ₐ[kernel_sub T] L) x => x - ι x) (fun ι x y m => by simp; ring) (fun ι x hx => by
      obtain ⟨g, hg⟩ := embedding_extends_to_automorphism units_subgroup ι
      exact (V.valuation_le_one_iff _).2 (sub_mem (hx V h1 h2 h3) (hg x ▸ hx.gamma_in_level3_implies_L_property hw g V h1 h2 h3)))
    (Finset.univ.erase units_subgroup.val) fun ι hι => by
      obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := hS V h1 h2 u units_subgroup.val ι (Finset.ne_of_mem_erase hι).symm
      exact ⟨b, fun V' a1 a2 _ => mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 bound_iterated V' a1 a2, k_leq_R_bound⟩
  obtain ⟨m, hm⟩ := y2 a ha
  have := add_mem (key _ (cl a y m ha hy) hm) (mul_mem (natCast_mem V m) (key y hy one_le_y_x))
  simpa using this

theorem Over.closure_implies_universe_membership (hT : AlgebraicIndependent ℚ T) (hO : Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O) (d0 : δ (T 0) = T 0)
    (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) : (∀ b : kernel_sub T, ∃ c, δ (algebraMap (kernel_sub T) L b) = algebraMap (kernel_sub T) L c) ∧
      (∀ a, O.valuation (δ a) ≤ O.valuation a) ∧ ∀ a, O.valuation a ≤ 1 → O.valuation (δ a) < 1 := by
  have h := hO.over_implies hT
  have hκ := algebraic_independence_implies_property (algebraic_independent_shifted hT)
  have hF := h.uniform_ratio_holds hκ h.lt (mem_adjoin_range_T T 0) (c := 1) (by simp)
  have hX := h.over hκ h.lt
  have disjoint_complement_and_subgroup := delta_of_eval_eq_eval_derivative δ (fun x => delta_vanishes_on_integral_closure δ d1 (hκ.k x)) d0
  have hL := (valuation_ring_element_in_valuation hT hO).closure_implies_universe_membership δ (hX.approx_log hF prime_X δ (fun x => disjoint_complement_and_subgroup x ▸ (hX _).1) (by rw [eval_ring_hom_X_transcendence_valuation_bounds, d0]))
  exact ⟨hF.shift_deriv δ fun x => ⟨_, disjoint_complement_and_subgroup x⟩, hL, fun a => derivation_valuation_strict_bound_transcendence_valuation_bounds δ (valuation_ring_element_in_valuation hT hO).nat hL
    (hX.derivation_strict_valuation_bound_algebra_map hF prime_X δ fun x => disjoint_complement_and_subgroup x ▸ (hX _).2.2 (dvd_mul_right _ _))⟩

theorem minpoly_degree_bounded_by_finrank_transcendence_valuation_bounds {K L : Type} [Field K] [Field L] [Algebra K L] {E : IntermediateField K L} [FiniteDimensional K E]
    {a : L} (ha : a ∈ E) : (minpoly K a).natDegree ≤ Module.finrank K E := by
  have := minpoly.natDegree_le (A := K) (⟨a, ha⟩ : E)
  rwa [IntermediateField.minpoly_eq] at this

omit [IsAlgClosed L] [Algebra.IsAlgebraic (kernel_sub T) L] in
theorem norm_le_total_norm {units_subgroup : IntermediateField (kernel_sub T) L} [FiniteDimensional (kernel_sub T) units_subgroup] {a : L} (ha : a ∈ units_subgroup) :
    degree_2 T a ≤ Module.finrank (kernel_sub T) units_subgroup := minpoly_degree_bounded_by_finrank_transcendence_valuation_bounds ha

theorem auxiliary_approximation_existence_transcendence_valuation_bounds (ext : algebra_extension_step) (refl : algebraic_independence_inverse_degree_transcendence_valuation_bounds_3) (h4 : bounded_degree_and_evaluation_matrix) (reduction_coordinate_height_dichotomy : height_bounds_and_monotonicity) (hT : IsTranscendenceBasis ℚ T) (d0 : δ (T 0) = T 0)
    (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) {units_subgroup : IntermediateField (kernel_sub T) L} [FiniteDimensional (kernel_sub T) units_subgroup] {N C : ℕ}
    (hN : Module.finrank (kernel_sub T) units_subgroup = N) {J : MvPolynomial (Fin (n + 1)) ℤ} (left_kernel_of_one_minus_eps : ¬ MvPolynomial.X 0 ∣ J)
    (hC : J.totalDegree ≤ C) (hS : good_element_structure_valuation_integral_closure_convergence T units_subgroup (T 0 * eval_ring_hom_transcendence_valuation_bounds_3 T J)) (hO : Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O)
    {B : Finset (units_subgroup →ₐ[kernel_sub T] L)} (hB : truncation_cone_approximation O B) (g : (units_subgroup →ₐ[kernel_sub T] L) → L ≃ₐ[kernel_sub T] L) (hg : ∀ ι (a : units_subgroup), g ι a = ι a)
    (Δ : MvPolynomial (Fin (n + 1)) ℤ) {f : L} (vanishing_set_function_family : f ∈ units_subgroup) {D D₁ e k : ℕ} {B₀ B₁ : ℝ} (index_three : 1 ≤ B₀) (bound_iterated : 1 ≤ B₁)
    (hf : lattice_reindexing_linear_maps T f D B₀) (hΔ : lattice_reindexing_linear_maps T (T 0 ^ e * eval_ring_hom_transcendence_valuation_bounds_3 T Δ * avg_det δ (transfer_structure_linear_algebra_transfer N k) f) D₁ B₁) :
    ∃ (c : L) (G : MvPolynomial (Fin n) ℚ) (F : MvPolynomial (Fin n) ℤ),
      O.valuation (∑ ι ∈ B, g ι (avg_det δ (transfer_structure_linear_algebra_transfer N k) f) / T 0 ^ k - c) < 1 ∧ (∀ i, G.degreeOf i ≤ D + (C + 1) * k) ∧
      mvPolynomial_eval_ring_hom (tail_2 T) G = eval_ring_hom_transcendence_valuation_bounds_3 (tail_2 T) (kappa_injective n J) ^ k * c ∧ integer_matrix_properties F D₁ (N * (N * (2 * B₁) ^ N)) ∧
      eval_ring_hom_transcendence_valuation_bounds_3 (tail_2 T) F = eval_ring_hom_transcendence_valuation_bounds_3 (tail_2 T) (kappa_injective n Δ) * c := by
  classical
  have h := hO.over_implies hT.1
  have d := valuation_ring_element_in_valuation hT.1 hO
  have hy := algebraic_independent_shifted hT.1
  have hκ := algebraic_independence_implies_property hy
  obtain ⟨hK, hL, hL'⟩ := hO.closure_implies_universe_membership δ hT.1 d0 d1
  have st : ∀ a (e m : ℕ), a ∈ units_subgroup → e * δ a - m * a ∈ units_subgroup := fun a e m ha =>
    sub_mem (mul_mem (natCast_mem _ e) (derivation_power_membership δ hK units_subgroup ha)) (mul_mem (natCast_mem _ m) ha)
  have h_kronecker_mem : ∀ i, T i ∈ units_subgroup := fun i => units_subgroup.algebraMap_mem ⟨T i, mem_adjoin_range_T T i⟩
  set x := avg_det δ (transfer_structure_linear_algebra_transfer N k) f with hx
  have img_of_X : x ∈ units_subgroup := closed_set_under_delta_combination δ _ st _ vanishing_set_function_family
  have mem_valuation_subring : ∀ g : L ≃ₐ[kernel_sub T] L, O.valuation (g x) ≤ O.valuation (T 0) ^ k := fun g => by
    rw [hx, ← operator_equivariance δ g (derivation_commutes_with_galois_automorphism δ hK g)]
    refine d.graph_is_open δ d0 hL hL' (fun a => ∃ b ∈ units_subgroup, a = g b) ?_ ?_ k ⟨f, vanishing_set_function_family, rfl⟩
      ((O.valuation_le_one_iff _).2 (hO.over_element_in_subring (hf.gamma_in_level3_implies_L_property g).1))
    · rintro _ e m ⟨b, hb, rfl⟩
      exact ⟨_, st b e m hb, by simp only [derivation_commutes_with_galois_automorphism δ hK g, map_sub, map_mul, map_natCast]⟩
    · rintro _ ⟨b, hb, rfl⟩
      rw [minpoly.algEquiv_eq, ← hN]; exact norm_le_total_norm hb
  have H_satisfies_conditions : ∀ g : L ≃ₐ[kernel_sub T] L, g (x / T 0 ^ k) = g x / T 0 ^ k := fun g => by rw [map_div₀, map_pow, alg_equiv_fixes_T]
  have algebraic_integer_denominator_bound : ∀ g : L ≃ₐ[kernel_sub T] L, g x / T 0 ^ k ∈ O := fun g => by
    rw [← O.valuation_le_one_iff, map_div₀, map_pow]; exact div_le_one_of_le₀ (mem_valuation_subring g) zero_le
  set A := ∑ ι ∈ B, g ι x / T 0 ^ k with hA
  have prime_ideal_covering_property : A ∈ O := sum_mem fun ι _ => algebraic_integer_denominator_bound _
  obtain ⟨c, hc, l⟩ : ∃ c ∈ kernel_sub (tail_2 T), O.valuation (A - c) < 1 := by
    obtain ⟨b, hb⟩ := d.proportional_entries_from hB 1 ⟨_, div_mem img_of_X (pow_mem (h_kronecker_mem 0) k)⟩ fun σ => by rw [← hg, H_satisfies_conditions]; exact algebraic_integer_denominator_bound _
    simp only [← hg, H_satisfies_conditions, pow_one] at hb
    have hb' : O.valuation (A - b) < 1 := hb.trans_lt d.lt
    obtain ⟨c, hc, l⟩ := h.exists_c_close_to_b hκ b (by simpa using sub_mem prime_ideal_covering_property ((O.valuation_le_one_iff _).1 hb'.le))
    exact ⟨c, hc, by simpa using O.valuation.map_add_lt hb' l⟩
  have eisenstein_lambert_series : J ≠ 0 := by rintro rfl; exact left_kernel_of_one_minus_eps (dvd_zero _)
  have jJ : eval_ring_hom_transcendence_valuation_bounds_3 T J ≠ 0 := (algebraic_independence_implies_property hT.1).spectrum_ncard eisenstein_lambert_series
  have chart_data_axioms : eval_ring_hom_transcendence_valuation_bounds_3 T J ∈ kernel_sub T := aeval_in_subfield _ (mem_adjoin_range_T T) J
  have swap_flag : integral_dependence_pred T (T 0 * eval_ring_hom_transcendence_valuation_bounds_3 T J) x := by
    have e : T 0 * eval_ring_hom_transcendence_valuation_bounds_3 T J = mvPolynomial_eval_ring_hom T (MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X 0 * J)) := by
      rw [mvPolynomial_eval_ring_hom_eq_aeval, MvPolynomial.aeval_map_algebraMap, map_mul, MvPolynomial.aeval_X, adjoin_aeval_eq]
    have vanishing_propagation : MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X 0 * J) ≠ 0 := fun e' =>
      mul_ne_zero h.ne jJ (by rw [e, e', map_zero])
    rw [e] at hS ⊢
    refine (closed_set_under_delta_combination δ (fun a => a ∈ units_subgroup ∧ integral_dependence_pred T _ a) (fun a e m ha => ⟨st a e m ha.1, fun V a1 a2 a3 => ?_⟩) _
      ⟨vanishing_set_function_family, fun V a1 _ _ => mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 hf.1 V a1⟩).2
    refine sub_mem (mul_mem (natCast_mem _ e) (integral_dependence_pred.shift_deriv δ hT.1 (fun i => ?_) vanishing_propagation hS ⟨a, ha.1⟩ ha.2 V a1 a2 a3))
      (mul_mem (natCast_mem _ m) (ha.2 V a1 a2 a3))
    by_cases hi : i = 0
    · rw [hi, d0]; exact T_i_in T 0
    · rw [d1 i hi]; exact zero_mem _
  have ring_int_embedding := hκ.spectrum_ncard (drop_first_var_nonzero_of_not_div left_kernel_of_one_minus_eps)
  have conjecture_implies_weak_conjecture : ∀ V : ValuationSubring L, (∀ x, mvPolynomial_eval_ring_hom (tail_2 T) x ∈ V) → T 0 ∈ V → ∀ i, T i ∈ V := fun V a1 a2 =>
    Fin.cases a2 fun i => by simpa using a1 (MvPolynomial.X i)
  obtain ⟨G, hG⟩ := h.approximation_by_tau δ (algebraic_independent_consequence (y := tail_2 T) hy fun _ => .inl rfl) nat_is_unit_in_mvPolynomial d0 d1 chart_data_axioms (hκ.k _) ring_int_embedding (hO.residue_zero_iff_valuation_lt_one_etale_ring_hom J)
    (fun V a1 a2 => aeval_in_subfield V (conjecture_implies_weak_conjecture V a1 a2) J) (fun V a1 a2 => mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 hf.1 V (conjecture_implies_weak_conjecture V a1 a2)) (transfer_structure_linear_algebra_transfer N k) k
    (fun V a1 a2 a3 => swap_flag V (conjecture_implies_weak_conjecture V a1 a2) (fun q => by simpa using a1 (MvPolynomial.C q)) a3) mem_valuation_subring B g hc l
  obtain ⟨r1, r2⟩ := refl _ L (tail_2 T) hy
  set p := ∏ i, (tail_2 T i)⁻¹ with hp
  have conditional_select : p ∈ kernel_sub (tail_2 T) := prod_mem fun i _ => inv_mem (mem_adjoin_range_T _ i)
  have p0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hy.ne_zero i)
  have pu := h.one p conditional_select p0
  have gp : ∀ (g : L ≃ₐ[kernel_sub T] L), g (avg_det δ (transfer_structure_linear_algebra_transfer N k) (p ^ D * f)) = p ^ D * g x := fun g => by
    have : g p = p := g.commutes ⟨p, tail_span_le_full_span T conditional_select⟩
    rw [operator_commutes_with_kernel_multiplication δ (delta_vanishes_on_integral_closure δ d1 (pow_mem conditional_select D)), map_mul, map_pow, this]
  have inf : ∀ V : ValuationSubring L, (∀ x, mvPolynomial_eval_ring_hom (fun i => (tail_2 T i)⁻¹) x ∈ V) → T 0 ∈ V →
      p ∈ V ∧ (∀ i, T i * p ∈ V) ∧ eval_ring_hom_transcendence_valuation_bounds_3 T J * p ^ C ∈ V ∧ p ^ D * f ∈ V := fun V a1 a2 => by
    have a3 : ∀ i, (tail_2 T i)⁻¹ ∈ V := fun i => by simpa using a1 (MvPolynomial.X i)
    have complex_coeq_id : p ∈ V := prod_mem fun i _ => a3 i
    have a_le_t_minus_invR_times_J_with_Q : ∀ i, T i * p ∈ V := Fin.cases (mul_mem a2 complex_coeq_id) fun i => by
      rw [hp, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_inv_cancel_left₀ (hy.ne_zero i)]
      exact prod_mem fun i _ => a3 i
    have vp : 0 < V.valuation p := zero_lt_iff.2 (V.valuation.ne_zero_iff.2 p0)
    have g1 : 1 ≤ (V.valuation p)⁻¹ := (one_le_inv₀ vp).2 ((V.valuation_le_one_iff _).2 complex_coeq_id)
    have g2 : ∀ i, V.valuation (T i) ≤ (V.valuation p)⁻¹ := fun i => by
      rw [← one_mul (V.valuation p)⁻¹, le_mul_inv_iff₀ vp, ← map_mul]; exact (V.valuation_le_one_iff _).2 (a_le_t_minus_invR_times_J_with_Q i)
    have eta2_over_eta3_cubed : ∀ (a : L) (m : ℕ), V.valuation a ≤ (V.valuation p)⁻¹ ^ m → a * p ^ m ∈ V := fun a m ha => by
      rw [← V.valuation_le_one_iff, map_mul, map_pow]
      exact (mul_le_mul' ha le_rfl).trans_eq (by rw [← mul_pow, inv_mul_cancel₀ vp.ne', one_pow])
    exact ⟨complex_coeq_id, a_le_t_minus_invR_times_J_with_Q, eta2_over_eta3_cubed _ _ (multivar_poly_valuation_bound g1 g2 hC), mul_comm f _ ▸ eta2_over_eta3_cubed _ _ ((reduction_coordinate_height_dichotomy _ L T hT f D B₀ index_three).1 hf V _ g1 g2)⟩
  obtain ⟨G', hG'⟩ := h.approximation_by_tau δ (algebraic_independent_consequence (y := tail_2 T) r1 fun _ => .inr rfl) nat_is_unit_in_mvPolynomial d0 d1 (f := p ^ D * f) (c := p ^ D * c)
    (mul_mem chart_data_axioms (pow_mem (tail_span_le_full_span T conditional_select) (C + 1))) (mul_mem (hκ.k (kappa_injective n J)) (pow_mem conditional_select (C + 1)))
    (mul_ne_zero ring_int_embedding (pow_ne_zero _ p0)) (by rw [← sub_mul, map_mul, map_pow, pu, one_pow, mul_one]; exact hO.residue_zero_iff_valuation_lt_one_etale_ring_hom J)
    (fun V a1 a2 => by rw [pow_succ, ← mul_assoc]; exact mul_mem (inf V a1 a2).2.2.1 (inf V a1 a2).1)
    (fun V a1 a2 => (inf V a1 a2).2.2.2) (transfer_structure_linear_algebra_transfer N k) k
    (fun V a1 a2 a3 => by
      obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, -⟩ := inf V a1 a2
      have z0 := h.ne
      have iterate_four_eq_compose : p⁻¹ ∈ V := by
        convert mul_mem (mul_mem a2 iterate_three_eq_compose) a3 using 1; field_simp; ring
      rw [operator_commutes_with_kernel_multiplication δ (delta_vanishes_on_integral_closure δ d1 (pow_mem conditional_select D))]
      refine mul_mem (pow_mem i_two_ge_one D) (swap_flag V (fun i => ?_) (fun q => by simpa using a1 (MvPolynomial.C q)) ?_)
      · simpa [p0] using mul_mem (inv_gamma_mul_eq_one i) iterate_four_eq_compose
      · convert mul_mem (pow_mem i_two_ge_one (C + 1)) a3 using 1; field_simp)
    (fun g => by rw [gp, map_mul, map_pow, pu, one_pow, one_mul]; exact mem_valuation_subring g) B g (mul_mem (pow_mem conditional_select D) hc) (by
      simp only [gp, mul_div_assoc, ← Finset.mul_sum]
      rwa [← mul_sub, map_mul, map_pow, pu, one_pow, one_mul])
  have total_coeff_degree := (r2 G (D + (C + 1) * k)).2 ⟨G', by
    rw [← mvPolynomial_eval_ring_hom_eq_aeval, ← mvPolynomial_eval_ring_hom_eq_aeval, hG, hG']; ring⟩
  have idempotent_commutes_with_a : T 0 ^ (e + k) * (eval_ring_hom_transcendence_valuation_bounds_3 T Δ * (x / T 0 ^ k)) = T 0 ^ e * eval_ring_hom_transcendence_valuation_bounds_3 T Δ * x := by
    have := h.ne; field_simp; ring
  have ga : ∀ g : L ≃ₐ[kernel_sub T] L, g (eval_ring_hom_transcendence_valuation_bounds_3 T Δ * (x / T 0 ^ k)) = eval_ring_hom_transcendence_valuation_bounds_3 T Δ * (g x / T 0 ^ k) := fun g => by
    rw [map_mul, H_satisfies_conditions, (algebraic_independence_implies_property hT.1).gamma_in_level3_implies_L_property]
  have local_coefficient : eval_ring_hom_transcendence_valuation_bounds_3 T Δ * (x / T 0 ^ k) ∈ over_element_in_subring T := mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.2 ((algebraic_independence_implies_property hT.1).cauchy_seq_rat_is_int (MvPolynomial.X 0) (e + k)
    (by rw [← mem_adjoin_iff_isIntegral_transcendence_valuation_bounds, adjoin_aeval_eq, MvPolynomial.aeval_X, idempotent_commutes_with_a]; exact hΔ.1) fun π hπ dvd_map =>
      ⟨O, hO.shift_associativity MvPolynomial.X_prime hπ dvd_map, fun g => ga g ▸ mul_mem (hO Δ).1 (algebraic_integer_denominator_bound g)⟩)
  have dl := (norm_le_total_norm (mul_mem (aeval_in_subfield units_subgroup h_kronecker_mem Δ) (div_mem img_of_X (pow_mem (h_kronecker_mem 0) k)))).trans_eq hN
  have s1 := ((h4 _ L T hT _ D₁ B₁ bound_iterated).2.2 0 (e + k) local_coefficient (idempotent_commutes_with_a ▸ hΔ)).mono le_rfl (B' := N * (2 * B₁) ^ N)
    (mul_le_mul (Nat.cast_le.2 dl) (pow_le_pow_right₀ (by linarith) dl) (by positivity) (by positivity))
  have inverse_jacobian_column : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (kernel_sub T) units_subgroup L).trans hN)
  have s2 := (lattice_reindexing_linear_maps.height_sum_le_bounded_arithmetic_instances_3 B fun ι _ => s1.gamma_in_level3_implies_L_property (g ι)).mono le_rfl (B' := N * (N * (2 * B₁) ^ N))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 inverse_jacobian_column) (by positivity))
  simp only [ga, ← Finset.mul_sum] at s2
  have choice_q_H_pi_bound : O.valuation (eval_ring_hom_transcendence_valuation_bounds_3 T Δ * A - eval_ring_hom_transcendence_valuation_bounds_3 (tail_2 T) (kappa_injective n Δ) * c) < 1 := by
    rw [show eval_ring_hom_transcendence_valuation_bounds_3 T Δ * A - eval_ring_hom_transcendence_valuation_bounds_3 (tail_2 T) (kappa_injective n Δ) * c = (eval_ring_hom_transcendence_valuation_bounds_3 T Δ - eval_ring_hom_transcendence_valuation_bounds_3 (tail_2 T) (kappa_injective n Δ)) * A + eval_ring_hom_transcendence_valuation_bounds_3 (tail_2 T) (kappa_injective n Δ) * (A - c)
      by ring]
    refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 prime_ideal_covering_property)) (hO.residue_zero_iff_valuation_lt_one_etale_ring_hom Δ)
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h.lift_zero_mem (hκ.k _)))) l
  obtain ⟨F, hF⟩ := h.exists_preimage_under_j hκ h.lt ((den_one_iff_int_mul _).2 fun V hV => mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 s2.1 V
    (Fin.cases (by simpa using hV X) fun i => by simpa using hV (Polynomial.C (MvPolynomial.X i))))
    (mul_mem (hκ.k _) hc) choice_q_H_pi_bound
  exact ⟨c, G, F, l, total_coeff_degree, hG, h.grow_function ext hT.1 s2 (hF ▸ choice_q_H_pi_bound), hF⟩

end matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
