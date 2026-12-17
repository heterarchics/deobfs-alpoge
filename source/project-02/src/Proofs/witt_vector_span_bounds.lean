module
public import Proofs.witt_eval_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_implications.is_fixed (witt_mv_polynomial)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private def pair_with_zero_index (l : ι) : tree_node_tree_pullback_submodule (fun _ : ι => 2) := ⟨(l, 0), Nat.two_pos⟩

private theorem pair_with_zero_index_fst (l : ι) : (pair_with_zero_index l).1 = (l, 0) := rfl

private theorem mem_ball_mono {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) K 1 γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ' := fun _ hQ =>
  (mem_closed_sublevel_iff (p := p)).2 fun a ha => ((mem_closed_sublevel_iff (p := p)).1 hQ a ha).trans h

private theorem span_mul_valuation_bound {S : Set (witt_mv_polynomial K 2 ι)} {Q A : witt_mv_polynomial K 2 ι} {b b' c : ℝ}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c) (hc : b + c ≤ b') (hA : A ∈ Submodule.span K S * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b) :
    Q * A ∈ Submodule.span K S * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b' := by
  refine Submodule.mul_induction_on hA (fun m hm n hn => ?_) fun x y hx hy => ?_
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hm (mem_ball_mono (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hQ hn))
  · rw [mul_add]
    exact add_mem hx hy

private theorem span_submodule_monotone_in_bound {κ : Type} (ρ : κ → MvPolynomial ι ℤ) {b b' : ℕ} (h : b ≤ b') :
    def_span_submodule p K ρ b ≤ def_span_submodule p K ρ b' :=
  mul_le_mul' le_rfl (mem_ball_mono (by exact_mod_cast h))

private theorem coeff_zero_eval_hom {S : Type} [CommRing S] [Algebra K S]
    (χ : witt_mv_polynomial K 2 ι →ₐ[K] S) (f : MvPolynomial ι ℤ) :
    χ ((def_witt_eval_poly p K f).coeff 0) = aeval (fun l => χ (X (pair_with_zero_index l))) f := by
  have h := AlgHom.congr_fun (comp_aeval (teichm_ller_lift p (fun _ : ι => 2) K)
    ((χ.toRingHom.comp (WittVector.constantCoeff (p := p))).toIntAlgHom)) f
  refine h.trans (congrArg (aeval · f) (funext fun l => ?_))
  simp [teichm_ller_lift, pair_with_zero_index]

private theorem coeff_zero_multiplicative (f f' : MvPolynomial ι ℤ) :
    (def_witt_eval_poly p K (f * f')).coeff 0 =
      (def_witt_eval_poly p K f).coeff 0 * (def_witt_eval_poly p K f').coeff 0 := by
  have h := coeff_zero_eval_hom (p := p) (AlgHom.id K (witt_mv_polynomial K 2 ι))
  simp only [AlgHom.id_apply] at h
  rw [h, h, h, map_mul]

private theorem evaluation_vanishes_on_span_submodule (hComp : coeff_truncation_and_eval_property) [CharP K p] {κ : Type}
    {ρ : κ → MvPolynomial ι ℤ} {x : tree_truncation_data p ι K} (hx : ∀ i, aeval x (ρ i) = 0) {b : ℕ}
    {A : witt_mv_polynomial K 2 ι} (hA : A ∈ def_span_submodule p K ρ b) : ev K _ x A = 0 := by
  rw [def_span_submodule] at hA
  refine Submodule.mul_induction_on hA (fun m hm n _ => ?_) fun y z hy hz => by simp [hy, hz]
  rw [map_mul]
  induction hm using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, j, hj, rfl⟩ := hy
    simp [(hComp p K ι (ρ i)).2.2 K x j hj, hx i]
  | zero => simp
  | add y z _ _ hy hz => simp [add_mul, hy, hz]
  | smul a y _ hy => simp [mul_assoc, hy]

private theorem coeff_zero_in_valuation_ideal (hComp : coeff_truncation_and_eval_property) [CharP K p] (f : MvPolynomial ι ℤ) :
    (def_witt_eval_poly p K f).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (f.totalDegree / p) := by
  simpa using ((hComp p K ι f).1 f.totalDegree 1 1 le_rfl zero_le_one fun _ => le_rfl).1

private theorem witt_coeff_power_in_weight_submodule (hComp : coeff_truncation_and_eval_property) [CharP K p] (f : MvPolynomial ι ℤ) :
    def_witt_coeff_power p K f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 f.totalDegree := by
  have h := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (coeff_zero_in_valuation_ideal hComp (K := K) f) p
  rw [def_witt_coeff_power]
  convert h using 1
  field_simp [(Fact.out : p.Prime).ne_zero]

section Local
variable [DecidableEq ι] (𝒟 : decomposition_data_ball_containment_transcendence ι) (ξ : tree_node_tree_pullback_submodule (fun _ : ι => 2) → K)

private def mv_poly_eval_ring_hom : MvPolynomial 𝒟.T ℤ →+* K :=
  (aeval fun t : 𝒟.T => ξ (pair_with_zero_index t.1)).toRingHom

private def local_polynomial_construction (v : tree_node_tree_pullback_submodule (fun _ : ι => 2)) : Polynomial K :=
  if h : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then (𝒟.ν ⟨v.1.1, h.1⟩).map (mv_poly_eval_ring_hom 𝒟 ξ)
  else Polynomial.X - Polynomial.C (ξ v)

private def span_of_evaluated_polys : Ideal (witt_mv_polynomial K 2 ι) :=
  Ideal.span (Set.range fun v => Polynomial.aeval (X v) (local_polynomial_construction 𝒟 ξ v))

private def partial_substitution_alg_hom : witt_mv_polynomial K 2 ι →ₐ[K] witt_mv_polynomial K 2 ι :=
  aeval fun v => if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then X v else C (ξ v)

private theorem substitution_on_generator (v : tree_node_tree_pullback_submodule (fun _ : ι => 2)) :
    partial_substitution_alg_hom 𝒟 ξ (X v) = if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then X v else C (ξ v) :=
  aeval_X _ _

private theorem substitution_preserves_ideal_class (f : witt_mv_polynomial K 2 ι) :
    Ideal.Quotient.mk (span_of_evaluated_polys 𝒟 ξ) (partial_substitution_alg_hom 𝒟 ξ f) = Ideal.Quotient.mk (span_of_evaluated_polys 𝒟 ξ) f := by
  have h : (Ideal.Quotient.mkₐ K (span_of_evaluated_polys 𝒟 ξ)).comp (partial_substitution_alg_hom 𝒟 ξ) =
      Ideal.Quotient.mkₐ K (span_of_evaluated_polys 𝒟 ξ) := by
    refine algHom_ext fun v => ?_
    by_cases frame_derivative_formula : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
    · simp [substitution_on_generator, frame_derivative_formula]
    · simp only [AlgHom.comp_apply, substitution_on_generator, frame_derivative_formula, ite_false, Ideal.Quotient.mkₐ_eq_mk]
      refine (Ideal.Quotient.eq.2 ?_).symm
      refine Ideal.subset_span ⟨v, ?_⟩
      simp [local_polynomial_construction, frame_derivative_formula]
  exact AlgHom.congr_fun h f

private theorem eval_subst_agrees_on_T0 (f : witt_mv_polynomial K 2 ι) : eval ξ (partial_substitution_alg_hom 𝒟 ξ f) = eval ξ f := by
  have h : (aeval ξ).comp (partial_substitution_alg_hom 𝒟 ξ) = aeval ξ := by
    refine algHom_ext fun v => ?_
    by_cases frame_derivative_formula : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 <;> simp [substitution_on_generator, frame_derivative_formula]
  simpa [coe_aeval_eq_eval] using AlgHom.congr_fun h f

private theorem substitution_coeff_zero_identity (q : Polynomial (MvPolynomial 𝒟.T ℤ)) (l : {l // l ∉ 𝒟.T}) :
    partial_substitution_alg_hom 𝒟 ξ ((def_witt_eval_poly p K (eval_multivar_poly_at_point (fun i : 𝒟.T => X i.1) (X l.1) q)).coeff 0) =
      Polynomial.aeval (X (pair_with_zero_index l.1)) (q.map (mv_poly_eval_ring_hom 𝒟 ξ)) := by
  rw [coeff_zero_eval_hom, eval_multivar_poly_at_point, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂,
    Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1
  · refine ringHom_ext (fun n => by simp) fun t => ?_
    simp [substitution_on_generator, mv_poly_eval_ring_hom, pair_with_zero_index_fst]
  · simp [substitution_on_generator, pair_with_zero_index_fst, l.2]

private theorem evaluated_polynomial_is_mapped_nu (l : {l // l ∉ 𝒟.T}) :
    local_polynomial_construction 𝒟 ξ (pair_with_zero_index l.1) = (𝒟.ν l).map (mv_poly_eval_ring_hom 𝒟 ξ) :=
  dite_eq_left ⟨l.2, rfl⟩

private theorem evaluated_polynomial_is_linear {v : tree_node_tree_pullback_submodule (fun _ : ι => 2)} (frame_derivative_formula : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0)) :
    local_polynomial_construction 𝒟 ξ v = Polynomial.X - Polynomial.C (ξ v) :=
  dite_eq_right frame_derivative_formula

private theorem constant_coeff_product_of_derivatives [Fintype ι] :
    partial_substitution_alg_hom 𝒟 ξ ((def_witt_eval_poly p K 𝒟.derivative_product).coeff 0) =
      ∏ v, Polynomial.aeval (X v) (Polynomial.derivative (local_polynomial_construction 𝒟 ξ v)) := by
  have hl (l : {l // l ∉ 𝒟.T}) : partial_substitution_alg_hom 𝒟 ξ ((def_witt_eval_poly p K
      (eval_multivar_poly_at_point (fun i : 𝒟.T => X i.1) (X l.1) (Polynomial.derivative (𝒟.ν l)))).coeff 0) =
      Polynomial.aeval (X (pair_with_zero_index l.1))
        (Polynomial.derivative (local_polynomial_construction 𝒟 ξ (pair_with_zero_index l.1))) := by
    rw [substitution_coeff_zero_identity, evaluated_polynomial_is_mapped_nu, Polynomial.derivative_map]
  have hinj : Set.InjOn (fun l : {l // l ∉ 𝒟.T} => pair_with_zero_index l.1)
      (Finset.univ : Finset {l // l ∉ 𝒟.T}) :=
    fun l _ l' _ h => Subtype.ext (congrArg (·.1.1) h)
  rw [coeff_zero_eval_hom, decomposition_data_ball_containment_transcendence.derivative_product, map_prod]
  rw [Finset.prod_congr rfl fun l _ => (coeff_zero_eval_hom _ _).symm.trans (hl l)]
  rw [← Finset.prod_image (f := fun v => Polynomial.aeval (X v)
    (Polynomial.derivative (local_polynomial_construction 𝒟 ξ v))) hinj]
  refine Finset.prod_subset (Finset.subset_univ _) fun v _ frame_derivative_formula => ?_
  have hv' : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0) := by
    rintro ⟨h₁, h₂⟩
    refine frame_derivative_formula (Finset.mem_image.2 ⟨⟨v.1.1, h₁⟩, Finset.mem_univ _, Subtype.ext ?_⟩)
    exact Prod.ext rfl h₂.symm
  simp [evaluated_polynomial_is_linear 𝒟 ξ hv']

private def witt_vector_from_two_level_data (y : tree_node_tree_pullback_submodule (fun _ : ι => 2) → K) (l : ι) : WittVector p K :=
  WittVector.mk p fun n => if h : n < 2 then y ⟨(l, n), h⟩ else 0

private theorem existence_of_witt_vector_root (hRoot : hensel_lift_witt_vector_ball_containment_transcendence) [IsAlgClosed K] [CharP K p]
    (hlead : ∀ l, mv_poly_eval_ring_hom 𝒟 ξ (𝒟.ν l).leadingCoeff ≠ 0) (y : tree_node_tree_pullback_submodule (fun _ : ι => 2) → K)
    (hy : ∀ v, (local_polynomial_construction 𝒟 ξ v).eval (y v) = 0 ∧
      (Polynomial.derivative (local_polynomial_construction 𝒟 ξ v)).eval (y v) ≠ 0) :
    ∃ x : tree_truncation_data p ι K, common_zeros_of_set (Set.range 𝒟.rel) x ∧
      ∀ v : tree_node_tree_pullback_submodule (fun _ : ι => 2), v.1.1 ∈ 𝒟.T ∨ v.1.2 = 0 → (x v.1.1).coeff v.1.2 = y v := by
  have h_aeval_eq_9 (v : tree_node_tree_pullback_submodule (fun _ : ι => 2)) (frame_derivative_formula : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0)) : y v = ξ v := by
    have h := (hy v).1
    rwa [evaluated_polynomial_is_linear 𝒟 ξ frame_derivative_formula, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at h
  set φ : MvPolynomial 𝒟.T ℤ →+* WittVector p K :=
    (aeval fun t : 𝒟.T => witt_vector_from_two_level_data y t.1).toRingHom
  have hφ : WittVector.constantCoeff.comp φ = mv_poly_eval_ring_hom 𝒟 ξ := by
    refine ringHom_ext (fun n => by simp) fun t => ?_
    have h := h_aeval_eq_9 (pair_with_zero_index t.1) fun h => h.1 t.2
    simp only [RingHom.comp_apply, φ, mv_poly_eval_ring_hom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aeval_X]
    exact h
  have hcoeff (q : Polynomial (MvPolynomial 𝒟.T ℤ)) (a : K) :
      (q.map φ).eval₂ WittVector.constantCoeff a = (q.map (mv_poly_eval_ring_hom 𝒟 ξ)).eval a := by
    rw [Polynomial.eval₂_map, hφ, Polynomial.eval_map]
  have bounded_integral_power_and_root (l : {l // l ∉ 𝒟.T}) :
      ∃ Y : WittVector p K, ((𝒟.ν l).map φ).eval Y = 0 ∧ Y.coeff 0 = y (pair_with_zero_index l.1) := by
    have frame_derivative_formula := hy (pair_with_zero_index l.1)
    rw [evaluated_polynomial_is_mapped_nu] at frame_derivative_formula
    have h0 : (φ (𝒟.ν l).leadingCoeff).coeff 0 ≠ 0 := by
      change WittVector.constantCoeff (φ _) ≠ 0
      rw [← RingHom.comp_apply, hφ]
      exact hlead l
    refine hRoot p K _ _ ?_ ?_ ?_
    · rwa [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero φ fun h => h0 (by simp [h])]
    · rw [hcoeff]
      exact frame_derivative_formula.1
    · rw [Polynomial.derivative_map, hcoeff, ← Polynomial.derivative_map]
      exact frame_derivative_formula.2
  choose Y hY log_height_nonneg_4 using bounded_integral_power_and_root
  let x : tree_truncation_data p ι K := fun l => if h : l ∈ 𝒟.T then witt_vector_from_two_level_data y l else Y ⟨l, h⟩
  refine ⟨x, ?_, ?_⟩
  · rintro _ ⟨l, rfl⟩
    have h := hY l
    rw [Polynomial.eval_map] at h
    rw [decomposition_data_ball_containment_transcendence.rel, eval_multivar_poly_at_point, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
    convert h using 2
    · exact ringHom_ext (fun n => by simp) fun t => by simp [x, φ, t.2]
    · simp [x, l.2]
  · rintro ⟨⟨l, j⟩, hj⟩ frame_derivative_formula
    by_cases hl : l ∈ 𝒟.T
    · have hj' : j ≤ 1 := Nat.lt_succ_iff.mp hj
      simp [x, hl, witt_vector_from_two_level_data, hj']
    · obtain rfl : j = 0 := frame_derivative_formula.resolve_left hl
      simp only [x, dite_eq_right hl]
      exact log_height_nonneg_4 ⟨l, hl⟩

end Local

private theorem degree_bound_under_aeval {σ : Type} [DecidableEq σ] (g : σ → MvPolynomial σ K) (w : σ)
    (k : ℕ) (hg : ∀ v, degreeOf w (g v) ≤ if v = w then k else 0) (f : MvPolynomial σ K) :
    degreeOf w (aeval g f) ≤ k * degreeOf w f := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  calc degreeOf w (C (f.coeff m) * ∏ i ∈ m.support, g i ^ m i)
      ≤ ∑ i ∈ m.support, degreeOf w (g i ^ m i) :=
        (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_le _ _ _)
    _ ≤ ∑ i ∈ m.support, m i * (if i = w then k else 0) :=
        Finset.sum_le_sum fun i _ => (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hg i))
    _ ≤ k * m w := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
        split_ifs <;> simp [mul_comm]
    _ ≤ k * degreeOf w f := Nat.mul_le_mul_left _ (monomial_le_degreeOf w hm)

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem monotone_in_L [Fintype ι] [DecidableEq ι] {𝒟 : decomposition_data_ball_containment_transcendence ι} {g g' : ℕ} (h : g ≤ g')
    (h_lambda_decay : 𝒟.field_extension_data g) : 𝒟.field_extension_data g' where
  card_le := h_lambda_decay.card_le.trans h
  bounded l := ⟨(h_lambda_decay.bounded l).1.trans h, fun k => poly_degree_monotone_algebraic_independence_bounding h ((h_lambda_decay.bounded l).2 k)⟩
  pos := h_lambda_decay.pos
  field_ext_data_3 := poly_degree_monotone_algebraic_independence_bounding h h_lambda_decay.field_ext_data_3
  wronskian_dvd_e := h_lambda_decay.wronskian_dvd_e
  lead_dvd_e := h_lambda_decay.lead_dvd_e

private theorem tower_inequalities {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    G (3 * g + G g) + 2 * G g + (3 * g + G g) * G g + 3 * g +
      (2 * g + (3 * g + G g) * g + g * g) ≤ G' g ∧ 1 + (3 * g + G g) + 3 + g ≤ G' g := by
  obtain ⟨⟨hmono, h_det_norm_lower_bound⟩, is_match_at⟩ := h
  have hsq (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (h_det_norm_lower_bound b)
  have hle (b : ℕ) : b ≤ G b := by nlinarith [hsq b]
  have hga : 3 * g + 2 ≤ G g := by nlinarith [hsq g]
  have h4 : 3 * g + G g ≤ G (G g) := by nlinarith [hsq (G g)]
  have hc : G (3 * g + G g) ≤ G (G (G g)) := hmono h4
  have hac : G g ≤ G (G (G g)) := (hle _).trans (hmono (hle _))
  have h_c_sq_bound : (G (G (G g)) + 2) ^ 4 ≤ G (G (G (G g))) :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith [hle (G (G g))])).trans (h_det_norm_lower_bound _)
  have h_iterate_bound_42 : G^[4] g ≤ G^[99] g :=
    Function.monotone_iterate_of_id_le (fun b => hle b) (by norm_num) g
  have hfin : G (G (G (G g))) ≤ G' g := h_iterate_bound_42.trans (is_match_at g)
  have h₁ : (3 * g + G g) * G g ≤ 2 * (G (G (G g)) * G (G (G g))) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) hac
  have h₂ : (3 * g + G g) * g ≤ 2 * (G (G (G g)) * G (G (G g))) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) (by omega)
  have h₃ : g * g ≤ G (G (G g)) * G (G (G g)) := Nat.mul_le_mul (by omega) (by omega)
  have h₄ : 8 * G (G (G g)) + 5 * (G (G (G g)) * G (G (G g))) + 4 ≤ (G (G (G g)) + 2) ^ 4 := by
    nlinarith
  constructor <;> omega

private theorem main_vanishing_result_ball_containment_transcendence (hComp : coeff_truncation_and_eval_property) (hRoot : hensel_lift_witt_vector_ball_containment_transcendence)
    (h_invariant_2 : simple_zero_ideal_membership) (h_hermite_conditions : degree_bound_ideal_membership) [Fintype ι] [DecidableEq ι] {𝒟 : decomposition_data_ball_containment_transcendence ι}
    [IsAlgClosed K] [CharP K p] (hpos : ∀ l, 0 < (𝒟.ν l).natDegree) (det_ratio_eq : 𝒟.derivative_product ∣ 𝒟.E)
    {A' r c : witt_mv_polynomial K 2 ι}
    {N : Submodule K (witt_mv_polynomial K 2 ι)}
    (house_one_le_one_house_function_and_theta_polynomials : ∀ l ∉ 𝒟.T, A'.degreeOf ⟨(l, 1), Nat.one_lt_two⟩ = 0)
    (h_homogeneous_in_set : ∀ x : tree_truncation_data p ι K, good_point_with_nonzero_eval (Set.range 𝒟.rel) 𝒟.E x → ev K _ x A' = 0)
    (total_coeff_degree : ∀ l : {l // l ∉ 𝒟.T}, r.degreeOf ⟨(l.1, 0), Nat.two_pos⟩ < (𝒟.ν l).natDegree)
    (hr : c * (def_witt_coeff_power p K 𝒟.E ^ 3 * A') - r ∈
      Submodule.span K (Set.range fun l => (def_witt_eval_poly p K (𝒟.rel l)).coeff 0) * N) :
    (def_witt_eval_poly p K 𝒟.lead).coeff 0 * r = 0 := by
  refine MvPolynomial.funext fun ξ => ?_
  rw [map_mul, map_zero]
  by_cases hξ : eval ξ ((def_witt_eval_poly p K 𝒟.lead).coeff 0) = 0
  · rw [hξ, zero_mul]
  have hlead (l : {l // l ∉ 𝒟.T}) : mv_poly_eval_ring_hom 𝒟 ξ (𝒟.ν l).leadingCoeff ≠ 0 := by
    have neg_varpi_le_xi : aeval (R := K) ξ ((def_witt_eval_poly p K 𝒟.lead).coeff 0) ≠ 0 := hξ
    rw [coeff_zero_eval_hom, decomposition_data_ball_containment_transcendence.lead, map_prod] at neg_varpi_le_xi
    have h' := Finset.prod_ne_zero_iff.1 neg_varpi_le_xi l (Finset.mem_univ _)
    rw [aeval_rename] at h'
    convert h' using 2
    simp only [mv_poly_eval_ring_hom, aeval_X]
    rfl
  set I := span_of_evaluated_polys 𝒟 ξ
  have kernel_nonzero (v : tree_node_tree_pullback_submodule (fun _ : ι => 2)) : local_polynomial_construction 𝒟 ξ v ≠ 0 := by
    by_cases frame_derivative_formula : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
    · obtain ⟨l, rfl⟩ : ∃ l : {l // l ∉ 𝒟.T}, v = pair_with_zero_index l.1 :=
        ⟨⟨v.1.1, frame_derivative_formula.1⟩, Subtype.ext (Prod.ext rfl frame_derivative_formula.2)⟩
      refine Polynomial.ne_zero_of_natDegree_gt (n := 0) ?_
      rw [evaluated_polynomial_is_mapped_nu, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hlead _)]
      exact hpos l
    · rw [evaluated_polynomial_is_linear 𝒟 ξ frame_derivative_formula]
      exact Polynomial.X_sub_C_ne_zero _
  have h_pderiv_zero_2 (y : tree_node_tree_pullback_submodule (fun _ : ι => 2) → K)
      (hy : ∀ v, (local_polynomial_construction 𝒟 ξ v).eval (y v) = 0 ∧
        (Polynomial.derivative (local_polynomial_construction 𝒟 ξ v)).eval (y v) ≠ 0) :
      eval y (def_witt_coeff_power p K 𝒟.E * A') = 0 := by
    obtain ⟨x, hx0, hxy⟩ := existence_of_witt_vector_root 𝒟 ξ hRoot hlead y hy
    have hE : eval y (def_witt_coeff_power p K 𝒟.E) = ((aeval x 𝒟.E).coeff 0) ^ p := by
      rw [← (hComp p K ι 𝒟.E).2.2 K x 0 Nat.two_pos, def_witt_coeff_power, map_pow]
      congr 1
      have h₁ := coeff_zero_eval_hom (p := p) (aeval (R := K) y) 𝒟.E
      have h₂ := coeff_zero_eval_hom (p := p) (ev K (fun _ : ι => 2) x) 𝒟.E
      refine (h₁.trans ?_).trans h₂.symm
      refine congrArg (aeval · 𝒟.E) (funext fun l => ?_)
      simp only [ev, aeval_X]
      exact (hxy _ (Or.inr rfl)).symm
    have hA : eval y A' = ev K _ x A' := by
      change eval₂ (RingHom.id K) y A' = eval₂ (RingHom.id K) (fun v => (x v.1.1).coeff v.1.2) A'
      refine eval₂_congr _ _ _ fun {v m} frame_derivative_formula hm => (hxy v ?_).symm
      by_contra hcon
      simp only [not_or] at hcon
      obtain ⟨⟨l, j⟩, hj⟩ := v
      obtain rfl : j = 1 := by simp only at hcon hj; omega
      have h₁ := monomial_le_degreeOf ⟨(l, 1), hj⟩ (mem_support_iff.2 hm)
      have h₂ := house_one_le_one_house_function_and_theta_polynomials l hcon.1
      have h₃ := Finsupp.mem_support_iff.1 frame_derivative_formula
      omega
    rw [map_mul, hE, hA]
    by_cases h_e_eq_zero : (aeval x 𝒟.E).coeff 0 = 0
    · rw [h_e_eq_zero, zero_pow (Fact.out : p.Prime).ne_zero, zero_mul]
    · rw [h_homogeneous_in_set x ⟨hx0, h_e_eq_zero⟩, mul_zero]
  have hSR := h_invariant_2 K _ (local_polynomial_construction 𝒟 ξ) (def_witt_coeff_power p K 𝒟.E * A') kernel_nonzero h_pderiv_zero_2
  have left_kernel_of_one_minus_eps : Ideal.Quotient.mk I ((def_witt_eval_poly p K 𝒟.derivative_product).coeff 0) ^ 2 *
      Ideal.Quotient.mk I (def_witt_coeff_power p K 𝒟.E * A') = 0 := by
    rw [← substitution_preserves_ideal_class, constant_coeff_product_of_derivatives, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hSR
  obtain ⟨d, hd⟩ := det_ratio_eq
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 :=
    ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le).symm⟩
  have hB : def_witt_coeff_power p K 𝒟.E ^ 3 * A' ∈ I := by
    set a := (def_witt_eval_poly p K 𝒟.derivative_product).coeff 0
    set b := (def_witt_eval_poly p K d).coeff 0
    have scaled_eval_bound_2 : def_witt_coeff_power p K 𝒟.E = (a * b) ^ (k + 1) := by
      rw [def_witt_coeff_power, hd, coeff_zero_multiplicative, ← hk]
    have h : ((a * b) ^ (k + 1)) ^ 3 * A' =
        a ^ 2 * ((a * b) ^ (k + 1) * A') * (a ^ (2 * k) * b ^ (2 * (k + 1))) := by ring
    rw [← Ideal.Quotient.eq_zero_iff_mem, scaled_eval_bound_2, h, map_mul, map_mul, map_pow, ← scaled_eval_bound_2, left_kernel_of_one_minus_eps, zero_mul]
  have hrel (l : {l // l ∉ 𝒟.T}) : (def_witt_eval_poly p K (𝒟.rel l)).coeff 0 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← substitution_preserves_ideal_class, Ideal.Quotient.eq_zero_iff_mem]
    have h := substitution_coeff_zero_identity (p := p) 𝒟 ξ (𝒟.ν l) l
    rw [← evaluated_polynomial_is_mapped_nu] at h
    change partial_substitution_alg_hom 𝒟 ξ ((def_witt_eval_poly p K (eval_multivar_poly_at_point _ _ (𝒟.ν l))).coeff 0) ∈ I
    rw [h]
    exact Ideal.subset_span ⟨_, rfl⟩
  have h_deformation : Submodule.span K (Set.range fun l => (def_witt_eval_poly p K (𝒟.rel l)).coeff 0) * N ≤
      I.restrictScalars K := by
    refine Submodule.mul_le.2 fun m hm n _ => I.mul_mem_right n ?_
    refine (Submodule.span_le (p := I.restrictScalars K)).2 ?_ hm
    rintro _ ⟨l, rfl⟩
    exact hrel l
  have h_integral_chi : r ∈ I := by
    have h := I.sub_mem (I.mul_mem_left c hB) (h_deformation hr)
    rwa [sub_sub_cancel] at h
  have hfr : partial_substitution_alg_hom 𝒟 ξ r ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, substitution_preserves_ideal_class, Ideal.Quotient.eq_zero_iff_mem]
    exact h_integral_chi
  have h_main_bound_4 (v : tree_node_tree_pullback_submodule (fun _ : ι => 2)) :
      (partial_substitution_alg_hom 𝒟 ξ r).degreeOf v < (local_polynomial_construction 𝒟 ξ v).natDegree := by
    have hle := degree_bound_under_aeval (fun u => if u.1.1 ∉ 𝒟.T ∧ u.1.2 = 0 then X u else C (ξ u)) v
      (if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then 1 else 0) ?_ r
    · by_cases frame_derivative_formula : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
      · rw [ite_eq_left frame_derivative_formula, one_mul] at hle
        obtain ⟨l, rfl⟩ : ∃ l : {l // l ∉ 𝒟.T}, v = pair_with_zero_index l.1 :=
          ⟨⟨v.1.1, frame_derivative_formula.1⟩, Subtype.ext (Prod.ext rfl frame_derivative_formula.2)⟩
        rw [evaluated_polynomial_is_mapped_nu, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hlead l)]
        exact hle.trans_lt (total_coeff_degree l)
      · rw [ite_eq_right frame_derivative_formula, zero_mul] at hle
        rw [evaluated_polynomial_is_linear 𝒟 ξ frame_derivative_formula, Polynomial.natDegree_X_sub_C]
        exact hle.trans_lt one_pos
    · intro u
      by_cases hu : u.1.1 ∉ 𝒟.T ∧ u.1.2 = 0
      · rw [ite_eq_left hu, degreeOf_X]
        by_cases huv : u = v
        · subst huv
          simp [hu]
        · simp [huv, Ne.symm huv]
      · rw [ite_eq_right hu, degreeOf_C]
        exact Nat.zero_le _
  have house_zero_eq_zero_house_function_and_theta_polynomials := h_hermite_conditions K _ (local_polynomial_construction 𝒟 ξ) (partial_substitution_alg_hom 𝒟 ξ r) hfr h_main_bound_4
  rw [← eval_subst_agrees_on_T0 𝒟 ξ r, house_zero_eq_zero_house_function_and_theta_polynomials, map_zero, mul_zero]

theorem main_theorem_statement_ball_containment_transcendence : cond_a_implies_b_f := by
  intro hComp hRoot h_invariant_2 h_hermite_conditions G G' h_inj_result h_g_intro h_identity_fixes_period h_nonzero_degree_zero ι _ _ 𝒟 g hg
  obtain ⟨hsize, exp_nilpotent_intertiner⟩ := tower_inequalities h_inj_result g
  set g₁ := 3 * g + G g with hg₁
  refine ⟨1 + g₁ + 3 + g, exp_nilpotent_intertiner, fun p _ K _ _ _ A hA h_homogeneous_in_set => ?_⟩
  have hp := (Fact.out : p.Prime)
  by_cases h_e_eq_zero : 𝒟.E = 0
  · have h : def_witt_coeff_power p K 𝒟.E = 0 := by simp [h_e_eq_zero, def_witt_coeff_power, def_witt_eval_poly, hp.ne_zero]
    rw [h, zero_pow (by omega), zero_mul]
    exact zero_mem _
  obtain ⟨-, -, -, h_last_8⟩ := h_g_intro ι 𝒟 g hg
  obtain ⟨A', h_exists_a_prime, obtain_a'_prop, hA'⟩ := h_identity_fixes_period ι 𝒟 g hg p K A hA
  have gauss_valuation_on_polynomials (f : MvPolynomial ι ℤ) {b : ℕ} (hf : f.totalDegree ≤ b) :
      (def_witt_eval_poly p K f).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b :=
    mem_ball_mono ((div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hp.one_lt.le)).trans
      (by exact_mod_cast hf)) (coeff_zero_in_valuation_ideal hComp f)
  have scaled_eval_bound_2 (f : MvPolynomial ι ℤ) {b : ℕ} (hf : f.totalDegree ≤ b) :
      def_witt_coeff_power p K f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b :=
    mem_ball_mono (by exact_mod_cast hf) (witt_coeff_power_in_weight_submodule hComp f)
  have hE := scaled_eval_bound_2 𝒟.E hg.field_ext_data_3.1
  have hB : def_witt_coeff_power p K 𝒟.E ^ 3 * A' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 g₁ :=
    mem_ball_mono (le_of_eq (by push_cast [g₁]; ring)) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hE 3) h_exists_a_prime)
  obtain ⟨r, h_r_bound, hr⟩ := h_nonzero_degree_zero ι 𝒟 g₁ (monotone_in_L (by omega) hg) p K _ hB
  have witt_vector_prop (x : tree_truncation_data p ι K) (hx : good_point_with_nonzero_eval (Set.range 𝒟.rel) 𝒟.E x) : ev K _ x A' = 0 := by
    have h := evaluation_vanishes_on_span_submodule hComp (fun i => hx.1 _ ⟨i, rfl⟩) hA'
    rwa [map_sub, map_mul, h_homogeneous_in_set x hx, mul_zero, zero_sub, neg_eq_zero] at h
  have v_le_bound_expr := main_vanishing_result_ball_containment_transcendence hComp hRoot h_invariant_2 h_hermite_conditions hg.pos hg.wronskian_dvd_e obtain_a'_prop
    witt_vector_prop h_r_bound hr
  have l_pos := gauss_valuation_on_polynomials 𝒟.lead h_last_8.1
  have h_good_structure_bound := scaled_eval_bound_2 𝒟.lead h_last_8.1
  have h₁ : (def_witt_eval_poly p K 𝒟.lead).coeff 0 * (def_witt_coeff_power p K 𝒟.lead ^ g₁ *
      (def_witt_coeff_power p K 𝒟.E ^ 3 * A')) ∈ def_span_submodule p K 𝒟.rel (G g₁ + G g) := by
    have h := span_mul_valuation_bound (b' := ((G g₁ + G g : ℕ) : ℝ)) l_pos (by push_cast; rfl) hr
    rw [mul_sub, v_le_bound_expr, sub_zero] at h
    refine mul_le_mul' (Submodule.span_mono ?_) le_rfl h
    rintro _ ⟨l, rfl⟩
    exact ⟨l, 0, Nat.two_pos, rfl⟩
  have hM : (def_witt_eval_poly p K 𝒟.lead).coeff 0 * def_witt_coeff_power p K 𝒟.lead ^ g₁ * def_witt_coeff_power p K 𝒟.E ^ 3 ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((G g + g₁ * G g + 3 * g : ℕ) : ℝ) :=
    mem_ball_mono (le_of_eq (by push_cast; ring)) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 l_pos (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_good_structure_bound g₁)) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hE 3))
  have h₂ := span_mul_valuation_bound (b' := ((G g + (G g + g₁ * G g + 3 * g) : ℕ) : ℝ)) hM
    (by push_cast; rfl) hA'
  have h₃ : (def_witt_eval_poly p K 𝒟.lead).coeff 0 * def_witt_coeff_power p K 𝒟.lead ^ g₁ * def_witt_coeff_power p K 𝒟.E ^ 3 *
      def_witt_coeff_power p K 𝒟.derivative_product ^ g * A ∈ def_span_submodule p K 𝒟.rel (G g₁ + 2 * G g + g₁ * G g + 3 * g) := by
    have h := add_mem (span_submodule_monotone_in_bound (p := p) (K := K) 𝒟.rel
      (show G g + (G g + g₁ * G g + 3 * g) ≤ G g₁ + 2 * G g + g₁ * G g + 3 * g by omega) h₂)
      (span_submodule_monotone_in_bound 𝒟.rel (show G g₁ + G g ≤ G g₁ + 2 * G g + g₁ * G g + 3 * g by omega) h₁)
    convert h using 1
    ring
  obtain ⟨c₁, hc₁⟩ := hg.lead_dvd_e
  obtain ⟨c₂, hc₂⟩ := hg.wronskian_dvd_e
  have total_coeff_degree (f f' : MvPolynomial ι ℤ) (h : 𝒟.E = f * f') : f'.totalDegree ≤ g := by
    have h' := totalDegree_mul_of_isDomain (left_ne_zero_of_mul (h ▸ h_e_eq_zero))
      (right_ne_zero_of_mul (h ▸ h_e_eq_zero))
    rw [← h] at h'
    have := hg.field_ext_data_3.1
    omega
  have house_pow_le_pow_house : (def_witt_eval_poly p K 𝒟.E).coeff 0 ^ (p - 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 g := by
    refine mem_ball_mono ?_ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (coeff_zero_in_valuation_ideal hComp 𝒟.E) (p - 1))
    have hd : (𝒟.E.totalDegree : ℝ) ≤ g := by exact_mod_cast hg.field_ext_data_3.1
    calc ((p - 1 : ℕ) : ℝ) * (𝒟.E.totalDegree / p) ≤ p * (𝒟.E.totalDegree / p) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le p 1) (by positivity)
      _ ≤ g := by rwa [mul_div_cancel₀ _ (by exact_mod_cast hp.ne_zero)]
  have hQ : (def_witt_eval_poly p K c₁).coeff 0 * (def_witt_eval_poly p K 𝒟.E).coeff 0 ^ (p - 1) *
      def_witt_coeff_power p K c₁ ^ g₁ * def_witt_coeff_power p K c₂ ^ g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((2 * g + g₁ * g + g * g : ℕ) : ℝ) :=
    mem_ball_mono (le_of_eq (by push_cast; ring)) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2
      (gauss_valuation_on_polynomials c₁ (total_coeff_degree _ _ hc₁)) house_pow_le_pow_house) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (scaled_eval_bound_2 c₁ (total_coeff_degree _ _ hc₁)) g₁))
      (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (scaled_eval_bound_2 c₂ (total_coeff_degree _ _ hc₂)) g))
  have h_approx_condition : def_witt_coeff_power p K 𝒟.E = (def_witt_eval_poly p K 𝒟.lead).coeff 0 *
      ((def_witt_eval_poly p K c₁).coeff 0 * (def_witt_eval_poly p K 𝒟.E).coeff 0 ^ (p - 1)) := by
    rw [← mul_assoc, ← coeff_zero_multiplicative, ← hc₁, ← pow_succ',
      Nat.sub_add_cancel hp.one_lt.le, def_witt_coeff_power]
  have h_prob_indep_bound : def_witt_coeff_power p K 𝒟.E = def_witt_coeff_power p K 𝒟.lead * def_witt_coeff_power p K c₁ := by
    simp only [def_witt_coeff_power]
    rw [hc₁, coeff_zero_multiplicative, mul_pow]
  have w_unipotent : def_witt_coeff_power p K 𝒟.E = def_witt_coeff_power p K 𝒟.derivative_product * def_witt_coeff_power p K c₂ := by
    simp only [def_witt_coeff_power]
    rw [hc₂, coeff_zero_multiplicative, mul_pow]
  have hsplit : def_witt_coeff_power p K 𝒟.E ^ (1 + g₁ + 3 + g) * A =
      ((def_witt_eval_poly p K c₁).coeff 0 * (def_witt_eval_poly p K 𝒟.E).coeff 0 ^ (p - 1) *
        def_witt_coeff_power p K c₁ ^ g₁ * def_witt_coeff_power p K c₂ ^ g) *
      ((def_witt_eval_poly p K 𝒟.lead).coeff 0 * def_witt_coeff_power p K 𝒟.lead ^ g₁ * def_witt_coeff_power p K 𝒟.E ^ 3 *
        def_witt_coeff_power p K 𝒟.derivative_product ^ g * A) := by
    calc def_witt_coeff_power p K 𝒟.E ^ (1 + g₁ + 3 + g) * A =
        ((def_witt_eval_poly p K 𝒟.lead).coeff 0 *
          ((def_witt_eval_poly p K c₁).coeff 0 * (def_witt_eval_poly p K 𝒟.E).coeff 0 ^ (p - 1))) *
          (def_witt_coeff_power p K 𝒟.lead * def_witt_coeff_power p K c₁) ^ g₁ * def_witt_coeff_power p K 𝒟.E ^ 3 *
          (def_witt_coeff_power p K 𝒟.derivative_product * def_witt_coeff_power p K c₂) ^ g * A := by
          rw [← h_approx_condition, ← h_prob_indep_bound, ← w_unipotent]
          ring
      _ = _ := by ring
  rw [hsplit]
  exact span_submodule_monotone_in_bound 𝒟.rel hsize (span_mul_valuation_bound hQ (by push_cast; rfl) h₃)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
