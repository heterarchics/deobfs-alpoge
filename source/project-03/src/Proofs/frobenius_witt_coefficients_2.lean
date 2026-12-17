import Proofs.witt_eval_approximation
import Proofs.witt_vector_polynomial_expansion

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem frobenius_coeff_zero_vanishes (x : WittVector p R) :
    eval₂Hom (Int.castRingHom R) ![x.coeff 0, 0] (bounded_height_framework.D.witt_add_correction_poly p) = 0 := by
  have h := bounded_height_framework.D.witt_add_coeff_one_formula p x 0
  simp only [add_zero, WittVector.zero_coeff] at h
  linear_combination -h

private theorem witt_eval_coeff_one_formula [CharP R p] (P : Polynomial (WittVector p R))
    (θ : WittVector p R) :
    (P.eval θ).coeff 1 = (P.eval (WittVector.teichmuller p (θ.coeff 0))).coeff 1 +
      (P.derivative.eval θ).coeff 0 ^ p * θ.coeff 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨e, he⟩ : ∃ e, e = WittVector.teichmuller p (θ.coeff 0) := ⟨_, rfl⟩
  rw [← he]
  have he0 : e.coeff 0 = θ.coeff 0 := by rw [he, WittVector.teichmuller_coeff_zero]
  have he1 : e.coeff 1 = 0 := by rw [he, WittVector.teichmuller_coeff_pos p _ 1 one_pos]
  have height_bound_with_discriminant_height_and_lattice_definitions : (θ - e).coeff 0 = 0 := by
    simp only [← WittVector.constantCoeff_apply, map_sub]
    simp only [WittVector.constantCoeff_apply, he0, sub_self]
  have norm_le_one_2 : (θ - e).coeff 1 = θ.coeff 1 := by
    have h := bounded_height_framework.D.witt_add_coeff_one_formula p e (θ - e)
    rw [add_sub_cancel, height_bound_with_discriminant_height_and_lattice_definitions, frobenius_coeff_zero_vanishes, he1] at h
    linear_combination -h
  have hd : (P.derivative.eval e).coeff 0 = (P.derivative.eval θ).coeff 0 := by
    simp only [← WittVector.constantCoeff_apply, ← Polynomial.eval₂_at_apply]
    simp only [WittVector.constantCoeff_apply, he0]
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion P e (θ - e)
  rw [add_sub_cancel] at hk
  have corollary_Q : (P.derivative.eval e * (θ - e)).coeff 0 = 0 := by
    rw [WittVector.mul_coeff_zero, height_bound_with_discriminant_height_and_lattice_definitions, mul_zero]
  have hb1 : (P.derivative.eval e * (θ - e)).coeff 1 =
      (P.derivative.eval θ).coeff 0 ^ p * θ.coeff 1 := by
    rw [bounded_height_framework.D.witt_mul_coeff_one_char_p, height_bound_with_discriminant_height_and_lattice_definitions, norm_le_one_2, hd, zero_pow hp0, zero_mul, add_zero]
  have transition_matrix_existence : (k * (θ - e) ^ 2).coeff 0 = 0 := by
    rw [WittVector.mul_coeff_zero, pow_two, WittVector.mul_coeff_zero, height_bound_with_discriminant_height_and_lattice_definitions, zero_mul, mul_zero]
  have from_membership : (k * (θ - e) ^ 2).coeff 1 = 0 := by
    rw [bounded_height_framework.D.witt_mul_coeff_one_char_p, pow_two, bounded_height_framework.D.witt_mul_coeff_one_char_p, WittVector.mul_coeff_zero, height_bound_with_discriminant_height_and_lattice_definitions]
    simp [hp0]
  rw [hk, bounded_height_framework.D.witt_add_coeff_one_formula, from_membership, transition_matrix_existence, frobenius_coeff_zero_vanishes, bounded_height_framework.D.witt_add_coeff_one_formula, corollary_Q,
    frobenius_coeff_zero_vanishes, hb1]
  ring

variable {L : Type} (A : Subring R)

private theorem aeval_preserves_subring_ball_containment_transcendence {x : L → R} (hx : ∀ l, x l ∈ A) (F : MvPolynomial L ℤ) :
    aeval x F ∈ A := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simpa using A.add_mem hf hg
  | mul_X f l hf => simpa using A.mul_mem hf (hx l)

private theorem aeval_witt_coeff_in_subring {x : L → WittVector p R} (hx : ∀ l j, (x l).coeff j ∈ A)
    (F : MvPolynomial L ℤ) (j : ℕ) : (aeval x F).coeff j ∈ A := by
  let y : L → WittVector p A := fun l ↦ WittVector.mk p fun j ↦ ⟨(x l).coeff j, hx l j⟩
  have hy : x = fun l ↦ WittVector.map A.subtype (y l) := by
    funext l
    ext j
    simp [y, WittVector.map_coeff]
  have h : aeval x F = WittVector.map A.subtype (aeval y F) := by
    rw [hy]
    exact (DFunLike.congr_fun (comp_aeval y (WittVector.map (p := p) A.subtype).toIntAlgHom) F).symm
  rw [h, WittVector.map_coeff]
  exact ((aeval y F).coeff j).2

private theorem teichmuller_coeff_in_subring {t : R} (ht : t ∈ A) (j : ℕ) :
    (WittVector.teichmuller p t).coeff j ∈ A := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rwa [WittVector.teichmuller_coeff_zero]
  · rw [WittVector.teichmuller_coeff_pos p t j hj]
    exact A.zero_mem

private theorem coeff_zero_aeval_commutes (x : L → WittVector p R) (F : MvPolynomial L ℤ) :
    (aeval x F).coeff 0 = aeval (fun l ↦ (x l).coeff 0) F := by
  rw [← WittVector.constantCoeff_apply]
  exact DFunLike.congr_fun (comp_aeval x (WittVector.constantCoeff (p := p) (R := R)).toIntAlgHom) F

end Witt


section reduction_problem_data
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

private def supported_set_definition (T : Finset ι) : Set (tree_node_tree_pullback_submodule fun _ : ι ↦ 2) := {v | v.1.1 ∈ T ∨ v.1.2 = 0}

omit [Fact p.Prime] in
private theorem witt_vector_X_coeff (l : ι) (j : ℕ) (hj : j < 2) :
    (teichm_ller_lift p (fun _ : ι ↦ 2) K l).coeff j = X ⟨(l, j), hj⟩ := by
  rw [teichm_ller_lift, WittVector.coeff_mk, dite_eq_left_of_eq_true (eq_true hj)]

omit [Fact p.Prime] in
private theorem ghost_coeff_supported {T : Finset ι} {l : ι} (hl : l ∈ T) (j : ℕ) :
    (teichm_ller_lift p (fun _ : ι ↦ 2) K l).coeff j ∈ supported K (supported_set_definition T) := by
  rw [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs
  · exact X_mem_supported.2 (Or.inl hl)
  · exact zero_mem _

private theorem aeval_commutes {T : Finset ι} {R : Type} [CommRing R] (x : ι → R) (l : ι)
    (q : Polynomial (MvPolynomial T ℤ)) :
    aeval x (eval_multivar_poly_at_point (fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)) (X l) q) =
      (q.map (aeval fun i : T ↦ x i.1).toRingHom).eval (x l) := by
  rw [eval_multivar_poly_at_point, Polynomial.eval_map]
  change (aeval x).toRingHom (q.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun F ↦ by
      induction F using MvPolynomial.induction_on <;> simp_all
  · exact aeval_X _ _

private theorem witt_poly_supported (T : Finset ι) (f : MvPolynomial ι ℤ) :
    def_witt_coeff_power p K f ∈ supported K (supported_set_definition T) := by
  rw [def_witt_coeff_power, def_witt_eval_poly, coeff_zero_aeval_commutes]
  refine Subalgebra.pow_mem _ (aeval_preserves_subring_ball_containment_transcendence (supported K _).toSubring (fun l ↦ ?_) f) p
  rw [witt_vector_X_coeff p K l 0 two_pos]
  exact X_mem_supported.2 (Or.inr rfl)

private theorem derivative_coeff_one_minus_ghost_in_support [CharP K p] (𝒟 : decomposition_data_ball_containment_transcendence ι)
    (v : tree_node_tree_pullback_submodule fun _ : ι ↦ 2) (boolean_component_weight : v.1.1 ∉ 𝒟.T) (h1 : v.1.2 = 1) :
    (def_witt_eval_poly p K (𝒟.rel ⟨v.1.1, boolean_component_weight⟩)).coeff 1 - def_witt_coeff_power p K (eval_multivar_poly_at_point
      (fun i : 𝒟.T ↦ X i.1) (X v.1.1) (Polynomial.derivative (𝒟.ν ⟨v.1.1, boolean_component_weight⟩))) * X v ∈
      supported K (supported_set_definition 𝒟.T) := by
  classical
  obtain ⟨⟨l, j⟩, hj⟩ := v
  dsimp only at boolean_component_weight h1 ⊢
  subst h1
  have hrel : def_witt_eval_poly p K (𝒟.rel ⟨l, boolean_component_weight⟩) = ((𝒟.ν ⟨l, boolean_component_weight⟩).map
      (aeval fun i : 𝒟.T ↦ teichm_ller_lift p (fun _ : ι ↦ 2) K i.1).toRingHom).eval
        (teichm_ller_lift p (fun _ : ι ↦ 2) K l) := aeval_commutes _ _ _
  rw [hrel, def_witt_coeff_power, def_witt_eval_poly, aeval_commutes, ← Polynomial.derivative_map,
    ← witt_vector_X_coeff p K l 1 one_lt_two, witt_eval_coeff_one_formula, add_sub_cancel_right]
  set t := WittVector.teichmuller p ((teichm_ller_lift p (fun _ : ι ↦ 2) K l).coeff 0)
  let y : ι → WittVector p (witt_mv_polynomial K 2 ι) := fun i ↦
    if i = l then t else if i ∈ 𝒟.T then teichm_ller_lift p (fun _ : ι ↦ 2) K i else 0
  have hT : (fun i : 𝒟.T ↦ y i.1) = fun i ↦ teichm_ller_lift p (fun _ : ι ↦ 2) K i.1 :=
    funext fun i ↦ by simp [y, ne_of_mem_of_not_mem i.2 boolean_component_weight, i.2]
  have hy : ((𝒟.ν ⟨l, boolean_component_weight⟩).map (aeval fun i : 𝒟.T ↦ teichm_ller_lift p (fun _ : ι ↦ 2) K i.1).toRingHom).eval t =
      aeval y (𝒟.rel ⟨l, boolean_component_weight⟩) := by
    rw [decomposition_data_ball_containment_transcendence.rel, aeval_commutes, hT]
    simp [y]
  rw [hy]
  refine aeval_witt_coeff_in_subring (supported K _).toSubring (fun i k ↦ ?_) _ 1
  simp only [y]
  split_ifs with hl hT'
  · refine teichmuller_coeff_in_subring _ ?_ k
    rw [witt_vector_X_coeff p K l 0 two_pos]
    exact X_mem_supported.2 (Or.inr rfl)
  · exact ghost_coeff_supported p K hT' k
  · simp

end reduction_problem_data


section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private theorem total_degree_bound_composition {T : Finset ι} (l : ι) {q : Polynomial (MvPolynomial T ℤ)}
    {g : ℕ} (hq : q.natDegree ≤ g) (hc : ∀ k, (q.coeff k).totalDegree ≤ g) :
    (eval_multivar_poly_at_point (fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)) (X l) q).totalDegree ≤ 2 * g := by
  rw [eval_multivar_poly_at_point, Polynomial.eval₂_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hk : k ≤ g := by have := Finset.mem_range.1 hk; omega
  have h1 : ((aeval fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)).toRingHom (q.coeff k)).totalDegree ≤
      g := by
    have e (F : MvPolynomial T ℤ) : (aeval fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)).toRingHom F =
        rename Subtype.val F := by
      induction F using MvPolynomial.induction_on <;> simp_all
    rw [e]
    exact (totalDegree_rename_le _ _).trans (hc k)
  have h2 : ((X l : MvPolynomial ι ℤ) ^ k).totalDegree ≤ k :=
    (totalDegree_pow _ _).trans (by simp [totalDegree_X])
  calc _ ≤ _ := totalDegree_mul _ _
    _ ≤ g + k := add_le_add h1 h2
    _ ≤ 2 * g := by omega

private theorem derivative_degree_bound_ball_containment_transcendence {T : Type} {q : Polynomial (MvPolynomial T ℤ)} {g : ℕ}
    (hq : q.natDegree ≤ g) (hc : ∀ k, (q.coeff k).totalDegree ≤ g) :
    (Polynomial.derivative q).natDegree ≤ g ∧
      ∀ k, ((Polynomial.derivative q).coeff k).totalDegree ≤ g := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by omega), fun k ↦ ?_⟩
  rw [Polynomial.coeff_derivative]
  have h : ((k : MvPolynomial T ℤ) + 1).totalDegree = 0 := by
    rw [show ((k : MvPolynomial T ℤ) + 1) = C ((k : ℤ) + 1) by simp]
    exact totalDegree_C _
  exact (totalDegree_mul _ _).trans (by rw [h, add_zero]; exact hc _)

variable (p K) in
private theorem witt_coeff_power_in_weight_submodule [CharP K p] (hC : coeff_truncation_and_eval_property) {f : MvPolynomial ι ℤ} {c : ℕ}
    (hf : f.totalDegree ≤ c) :
    def_witt_coeff_power p K f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 c ∧
      (def_witt_eval_poly p K f).coeff 1 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 c := by
  obtain ⟨h0, h1⟩ := (hC p K ι f).1 c 1 1 hf zero_le_one fun _ ↦ le_rfl
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := pow_mem_valuation_set_graded_ideal_witt_constructions_2 h0 p
  rw [show (p : ℝ) * (c * 1 / p) = c by field_simp] at h
  exact ⟨h, by simpa using h1⟩

private theorem norm_set_monotone_root_height_bounds_3 {Q : witt_mv_polynomial K 2 ι} {a b : ℝ} (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 a)
    (hab : a ≤ b) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 b :=
  mem_closed_sublevel_iff.2 fun m hm ↦ (mem_closed_sublevel_iff.1 h m hm).trans hab

private theorem monomial_in_ideal_ball (m : grid_index_type fun _ : ι ↦ 2) :
    (monomial m 1 : witt_mv_polynomial K 2 ι) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 (field_extension_degree p 1 m) :=
  mem_closed_sublevel_iff.2 fun a ha ↦ by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

private theorem finset_prod_valuation {β : Type} (s : Finset β) (f : β → witt_mv_polynomial K 2 ι) {c : ℝ}
    (h : ∀ b ∈ s, f b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 c) :
    ∏ b ∈ s, f b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 (s.card * c) := by
  induction s using Finset.cons_induction with
  | empty => simpa [field_extension_degree] using monomial_in_ideal_ball (p := p) (K := K) (0 : grid_index_type fun _ : ι ↦ 2)
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons]
    convert norm_set_mul (h a (Finset.mem_cons_self a s))
      (ih fun b hb ↦ h b (Finset.mem_cons_of_mem hb)) using 2
    push_cast
    ring

private theorem submodule_ideal_ball_mono (H : Submodule K (witt_mv_polynomial K 2 ι)) {r r' : ℝ} (h : r ≤ r') :
    H * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 r ≤ H * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 r' :=
  mul_le_mul' le_rfl fun _ hx ↦ norm_set_monotone_root_height_bounds_3 hx h

private theorem mem_ball_mul_of_mem_ball {H : Submodule K (witt_mv_polynomial K 2 ι)} {x y : witt_mv_polynomial K 2 ι} {r k : ℝ}
    (hx : x ∈ H * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 r) (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 k) :
    x * y ∈ H * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 (r + k) := by
  have h : H * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 r * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 k ≤
      H * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 (r + k) := by
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ ha _ hb ↦ norm_set_mul ha hb)
  exact h (Submodule.mul_mem_mul hx hy)

end Degrees


section Substitution
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private def count_d_supported_vars (D : tree_node_tree_pullback_submodule (fun _ : ι ↦ 2) → Prop) [DecidablePred D] (m : grid_index_type fun _ : ι ↦ 2) :
    ℕ :=
  Finsupp.weight (fun v ↦ if D v then 1 else 0) m

variable (p) in
private def good_pair_condition_ball_containment_transcendence (H : Submodule K (witt_mv_polynomial K 2 ι)) (D : tree_node_tree_pullback_submodule (fun _ : ι ↦ 2) → Prop)
    [DecidablePred D] (b : witt_mv_polynomial K 2 ι) (s : tree_node_tree_pullback_submodule (fun _ : ι ↦ 2) → witt_mv_polynomial K 2 ι) (β : ℝ)
    (m : grid_index_type fun _ : ι ↦ 2) : Prop :=
  (count_d_supported_vars D m : ℝ) ≤ field_extension_degree p 1 m ∧
    aeval (fun v ↦ if D v then b * X v else X v) (monomial m (1 : K)) =
      b ^ count_d_supported_vars D m * monomial m 1 ∧
    aeval (fun v ↦ if D v then s v else X v) (monomial m (1 : K)) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 (field_extension_degree p 1 m + β * count_d_supported_vars D m) ∧
    aeval (fun v ↦ if D v then b * X v else X v) (monomial m (1 : K)) -
        aeval (fun v ↦ if D v then s v else X v) (monomial m (1 : K)) ∈
      H * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 (field_extension_degree p 1 m + β * count_d_supported_vars D m)

variable {H : Submodule K (witt_mv_polynomial K 2 ι)} {D : tree_node_tree_pullback_submodule (fun _ : ι ↦ 2) → Prop} [DecidablePred D]
  {b : witt_mv_polynomial K 2 ι} {s : tree_node_tree_pullback_submodule (fun _ : ι ↦ 2) → witt_mv_polynomial K 2 ι} {β : ℝ}

private theorem good_pair_zero_monomial : good_pair_condition_ball_containment_transcendence p H D b s β 0 := by
  refine ⟨by simp [count_d_supported_vars, field_extension_degree], by simp [count_d_supported_vars], ?_, by simp⟩
  simpa [field_extension_degree, count_d_supported_vars] using monomial_in_ideal_ball (p := p) (K := K) (0 : grid_index_type fun _ : ι ↦ 2)

private theorem good_pair_add_monomial (hb : b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 β)
    {m₁ m₂ : grid_index_type fun _ : ι ↦ 2} (h₁ : good_pair_condition_ball_containment_transcendence p H D b s β m₁)
    (h₂ : good_pair_condition_ball_containment_transcendence p H D b s β m₂) : good_pair_condition_ball_containment_transcendence p H D b s β (m₁ + m₂) := by
  obtain ⟨c₁, e₁, d₁, r₁⟩ := h₁
  obtain ⟨c₂, e₂, d₂, r₂⟩ := h₂
  have hn : count_d_supported_vars D (m₁ + m₂) = count_d_supported_vars D m₁ + count_d_supported_vars D m₂ := map_add _ _ _
  have hg : field_extension_degree p 1 (m₁ + m₂) = field_extension_degree p 1 m₁ + field_extension_degree p 1 m₂ := map_add _ _ _
  have hr : field_extension_degree p 1 (m₁ + m₂) + β * (count_d_supported_vars D (m₁ + m₂) : ℝ) =
      field_extension_degree p 1 m₁ + β * count_d_supported_vars D m₁ + (field_extension_degree p 1 m₂ + β * count_d_supported_vars D m₂) := by
    rw [hg, hn]
    push_cast
    ring
  have hm : (monomial (m₁ + m₂) (1 : K) : witt_mv_polynomial K 2 ι) = monomial m₁ 1 * monomial m₂ 1 := by
    rw [monomial_mul_monomial, one_mul]
  have hΦ : aeval (fun v ↦ if D v then b * X v else X v) (monomial m₂ (1 : K)) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 (field_extension_degree p 1 m₂ + β * count_d_supported_vars D m₂) := by
    rw [e₂]
    exact norm_set_monotone_root_height_bounds_3 (norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hb _) (monomial_in_ideal_ball m₂)) (le_of_eq (by ring))
  refine ⟨by rw [hn, hg]; push_cast; linarith, by rw [hm, map_mul, e₁, e₂, hn]; ring, ?_, ?_⟩
  · rw [hm, map_mul, hr]
    exact norm_set_mul d₁ d₂
  · rw [hm, map_mul, map_mul, hr]
    have key : ∀ x y z w : witt_mv_polynomial K 2 ι, x * y - z * w = (x - z) * y + (y - w) * z := fun _ _ _ _ ↦ by
      ring
    rw [key]
    refine add_mem (mem_ball_mul_of_mem_ball r₁ hΦ) ?_
    exact submodule_ideal_ball_mono H (le_of_eq (by ring)) (mem_ball_mul_of_mem_ball r₂ d₁)

private theorem good_pair_single_var (hD : ∀ v, D v → v.1.2 = 1)
    (hs : ∀ v, D v → s v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 (1 + β))
    (hd : ∀ v, D v → b * X v - s v ∈ H * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 (1 + β))
    (v : tree_node_tree_pullback_submodule fun _ : ι ↦ 2) : good_pair_condition_ball_containment_transcendence p H D b s β (Finsupp.single v 1) := by
  have hX : (monomial (Finsupp.single v 1) (1 : K) : witt_mv_polynomial K 2 ι) = X v := rfl
  have total_coeff_degree : field_extension_degree p 1 (Finsupp.single v 1) = monomial_weight p v := by simp [field_extension_degree, Finsupp.weight_single]
  have hn : count_d_supported_vars D (Finsupp.single v 1) = if D v then 1 else 0 := by
    simp [count_d_supported_vars, Finsupp.weight_single]
  have hX' := monomial_in_ideal_ball (p := p) (K := K) (Finsupp.single v 1)
  rw [hX, total_coeff_degree] at hX'
  by_cases h : D v
  · have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have h1 : monomial_weight p v = 1 := by simp [monomial_weight, hD v h, hp]
    have hr : 1 + β =
        field_extension_degree p 1 (Finsupp.single v 1) + β * (count_d_supported_vars D (Finsupp.single v 1) : ℝ) := by
      simp [total_coeff_degree, hn, h, h1]
    refine ⟨by simp [hn, total_coeff_degree, h, h1], ?_, ?_, ?_⟩
    · simp only [hX, aeval_X, hn, h, ↓reduceIte, pow_one]
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr]
      exact hs v h
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr]
      exact hd v h
  · have hr : field_extension_degree p 1 (Finsupp.single v 1) =
        field_extension_degree p 1 (Finsupp.single v 1) + β * (count_d_supported_vars D (Finsupp.single v 1) : ℝ) := by
      simp [hn, h]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [total_coeff_degree, hn]
      simp only [h, ↓reduceIte, Nat.cast_zero]
      unfold monomial_weight
      positivity
    · simp only [hX, aeval_X, hn, h, ↓reduceIte, pow_zero, one_mul]
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr, total_coeff_degree]
      exact hX'
    · simp only [hX, aeval_X, h, ↓reduceIte, sub_self]
      exact zero_mem _

private theorem good_pair_all_monomial (hb : b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 β)
    (hD : ∀ v, D v → v.1.2 = 1) (hs : ∀ v, D v → s v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 (1 + β))
    (hd : ∀ v, D v → b * X v - s v ∈ H * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 (1 + β))
    (m : grid_index_type fun _ : ι ↦ 2) : good_pair_condition_ball_containment_transcendence p H D b s β m := by
  induction m using Finsupp.induction_linear with
  | zero => exact good_pair_zero_monomial
  | add m₁ m₂ h₁ h₂ => exact good_pair_add_monomial hb h₁ h₂
  | single v k =>
    induction k with
    | zero =>
      rw [Finsupp.single_zero]
      exact good_pair_zero_monomial
    | succ k ih =>
      rw [Finsupp.single_add]
      exact good_pair_add_monomial hb ih (good_pair_single_var hD hs hd v)

end Substitution


section Bounds

private theorem poly_bound_le_pow (g : ℕ) : g + (2 * g * g + 2 * g) * g ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · calc g + (2 * g * g + 2 * g) * g ≤ (g + 2) ^ 4 := by
          nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem lift_lower_bound_ball_containment_transcendence_2 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    g + (2 * g * g + 2 * g) * g ≤ G' g := by
  have hG (b : ℕ) : b ≤ G b :=
    ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hL.1.2 b)
  have is_match_at (n : ℕ) : ∀ b, b ≤ G^[n] b := by
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ n ih => exact fun b ↦ (hG b).trans (by rw [Function.iterate_succ_apply]; exact ih _)
  calc _ ≤ (g + 2) ^ (g + 2) := poly_bound_le_pow g
    _ ≤ G g := hL.1.2 g
    _ ≤ G^[98] (G g) := is_match_at 98 _
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hL.2 g

private theorem degree_of_unsupported_var_zero {σ K : Type} [Field K] {s : Set σ}
    {Q : MvPolynomial σ K} (hQ : Q ∈ supported K s) {v : σ} (boolean_component_weight : v ∉ s) : Q.degreeOf v = 0 := by
  by_contra h
  exact boolean_component_weight (mem_supported.1 hQ (Finset.mem_coe.2 (mem_vars_iff_degreeOf_ne_zero.2 h)))

end Bounds

theorem coeff_truncation_implies_approximation : implies_coeff_truncation_to_approximation := by
  intro hC G G' hL _ ι _ _ 𝒟 g hs p _ K _ _ A hA
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let D (l : {l // l ∉ 𝒟.T}) : witt_mv_polynomial K 2 ι := def_witt_coeff_power p K (eval_multivar_poly_at_point (fun i : 𝒟.T ↦
    (X i.1 : MvPolynomial ι ℤ)) (X l.1) (Polynomial.derivative (𝒟.ν l)))
  let R (l : {l // l ∉ 𝒟.T}) : witt_mv_polynomial K 2 ι := (def_witt_eval_poly p K (𝒟.rel l)).coeff 1
  let E (l : {l // l ∉ 𝒟.T}) : witt_mv_polynomial K 2 ι := ∏ m ∈ Finset.univ.erase l, D m
  have det_ratio_eq : def_witt_coeff_power p K 𝒟.wronskian_bracket = ∏ l, D l := by
    simp only [D, decomposition_data_ball_containment_transcendence.wronskian_bracket, def_witt_coeff_power, def_witt_eval_poly, map_prod, ← WittVector.constantCoeff_apply,
      Finset.prod_pow]
  have hDE (l) : def_witt_coeff_power p K 𝒟.wronskian_bracket = D l * E l := by
    rw [det_ratio_eq, Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  have hcard : Fintype.card {l // l ∉ 𝒟.T} ≤ g :=
    (Fintype.card_subtype_le _).trans hs.card_le
  have hD (l) : D l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 (2 * g) := by
    obtain ⟨h1, h2⟩ := hs.bounded l
    obtain ⟨h_coeff_eq_9, h2'⟩ := derivative_degree_bound_ball_containment_transcendence h1 fun k ↦ (h2 k).1
    exact_mod_cast (witt_coeff_power_in_weight_submodule p K hC (total_degree_bound_composition l.1 h_coeff_eq_9 h2')).1
  have hR (l) : R l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 (2 * g) := by
    obtain ⟨h1, h2⟩ := hs.bounded l
    exact_mod_cast (witt_coeff_power_in_weight_submodule p K hC (total_degree_bound_composition l.1 h1 fun k ↦ (h2 k).1)).2
  have H_product_rule (s : Finset {l // l ∉ 𝒟.T}) :
      ∏ l ∈ s, D l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 (2 * g * g) := by
    refine norm_set_monotone_root_height_bounds_3 (finset_prod_valuation s D fun l _ ↦ hD l) ?_
    have : (s.card : ℝ) ≤ g := by exact_mod_cast (Finset.card_le_univ s).trans hcard
    nlinarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 2 * g * g + 2 * g := ⟨_, rfl⟩
  have h_wronskian_update : def_witt_coeff_power p K 𝒟.wronskian_bracket ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 β :=
    norm_set_monotone_root_height_bounds_3 (det_ratio_eq ▸ H_product_rule Finset.univ) (by linarith)
  have hX (v : tree_node_tree_pullback_submodule fun _ : ι ↦ 2) (h : v.1.2 = 1) : X v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 1 := by
    refine mem_closed_sublevel_iff.2 fun a ha ↦ ?_
    rw [support_X, Finset.mem_singleton] at ha
    subst ha
    simp [field_extension_degree, Finsupp.weight_single, monomial_weight, h, hp]
  let derivation_structure_standard_etale_charts (v : tree_node_tree_pullback_submodule fun _ : ι ↦ 2) : Prop := v.1.1 ∉ 𝒟.T ∧ v.1.2 = 1
  let s (v : tree_node_tree_pullback_submodule fun _ : ι ↦ 2) : witt_mv_polynomial K 2 ι := if h : v.1.1 ∈ 𝒟.T then 0 else
    def_witt_coeff_power p K 𝒟.wronskian_bracket * X v - E ⟨v.1.1, h⟩ * R ⟨v.1.1, h⟩
  let H : Submodule K (witt_mv_polynomial K 2 ι) :=
    Submodule.span K {a | ∃ i, ∃ j < 2, a = (def_witt_eval_poly p K (𝒟.rel i)).coeff j}
  have hs' (v) (h : derivation_structure_standard_etale_charts v) : s v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 (1 + β) := by
    simp only [s, h.1, ↓reduceDIte]
    refine sub_mem (norm_set_monotone_root_height_bounds_3 (norm_set_mul h_wronskian_update (hX v h.2)) (by linarith)) ?_
    exact norm_set_monotone_root_height_bounds_3 (norm_set_mul (H_product_rule _) (hR _)) (by linarith)
  have hd (v) (h : derivation_structure_standard_etale_charts v) :
      def_witt_coeff_power p K 𝒟.wronskian_bracket * X v - s v ∈ H * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 (1 + β) := by
    have hmem : R ⟨v.1.1, h.1⟩ ∈ H := Submodule.subset_span (R := K)
      (s := {a | ∃ i, ∃ j < 2, a = (def_witt_eval_poly p K (𝒟.rel i)).coeff j})
      ⟨⟨v.1.1, h.1⟩, 1, one_lt_two, rfl⟩
    have hE : E ⟨v.1.1, h.1⟩ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 (1 + β) :=
      norm_set_monotone_root_height_bounds_3 (H_product_rule _) (by linarith)
    simp only [s, h.1, ↓reduceDIte, sub_sub_cancel]
    rw [show E ⟨v.1.1, h.1⟩ * R ⟨v.1.1, h.1⟩ = R ⟨v.1.1, h.1⟩ * E ⟨v.1.1, h.1⟩ from mul_comm _ _]
    exact Submodule.mul_mem_mul hmem hE
  have key := good_pair_all_monomial h_wronskian_update (fun v h ↦ h.2) hs' hd
  let ψ : witt_mv_polynomial K 2 ι →ₐ[K] witt_mv_polynomial K 2 ι := aeval (fun v ↦ if derivation_structure_standard_etale_charts v then s v else X v)
  have hψ (Q : witt_mv_polynomial K 2 ι) : ψ Q ∈ supported K (supported_set_definition 𝒟.T) := by
    induction Q using MvPolynomial.induction_on with
    | C a => simpa [ψ] using Subalgebra.algebraMap_mem (supported K _) a
    | add f₁ f₂ hf₁ hf₂ => simpa [ψ] using add_mem hf₁ hf₂
    | mul_X f v hf =>
      rw [map_mul]
      refine mul_mem hf ?_
      by_cases h : derivation_structure_standard_etale_charts v
      · have boolean_component_weight := derivative_coeff_one_minus_ghost_in_support p K 𝒟 v h.1 h.2
        have hE : E ⟨v.1.1, h.1⟩ ∈ supported K (supported_set_definition 𝒟.T) :=
          Subalgebra.prod_mem _ fun l _ ↦ witt_poly_supported p K _ _
        have he : s v = -(E ⟨v.1.1, h.1⟩ * (R ⟨v.1.1, h.1⟩ - D ⟨v.1.1, h.1⟩ * X v)) := by
          simp only [s, h.1, ↓reduceDIte, hDE ⟨v.1.1, h.1⟩]
          ring
        simp only [ψ, aeval_X, h, ↓reduceIte, he]
        exact neg_mem (mul_mem hE boolean_component_weight)
      · simp only [ψ, aeval_X, h, ↓reduceIte]
        refine X_mem_supported.2 ?_
        have global_presentation_existence_conjecture_trivial : v.1.2 < 2 := v.2
        simp only [derivation_structure_standard_etale_charts, not_and] at h
        by_cases hT : v.1.1 ∈ 𝒟.T
        · exact Or.inl hT
        · exact Or.inr (by have := h hT; omega)
  have hG : (g : ℝ) + β * g ≤ G' g := by
    have := lift_lower_bound_ball_containment_transcendence_2 hL g
    rw [hβ]
    exact_mod_cast this
  have beta_ne_zero : 0 ≤ β := by rw [hβ]; positivity
  have h_nat_degree_bound_3 (m) (hm : m ∈ A.support) :
      field_extension_degree p 1 m ≤ g ∧ count_d_supported_vars derivation_structure_standard_etale_charts m ≤ g := by
    have h := mem_closed_sublevel_iff.1 hA m hm
    exact ⟨h, by exact_mod_cast (key m).1.trans h⟩
  refine ⟨∑ m ∈ A.support, A.coeff m •
    (def_witt_coeff_power p K 𝒟.wronskian_bracket ^ (g - count_d_supported_vars derivation_structure_standard_etale_charts m) * ψ (monomial m 1)), ?_, fun l hl ↦ ?_, ?_⟩
  · refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨hm1, exponential_inverse_for_level_two⟩ := h_nat_degree_bound_3 m hm
    refine norm_set_monotone_root_height_bounds_3 (norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_wronskian_update _) (key m).2.2.1) ?_
    rw [Nat.cast_sub exponential_inverse_for_level_two]
    nlinarith
  · refine degree_of_unsupported_var_zero (Subalgebra.sum_mem _ fun m _ ↦
      Subalgebra.smul_mem _ (mul_mem (pow_mem (witt_poly_supported p K _ _) _) (hψ _)) _) ?_
    rintro (h | h)
    · exact hl h
    · exact one_ne_zero h
  · change _ ∈ H * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) K 1 (G' g)
    nth_rw 1 [A.as_sum]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    obtain ⟨hm1, exponential_inverse_for_level_two⟩ := h_nat_degree_bound_3 m hm
    obtain ⟨-, he, -, hr⟩ := key m
    have hsplit : def_witt_coeff_power p K 𝒟.wronskian_bracket ^ g * monomial m (A.coeff m) -
        A.coeff m • (def_witt_coeff_power p K 𝒟.wronskian_bracket ^ (g - count_d_supported_vars derivation_structure_standard_etale_charts m) * ψ (monomial m 1)) =
        A.coeff m • ((aeval fun v ↦ if derivation_structure_standard_etale_charts v then def_witt_coeff_power p K 𝒟.wronskian_bracket * X v else X v)
          (monomial m (1 : K)) - ψ (monomial m 1)) * def_witt_coeff_power p K 𝒟.wronskian_bracket ^ (g - count_d_supported_vars derivation_structure_standard_etale_charts m) := by
      have unitary_inverse_product : (monomial m (A.coeff m) : witt_mv_polynomial K 2 ι) = A.coeff m • monomial m (1 : K) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [unitary_inverse_product, he, ← pow_sub_mul_pow _ exponential_inverse_for_level_two]
      simp only [smul_eq_C_mul]
      ring
    rw [hsplit, Algebra.smul_mul_assoc]
    refine Submodule.smul_mem _ _ (submodule_ideal_ball_mono H ?_ (mem_ball_mul_of_mem_ball hr (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_wronskian_update _)))
    rw [Nat.cast_sub exponential_inverse_for_level_two]
    nlinarith

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
