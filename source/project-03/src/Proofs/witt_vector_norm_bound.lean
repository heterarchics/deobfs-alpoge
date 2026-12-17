module
public import Proofs.witt_bounded_forms

public section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private def witt_vector_coeff_zero_ring_hom (S : Type) [CommRing S] : WittVector p S →+* S where
  toFun x := x.coeff 0
  map_one' := WittVector.one_coeff_zero _ _
  map_mul' := WittVector.mul_coeff_zero
  map_zero' := by simp
  map_add' := WittVector.add_coeff_zero

private theorem ring_hom_commutes_with_aeval_gaussian_theta_transformations {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {L : Type}
    (y : L → A) (F : MvPolynomial L ℤ) : f (aeval y F) = aeval (fun l => f (y l)) F :=
  comp_aeval_apply y f.toIntAlgHom F

private theorem frobenius_binomial_identity {R : Type} [CommRing R] (a b : R) :
    (p : R) * ∑ i ∈ Finset.Ico 1 p, ((-((p.choose i : ℤ) / p) : ℤ) : R) * (a ^ i * b ^ (p - i)) =
      a ^ p + b ^ p - (a + b) ^ p := by
  have log_height_bound_2 : ∀ i ∈ Finset.Ico 1 p, (p : R) * (((-((p.choose i : ℤ) / p) : ℤ) : R) *
      (a ^ i * b ^ (p - i))) = -(a ^ i * b ^ (p - i) * p.choose i) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hd : (p : ℤ) ∣ p.choose i := by
      exact_mod_cast (Fact.out : p.Prime).dvd_choose_self (by omega) hi.2
    have hc : (p : R) * (((p.choose i : ℤ) / p : ℤ) : R) = p.choose i := by
      exact_mod_cast congrArg (Int.cast (R := R)) (Int.mul_ediv_cancel' hd)
    rw [Int.cast_neg]
    linear_combination (-(a ^ i * b ^ (p - i))) * hc
  rw [Finset.mul_sum, Finset.sum_congr rfl log_height_bound_2, add_pow, Finset.sum_range_succ,
    Finset.sum_range_eq_add_Ico _ (Fact.out : p.Prime).pos, Finset.sum_neg_distrib]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.sub_self, Nat.choose_self,
    Nat.cast_one, one_mul, mul_one]
  ring

private theorem witt_vector_add_coeff_one_ball_containment_transcendence_3 {S : Type} [CommRing S] (a b : WittVector p S) :
    (a + b).coeff 1 = a.coeff 1 + b.coeff 1 + ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : S) * (a.coeff 0 ^ i * b.coeff 0 ^ (p - i)) := by
  have h : WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) + ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : MvPolynomial (Fin 2 × ℕ) ℤ) *
        (X (0, 0) ^ i * X (1, 0) ^ (p - i)) := by
    have hW := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
    change bind₁ (WittVector.wittAdd p) _ = _ at hW
    simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
      rename_X, WittVector.wittAdd_zero, map_natCast] at hW
    apply mul_left_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero :
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0)
    rw [mul_add, frobenius_binomial_identity]
    linear_combination hW
  rw [WittVector.add_coeff, h]
  simp [WittVector.peval, Function.uncurry]

section weights
variable {K : Type} [Field K] {κ : Type} {dep : κ → ℕ} {ω : κ → ℝ}

private theorem norm_set_monotone_root_height_bounds_3 {γ γ' : ℝ} (h : γ ≤ γ') {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

private theorem variable_in_valuation_set (v : tree_node_tree_pullback_submodule dep) : (X v : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (ω v.1.1 * monomial_weight p v) :=
  mem_closed_sublevel_iff.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, field_extension_degree, Finsupp.weight_single, one_smul]

private theorem product_in_weight_sum {τ : Type} {f : τ → computable_with_exp_bound K dep} {w : τ → ℝ}
    (hf : ∀ i, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (w i)) (e : τ → ℕ) (s : Finset τ) :
    ∏ i ∈ s, f i ^ e i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ i ∈ s, (e i : ℝ) * w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hf i) (e i)) ih

private theorem aeval_preserves_norm_bound {κ' : Type} {h_dep : κ' → ℕ} {ω' : κ' → ℝ}
    {g : tree_node_tree_pullback_submodule dep → computable_with_exp_bound K h_dep} (hg : ∀ v, g v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K ω' (ω v.1.1 * monomial_weight p v)) {Q : computable_with_exp_bound K dep}
    {γ : ℝ} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) : aeval g Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K ω' γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ (norm_set_monotone_root_height_bounds_3 ?_ (product_in_weight_sum hg a a.support))
  refine le_of_eq_of_le ?_ (mem_closed_sublevel_iff.1 hQ a ha)
  simp [field_extension_degree, Finsupp.weight_apply, Finsupp.sum]

private theorem mv_polynomial_aeval_norm_bound {σ : Type} [Fintype σ] {g : σ → computable_with_exp_bound K dep} {w : σ → ℝ}
    (hg : ∀ e, g e ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (w e)) {f : MvPolynomial σ ℤ} {γ : ℝ}
    (hf : ∀ m ∈ f.support, ∑ e, (m e : ℝ) * w e ≤ γ) : aeval g f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, eq_intCast, ← zsmul_eq_mul]
  exact zsmul_mem (norm_set_monotone_root_height_bounds_3 (hf m hm) (product_in_weight_sum hg m Finset.univ)) _

private theorem binomial_sum_in_scaled_ideal {u w : computable_with_exp_bound K dep} {b : ℝ} (hu : u ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω b)
    (hw : w ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω b) : ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : computable_with_exp_bound K dep) * (u ^ i * w ^ (p - i)) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (p * b) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [← zsmul_eq_mul]
  refine zsmul_mem (norm_set_monotone_root_height_bounds_3 (le_of_eq ?_) (norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hu i) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hw (p - i)))) _
  rw [Nat.cast_sub (Finset.mem_Ico.1 hi).2.le]
  ring

private theorem at_zero_ball_containment_transcendence {v : tree_node_tree_pullback_submodule fun _ : κ => 2} (boolean_component_weight : v.1.2 = 0) : monomial_weight p v = 1 / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [monomial_weight, boolean_component_weight, zero_add, pow_one]
  field_simp

private theorem at_one_ball_containment_transcendence {v : tree_node_tree_pullback_submodule fun _ : κ => 2} (boolean_component_weight : v.1.2 = 1) : monomial_weight p v = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [monomial_weight, boolean_component_weight]
  field_simp

private theorem coeff_in_power_ideal (v : tree_node_tree_pullback_submodule fun _ : κ => 2) :
    (teichm_ller_lift p (fun _ : κ => 2) K v.1.1).coeff v.1.2 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (ω v.1.1 * monomial_weight p v) := by
  obtain ⟨⟨l, i⟩, hi⟩ := v
  have hi' : i < 2 := hi
  simp only [teichm_ller_lift, WittVector.coeff_mk, hi', dite_true]
  exact variable_in_valuation_set _

end weights

section shift
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c : ℕ} {τ : ι → ℝ} {t₀ s : ℝ}

variable (κ) in
private def ghost_weight_function (τ : ι → ℝ) (c : ℕ) (t₀ s : ℝ) : ι ⊕ Option κ → ℝ :=
  Sum.elim τ fun e => e.elim s fun _ => -(2 * s + c * t₀)

private theorem ghost_weight_inequality (ht : 0 ≤ t₀) (hs : 0 ≤ s) (hτ : ∀ l, τ l ≤ t₀)
    {m : ι ⊕ Option κ →₀ ℕ} (boolean_component_weight : m (.inr none) ≤ 2 * ∑ i, m (.inr (some i)))
    (hx : ∑ l, m (.inl l) ≤ c * ∑ i, m (.inr (some i))) :
    ∑ e, (m e : ℝ) * Sum.elim τ (fun e => e.elim s fun _ => -(2 * s + c * t₀)) e ≤ 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, ← Finset.sum_mul]
  have hτ' : ∑ l, (m (.inl l) : ℝ) * τ l ≤ (∑ l, (m (.inl l) : ℝ)) * t₀ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hτ l) (Nat.cast_nonneg _)
  have hv' : (m (.inr none) : ℝ) ≤ 2 * ∑ i, (m (.inr (some i)) : ℝ) := by exact_mod_cast boolean_component_weight
  have hx' : ∑ l, (m (.inl l) : ℝ) ≤ c * ∑ i, (m (.inr (some i)) : ℝ) := by exact_mod_cast hx
  nlinarith [mul_le_mul_of_nonneg_right hx' ht, mul_le_mul_of_nonneg_right hv' hs]

variable (S : main_structure_prop ι κ c p) (K : Type) [Field K]

private theorem coeff_zero_in_weighted_ideal (ht : 0 ≤ t₀) (hs : 0 ≤ s) (hτ : ∀ l, τ l ≤ t₀) (l : ι) :
    (def_witt_eval_poly p K (S.η l)).coeff 0 ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (ghost_weight_function κ τ c t₀ s) 0 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  change witt_vector_coeff_zero_ring_hom _ (aeval _ (S.η l)) ∈ _
  rw [ring_hom_commutes_with_aeval_gaussian_theta_transformations]
  refine mv_polynomial_aeval_norm_bound (w := fun e => ghost_weight_function κ τ c t₀ s e / p)
    (fun e => ?_) fun m hm => ?_
  · have h := coeff_in_power_ideal (p := p) (K := K) (ω := ghost_weight_function κ τ c t₀ s)
      (Subtype.mk (e, 0) (by norm_num))
    rw [at_zero_ball_containment_transcendence (p := p) (κ := ι ⊕ Option κ) (v := Subtype.mk (e, 0) (by norm_num)) rfl,
      mul_one_div] at h
    exact h
  · obtain ⟨-, boolean_component_weight, hx⟩ := S.support l m hm
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    exact div_nonpos_of_nonpos_of_nonneg (ghost_weight_inequality ht hs hτ boolean_component_weight hx) hp.le

private theorem teichmuller_coeff_in_weighted_ideal (ht : 0 ≤ t₀) (hs : 0 ≤ s) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀)
    (v : tree_node_tree_pullback_submodule fun _ : ι => 2) :
    (teichm_ller_lift p (fun _ : ι ⊕ Option κ => 2) K (.inl v.1.1) +
      WittVector.teichmuller p ((def_witt_eval_poly p K (S.η v.1.1)).coeff 0)).coeff v.1.2 ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (ghost_weight_function κ τ c t₀ s) (τ v.1.1 * monomial_weight p v) := by
  have hη := coeff_zero_in_weighted_ideal S K ht hs (fun l => (hτ l).2) v.1.1
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hl := (hτ l).1
  have hX : ∀ (i : ℕ) (hi : i < 2), (teichm_ller_lift p (fun _ : ι ⊕ Option κ => 2) K (.inl l)).coeff i ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (ghost_weight_function κ τ c t₀ s)
        (τ l * monomial_weight (dep := fun _ : ι => 2) p (Subtype.mk (l, i) hi)) := fun i hi => by
    have h := coeff_in_power_ideal (p := p) (K := K) (ω := ghost_weight_function κ τ c t₀ s)
      (Subtype.mk (Sum.inl l, i) hi)
    simp only [ghost_weight_function, Sum.elim_inl] at h
    exact h
  have hj : j < 2 := hj
  interval_cases j
  · rw [WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero]
    exact add_mem (hX 0 hj) (norm_set_monotone_root_height_bounds_3 (mul_nonneg hl (weight_positive_graded_ideal_witt_constructions _).le) hη)
  · rw [witt_vector_add_coeff_one_ball_containment_transcendence_3, WittVector.teichmuller_coeff_pos p _ 1 one_pos, add_zero,
      WittVector.teichmuller_coeff_zero]
    refine add_mem (hX 1 hj) (norm_set_monotone_root_height_bounds_3 (le_of_eq ?_) (binomial_sum_in_scaled_ideal (hX 0 (by norm_num))
      (norm_set_monotone_root_height_bounds_3 (mul_nonneg hl (weight_positive_graded_ideal_witt_constructions _).le) hη)))
    rw [at_zero_ball_containment_transcendence (p := p) (κ := ι) (v := Subtype.mk (l, 0) (by norm_num)) rfl,
      at_one_ball_containment_transcendence (p := p) (κ := ι) (v := Subtype.mk (l, 1) hj) rfl]
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    field_simp

end shift

theorem shift_boundedness_main : shift_boundedness_property := by
  intro ι κ _ _ c p _ S K _ _ τ t₀ s γ ht hs hτ A hA
  exact aeval_preserves_norm_bound (teichmuller_coeff_in_weighted_ideal S K ht hs hτ) hA

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
