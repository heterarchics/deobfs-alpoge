import Proofs.witt_poly_reindex_coeff
import Auxiliary.witt_teichmuller_twist

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds

section w_section
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

theorem one_in_valuation_ring (ω : ι → ℝ) : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 :=
  mem_closed_sublevel_iff.2 fun a ha => by
    rw [← MvPolynomial.C_1] at ha
    rw [valuation_weight_filtration.weighted_grading_homomorphism.constant_poly_support_is_zero ha]
    simp [degree_2]

theorem constant_in_valuation_module (ω : ι → ℝ) (x : K) : (C x : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K ω 0 :=
  mem_valuation_set_iff_val_eq.2 fun a ha => by
    rw [valuation_weight_filtration.weighted_grading_homomorphism.constant_poly_support_is_zero ha]
    simp [degree_2]

theorem variable_in_valuation_module [Nontrivial K] (v : tree_node_tree_pullback_submodule dep) : (X v : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K 1 (monomial_weight p v) :=
  mem_valuation_set_iff_val_eq.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [degree_2, Finsupp.weight_single]

theorem monomial_coeff_in_valuation_ring {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (computable_with_exp_bound K dep)).coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact one_in_valuation_ring ω
  · exact zero_mem _

variable (p K dep) in
def coeffwise_valuation_add_subgroup (σ : Type) (ω : ι → ℝ) (t : ℝ) : AddSubgroup (MvPolynomial σ (computable_with_exp_bound K dep)) where
  carrier := {P | ∀ a, P.coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω t}
  add_mem' {P Q} hP hQ a := by
    have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [h]; exact add_mem (hP a) (hQ a)
  zero_mem' a := by
    have h : (0 : MvPolynomial σ (computable_with_exp_bound K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _
  neg_mem' {P} hP a := by
    have h : (-P).coeff a = -P.coeff a := by simp
    rw [h]; exact neg_mem (hP a)

omit [Fact p.Prime] in
theorem coeffwise_valuation_membership_iff {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (computable_with_exp_bound K dep)} :
    P ∈ coeffwise_valuation_add_subgroup p K dep σ ω t ↔ ∀ a, P.coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω t := Iff.rfl

variable (p K dep) in
def filtered_ring_mvar_coeff (σ : Type) (ω : ι → ℝ) (c : ℝ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (MvPolynomial σ (computable_with_exp_bound K dep)) where
  F k := coeffwise_valuation_add_subgroup p K dep σ ω (c * k)
  one := coeffwise_valuation_membership_iff.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using one_in_valuation_ring (p := p) (K := K) (dep := dep) ω
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine coeffwise_valuation_membership_iff.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (coeffwise_valuation_membership_iff.1 hP b.1) (coeffwise_valuation_membership_iff.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
def filtered_ring_witt_coeff (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound R dep) where
  F k := (weight_eq_submodule p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact constant_in_valuation_module 1 1
  mul := by
    intro x y P Q hP hQ
    have h := mul_mem_valuation_set_graded_ideal_witt_constructions_4 ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rw [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]
    exact h

theorem filtered_ring_witt_mem_iff_witt_vector_filtration_and_weighted_graded {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : computable_with_exp_bound R dep} :
    P ∈ (filtered_ring_witt_coeff p R dep c).F k ↔ P ∈ weight_eq_submodule p dep R 1 (c * k) := Submodule.mem_toAddSubgroup _

end w_section

section Universal
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

theorem valuation_of_witt_polynomial_element (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtered_ring_mvar_coeff p K dep (tree_node_tree_pullback_submodule fun _ : κ => N) ω c) 0 m
        (teichm_ller_lift p (fun _ : κ => N) (computable_with_exp_bound K dep) i) := by
  intro k _
  refine coeffwise_valuation_membership_iff.2 fun a => ?_
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs
  · simpa using monomial_coeff_in_valuation_ring (p := p) (K := K) (dep := dep) ω _ a
  · have h : (0 : MvPolynomial (tree_node_tree_pullback_submodule fun _ : κ => N) (computable_with_exp_bound K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _

theorem valuation_of_witt_element_nontrivial [Nontrivial K] (N m : ℕ) (i : κ) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtered_ring_witt_coeff p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m
        (teichm_ller_lift p (fun _ : κ => N) K i) := by
  intro k _
  rw [filtered_ring_witt_mem_iff_witt_vector_filtration_and_weighted_graded]
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with h
  · have e : monomial_weight (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [monomial_weight]; push_cast; ring
    rw [← e]
    exact variable_in_valuation_module _
  · exact zero_mem _

theorem filtration_bound_witt_map {R : Type} [CommRing R] (m : ℕ) (c : ℝ) (Z : WittVector p R) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtered_ring_witt_coeff p R dep c) 0 m (WittVector.map (C : R →+* computable_with_exp_bound R dep) Z) := by
  intro k _
  rw [filtered_ring_witt_mem_iff_witt_vector_filtration_and_weighted_graded, WittVector.map_coeff]
  simpa using constant_in_valuation_module (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

theorem valuation_of_mapped_witt_vector (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ)
    (Z : WittVector p (witt_mv_polynomial K (m + 1) ι))
    (morphism_evaluation_at_points : ∀ k < m + 1, Z.coeff k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtered_ring_mvar_coeff p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : witt_mv_polynomial K (m + 1) ι →+* MvPolynomial σ (witt_mv_polynomial K (m + 1) ι)) Z) := by
  intro k hk
  refine coeffwise_valuation_membership_iff.2 fun a => ?_
  classical
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · have e : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) =
        γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)) := by
      push_cast; ring
    rw [e]
    exact morphism_evaluation_at_points k (by omega)
  · exact zero_mem _

theorem eval_witt_poly_coefficient_bound {n : ℕ} (r : tree_lift_data p κ (witt_mv_polynomial K n ι)) (ω : ι → ℝ) (w γ' : ℝ)
    (P : computable_with_exp_bound (witt_mv_polynomial K n ι) fun _ : κ => n) (h1 : ∀ a, P.coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω γ')
    (h2 : P ∈ weight_eq_submodule p (fun _ : κ => n) (witt_mv_polynomial K n ι) 1 w) :
    MvPolynomial.eval (fun v : tree_node_tree_pullback_submodule (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      eigenform_submodule_witt_vector_valuation_filtration_3 p K n w r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω γ' := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, mem_valuation_set_iff_val_eq.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact mem_valuation_set_iff_val_eq.1 h2 a ha
  · show MvPolynomial.aeval (fun v : tree_node_tree_pullback_submodule (fun _ : κ => n) => (r v.1.1).coeff v.1.2)
        (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

theorem coeff_product_via_eval2hom {m : ℕ} (r : tree_lift_data p κ (witt_mv_polynomial K (m + 1) ι)) (i : κ)
    (Z : WittVector p (witt_mv_polynomial K (m + 1) ι))
    {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j = MvPolynomial.eval
        (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((teichm_ller_lift p (fun _ : κ => m + 1) (witt_mv_polynomial K (m + 1) ι) i *
        WittVector.map (C : witt_mv_polynomial K (m + 1) ι →+* computable_with_exp_bound (witt_mv_polynomial K (m + 1) ι) fun _ : κ => m + 1) Z).coeff
            j) := by
  rw [← WittVector.map_coeff, map_mul]
  have morphism_evaluation_at_points : WittVector.map (MvPolynomial.eval fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) =>
      (r v.1.1).coeff v.1.2)
      (WittVector.map (C : witt_mv_polynomial K (m + 1) ι →+* computable_with_exp_bound (witt_mv_polynomial K (m + 1) ι) fun _ : κ => m + 1) Z) = Z := by
    ext k
    simp [WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map
      (MvPolynomial.eval fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (teichm_ller_lift p (fun _ : κ => m + 1) (witt_mv_polynomial K (m + 1) ι) i)).coeff k := by
    intro k hk
    rw [WittVector.map_coeff]
    have hk' : k < m + 1 := by omega
    show (r i).coeff k = MvPolynomial.eval
        (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (if h : k < m + 1 then
        (X (⟨(i, k), h⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1) : computable_with_exp_bound (witt_mv_polynomial K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1)).symm
  rw [morphism_evaluation_at_points]
  refine valuation_weight_filtration.witt_truncate_eq_iff.1 ?_ j hj
  rw [map_mul, map_mul, valuation_weight_filtration.witt_truncate_eq_iff.2 hY]

end Evaluation

theorem scalar_mult_coefficient_bound_main : scalar_mult_norm_bound := by
  intro p _ K _ _ n ι κ r i Z ω γ morphism_evaluation_at_points j hj
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (valuation_of_witt_polynomial_element (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1) m ω
    (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (valuation_of_mapped_witt_vector m (tree_node_tree_pullback_submodule fun _ : κ => m + 1) ω γ Z morphism_evaluation_at_points) j hj'
  have h2 := (valuation_of_witt_element_nontrivial (p := p) (K := witt_mv_polynomial K (m + 1) ι) (m + 1) m i).mul
    (filtration_bound_witt_map (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z) j hj'
  rw [coeff_product_via_eval2hom r i Z hj']
  have e1 : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [filtered_ring_witt_mem_iff_witt_vector_filtration_and_weighted_graded, e2] at h2
  have h_coeff_eq_4 := coeffwise_valuation_membership_iff.1 h1
  rw [e1] at h_coeff_eq_4
  exact eval_witt_poly_coefficient_bound r ω _ _ _ h_coeff_eq_4 h2

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.height_bound_implications.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem formula_witt_vector_filtration_and_weighted_graded_3 {n : ℕ} {ι : Type} (a : grid_index_type fun _ : ι => n) :
    degree_2 p 1 a = (witt_p_weight p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [degree_2, witt_p_weight, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [monomial_weight, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

private theorem upper_bound_witt_vector_filtration_and_weighted_graded {n : ℕ} {ι : Type} (hn : 0 < n)
    {a : grid_index_type fun _ : ι => n} {b : ℕ}
    (h : degree_2 p 1 a ≤ b) : witt_p_weight p a ≤ p ^ (n - 1) * b := by
  rw [formula_witt_vector_filtration_and_weighted_graded_3] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Nat.add_sub_cancel]
  have e : (witt_p_weight p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) =
      (witt_p_weight p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (witt_p_weight p a : ℝ) ≤ (p : ℝ) ^ m * b)

private theorem teichmuller_smul_ev_monomial {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S)
    (y : tree_lift_data p ι S) (a : grid_index_type dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ witt_p_weight p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, valuation_weight_filtration.teichmuller_times_witt_coeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [witt_p_weight, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem witt_polynomial_map_commutes_witt_vector_filtration_and_weighted_graded {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    witt_vector_eval_hom p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (witt_vector_eval_hom p K z P) := by
  have h : witt_vector_eval_hom p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (witt_vector_eval_hom p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, witt_vector_eval_hom, coe_eval₂Hom, eval₂_C]
      ext j
      simp [WittVector.map_coeff]
    · simp [witt_vector_eval_hom]
  exact RingHom.congr_fun h P

private theorem ghost_map_commutes_with_ring_hom {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (m : ℕ)
    (D : WittVector p S) : WittVector.map f (witt_vector_char_poly_partial_sum m D) = witt_vector_char_poly_partial_sum m (WittVector.map f D) := by
  simp [witt_vector_char_poly_partial_sum, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]

private theorem coeff_eq_of_congr_mod {S : Type} [CommRing S] {m : ℕ} {Y T : WittVector p S}
    (h : witt_vector_truncation_agreement_core_diophantine_approximation m Y T)
    (η : WittVector p S) {j : ℕ} (hj : j < m) : (η * Y).coeff j = (η * T).coeff j := by
  have ht : WittVector.truncate m Y = WittVector.truncate m T :=
    TruncatedWittVector.ext fun i => by rw [WittVector.coeff_truncate, WittVector.coeff_truncate];
                                          exact h i i.2
  have h2 : WittVector.truncate m (η * Y) = WittVector.truncate m (η * T) := by
    rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun Z : TruncatedWittVector p m S => Z.coeff ⟨j, hj⟩) h2
  simpa only [WittVector.coeff_truncate] using h3

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem coeff_formula_witt_vector_filtration_and_weighted_graded (hE : teichmuller_power_congruence) {S : Type} [CommRing S] [Algebra K S]
    [CharP S p]
    (φ : witt_mv_polynomial K n (α ⊕ β) →ₐ[K] S) (l : β) (y : WittVector p S)
    (hy : WittVector.map (φ : witt_mv_polynomial K n (α ⊕ β) →+* S) (witt_vector_inl_embedding p K n (β := β) den) * y =
      WittVector.map (φ : witt_mv_polynomial K n (α ⊕ β) →+* S)
          (witt_vector_eval_hom p K (fun a => teichm_ller_lift p _ K (.inl a)) (num l)))
    {j : ℕ} (hj : j < n) :
    φ ((witt_vector_right_component p K n den num (.inr l)).coeff j) =
      (φ ((witt_vector_inl_embedding p K n (β := β) den).coeff 0) ^ n) ^ p ^ j *
        (y - WittVector.map (φ : witt_mv_polynomial K n (α ⊕ β) →+* S) (teichm_ller_lift p _ K (.inr l))).coeff j := by
  have key : WittVector.map (φ : witt_mv_polynomial K n (α ⊕ β) →+* S) (witt_vector_right_component p K n den num (.inr l)) =
      (y - WittVector.map (φ : witt_mv_polynomial K n (α ⊕ β) →+* S) (teichm_ller_lift p _ K (.inr l))) *
        (WittVector.map (φ : witt_mv_polynomial K n (α ⊕ β) →+* S) (witt_vector_inl_embedding p K n (β := β) den) *
          witt_vector_char_poly_partial_sum n (WittVector.map (φ : witt_mv_polynomial K n (α ⊕ β) →+* S)
              (witt_vector_inl_embedding p K n (β := β) den))) := by
    simp only [witt_vector_right_component, Sum.elim_inr, rel, map_mul, map_neg, map_sub, ghost_map_commutes_with_ring_hom]
    rw [← hy]
    simp only [witt_vector_inl_embedding]
    ring
  have h_k_exists := hE p S n (WittVector.map (φ : witt_mv_polynomial K n (α ⊕ β) →+* S) (witt_vector_inl_embedding p K n (β := β) den))
  have hc : φ ((witt_vector_right_component p K n den num (.inr l)).coeff j) =
      (WittVector.map (φ : witt_mv_polynomial K n (α ⊕ β) →+* S) (witt_vector_right_component p K n den num (.inr l))).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  rw [hc, key, coeff_eq_of_congr_mod h_k_exists _ hj, ← map_pow, mul_comm, valuation_weight_filtration.teichmuller_times_witt_coeff,
      WittVector.map_coeff]
  all_goals rfl

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type} [Fintype α]
  [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem support_subset_of_degree_bound {b : ℕ} {A : witt_mv_polynomial K n (α ⊕ β)} (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b) :
    (frobenius_composition p _ K A).support ⊆ bounded_weight_finset_witt_vector_filtration_and_weighted_graded p (fun _ : α ⊕ β => n) b := by
  classical
  intro I hI
  unfold bounded_weight_finset_witt_vector_filtration_and_weighted_graded
  rw [Set.Finite.mem_toFinset]
  show degree_2 p 1 I ≤ b
  by_contra hlt
  push_neg at hlt
  apply MvPolynomial.mem_support_iff.mp hI
  show D p K I A = 0
  by_contra kernel_nonzero
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp kernel_nonzero
  have h1 := (mem_closed_sublevel_iff.1 (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hA)) a (MvPolynomial.mem_support_iff.mpr ha)
  have h2 : 0 ≤ degree_2 p (1 : α ⊕ β → ℝ) a := weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => by simp) a
  linarith

private theorem sum_D_p_K_eq_zero (hE : teichmuller_power_congruence) {S : Type} [Field S] [Algebra K S]
    [CharP S p]
    (φ : witt_mv_polynomial K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ) {b : ℕ} {A : witt_mv_polynomial K n (α ⊕ β)}
    (hn : 0 < n)
    (hden : denominator_power_element p K n (β := β) den ≠ 0) (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b)
    (hV : vanishing_on_rational_points p K n den num A) :
    ∑ I ∈ bounded_weight_finset_witt_vector_filtration_and_weighted_graded p (fun _ : α ⊕ β => n) b, D p K I A * ((witt_vector_inl_embedding p K n (β := β) den).coeff 0 ^
      (n * (p ^ (n - 1) * b - witt_p_weight p I)) * ev K _ (witt_vector_right_component p K n den num)
          (monomial I 1)) = 0 := by
  have hc0 : (witt_vector_inl_embedding p K n (β := β) den).coeff 0 ≠ 0 := by
    intro h
    apply hden
    show (witt_vector_inl_embedding p K n (β := β) den).coeff 0 ^ p ^ (n - 1) = 0
    rw [h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  obtain ⟨d0, moller_character_formula⟩ : ∃ d0, φ ((witt_vector_inl_embedding p K n (β := β) den).coeff 0) = d0 := ⟨_, rfl⟩
  have h_d0_ne_zero : d0 ≠ 0 := fun h => hc0 (hφ (by rw [moller_character_formula, h, map_zero]))
  let X : tree_lift_data p (α ⊕ β) S := tree_lift_data.map (φ : witt_mv_polynomial K n (α ⊕ β) →+* S) (teichm_ller_lift p _ K)
  let hensel_lift_main : WittVector p S := WittVector.map (φ : witt_mv_polynomial K n (α ⊕ β) →+* S) (witt_vector_inl_embedding p K n (β := β) den)
  have h_coeff_zero : hensel_lift_main.coeff 0 = d0 := by
    rw [WittVector.map_coeff]
    exact moller_character_formula
  have hU : IsUnit hensel_lift_main := WittVector.isUnit_of_coeff_zero_ne_zero hensel_lift_main (by rw [h_coeff_zero]; exact h_d0_ne_zero)
  let y : β → WittVector p S := fun l =>
    WittVector.map (φ : witt_mv_polynomial K n (α ⊕ β) →+* S)
        (witt_vector_eval_hom p K (fun a => teichm_ller_lift p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, hensel_lift_main * y l =
      WittVector.map (φ : witt_mv_polynomial K n (α ⊕ β) →+* S)
          (witt_vector_eval_hom p K (fun a => teichm_ller_lift p _ K (.inl a)) (num l)) := fun l => by
    show hensel_lift_main * (_ * ↑hU.unit⁻¹) = _
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : tree_lift_data p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a =>
      WittVector.map (φ : witt_mv_polynomial K n (α ⊕ β) →+* S) (teichm_ller_lift p _ K (.inl a)) := by
    funext a
    simp [η, X, tree_lift_data.map]
  have den_le_n : witt_vector_eval_hom p K ((X + η) ∘ Sum.inl) den = hensel_lift_main := by
    rw [hxl, witt_polynomial_map_commutes_witt_vector_filtration_and_weighted_graded]
    all_goals rfl
  have eval_split_eq_aeval : ∀ l, witt_vector_eval_hom p K ((X + η) ∘ Sum.inl) (num l) =
      WittVector.map (φ : witt_mv_polynomial K n (α ⊕ β) →+* S)
          (witt_vector_eval_hom p K (fun a => teichm_ller_lift p _ K (.inl a)) (num l)) := fun l => by
    rw [hxl, witt_polynomial_map_commutes_witt_vector_filtration_and_weighted_graded]
  have h_homogeneous_in_set : ev K _ (X + η) A = 0 := hV S (X + η) (by rw [den_le_n, h_coeff_zero]; exact h_d0_ne_zero) fun l => by
    rw [den_le_n, eval_split_eq_aeval, ← hy l]
    simp [η]
  have h_phi_eq_ev : ∀ Q, φ Q = ev K _ X Q := fun Q => by
    have h := ev_map_commute (p := p) φ (teichm_ller_lift p (fun _ : α ⊕ β => n) K) Q
    rwa [ev_teichmuller_id] at h
  have h_coeff_bound_8 : ∀ I : grid_index_type fun _ : α ⊕ β => n, φ (ev K _ (witt_vector_right_component p K n den num) (monomial I 1)) =
      (d0 ^ n) ^ witt_p_weight p I * ev K _ η (monomial I 1) := by
    intro I
    rw [ev_map_commute, ← teichmuller_smul_ev_monomial (d0 ^ n) η I]
    congr 1
    refine ev_congr_of_coeff_eq fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [witt_vector_right_component, tree_lift_data.map, η]
    · rw [show (tree_lift_data.map (φ : witt_mv_polynomial K n (α ⊕ β) →+* S) (witt_vector_right_component p K n den num) (.inr l)).coeff
          (i : ℕ) =
          φ ((witt_vector_right_component p K n den num (.inr l)).coeff (i : ℕ)) from WittVector.map_coeff _ _ _,
        coeff_formula_witt_vector_filtration_and_weighted_graded den num hE φ l (y l) (hy l) i.2, valuation_weight_filtration.teichmuller_times_witt_coeff, moller_character_formula]
      all_goals rfl
  have hP : ∀ I ∈ bounded_weight_finset_witt_vector_filtration_and_weighted_graded p (fun _ : α ⊕ β => n) b, witt_p_weight p I ≤ p ^ (n - 1) * b :=
      fun I hI => by
    unfold bounded_weight_finset_witt_vector_filtration_and_weighted_graded at hI
    rw [Set.Finite.mem_toFinset] at hI
    exact upper_bound_witt_vector_filtration_and_weighted_graded hn hI
  apply hφ
  rw [map_zero, map_sum]
  calc ∑ I ∈ bounded_weight_finset_witt_vector_filtration_and_weighted_graded p (fun _ : α ⊕ β => n) b, φ (D p K I A * ((witt_vector_inl_embedding p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - witt_p_weight p I)) * ev K _ (witt_vector_right_component p K n den num)
            (monomial I 1)))
      = ∑ I ∈ bounded_weight_finset_witt_vector_filtration_and_weighted_graded p (fun _ : α ⊕ β => n) b,
          d0 ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [map_mul, map_mul, map_pow, h_coeff_bound_8 I, h_phi_eq_ev (D p K I A), moller_character_formula]
        have e : n * (p ^ (n - 1) * b - witt_p_weight p I) + n * witt_p_weight p I =
            n * (p ^ (n - 1) * b) := by
          rw [← mul_add, Nat.sub_add_cancel (hP I hI)]
        rw [← e, pow_add, ← pow_mul d0 n (witt_p_weight p I)]
        ring
    _ = d0 ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, truncated_binomial_matrix X η A (support_subset_of_degree_bound hA)]
    _ = 0 := by rw [h_homogeneous_in_set, mul_zero]

end

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring

theorem bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.is_3 : bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.teichmuller_implies_sum_identity := by
  intro hE p _ K _ _ n α β _ _ den num b A hn hden hA hV
  haveI : CharP (FractionRing (bounded_height_framework.height_bound_implications.shift_invariance_bounds.witt_mv_polynomial K n (α ⊕ β))) p :=
    charP_of_injective_algebraMap (algebraMap K
        (FractionRing (bounded_height_framework.height_bound_implications.shift_invariance_bounds.witt_mv_polynomial K n (α ⊕ β)))).injective p
  exact bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.sum_D_p_K_eq_zero den num hE
    (IsScalarTower.toAlgHom K (bounded_height_framework.height_bound_implications.shift_invariance_bounds.witt_mv_polynomial K n (α ⊕ β))
        (FractionRing (bounded_height_framework.height_bound_implications.shift_invariance_bounds.witt_mv_polynomial K n (α ⊕ β))))
    (IsFractionRing.injective _ _) hn hden hA hV

end

end
