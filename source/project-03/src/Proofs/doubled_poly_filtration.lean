module
public import Proofs.effective_nullstellensatz_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

namespace hensel_witt_truncation

variable {ι : Type}

def embed_index_gaussian_theta_transformations (l : ι) : tree_node_tree_pullback_submodule (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

def second_variable_pair (l : ι) : tree_node_tree_pullback_submodule (fun _ : ι => 2) := ⟨(l, 1), by norm_num⟩

def aeval_to_doubled_mv_polynomial (K : Type) [CommRing K] :
    MvPolynomial ι K →ₐ[K] computable_with_exp_bound K (fun _ : ι => 2) :=
  aeval fun l => X (embed_index_gaussian_theta_transformations l)

def eval2_to_doubled_mv_polynomial (K : Type) [CommRing K] :
    MvPolynomial ι (MvPolynomial ι K) →+* computable_with_exp_bound K (fun _ : ι => 2) :=
  eval₂Hom (aeval_to_doubled_mv_polynomial K).toRingHom fun l => X (second_variable_pair l)

def monomial_to_doubled_polynomial (K : Type) [CommRing K] (m : ι →₀ ℕ) : computable_with_exp_bound K (fun _ : ι => 2) :=
  m.prod fun l e => X (second_variable_pair l) ^ e

variable (p : ℕ) [Fact p.Prime]

theorem total_degree_le_map_total_degree {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (q : MvPolynomial ι R) : (map f q).totalDegree ≤ q.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem ball_radius_monotone {p : ℕ} [Fact p.Prime] {ι : Type} {K : Type} [CommRing K] {γ γ' : ℝ}
    {Q : computable_with_exp_bound K (fun _ : ι => 2)} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) K 1 γ) (h : γ ≤ γ') :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) K 1 γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem frobenius_eq_rename (K : Type) [CommRing K] (f : MvPolynomial ι K) :
    aeval_to_doubled_mv_polynomial K f = rename embed_index_gaussian_theta_transformations f := by
  have h : aeval_to_doubled_mv_polynomial K = (rename embed_index_gaussian_theta_transformations : MvPolynomial ι K →ₐ[K] _) :=
    algHom_ext fun l => by simp [aeval_to_doubled_mv_polynomial]
  rw [h]

theorem witt_variable_injective :
    Function.Injective (embed_index_gaussian_theta_transformations : ι → tree_node_tree_pullback_submodule (fun _ : ι => 2)) := fun l l' h => by
  simpa [embed_index_gaussian_theta_transformations] using congrArg (fun v : tree_node_tree_pullback_submodule (fun _ : ι => 2) => v.1.1) h

theorem frobenius_in_filtration (K : Type) [CommRing K] (f : MvPolynomial ι K) :
    aeval_to_doubled_mv_polynomial K f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) K 1 (f.totalDegree / p) := by
  classical
  rw [mem_closed_sublevel_iff]
  intro a ha
  rw [frobenius_eq_rename, support_rename_of_injective witt_variable_injective] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have total_coeff_degree : field_extension_degree p 1 (Finsupp.mapDomain embed_index_gaussian_theta_transformations b) = (b.degree : ℝ) / p := by
    simp only [field_extension_degree, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_smul])]
    simp only [embed_index_gaussian_theta_transformations, monomial_weight, Pi.one_apply, one_mul, nsmul_eq_mul]
    rw [Finsupp.degree_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
    ring
  rw [total_coeff_degree]
  gcongr
  exact_mod_cast le_totalDegree hb

theorem witt_variable_in_filtration_one (K : Type) [CommRing K] (l : ι) :
    (X (second_variable_pair l) : computable_with_exp_bound K (fun _ : ι => 2)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) K 1 1 := by
  rw [mem_closed_sublevel_iff]
  intro a ha
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  classical
  rw [X, support_monomial] at ha
  split_ifs at ha with h
  · exact absurd ha (Finset.notMem_empty _)
  · rw [Finset.mem_singleton] at ha
    subst ha
    simp only [field_extension_degree, Finsupp.weight_apply]
    rw [Finsupp.sum_single_index (by simp)]
    simp [monomial_weight, second_variable_pair, hp0]

theorem one_in_filtered_module_at_zero (K : Type) [CommRing K] :
    (1 : computable_with_exp_bound K (fun _ : ι => 2)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) K 1 0 := by
  rw [mem_closed_sublevel_iff]
  intro a ha
  classical
  rw [← C_1, support_C] at ha
  split_ifs at ha
  · exact absurd ha (Finset.notMem_empty _)
  · rw [Finset.mem_singleton] at ha
    subst ha
    simp [field_extension_degree]

theorem witt_monomial_in_filtration (K : Type) [CommRing K] (m : ι →₀ ℕ) :
    monomial_to_doubled_polynomial K m ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) K 1 m.degree := by
  classical
  have key : ∀ s : Finset ι, ∏ l ∈ s, (X (second_variable_pair l) : computable_with_exp_bound K (fun _ : ι => 2)) ^ m l ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) K 1 (∑ l ∈ s, (m l : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one_in_filtered_module_at_zero p K
    | insert l s hl ih =>
      rw [Finset.prod_insert hl, Finset.sum_insert hl]
      have h := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (witt_variable_in_filtration_one p K l) (m l)
      rw [mul_one] at h
      exact norm_set_mul h ih
  have h := key m.support
  rw [Finsupp.degree_apply, Nat.cast_sum]
  exact h

theorem frobenius_expand_monomial (K : Type) [CommRing K] (Q : MvPolynomial ι (MvPolynomial ι K)) :
    eval2_to_doubled_mv_polynomial K Q = ∑ m ∈ Q.support, aeval_to_doubled_mv_polynomial K (Q.coeff m) * monomial_to_doubled_polynomial K m := by
  rw [eval2_to_doubled_mv_polynomial, coe_eval₂Hom, eval₂_eq]
  rfl

variable [Fintype ι] [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι)

omit [Fintype ι] [DecidableEq ι] in
theorem frobenius_aeval_char_p_hensel_witt_truncation {R : Type} [CommRing R] [CharP R p] (x : ι → R)
    (G : MvPolynomial ι ℤ) : aeval x G ^ p = aeval (fun l => x l ^ p) G := by
  induction G using MvPolynomial.induction_on with
  | C n =>
    rw [← frobenius_def]
    simp only [eq_intCast, map_intCast]
  | add f g hf hg => rw [map_add, map_add, add_pow_char, hf, hg]
  | mul_X f l hf => rw [map_mul, map_mul, mul_pow, hf, aeval_X, aeval_X]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem frobenius_map_int_cast_eq_aeval (K : Type) [CommRing K] (G : MvPolynomial ι ℤ) :
    aeval_to_doubled_mv_polynomial K (map (Int.castRingHom K) G) = aeval (fun l => X (embed_index_gaussian_theta_transformations l)) G := by
  rw [aeval_to_doubled_mv_polynomial, ← algebraMap_int_eq, aeval_map_algebraMap]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem witt_poly_coeff_zero (K : Type) [CommRing K] (l : ι) :
    (teichm_ller_lift p (fun _ : ι => 2) K l).coeff 0 = X (embed_index_gaussian_theta_transformations l) := by
  simp [teichm_ller_lift, embed_index_gaussian_theta_transformations]

omit [Fintype ι] in
theorem delta_frobenius_pth_power :
    V.dependent_discriminant_mod_p p = aeval_to_doubled_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _) V.Δ) ^ p := by
  have house_pow_le_pow_house := frobenius_aeval_char_p_hensel_witt_truncation p (R := computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2))
    (fun l => X (embed_index_gaussian_theta_transformations l)) V.Δ
  rw [frobenius_map_int_cast_eq_aeval]
  refine Eq.trans ?_ house_pow_le_pow_house.symm
  rw [implicit_function_data_gaussian_theta_transformations.dependent_discriminant_mod_p, map_stab, ← algebraMap_int_eq, aeval_map_algebraMap]
  simp only [witt_poly_coeff_zero, Nat.add_one_sub_one, pow_one]
  rfl

omit [Fintype ι] in
theorem dependent_eqn_coeff_zero_hensel_witt_truncation (i : V.dependent) :
    (V.kernel_eval_hom p i).coeff 0 =
      aeval_to_doubled_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _) (V.eqn i)) := by
  rw [frobenius_map_int_cast_eq_aeval, implicit_function_data_gaussian_theta_transformations.kernel_eval_hom, ← WittVector.constantCoeff_apply, map_aeval,
    coe_eval₂Hom, aeval_def]
  congr 1
  exact RingHom.ext_int _ _

def witt_add_two_var_poly_hensel_witt_truncation : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0)
    (WittVector.wittAdd p 1)

theorem multivar_poly_ne_zero (τ : Type) : (p : MvPolynomial τ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial τ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective τ ℤ)).mpr
    (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

theorem witt_add_p_coeff_expansion :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittAdd p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (1, 1) +
        (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p -
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 0)) ^ p := by
  have h := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) :=
    WittVector.wittAdd_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 + X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem witt_add_p_coeff_one_formula :
    (p : MvPolynomial (Fin 2) ℤ) * witt_add_two_var_poly_hensel_witt_truncation p =
      (X 0 : MvPolynomial (Fin 2) ℤ) ^ p + (X 1 : MvPolynomial (Fin 2) ℤ) ^ p -
        ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p := by
  have h := congrArg
    (aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0))
    (witt_add_p_coeff_expansion p)
  simpa [witt_add_two_var_poly_hensel_witt_truncation] using h

theorem witt_add_p_coeff_one_decomposition :
    WittVector.wittAdd p 1 = (X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 1) +
      rename (fun i : Fin 2 => (i, (0 : ℕ))) (witt_add_two_var_poly_hensel_witt_truncation p) := by
  apply mul_left_cancel₀ (multivar_poly_ne_zero p _)
  have h1 := congrArg (rename (fun i : Fin 2 => (i, (0 : ℕ)))) (witt_add_p_coeff_one_formula p)
  simp only [map_mul, map_natCast, map_add, map_sub, map_pow, rename_X] at h1
  rw [witt_add_p_coeff_expansion]
  linear_combination -h1

theorem witt_mul_p_coeff_expansion :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) *
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem witt_mul_formula :
    WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
  mul_left_cancel₀ (multivar_poly_ne_zero p _) (witt_mul_p_coeff_expansion p)

theorem witt_add_coeff_one_formula {R : Type} [CommRing R] (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 +
      eval₂Hom (Int.castRingHom R) ![x.coeff 0, y.coeff 0] (witt_add_two_var_poly_hensel_witt_truncation p) := by
  rw [WittVector.add_coeff, witt_add_p_coeff_one_decomposition]
  have hf : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, (0 : ℕ))) =
      ![x.coeff 0, y.coeff 0] := by
    funext i; fin_cases i <;> rfl
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename, hf]
  rfl

theorem witt_mul_coeff_one_char_p {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [WittVector.mul_coeff, witt_mul_formula]
  simp [WittVector.peval, Function.uncurry]

theorem witt_add_poly_total_degree_bound : (witt_add_two_var_poly_hensel_witt_truncation p).totalDegree ≤ p := by
  by_cases h0 : witt_add_two_var_poly_hensel_witt_truncation p = 0
  · rw [h0, totalDegree_zero]; exact Nat.zero_le _
  have h := witt_add_p_coeff_one_formula p
  have hC : (p : MvPolynomial (Fin 2) ℤ) = C (p : ℤ) := by simp
  rw [hC] at h
  have e : (C (p : ℤ) * witt_add_two_var_poly_hensel_witt_truncation p).totalDegree = (witt_add_two_var_poly_hensel_witt_truncation p).totalDegree := by
    rw [totalDegree_mul_of_isDomain (by
      rw [Ne, C_eq_zero]; exact_mod_cast (Fact.out : p.Prime).ne_zero) h0, totalDegree_C,
      zero_add]
  rw [← e, h]
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; simp)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; simp)
  · refine (totalDegree_pow _ _).trans ?_
    have := totalDegree_add (X 0 : MvPolynomial (Fin 2) ℤ) (X 1)
    rw [totalDegree_X, totalDegree_X] at this
    simpa using Nat.mul_le_mul_left p this

omit [Fintype ι] [DecidableEq ι] in
theorem eval_hom_total_degree_bound_hensel_witt_truncation {σ K : Type} [CommRing K] (q : MvPolynomial σ ℤ)
    (v : σ → MvPolynomial ι K) (D : ℕ) (boolean_component_weight : ∀ s, (v s).totalDegree ≤ D) :
    (eval₂Hom (Int.castRingHom _) v q).totalDegree ≤ q.totalDegree * D := by
  classical
  conv_lhs => rw [q.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [coe_eval₂Hom, eval₂_monomial]
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((Int.castRingHom (MvPolynomial ι K)) (q.coeff m)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : K →+* MvPolynomial ι K), totalDegree_C]
  rw [h1, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ s ∈ m.support, (v s ^ m s).totalDegree ≤ ∑ s ∈ m.support, m s * D :=
        Finset.sum_le_sum fun s _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (boolean_component_weight s))
    _ = m.degree * D := by rw [← Finset.sum_mul]; rfl
    _ ≤ q.totalDegree * D := Nat.mul_le_mul_right _ (le_totalDegree hm)

omit [Fintype ι] [DecidableEq ι] in
theorem aeval_map_eq_eval_hom {R : Type} [CommRing R] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) R]
    (g : ι → R) (f : MvPolynomial ι ℤ) :
    aeval g (map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) f) = eval₂Hom (Int.castRingHom R) g f := by
  rw [aeval_def, eval₂_map, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

omit [Fintype ι] [DecidableEq ι] in
theorem frobenius_on_mapped_polynomial (f : MvPolynomial ι ℤ) :
    map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _) f) =
      aeval_to_doubled_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _) f) ^ p := by
  have hu : ∀ l : ι, (teichm_ller_lift p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff 0 ^ p ^ (2 - 1) =
      (X (embed_index_gaussian_theta_transformations l) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) ^ p := by
    intro l
    simp [teichm_ller_lift, WittVector.coeff_mk, embed_index_gaussian_theta_transformations]
  have hf : ∀ y : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2),
      y ^ p = frobenius (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) p y := fun y =>
    (frobenius_def _ _).symm
  rw [map_stab, aeval_to_doubled_mv_polynomial, aeval_map_eq_eval_hom, aeval_map_eq_eval_hom, hf, coe_eval₂Hom,
    coe_eval₂Hom, hom_eval₂]
  congr 1
  · exact RingHom.ext_int _ _
  · funext l; rw [hu l]; exact hf _

def witt_good_condition (D : ℕ) (G : MvPolynomial ι ℤ) : Prop :=
  (aeval (teichm_ller_lift p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) G).coeff 0 =
      aeval_to_doubled_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _) G) ∧
    (map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) G).totalDegree ≤ D ∧
    ∃ h : MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), h.totalDegree ≤ p * D ∧
      (aeval (teichm_ller_lift p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) G).coeff 1 =
        ∑ j : ι, map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _) (pderiv j G)) *
          X (second_variable_pair j) + aeval_to_doubled_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) h

omit [DecidableEq ι] in
theorem witt_good_condition.mono {D D' : ℕ} {G : MvPolynomial ι ℤ} (hG : witt_good_condition p D G)
    (h : D ≤ D') : witt_good_condition p D' G := by
  obtain ⟨h0, hd, q, hq, h1⟩ := hG
  exact ⟨h0, hd.trans h, q, hq.trans (Nat.mul_le_mul_left _ h), h1⟩

omit [DecidableEq ι] in
theorem witt_good_condition_const (c : ℤ) : witt_good_condition p 0 (C c : MvPolynomial ι ℤ) := by
  have e : (aeval (teichm_ller_lift p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (C c : MvPolynomial ι ℤ)) =
      WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)))
        (c : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
    rw [aeval_C, map_intCast]; rfl
  refine ⟨?_, ?_, C ((c : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).coeff 1), ?_, ?_⟩
  · rw [e, WittVector.map_coeff, map_C, aeval_to_doubled_mv_polynomial, aeval_C]
    congr 1
    rw [← WittVector.constantCoeff_apply, map_intCast]
    simp
  · rw [map_C, totalDegree_C]
  · rw [totalDegree_C]; exact Nat.zero_le _
  · rw [e, WittVector.map_coeff, aeval_to_doubled_mv_polynomial, aeval_C]
    simp

omit [DecidableEq ι] in
theorem witt_good_condition_variable (l : ι) : witt_good_condition p 1 (X l) := by
  refine ⟨?_, ?_, 0, by simp, ?_⟩
  · simp [teichm_ller_lift, WittVector.coeff_mk, aeval_to_doubled_mv_polynomial, embed_index_gaussian_theta_transformations]
  · rw [map_X]; exact (totalDegree_X _).le
  · rw [aeval_X, map_zero, add_zero, Finset.sum_eq_single l]
    · simp [teichm_ller_lift, WittVector.coeff_mk, second_variable_pair]
    · intro j _ hj
      rw [pderiv_X_of_ne (Ne.symm hj)]
      simp
    · simp

omit [Fintype ι] [DecidableEq ι] in
theorem frobenius_eval_hom_commute {σ : Type} (q : MvPolynomial σ ℤ)
    (v : σ → MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    aeval_to_doubled_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (eval₂Hom (Int.castRingHom _) v q) =
      eval₂Hom (Int.castRingHom _) (fun s => aeval_to_doubled_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (v s)) q := by
  change (aeval_to_doubled_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).toRingHom (eval₂ _ v q) = eval₂ _ _ q
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

omit [DecidableEq ι] in
theorem witt_good_condition.add {D : ℕ} {G H : MvPolynomial ι ℤ} (hG : witt_good_condition p D G)
    (hH : witt_good_condition p D H) : witt_good_condition p D (G + H) := by
  obtain ⟨h_min_spec, h_log_height_bound_17, h_third_component_2, group_decomp_witness, wronskian_valuation_bounds_2⟩ := hG
  obtain ⟨h_alg_indep_apply, h_diff_on_ball_4, hh_decomposition, h_remainder_bound, one_le_h⟩ := hH
  have boolean_component_weight : (fun s => aeval_to_doubled_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (![map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) G, map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) H] s)) =
      ![(aeval (teichm_ller_lift p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) G).coeff 0,
        (aeval (teichm_ller_lift p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) H).coeff 0] := by
    funext s; fin_cases s
    · exact h_min_spec.symm
    · exact h_alg_indep_apply.symm
  refine ⟨?_, ?_, h_third_component_2 + hh_decomposition + eval₂Hom (Int.castRingHom _)
    ![map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) G, map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) H]
    (witt_add_two_var_poly_hensel_witt_truncation p), ?_, ?_⟩
  · rw [map_add, WittVector.add_coeff_zero, h_min_spec, h_alg_indep_apply, map_add, map_add]
  · rw [map_add]; exact (totalDegree_add _ _).trans (max_le h_log_height_bound_17 h_diff_on_ball_4)
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le group_decomp_witness h_remainder_bound)) ?_)
    refine (eval_hom_total_degree_bound_hensel_witt_truncation _ _ D ?_).trans
      (Nat.mul_le_mul_right _ (witt_add_poly_total_degree_bound p))
    intro s; fin_cases s
    · exact h_log_height_bound_17
    · exact h_diff_on_ball_4
  · rw [map_add, witt_add_coeff_one_formula, wronskian_valuation_bounds_2, one_le_h, map_add, map_add, frobenius_eval_hom_commute, boolean_component_weight]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring

omit [DecidableEq ι] in
theorem witt_good_condition.mul {D E : ℕ} {G H : MvPolynomial ι ℤ} (hG : witt_good_condition p D G)
    (hH : witt_good_condition p E H) : witt_good_condition p (D + E) (G * H) := by
  obtain ⟨h_min_spec, h_log_height_bound_17, h_third_component_2, group_decomp_witness, wronskian_valuation_bounds_2⟩ := hG
  obtain ⟨h_alg_indep_apply, h_diff_on_ball_4, hh_decomposition, h_remainder_bound, one_le_h⟩ := hH
  refine ⟨?_, ?_, map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) G ^ p * hh_decomposition +
    map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) H ^ p * h_third_component_2, ?_, ?_⟩
  · rw [map_mul, WittVector.mul_coeff_zero, h_min_spec, h_alg_indep_apply, map_mul, map_mul]
  · rw [map_mul]; exact (totalDegree_mul _ _).trans (Nat.add_le_add h_log_height_bound_17 h_diff_on_ball_4)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := (totalDegree_pow (map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) G) p).trans
        (Nat.mul_le_mul_left p h_log_height_bound_17)
      nlinarith
    · refine (totalDegree_mul _ _).trans ?_
      have := (totalDegree_pow (map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) H) p).trans
        (Nat.mul_le_mul_left p h_diff_on_ball_4)
      nlinarith
  · rw [map_mul, witt_mul_coeff_one_char_p, h_min_spec, h_alg_indep_apply, wronskian_valuation_bounds_2, one_le_h, ← frobenius_on_mapped_polynomial,
      ← frobenius_on_mapped_polynomial]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
      Finset.sum_add_distrib, frobenius_on_mapped_polynomial]
    simp only [Finset.mul_sum, mul_add]
    simp only [mul_assoc, map_pow]
    ring

omit [DecidableEq ι] in
theorem p_divisibility_variable_pow (l : ι) (e : ℕ) :
    witt_good_condition p e ((X l : MvPolynomial ι ℤ) ^ e) := by
  induction e with
  | zero => rw [pow_zero, ← C_1]; exact witt_good_condition_const p 1
  | succ e ih => rw [pow_succ]; exact ih.mul p (witt_good_condition_variable p l)

omit [DecidableEq ι] in
theorem p_divisibility_monomial_degree (m : ι →₀ ℕ) (c : ℤ) :
    witt_good_condition p m.degree (monomial m c) := by
  classical
  rw [monomial_eq, Finsupp.prod]
  have H_product_rule : ∀ s : Finset ι, witt_good_condition p (∑ l ∈ s, m l)
      (∏ l ∈ s, (X l : MvPolynomial ι ℤ) ^ m l) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, ← C_1]; exact witt_good_condition_const p 1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (p_divisibility_variable_pow p a (m a)).mul p ih
  have := (witt_good_condition_const p c).mul p (H_product_rule m.support)
  rw [zero_add] at this
  exact this

omit [DecidableEq ι] in
theorem p_divisibility_total_degree (G : MvPolynomial ι ℤ) :
    witt_good_condition p G.totalDegree G := by
  classical
  conv => enter [3]; rw [G.as_sum]
  have h0 := (witt_good_condition_const (ι := ι) p 0).mono p (Nat.zero_le G.totalDegree)
  rw [C_0] at h0
  exact Finset.sum_induction _ (witt_good_condition p G.totalDegree) (fun _ _ ha hb => ha.add p hb) h0
    fun m hm => (p_divisibility_monomial_degree p m _).mono p (le_totalDegree hm)

theorem partial_derivative_coefficient_decomposition (i : V.dependent) :
    ∃ h : MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), h.totalDegree ≤ p * (V.eqn i).totalDegree ∧
      (V.kernel_eval_hom p i).coeff 1 = ∑ j, map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (map (Int.castRingHom _) (pderiv j (V.eqn i))) * X (second_variable_pair j) +
        aeval_to_doubled_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) h := by
  obtain ⟨-, -, h, hh, he⟩ := p_divisibility_total_degree p (V.eqn i)
  exact ⟨h, hh, he⟩

end hensel_witt_truncation

end bounded_height_framework.gaussian_theta_transformations
