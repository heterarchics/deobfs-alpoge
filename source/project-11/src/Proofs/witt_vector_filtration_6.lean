import Proofs.mv_polynomial_weight_filtration
import Proofs.hensel_lifting_witt

noncomputable section

namespace multivariate_polynomial_homogeneous.hensel_lifting_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section section_name_7
variable {p : ℕ} [Fact p.Prime]

def filter_ideal_of_ideal {S : Type} [CommRing S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (m : ℕ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (WittVector p S) where
  F γ := { carrier := {a | valuation_weight_filtration.coeff_in_filter_scaled Φ γ m a}
           zero_mem' := valuation_weight_filtration.coeff_in_filter_scaled.zero_2
           add_mem' := fun ha hb => valuation_weight_filtration.coeff_in_filter_scaled.add ha hb
           neg_mem' := fun ha => valuation_weight_filtration.coeff_in_filter_scaled.tag_negate ha }
  one := valuation_weight_filtration.coeff_in_filter_scaled.one_2
  mul := fun ha hb => valuation_weight_filtration.coeff_in_filter_scaled.mul ha hb

theorem filter_ideal_of_ideal_monotone {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} (hΦ : Monotone Φ.F) (m : ℕ) :
    Monotone (filter_ideal_of_ideal (p := p) Φ m).F := fun _ _ h _ ha => valuation_weight_filtration.coeff_in_filter_scaled.mono hΦ ha h

def neg_weighted_filtration (p : ℕ) (S : Type) [CommRing S] (κ : Type) (n : ℕ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound S fun _ : κ => n) :=
  valuation_weight_filtration.weight_filtration_valuation_weight_filtration S fun v => -weight_of_element p v

omit [Fact p.Prime] in
private theorem neg_weight_eq_neg_of_weight {ι : Type} {dep : ι → ℕ} (a : grid_index_type dep) :
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => -weight_of_element p v) a = -Finsupp.weight (weight_of_element p) a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_neg, Finset.sum_neg_distrib]

omit [Fact p.Prime] in
theorem witt_vector_in_zero_filtration {S κ : Type} [CommRing S] {n : ℕ} (P : computable_with_exp_bound S fun _ : κ => n) :
    P ∈ (neg_weighted_filtration p S κ n).F 0 := by
  refine valuation_weight_filtration.weight_filtration_mem_iff.2 fun a _ => ?_
  rw [neg_weight_eq_neg_of_weight, neg_nonpos]
  exact p_weight_nonneg a

theorem witt_vector_in_filtration_from_height_bound {S κ : Type} [CommRing S] [Finite κ] {m j : ℕ}
    {P : computable_with_exp_bound S fun _ : κ => m + 1} (h : P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => m + 1) S 1 ((p : ℝ) ^ j / p ^ m)) :
    P ∈ (neg_weighted_filtration p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  refine valuation_weight_filtration.weight_filtration_mem_iff.2 fun a ha => ?_
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 : (p : ℝ) ^ j / p ^ m ≤ field_extension_degree p 1 a :=
    (mem_restrictSupport_iff _).1 h (Finset.mem_coe.2 ha)
  have h2 : (p : ℝ) ^ j * p ≤ p * Finsupp.weight (weight_of_element p) a := by
    rw [← p_pow_relation]
    calc (p : ℝ) ^ j * p = p ^ j / p ^ m * p ^ (m + 1) := by field_simp; ring
      _ ≤ field_extension_degree p 1 a * p ^ (m + 1) := by gcongr
  have h3 : (p : ℝ) ^ j ≤ Finsupp.weight (weight_of_element p) a :=
    le_of_mul_le_mul_left (by linarith) hp
  have h4 : (p : ℤ) ^ j ≤ Finsupp.weight (weight_of_element p) a := by exact_mod_cast h3
  rw [neg_weight_eq_neg_of_weight]
  linarith

omit [Fact p.Prime] in
theorem ghost_component_in_filtration {S κ : Type} [CommRing S] {m j : ℕ} (i : κ) (hj : j ≤ m) :
    (teichm_ller_lift p (fun _ : κ => m + 1) S i).coeff j ∈ (neg_weighted_filtration p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have h : (teichm_ller_lift p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [teichm_ller_lift, hj]
  rw [h]
  simpa [weight_of_element, neg_weighted_filtration] using
    valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := S) (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => -weight_of_element p v)
      ⟨(i, j), Nat.lt_succ_of_le hj⟩

theorem truncate_map_witt_polynomial_eq_truncate_eval {S A κ : Type} [CommRing S] [CommRing A] {m : ℕ} (g : S →+* A)
    (ε : κ → WittVector p A) (i : κ) :
    WittVector.truncate (m + 1)
        (WittVector.map (eval₂Hom g fun x : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (ε x.1.1).coeff x.1.2)
          (teichm_ller_lift p (fun _ : κ => m + 1) S i)) = WittVector.truncate (m + 1) (ε i) := by
  refine valuation_weight_filtration.witt_truncate_eq_iff.2 fun j hj => ?_
  have h : (teichm_ller_lift p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [teichm_ller_lift, hj]
  rw [WittVector.map_coeff, h]
  exact eval₂Hom_X' _ _ _

theorem coeff_is_nilpotent_under_height_condition {A κ K : Type} [CommRing A] [Field K] [Algebra K A] [Finite κ]
    {m t : ℕ} (ε : witt_vector_family p κ A)
    (hε : ∀ J : grid_index_type fun _ : κ => m + 1, (t : ℝ) ≤ field_extension_degree p 1 J → ev K _ ε (monomial J 1) = 0)
    (x : tree_node_tree_pullback_submodule (fun _ : κ => m + 1)) : IsNilpotent ((ε x.1.1).coeff x.1.2) := by
  refine ⟨t * p ^ (m + 1), ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have total_coeff_degree : (t : ℝ) ≤ field_extension_degree p 1 (Finsupp.single x (t * p ^ (m + 1))) := by
    have h := p_pow_relation (p := p) (m + 1) (Finsupp.single x (t * p ^ (m + 1)))
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul, weight_of_element] at h
    push_cast at h
    have hd : field_extension_degree p 1 (Finsupp.single x (t * p ^ (m + 1))) = t * (p * p ^ x.1.2) := by
      apply mul_right_cancel₀ (pow_pos (by linarith : (0 : ℝ) < p) (m + 1)).ne'
      rw [h]; ring
    rw [hd]
    exact le_mul_of_one_le_right t.cast_nonneg
      (one_le_mul_of_one_le_of_one_le hp1 (one_le_pow₀ hp1))
  have h0 := hε _ total_coeff_degree
  simp only [ev, aeval_monomial, map_one, one_mul] at h0
  rwa [Finsupp.prod_single_index (by simp)] at h0

end section_name_7

def weighted_degree_witt_vector_hensel_filtration {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  a.support.sup fun k => (a.coeff k).totalDegree + k

def degree_two_or_kappa_ideal (ν κ A : Type) [CommRing A] [Fintype ν] : Ideal (MvPolynomial (ν ⊕ κ) A) where
  carrier := {P | ∀ a ∈ P.support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)}
  zero_mem' := by simp
  add_mem' := fun {P Q} hP hQ a ha => by
    classical
    rcases Finset.mem_union.mp (support_add ha) with h | h
    exacts [hP a h, hQ a h]
  smul_mem' := fun c {P} hP a ha => by
    classical
    rw [smul_eq_mul] at ha
    obtain ⟨d, -, e, he, rfl⟩ := Finset.mem_add.mp (support_mul c P ha)
    rcases hP e he with ⟨k, hk⟩ | h
    · exact .inl ⟨k, by simp only [Finsupp.add_apply]; omega⟩
    · exact .inr (h.trans (Finset.sum_le_sum fun l _ => by simp))

def filter_level_ideal {R : Type} [CommRing R] (𝔉 : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant R) (htop : ∀ a, a ∈ 𝔉.F 0) (x : ℤ) : Ideal R where
  carrier := 𝔉.F x
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' := fun c a ha => by simpa using 𝔉.mul (htop c) ha

section evaluation
variable {γ ι B B' : Type} [CommRing B] [CommRing B']

theorem map_rename_eq_rename_map (g : B →+* B') (c : γ → B) (x : ι → B) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    g (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x Q) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (g ∘ c) (g ∘ x) Q := by
  change (g.comp (eval₂Hom (Int.castRingHom B) (Sum.elim c x))) Q = _
  rw [comp_eval₂Hom, RingHom.ext_int (g.comp (Int.castRingHom B)) (Int.castRingHom B')]
  have : (fun i => g (Sum.elim c x i)) = Sum.elim (g ∘ c) (g ∘ x) :=
    funext fun i => by cases i <;> rfl
  rw [this]
  rfl

theorem map_aeval_eq_aeval (g : B →+* B') (c : γ → B) (x : ι → B) (Θ : B)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    g (polynomial_eval_via_hom c x Θ a) = polynomial_eval_via_hom (g ∘ c) (g ∘ x) (g Θ) a := by
  rw [polynomial_eval_via_hom, Polynomial.hom_eval₂, polynomial_eval_via_hom]
  congr 1
  exact RingHom.ext fun Q => map_rename_eq_rename_map g c x Q

private theorem mvpoly_eval_in_filtration_by_total_degree (𝔉 : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant B) (h_hermite_cond : Monotone 𝔉.F) {c : γ → B} {x : ι → B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x Q ∈ 𝔉.F Q.totalDegree := by
  rw [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, coe_eval₂Hom, eval₂_eq]
  refine sum_mem fun a ha => ?_
  have boolean_component_weight : ∀ v, Sum.elim c x v ∈ 𝔉.F 1 := fun v => by cases v <;> simp [hc, hx]
  have h := 𝔉.mul (valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.valuation_int_cast 𝔉 (Q.coeff a))
    (valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.finset_prod_x 𝔉 fun i (_ : i ∈ a.support) => valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.pow 𝔉 (boolean_component_weight i) (a i))
  refine h_hermite_cond ?_ (by simpa using h)
  have := le_totalDegree ha
  rw [Finsupp.sum] at this
  exact_mod_cast this

private theorem iterated_eval_in_filtration_by_weight (𝔉 : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant B) (h_hermite_cond : Monotone 𝔉.F) {c : γ → B} {x : ι → B} {Θ : B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (hΘ : Θ ∈ 𝔉.F 1)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    polynomial_eval_via_hom c x Θ a ∈ 𝔉.F (weighted_degree_witt_vector_hensel_filtration a) := by
  rw [polynomial_eval_via_hom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun k hk => h_hermite_cond ?_ (𝔉.mul (mvpoly_eval_in_filtration_by_total_degree 𝔉 h_hermite_cond hc hx (a.coeff k))
    (by simpa using valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.pow 𝔉 hΘ k))
  exact_mod_cast Finset.le_sup (f := fun k => (a.coeff k).totalDegree + k) hk

private theorem mvpoly_eval_respects_ideal (I : Ideal B) (c : γ → B) {x x' : ι → B} (hx : ∀ i, x i - x' i ∈ I)
    (Q : MvPolynomial (γ ⊕ ι) ℤ) : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x Q - mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x' Q ∈ I := by
  have h : Ideal.Quotient.mk I ∘ x = Ideal.Quotient.mk I ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, map_rename_eq_rename_map, map_rename_eq_rename_map, h]

private theorem iterated_eval_respects_ideal (I : Ideal B) (c : γ → B) {x x' : ι → B} {Θ tiling_type : B}
    (hx : ∀ i, x i - x' i ∈ I) (hΘ : Θ - tiling_type ∈ I) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    polynomial_eval_via_hom c x Θ a - polynomial_eval_via_hom c x' tiling_type a ∈ I := by
  have h : Ideal.Quotient.mk I ∘ x = Ideal.Quotient.mk I ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, map_aeval_eq_aeval, map_aeval_eq_aeval, h, Ideal.Quotient.eq.2 hΘ]

private theorem inr_variable_in_ideal {ν κ A : Type} [CommRing A] [Fintype ν] (k : κ) :
    (X (.inr k) : MvPolynomial (ν ⊕ κ) A) ∈ degree_two_or_kappa_ideal ν κ A := by
  classical
  intro a ha
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  · exact .inl ⟨k, by simp [← h]⟩
  · exact absurd rfl ha

private theorem inl_variable_sq_in_ideal {ν κ A : Type} [CommRing A] [Fintype ν] (u : ν) :
    (X (.inl u) : MvPolynomial (ν ⊕ κ) A) ^ 2 ∈ degree_two_or_kappa_ideal ν κ A := by
  classical
  intro a ha
  rw [X_pow_eq_monomial, mem_support_iff, coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    refine .inr ?_
    calc 2 = (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl u) := by simp
      _ ≤ ∑ l, (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l) :=
        Finset.single_le_sum (f := fun l => (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · exact absurd rfl ha

private theorem taylor_remainder_in_ideal_hensel_lifting_filtration {ν κ A : Type} [CommRing A] [Fintype ν] (u : ν)
    (c : γ → MvPolynomial (ν ⊕ κ) A) (x : ι → MvPolynomial (ν ⊕ κ) A)
    (Θ : MvPolynomial (ν ⊕ κ) A) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    polynomial_eval_via_hom c x (Θ + X (.inl u)) a - polynomial_eval_via_hom c x Θ a -
      polynomial_eval_via_hom c x Θ (Polynomial.derivative a) * X (.inl u) ∈ degree_two_or_kappa_ideal ν κ A := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hy : Ideal.Quotient.mk (degree_two_or_kappa_ideal ν κ A) (X (.inl u)) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact inl_variable_sq_in_ideal u
  rw [map_sub, map_sub, map_mul, map_aeval_eq_aeval, map_aeval_eq_aeval, map_aeval_eq_aeval, map_add]
  simp only [polynomial_eval_via_hom, ← Polynomial.eval_map]
  rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ hy, Polynomial.derivative_map]
  ring

end evaluation

section equations
variable {γ Φ B : Type} {s : ℕ} (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B)

def filtration_degree_bound : ℕ :=
  max (1 + max (weighted_degree_witt_vector_hensel_filtration 𝓜.W) (weighted_degree_witt_vector_hensel_filtration (Polynomial.derivative 𝓜.W)))
    (2 + 𝓜.dl.totalDegree)

def evaluation_bound_witt_vector_hensel_filtration [Fintype Φ] : ℕ :=
  Finset.univ.sup (fun f => weighted_degree_witt_vector_hensel_filtration (𝓜.el f)) + 2 + 2 * filtration_degree_bound 𝓜

variable {S : Type} [CommRing S]

def w_error_term (c : γ → S) (T : Fin s → S) (Θ pointwise_eq_of_family_eq : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C pointwise_eq_of_family_eq * (polynomial_eval_via_hom (C ∘ c) (fun i => C (T i) + X (.inr i)) (C Θ + X (.inl ())) 𝓜.W -
    polynomial_eval_via_hom (C ∘ c) (C ∘ T) (C Θ) 𝓜.W -
    polynomial_eval_via_hom (C ∘ c) (C ∘ T) (C Θ) (Polynomial.derivative 𝓜.W) * X (.inl ()))

def dl_error_term (c : γ → S) (T : Fin s → S) (vb : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C vb * (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (C ∘ c)
      (fun i => C (T i) + X (.inr i)) 𝓜.dl - mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (C ∘ c) (C ∘ T) 𝓜.dl) *
    (C vb + X (.inl ()))

def density_x (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S) (f : Φ) :
    S :=
  v (𝓜.inv f) *
    (polynomial_eval_via_hom c
        (fun i => T i + ε i) (Θ + η) (𝓜.el f) * (vb + η') - polynomial_eval_via_hom c T Θ (𝓜.el f) * vb)

theorem w_error_term_in_ideal (c : γ → S) (T : Fin s → S) (Θ pointwise_eq_of_family_eq : S) :
    w_error_term 𝓜 c T Θ pointwise_eq_of_family_eq ∈ degree_two_or_kappa_ideal Unit (Fin s) S := by
  have h1 := iterated_eval_respects_ideal (degree_two_or_kappa_ideal Unit (Fin s) S) (C ∘ c)
    (x := fun i => C (T i) + X (.inr i)) (x' := C ∘ T) (Θ := C Θ + X (.inl ()))
    (tiling_type := C Θ + X (.inl ()))
    (fun i => by simpa using inr_variable_in_ideal (ν := Unit) (A := S) i) (by simp) 𝓜.W
  have h2 := taylor_remainder_in_ideal_hensel_lifting_filtration (κ := Fin s) () (C ∘ c) (C ∘ T) (C Θ) 𝓜.W
  rw [w_error_term]
  convert Ideal.mul_mem_left _ (-C pointwise_eq_of_family_eq) (add_mem h1 h2) using 2
  ring

theorem dl_error_term_in_ideal (c : γ → S) (T : Fin s → S) (vb : S) :
    dl_error_term 𝓜 c T vb ∈ degree_two_or_kappa_ideal Unit (Fin s) S := by
  have h := mvpoly_eval_respects_ideal (degree_two_or_kappa_ideal Unit (Fin s) S) (C ∘ c)
    (x := fun i => C (T i) + X (.inr i)) (x' := C ∘ T)
    (fun i => by simpa using inr_variable_in_ideal (ν := Unit) (A := S) i) 𝓜.dl
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)

section total_cost_group_permutation_cost_bounds
variable (𝔉 : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (h_hermite_cond : Monotone 𝔉.F) {c : γ → S} {T : Fin s → S}
include h_hermite_cond

theorem w_error_term_filtration_bound (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {Θ pointwise_eq_of_family_eq : S}
    (hΘ : Θ ∈ 𝔉.F 1) (h_valuation_bound_8 : pointwise_eq_of_family_eq ∈ 𝔉.F 1) :
    w_error_term 𝓜 c T Θ pointwise_eq_of_family_eq ∈ (filtration_from_ball 𝔉 0).F (filtration_degree_bound 𝓜) := by
  have hm := transformed_filter_monotone h_hermite_cond (σ := Unit ⊕ Fin s) 0
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ (filtration_from_ball 𝔉 0).F 1 :=
    fun v => hm zero_le_one (transformed_filter_contains_scaled_element v (by simp))
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ (filtration_from_ball 𝔉 0).F 1 :=
    transformed_filter_membership 0
  have hc' : ∀ g, (C ∘ c) g ∈ (filtration_from_ball 𝔉 0).F 1 := fun g => hC (hc g)
  have h1 := iterated_eval_in_filtration_by_weight _ hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i)))
    (add_mem (hC hΘ) (hX (.inl ()))) 𝓜.W
  have h2 := iterated_eval_in_filtration_by_weight _ hm hc' (fun i => hC (hT i)) (hC hΘ) 𝓜.W
  have h3 := (filtration_from_ball 𝔉 0).mul
    (iterated_eval_in_filtration_by_weight _ hm hc' (fun i => hC (hT i)) (hC hΘ) (Polynomial.derivative 𝓜.W))
    (transformed_filter_contains_scaled_element (Φ := 𝔉) (w := 0) (x := 0) (.inl ()) (by simp))
  have hle := le_max_left (weighted_degree_witt_vector_hensel_filtration 𝓜.W : ℤ) (weighted_degree_witt_vector_hensel_filtration (Polynomial.derivative 𝓜.W))
  have h4 := sub_mem (sub_mem (hm hle h1) (hm hle h2)) (hm (by simp) h3)
  refine hm ?_ ((filtration_from_ball 𝔉 0).mul (neg_mem (hC h_valuation_bound_8)) h4)
  simp only [filtration_degree_bound]
  push_cast
  omega

theorem dl_error_term_filtration_bound (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {vb : S}
    (hvb : vb ∈ 𝔉.F 1) : dl_error_term 𝓜 c T vb ∈ (filtration_from_ball 𝔉 0).F (filtration_degree_bound 𝓜) := by
  have hm := transformed_filter_monotone h_hermite_cond (σ := Unit ⊕ Fin s) 0
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ (filtration_from_ball 𝔉 0).F 1 :=
    fun v => hm zero_le_one (transformed_filter_contains_scaled_element v (by simp))
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ (filtration_from_ball 𝔉 0).F 1 :=
    transformed_filter_membership 0
  have hc' : ∀ g, (C ∘ c) g ∈ (filtration_from_ball 𝔉 0).F 1 := fun g => hC (hc g)
  have h1 := mvpoly_eval_in_filtration_by_total_degree _ hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) 𝓜.dl
  have h2 := mvpoly_eval_in_filtration_by_total_degree _ hm hc' (fun i => hC (hT i)) 𝓜.dl
  refine hm ?_ ((filtration_from_ball 𝔉 0).mul ((filtration_from_ball 𝔉 0).mul (neg_mem (hC hvb)) (sub_mem h1 h2))
    (add_mem (hC hvb) (hX (.inl ()))))
  simp only [filtration_degree_bound]
  push_cast
  omega

theorem combined_error_filtration_bound (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {Θ vb : S} {v : Φ → S}
    {ε : Fin s → S} {η η' : S} (hΘ : Θ ∈ 𝔉.F 1) (hvb : vb ∈ 𝔉.F 1) (boolean_component_weight : ∀ f, v f ∈ 𝔉.F 1)
    (hε : ∀ i, ε i ∈ 𝔉.F 0) (hη : η ∈ 𝔉.F 0) (eta_bound : η' ∈ 𝔉.F 0) (f : Φ) :
    density_x 𝓜 c T Θ vb v ε η η' f ∈ 𝔉.F (1 + (weighted_degree_witt_vector_hensel_filtration (𝓜.el f) + 1)) := by
  have h1 := iterated_eval_in_filtration_by_weight 𝔉 h_hermite_cond hc (fun i => add_mem (hT i) (h_hermite_cond zero_le_one (hε i)))
    (add_mem hΘ (h_hermite_cond zero_le_one hη)) (𝓜.el f)
  have h2 := 𝔉.mul h1 (add_mem hvb (h_hermite_cond zero_le_one eta_bound))
  have h3 := 𝔉.mul (iterated_eval_in_filtration_by_weight 𝔉 h_hermite_cond hc hT hΘ (𝓜.el f)) hvb
  exact 𝔉.mul (boolean_component_weight _) (sub_mem h2 h3)

end total_cost_group_permutation_cost_bounds

theorem combined_error_in_ideal (I : Ideal S) (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S)
    {ε : Fin s → S} {η η' : S} (hε : ∀ i, ε i ∈ I) (hη : η ∈ I) (eta_bound : η' ∈ I) (f : Φ) :
    density_x 𝓜 c T Θ vb v ε η η' f ∈ I := by
  have h := iterated_eval_respects_ideal I c (x := fun i => T i + ε i) (x' := T) (Θ := Θ + η) (tiling_type := Θ)
    (fun i => by simpa using hε i) (by simpa using hη) (𝓜.el f)
  have : density_x 𝓜 c T Θ vb v ε η η' f = v (𝓜.inv f) *
      ((polynomial_eval_via_hom c (fun i => T i + ε i) (Θ + η) (𝓜.el f) -
          polynomial_eval_via_hom c T Θ (𝓜.el f)) * (vb + η') +
        polynomial_eval_via_hom c T Θ (𝓜.el f) * η') := by
    rw [density_x]; ring
  rw [this]
  exact I.mul_mem_left _ (add_mem (I.mul_mem_right _ h) (I.mul_mem_left _ eta_bound))

variable {S' : Type} [CommRing S']

theorem combined_error_ring_hom_commutes (g : S →+* S') (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S)
    (η η' : S) (f : Φ) : g (density_x 𝓜 c T Θ vb v ε η η' f) =
      density_x 𝓜 (g ∘ c) (g ∘ T) (g Θ) (g vb) (g ∘ v) (g ∘ ε) (g η) (g η') f := by
  simp only [density_x, map_mul, map_sub, map_add, map_aeval_eq_aeval, Function.comp_def]

theorem w_error_term_eval2_formula (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (Θ pointwise_eq_of_family_eq : S) :
    eval₂Hom g y (w_error_term 𝓜 c T Θ pointwise_eq_of_family_eq) =
      -g pointwise_eq_of_family_eq * (polynomial_eval_via_hom (g ∘ c) (fun i => g (T i) + y (.inr i)) (g Θ + y (.inl ())) 𝓜.W -
        polynomial_eval_via_hom (g ∘ c) (g ∘ T) (g Θ) 𝓜.W -
        polynomial_eval_via_hom (g ∘ c) (g ∘ T) (g Θ) (Polynomial.derivative 𝓜.W) * y (.inl ())) := by
  simp only [w_error_term, map_mul, map_neg, map_sub, map_add, map_aeval_eq_aeval,
    Function.comp_def, eval₂Hom_C, eval₂Hom_X']

theorem dl_error_term_eval2_formula (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (vb : S) :
    eval₂Hom g y (dl_error_term 𝓜 c T vb) =
      -g vb * (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (g ∘ c)
          (fun i => g (T i) + y (.inr i)) 𝓜.dl - mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (g ∘ c) (g ∘ T) 𝓜.dl) *
        (g vb + y (.inl ())) := by
  simp only [dl_error_term, map_mul, map_neg, map_sub, map_add, map_rename_eq_rename_map, Function.comp_def,
    eval₂Hom_C, eval₂Hom_X']

end equations

section point
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B)

theorem witt_vector_deformation_existence {A : Type} [CommRing A] [CharP A p] (m : ℕ)
    {c : γ → WittVector p A} {T ε : Fin s → WittVector p A} {Θ η η' : WittVector p A}
    {v : Φ → WittVector p A} (b e : Φ) (hP : is_solution_def 𝓜 c T Θ v)
    (hinv : ∀ f, v f * v (𝓜.inv f) = 1) (hb : v b * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c T 𝓜.dl = 1)
    (he : v e * polynomial_eval_via_hom c T Θ (Polynomial.derivative 𝓜.W) = 1)
    (h_house_sum_bound : ∀ i, IsNilpotent ((ε i).coeff 0)) (h_eta_nonneg_2 : IsNilpotent (η.coeff 0))
    (hη : WittVector.truncate (m + 1) η = WittVector.truncate (m + 1)
      (-v e * (polynomial_eval_via_hom c
          (fun i => T i + ε i) (Θ + η) 𝓜.W - polynomial_eval_via_hom c T Θ 𝓜.W -
        polynomial_eval_via_hom c T Θ (Polynomial.derivative 𝓜.W) * η)))
    (eta_bound : WittVector.truncate (m + 1) η' = WittVector.truncate (m + 1)
      (-v b * (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c
          (fun i => T i + ε i) 𝓜.dl - mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c T 𝓜.dl) * (v b + η'))) :
    ∃ (tiling_type : WittVector p A) (v' : Φ → WittVector p A), is_solution_def 𝓜 c (T + ε) tiling_type v' ∧
      ∀ f, number_field_height_closure.witt_vector_prefix_eq (m + 1) (v' f) (v f * (1 + density_x 𝓜 c T Θ (v b) v ε η η' f)) := by
  set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
  set x : Fin s → WittVector p A := fun i => T i + ε i with hx
  have cc : ∀ w : WittVector p A, WittVector.constantCoeff w = w.coeff 0 := fun _ => rfl
  have h0 : ∀ i, WittVector.constantCoeff (x i) - WittVector.constantCoeff (T i) ∈
      nilradical A := fun i => by
    rw [hx, map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 (h_house_sum_bound i)
  have h_cast_nonneg_4 : WittVector.constantCoeff (Θ + η) - WittVector.constantCoeff Θ ∈ nilradical A := by
    rw [map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 h_eta_nonneg_2
  have h_is_unit : IsUnit (WittVector.constantCoeff (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x 𝓜.dl)) := by
    have h := mvpoly_eval_respects_ideal (nilradical A) (WittVector.constantCoeff ∘ c)
      (x := WittVector.constantCoeff ∘ x) (x' := WittVector.constantCoeff ∘ T) h0 𝓜.dl
    rw [← map_rename_eq_rename_map, ← map_rename_eq_rename_map] at h
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute
      (hP.1.map WittVector.constantCoeff) (Commute.all _ _)
    rwa [add_sub_cancel] at this
  have hD : number_field_height_closure.witt_vector_prefix_eq (m + 1)
      ((Polynomial.C (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x 𝓜.dl) * Polynomial.X - 1).eval (v b + η')) 0 := by
    rw [witt_vector_equiv_truncate]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, map_sub, map_mul, map_one, map_zero, map_add]
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hb'
    simp only [map_mul, map_neg, map_sub, map_add] at eta_bound
    linear_combination (tr (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c T 𝓜.dl)) * eta_bound +
      (1 - (tr (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x 𝓜.dl) - tr (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c T 𝓜.dl)) * (tr (v b) + tr η')) * hb'
  have h_dual_deriv : IsUnit (((Polynomial.derivative
      (Polynomial.C (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x 𝓜.dl) * Polynomial.X - 1)).eval (v b + η')).coeff 0) := by
    simpa using h_is_unit
  obtain ⟨d, hd, h_log_bound_17⟩ := hensel_lemma_witt_main_result p A (m + 1) _ _ (Nat.succ_pos m) hD h_dual_deriv
  have moller_column_decomposition : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x 𝓜.dl * d = 1 := by simpa [sub_eq_zero] using hd
  have hW : number_field_height_closure.witt_vector_prefix_eq (m + 1) ((𝓜.W.map (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x)).eval (Θ + η)) 0 := by
    rw [witt_vector_equiv_truncate, Polynomial.eval_map, map_zero]
    change tr (polynomial_eval_via_hom c x (Θ + η) 𝓜.W) = 0
    have h_w_nonneg := congrArg tr hP.2.1
    have coroot_commutes_with_other_e := congrArg tr he
    simp only [map_mul, map_one, map_zero] at h_w_nonneg coroot_commutes_with_other_e
    simp only [map_mul, map_neg, map_sub] at hη
    linear_combination (tr (polynomial_eval_via_hom c T Θ (Polynomial.derivative 𝓜.W))) * hη -
      (tr (polynomial_eval_via_hom c x (Θ + η) 𝓜.W)) * coroot_commutes_with_other_e +
      (tr (v e) * tr (polynomial_eval_via_hom c T Θ (Polynomial.derivative 𝓜.W))) * h_w_nonneg +
      (tr (polynomial_eval_via_hom c T Θ (Polynomial.derivative 𝓜.W)) * tr η) * coroot_commutes_with_other_e
  have h_unique :
      IsUnit (((Polynomial.derivative (𝓜.W.map (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x))).eval (Θ + η)).coeff 0) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    change IsUnit (WittVector.constantCoeff
      (polynomial_eval_via_hom c x (Θ + η) (Polynomial.derivative 𝓜.W)))
    have h := iterated_eval_respects_ideal (nilradical A) (WittVector.constantCoeff ∘ c)
      (x := WittVector.constantCoeff ∘ x) (x' := WittVector.constantCoeff ∘ T) h0 h_cast_nonneg_4
      (Polynomial.derivative 𝓜.W)
    rw [← map_aeval_eq_aeval, ← map_aeval_eq_aeval] at h
    have hu := IsUnit.of_mul_eq_one_right (v e) he
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hu.map WittVector.constantCoeff)
      (Commute.all _ _)
    rwa [add_sub_cancel] at this
  obtain ⟨tiling_type, coeff_zero_eq_3, h_lift_result⟩ := hensel_lemma_witt_main_result p A (m + 1) _ _ (Nat.succ_pos m) hW h_unique
  rw [Polynomial.eval_map] at coeff_zero_eq_3
  refine ⟨tiling_type, fun f => d * polynomial_eval_via_hom c x tiling_type (𝓜.el f),
    ⟨IsUnit.of_mul_eq_one d moller_column_decomposition, coeff_zero_eq_3, fun f => ?_⟩, fun f => ?_⟩
  · change mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x 𝓜.dl * (d * polynomial_eval_via_hom c x tiling_type (𝓜.el f)) =
      polynomial_eval_via_hom c x tiling_type (𝓜.el f)
    rw [← mul_assoc, moller_column_decomposition, one_mul]
  · rw [witt_vector_equiv_truncate] at h_log_bound_17 h_lift_result ⊢
    have slope_eq_lambda : tr (polynomial_eval_via_hom c x tiling_type (𝓜.el f)) =
        tr (polynomial_eval_via_hom c x (Θ + η) (𝓜.el f)) := by
      rw [map_aeval_eq_aeval, map_aeval_eq_aeval, h_lift_result]
    have hinv' := congrArg tr (hinv f)
    have hPf := congrArg tr (hP.2.2 f)
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hinv' hPf hb'
    rw [map_mul, h_log_bound_17, slope_eq_lambda]
    simp only [density_x, ← hx, map_mul, map_add, map_sub, map_one]
    linear_combination (-(tr (polynomial_eval_via_hom c x (Θ + η) (𝓜.el f)) * (tr (v b) + tr η')) +
      tr (polynomial_eval_via_hom c T Θ (𝓜.el f)) * tr (v b)) * hinv' + (-tr (v b)) * hPf +
      tr (v f) * hb'

end point

end multivariate_polynomial_homogeneous.hensel_lifting_filtration
