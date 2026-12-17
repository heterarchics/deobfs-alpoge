module
public import Proofs.gaussian_theta_index_types
public import Proofs.witt_vector_cross_terms

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions height_bound_roth_theorem

variable {𝒞 : Cone} {d₀ d' : ℕ}

section Universal

variable (𝒞 d₀ d') (K : Type) [CommRing K]

abbrev poly_ring_gaussian_theta_transformations : Type := MvPolynomial (tree_node_tree_pullback_submodule (fixed_degree_two 𝒞 d₀ d') ⊕ Bool) K

variable {𝒞 d₀ d'}

def x_var (t : height_bound_roth_theorem 𝒞 d₀ d') (l : ℕ) (hl : l < 2) : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K :=
  X (Sum.inl ⟨(t, l), hl⟩)

def y_false : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K := X (Sum.inr false)

def y_true : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K := X (Sum.inr true)

def phi_t (t : height_bound_roth_theorem 𝒞 d₀ d') : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K :=
  x_var K t 0 (by norm_num) * y_true K

def frob_poly (p : ℕ) (c : Bool) (t : height_bound_roth_theorem 𝒞 d₀ d') : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K :=
  x_var K t 1 (by norm_num) * y_true K ^ p -
    x_var K t 0 (by norm_num) ^ p * x_var K (den c) 1 (by norm_num) * y_true K ^ (2 * p)

def ring_hom_eval (c : Bool) : base_ring_multivariate_polynomial 𝒞 d₀ d' →+* poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _) fun t => if matches_bool_inl c t then phi_t K t else 0

def aeval_alg_hom_gaussian_theta_transformations {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [Algebra K S] (c : Bool)
    (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (r : S) : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K →ₐ[K] S :=
  aeval (Sum.elim (fun v => (x v.1.1).coeff v.1.2)
    fun u => if u then ((x (den c)).coeff 0)⁻¹ else r)

def f_poly (c : Bool) : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K :=
  ((poly_from_X_values c).map (ring_hom_eval K c)).eval (y_false K)

def f_prime_poly (c : Bool) : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K :=
  ((Polynomial.derivative (monic_polynomial_degree_d0 c)).map (ring_hom_eval K c)).eval (f_poly K c)

def interp_poly_gaussian_theta_transformations (c : Bool) (a : 𝒞.θ) : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d') :=
  ∑ k : Fin d₀, Polynomial.C (X (inject_theta_fin_d0 c a k)) * Polynomial.X ^ (k : ℕ)

def chosen_poly (p : ℕ) [Fact p.Prime] (d : ℕ) :
    MvPolynomial ((Fin (d + 1) ⊕ Fin (d + 1)) ⊕ Unit) ℤ :=
  Classical.choose (witt_coefficient_formula_holds d p)

def coeff_poly (c : Bool) (k : Fin (d₀ + 1)) : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then phi_t K (index_d0_inj c ⟨k, h⟩) else 1

def frob_coeff (p : ℕ) (c : Bool) (k : Fin (d₀ + 1)) : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then frob_poly K p c (index_d0_inj c ⟨k, h⟩) else 0

def eval_coeff_gaussian_theta_transformations (c : Bool) (a : 𝒞.θ) (k : Fin (d₀ + 1)) : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then phi_t K (inject_theta_fin_d0 c a ⟨k, h⟩) else 0

def coeff_indexed_element (p : ℕ) (c : Bool) (a : 𝒞.θ) (k : Fin (d₀ + 1)) : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then frob_poly K p c (inject_theta_fin_d0 c a ⟨k, h⟩) else 0

def frobenius_twist_hom (p : ℕ) [Fact p.Prime] (c : Bool) : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _)
    (Sum.elim (Sum.elim (coeff_poly K c) (frob_coeff K p c)) fun _ => f_poly K c) (chosen_poly p d₀)

def frobenius_twist_hom_with_point (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _)
    (Sum.elim (Sum.elim (eval_coeff_gaussian_theta_transformations K c a) (coeff_indexed_element K p c a)) fun _ => f_poly K c)
    (chosen_poly p d₀)

def poly_eval_mapped (c : Bool) (a : 𝒞.θ) : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K :=
  ((interp_poly_gaussian_theta_transformations c a).map (ring_hom_eval K c)).eval (f_poly K c)

def derivative_frobenius_expression (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K :=
  (((Polynomial.derivative (interp_poly_gaussian_theta_transformations c a)).map (ring_hom_eval K c)).eval (f_poly K c)) ^ p *
      -frobenius_twist_hom K p c + f_prime_poly K c ^ p * frobenius_twist_hom_with_point K p c a

def eta_variable_eval (c : Bool) (j : 𝒞.η) : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K :=
  ((poly_from_coefficients_gaussian_theta_transformations fun k => X (inject_eta_fin_dprime c j k)).map (ring_hom_eval K c)).eval (y_false K)

def phi_polynomial_eval (c : Bool) (f : 𝒞.Φ) : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K :=
  ((poly_from_phi c f).map (ring_hom_eval K c)).eval (y_false K)

def weighted_degree_sum_gaussian_theta_transformations {ι : Type} {dep : ι → ℕ} (m : tree_node_tree_pullback_submodule dep →₀ ℕ) : ℕ :=
  m.sum fun v k => v.1.2 * k

def homogenize_polynomial_gaussian_theta_transformations_2 {ι : Type} {dep : ι → ℕ} (g : ℕ) (P : computable_with_exp_bound K dep) :
    MvPolynomial (tree_node_tree_pullback_submodule dep ⊕ Unit) K :=
  ∑ m ∈ P.support,
    monomial (m.mapDomain Sum.inl + Finsupp.single (Sum.inr ()) (g - weighted_degree_sum_gaussian_theta_transformations m))
      (P.coeff m)

def variable_assignment_map_gaussian_theta_transformations (p : ℕ) [Fact p.Prime] (c : Bool) :
    tree_node_tree_pullback_submodule 𝒞.depth ⊕ Unit → poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K :=
  Sum.elim (fun v => Sum.elim (fun a => if v.1.2 = 0 then poly_eval_mapped K c a else derivative_frobenius_expression K p c a)
    (fun j => eta_variable_eval K c j) v.1.1) fun _ => f_prime_poly K c ^ p

def main_composite_expression (p : ℕ) [Fact p.Prime] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → computable_with_exp_bound K 𝒞.depth) : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K :=
  (∑ f, phi_polynomial_eval K c f ^ p * aeval (variable_assignment_map_gaussian_theta_transformations K p c) (homogenize_polynomial_gaussian_theta_transformations_2 K g (P f))) ^ a *
    poly_eval_mapped K c a₀ ^ (p - a * b)

end Universal

section section_intro

variable (K : Type) [CommRing K]

def support_set_definition (c : Bool) : Set (tree_node_tree_pullback_submodule (fixed_degree_two 𝒞 d₀ d') ⊕ Bool) :=
  {w | ∀ v, w = Sum.inl v → matches_bool_top c v.1.1}

private theorem predicate_implies_support_condition {c : Bool} {t : height_bound_roth_theorem 𝒞 d₀ d'}
    (h : matches_bool_inl c t) : matches_bool_top c t := by
  rcases t with ⟨c', _ | _⟩ | _ <;> simp_all [matches_bool_inl, matches_bool_top]

private theorem denominator_satisfies_support_condition (c : Bool) : matches_bool_top c (den c : height_bound_roth_theorem 𝒞 d₀ d') := by
  simp [matches_bool_top, den]

private theorem variable_in_supported_ring {c : Bool} {w : tree_node_tree_pullback_submodule (fixed_degree_two 𝒞 d₀ d') ⊕ Bool}
    (hw : w ∈ support_set_definition c) :
    (X w : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K) ∈ supported K (support_set_definition c) := by
  rw [supported_eq_adjoin_X]
  exact Algebra.subset_adjoin ⟨w, hw, rfl⟩

private theorem coefficient_in_supported_ring {c : Bool} {t : height_bound_roth_theorem 𝒞 d₀ d'} (ht : matches_bool_top c t) (l : ℕ)
    (hl : l < 2) :
    x_var K t l hl ∈ supported K (support_set_definition c) := by
  refine variable_in_supported_ring K ?_
  intro v boolean_component_weight
  cases boolean_component_weight
  exact ht

private theorem inr_bool_in_supported (c : Bool) (u : Bool) :
    (X (Sum.inr u) : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K) ∈ supported K (support_set_definition c) := by
  refine variable_in_supported_ring K ?_
  intro v boolean_component_weight
  cases boolean_component_weight

private theorem inl_elem_in_supported {c : Bool} {t : height_bound_roth_theorem 𝒞 d₀ d'} (ht : matches_bool_top c t) :
    phi_t K t ∈ supported K (support_set_definition c) :=
  Subalgebra.mul_mem _ (coefficient_in_supported_ring K ht _ _) (inr_bool_in_supported K c true)

private theorem indexed_elem_in_supported (p : ℕ) {c : Bool} {t : height_bound_roth_theorem 𝒞 d₀ d'} (ht : matches_bool_top c t) :
    frob_poly K p c t ∈ supported K (support_set_definition c) := by
  unfold frob_poly
  refine Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (coefficient_in_supported_ring K ht _ _)
    (Subalgebra.pow_mem _ (inr_bool_in_supported K c true) _)) (Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (coefficient_in_supported_ring K ht _ _) _)
        (coefficient_in_supported_ring K (denominator_satisfies_support_condition c) _ _)) (Subalgebra.pow_mem _ (inr_bool_in_supported K c true) _))

private theorem eval2hom_int_poly_in_supported {σ : Type} {c : Bool} (F : MvPolynomial σ ℤ)
    (v : σ → poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K)
    (boolean_component_weight : ∀ i, v i ∈ supported K (support_set_definition c)) :
    eval₂Hom (Int.castRingHom _) v F ∈ supported K (support_set_definition c) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [coe_eval₂Hom, eval₂_C]
    exact Subalgebra.intCast_mem _ a
  | add f g hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
  | mul_X f i hf => rw [map_mul, coe_eval₂Hom, eval₂_X]; exact Subalgebra.mul_mem _ hf (boolean_component_weight i)

private theorem aeval_poly_in_supported {σ : Type} {c : Bool} (F : MvPolynomial σ K)
    (v : σ → poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K) (boolean_component_weight : ∀ i, v i ∈ supported K (support_set_definition c)) :
    aeval v F ∈ supported K (support_set_definition c) := by
  have h : aeval v F ∈ (aeval v).range := ⟨F, rfl⟩
  rw [aeval_range] at h
  exact Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact boolean_component_weight i) h

private theorem ring_hom_eval_stays_in_supported_set (c : Bool) (q : base_ring_multivariate_polynomial 𝒞 d₀ d') :
    ring_hom_eval K c q ∈ supported K (support_set_definition c) := by
  unfold ring_hom_eval
  refine eval2hom_int_poly_in_supported K q _ fun t => ?_
  split_ifs with h
  · exact inl_elem_in_supported K (predicate_implies_support_condition h)
  · exact Subalgebra.zero_mem _

private theorem poly_eval_in_supported {c : Bool} (q : Polynomial (poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K))
    (hq : ∀ n, q.coeff n ∈ supported K (support_set_definition c)) {z : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K}
    (hz : z ∈ supported K (support_set_definition c)) : q.eval z ∈ supported K (support_set_definition c) := by
  rw [Polynomial.eval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun n _ => Subalgebra.mul_mem _ (hq n) (Subalgebra.pow_mem _ hz _)

private theorem mapped_polynomial_eval_preserves_supported_set (c : Bool) (q : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d'))
    {z : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K} (hz : z ∈ supported K (support_set_definition c)) :
    (q.map (ring_hom_eval K c)).eval z ∈ supported K (support_set_definition c) :=
  poly_eval_in_supported K _ (fun n => by rw [Polynomial.coeff_map]; exact ring_hom_eval_stays_in_supported_set K c _) hz

private theorem in_supported_gaussian_theta_transformations_2 (c : Bool) : f_poly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈
    supported K (support_set_definition c) :=
  mapped_polynomial_eval_preserves_supported_set K c _ (inr_bool_in_supported K c false)

private theorem in_supported_gaussian_theta_transformations_3 (c : Bool) :
    f_prime_poly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈ supported K (support_set_definition c) :=
  mapped_polynomial_eval_preserves_supported_set K c _ (in_supported_gaussian_theta_transformations_2 K c)

private theorem in_supported_gaussian_theta_transformations_4 (p : ℕ) [Fact p.Prime] (c : Bool) :
    frobenius_twist_hom (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c ∈ supported K (support_set_definition c) := by
  refine eval2hom_int_poly_in_supported K _ _ fun i => ?_
  rcases i with (k | k) | _
  · simp only [Sum.elim_inl, coeff_poly]
    split_ifs
    · exact inl_elem_in_supported K (by simp [matches_bool_top, index_d0_inj])
    · exact Subalgebra.one_mem _
  · simp only [Sum.elim_inl, Sum.elim_inr, frob_coeff]
    split_ifs
    · exact indexed_elem_in_supported K p (by simp [matches_bool_top, index_d0_inj])
    · exact Subalgebra.zero_mem _
  · exact in_supported_gaussian_theta_transformations_2 K c

private theorem in_supported_gaussian_theta_transformations_5 (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    frobenius_twist_hom_with_point (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c a ∈ supported K (support_set_definition c) := by
  refine eval2hom_int_poly_in_supported K _ _ fun i => ?_
  rcases i with (k | k) | _
  · simp only [Sum.elim_inl, eval_coeff_gaussian_theta_transformations]
    split_ifs
    · exact inl_elem_in_supported K (by simp [matches_bool_top, inject_theta_fin_d0])
    · exact Subalgebra.zero_mem _
  · simp only [Sum.elim_inl, Sum.elim_inr, coeff_indexed_element]
    split_ifs
    · exact indexed_elem_in_supported K p (by simp [matches_bool_top, inject_theta_fin_d0])
    · exact Subalgebra.zero_mem _
  · exact in_supported_gaussian_theta_transformations_2 K c

private theorem in_supported_gaussian_theta_transformations_6 (p : ℕ) [Fact p.Prime] (c : Bool) (w : tree_node_tree_pullback_submodule 𝒞.depth ⊕ Unit) :
    variable_assignment_map_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c w ∈ supported K (support_set_definition c) := by
  rcases w with ⟨⟨a | j, l⟩, hl⟩ | _
  · show (if l = 0 then poly_eval_mapped K c a else derivative_frobenius_expression K p c a) ∈ _
    split_ifs
    · exact mapped_polynomial_eval_preserves_supported_set K c _ (in_supported_gaussian_theta_transformations_2 K c)
    · exact Subalgebra.add_mem _ (Subalgebra.mul_mem _
        (Subalgebra.pow_mem _ (mapped_polynomial_eval_preserves_supported_set K c _ (in_supported_gaussian_theta_transformations_2 K c)) _)
        (Subalgebra.neg_mem _ (in_supported_gaussian_theta_transformations_4 K p c)))
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (in_supported_gaussian_theta_transformations_3 K c) _) (in_supported_gaussian_theta_transformations_5 K p c a))
  · exact mapped_polynomial_eval_preserves_supported_set K c _ (inr_bool_in_supported K c false)
  · exact Subalgebra.pow_mem _ (in_supported_gaussian_theta_transformations_3 K c) _

private theorem in_supported_gaussian_theta_transformations_7 {p : ℕ} [Fact p.Prime] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → computable_with_exp_bound K 𝒞.depth) :
    main_composite_expression (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p g a b a₀ c P ∈
      supported K (support_set_definition c) := by
  unfold main_composite_expression
  refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.sum_mem _ fun f _ => ?_) _)
    (Subalgebra.pow_mem _ (mapped_polynomial_eval_preserves_supported_set K c _ (in_supported_gaussian_theta_transformations_2 K c)) _)
  exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (mapped_polynomial_eval_preserves_supported_set K c _ (inr_bool_in_supported K c false)) _)
    (aeval_poly_in_supported K _ _ (in_supported_gaussian_theta_transformations_6 K p c))

end section_intro

section h_section_3

variable (K : Type) [CommRing K]

def default_depth_element (c : Bool) : tree_node_tree_pullback_submodule (fixed_degree_two 𝒞 d₀ d') := ⟨(den c, 0), by simp [fixed_degree_two]⟩

def iterated_polynomial_alg_hom :
    poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K →ₐ[K] Polynomial (Polynomial (computable_with_exp_bound K (fixed_degree_two 𝒞 d₀ d'))) :=
  aeval (Sum.elim (fun v => Polynomial.C (Polynomial.C (X v)))
    fun u => if u then Polynomial.X else Polynomial.C Polynomial.X)

private theorem eval_two_var_monomial_decomposition (m : (tree_node_tree_pullback_submodule (fixed_degree_two 𝒞 d₀ d') ⊕ Bool) →₀ ℕ)
    (a : K) :
    iterated_polynomial_alg_hom K (monomial m a) = Polynomial.monomial (m (Sum.inr true))
      (Polynomial.monomial (m (Sum.inr false))
        (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) a)) := by
  conv_lhs => rw [← Finsupp.comapDomain_sumElim_comapDomain m]
  rw [iterated_polynomial_alg_hom, aeval_monomial, Finsupp.prod_sumElim,
    Finsupp.prod_fintype (Finsupp.comapDomain Sum.inr m Sum.inr_injective.injOn) _ (by simp),
    Fintype.prod_bool]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Finsupp.comapDomain_apply,
    Bool.false_eq_true, ite_true, ite_false, ← Polynomial.C_mul_X_pow_eq_monomial, monomial_eq,
    map_mul, map_finsuppProd, map_pow, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  ring

private theorem coeff_of_two_var_polynomial (E : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K) (k : ℕ) :
    (iterated_polynomial_alg_hom K E).coeff k = ∑ m ∈ E.support, if m (Sum.inr true) = k then
      Polynomial.monomial (m (Sum.inr false))
        (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) (E.coeff m)) else 0 := by
  conv_lhs => rw [E.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_two_var_monomial_decomposition, Polynomial.coeff_monomial]

end h_section_3

theorem vars_of_constructed_poly_satisfy_condition {p : ℕ} [Fact p.Prime] {g a b : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth} :
    ∀ w ∈ (main_composite_expression (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p g a b a₀ c P).vars,
      ∀ v, w = Sum.inl v → matches_bool_top c v.1.1 := by
  intro w hw v boolean_component_weight
  exact (mem_supported.mp (in_supported_gaussian_theta_transformations_7 _ g a b a₀ c P)) hw v boolean_component_weight

theorem existence_of_degree_bounded_multiplier {K : Type} [Field K] (c : Bool) (D : ℕ) (E : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K)
    (hE : ∀ u : Bool, degreeOf (Sum.inr u) E ≤ D)
    (boolean_component_weight : ∀ w ∈ E.vars, ∀ v, w = Sum.inl v → matches_bool_top c v.1.1) :
    ∃ H : Polynomial (computable_with_exp_bound K (fixed_degree_two 𝒞 d₀ d')), H.natDegree ≤ D ∧
      (∀ k, ∀ v ∈ (H.coeff k).vars, matches_bool_top c v.1.1) ∧
      ∀ {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [Algebra K S]
        (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (r : S), (x (den c)).coeff 0 ≠ 0 →
        (H.map (ev K (fixed_degree_two 𝒞 d₀ d') x).toRingHom).eval r =
          (x (den c)).coeff 0 ^ D * aeval_alg_hom_gaussian_theta_transformations K c x r E := by
  classical
  set n : computable_with_exp_bound K (fixed_degree_two 𝒞 d₀ d') := X (default_depth_element c) with hn
  set Q := iterated_polynomial_alg_hom K E with hQ
  have h_coeff_vanishes_3 : ∀ k, D < k → Q.coeff k = 0 := by
    intro k hk
    rw [hQ, coeff_of_two_var_polynomial]
    refine Finset.sum_eq_zero fun m hm => ?_
    have h1 := monomial_le_degreeOf (Sum.inr true) hm
    have h2 := hE true
    rw [ite_eq_right (by omega)]
  have h_aeval_bound_2 : ∀ k, (Q.coeff k).natDegree ≤ D := by
    intro k
    rw [hQ, coeff_of_two_var_polynomial]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    split_ifs
    · have h1 := monomial_le_degreeOf (Sum.inr false) hm
      have h2 := hE false
      exact (Polynomial.natDegree_monomial_le _).trans (by omega)
    · simp
  have h_matches_bool_top : ∀ k j, ∀ v ∈ ((Q.coeff k).coeff j).vars, matches_bool_top c v.1.1 := by
    intro k j v h_zmod2
    rw [hQ, coeff_of_two_var_polynomial, Polynomial.finsetSum_coeff] at h_zmod2
    obtain ⟨m, hm, h_zmod2⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ h_zmod2)
    split_ifs at h_zmod2 with h1
    · rw [Polynomial.coeff_monomial] at h_zmod2
      split_ifs at h_zmod2 with h2
      · obtain ⟨d, hd, h_val_lt_one_10⟩ := (mem_vars_iff_mem_support v).mp h_zmod2
        have hds := support_monomial_subset hd
        rw [Finset.mem_singleton] at hds
        subst hds
        rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at h_val_lt_one_10
        have hw : Sum.inl v ∈ E.vars :=
          (mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr h_val_lt_one_10⟩
        exact boolean_component_weight (Sum.inl v) hw v rfl
      · simp at h_zmod2
    · simp at h_zmod2
  refine ⟨∑ k ∈ Finset.range (D + 1), Q.coeff k * Polynomial.C (n ^ (D - k)), ?_, ?_, ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_mul_C_le _ _).trans (h_aeval_bound_2 k)
  · intro j v boolean_component_weight
    rw [Polynomial.finsetSum_coeff] at boolean_component_weight
    obtain ⟨k, _, boolean_component_weight⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ boolean_component_weight)
    rw [Polynomial.coeff_mul_C] at boolean_component_weight
    rcases Finset.mem_union.mp (vars_mul _ _ boolean_component_weight) with boolean_component_weight | boolean_component_weight
    · exact h_matches_bool_top k j v boolean_component_weight
    · have global_presentation_existence_conjecture_trivial := vars_pow _ _ boolean_component_weight
      rw [hn, vars_X, Finset.mem_singleton] at global_presentation_existence_conjecture_trivial
      subst global_presentation_existence_conjecture_trivial
      exact denominator_satisfies_support_condition c
  · intro p _ S _ _ x r quadratic_form_real_part_nonnegativity
    set φ := (ev K (fixed_degree_two 𝒞 d₀ d') x).toRingHom with hφ
    have hsplit : (aeval_alg_hom_gaussian_theta_transformations K c x r).toRingHom =
        (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom φ r) ((x (den c)).coeff 0)⁻¹).comp
          (iterated_polynomial_alg_hom K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [iterated_polynomial_alg_hom, aeval_alg_hom_gaussian_theta_transformations, hφ, ev, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
      · rintro (v | u)
        · simp [iterated_polynomial_alg_hom, aeval_alg_hom_gaussian_theta_transformations, hφ, ev]
        · cases u <;> simp [iterated_polynomial_alg_hom, aeval_alg_hom_gaussian_theta_transformations, hφ, ev]
    have h_k_exists_2 : aeval_alg_hom_gaussian_theta_transformations K c x r E = Polynomial.eval₂ (Polynomial.eval₂RingHom φ r)
        ((x (den c)).coeff 0)⁻¹ Q := by
      have := congrArg (fun h => h E) hsplit
      simpa using this
    have nat_degree_lt_d : Q.natDegree < D + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr h_coeff_vanishes_3)
    rw [h_k_exists_2, Polynomial.eval₂_eq_sum_range' _ nat_degree_lt_d, Polynomial.map_sum,
      Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h_degree_eq_5 : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have phi_coeff_eq_2 : φ n = (x (den c)).coeff 0 := by
      simp only [hφ, hn, ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rfl
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map, map_pow, phi_coeff_eq_2, pow_sub₀ _ quadratic_form_real_part_nonnegativity h_degree_eq_5, Polynomial.coe_eval₂RingHom,
      inv_pow]
    ring

end bounded_height_framework.gaussian_theta_transformations
