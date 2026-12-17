module
public import Proofs.gaussian_theta_polynomials_2
public import Proofs.witt_vector_cross_terms

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions height_bound_roth_theorem

variable {𝒞 : Cone} {d₀ d' : ℕ}

section section_start_12

private theorem eval2_hom_total_degree_bound_gaussian_theta_transformations {σ τ R K : Type*} [CommRing R] [CommRing K]
    (φ : R →+* MvPolynomial σ K) (hφ : ∀ r, (φ r).totalDegree = 0) (g : τ → MvPolynomial σ K)
    (F : MvPolynomial τ R) (B : ℕ)
    (hB : ∀ m ∈ F.support, (m.sum fun j k => k * (g j).totalDegree) ≤ B) :
    (eval₂Hom φ g F).totalDegree ≤ B := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine totalDegree_finsetSum_le fun m hm => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [hφ, zero_add]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun j _ => totalDegree_pow _ _).trans ?_)
  exact hB m hm

private theorem int_cast_total_degree_zero {σ K : Type*} [CommRing K] (n : ℤ) :
    (Int.castRingHom (MvPolynomial σ K) n).totalDegree = 0 := by
  rw [eq_intCast, ← map_intCast (C : K →+* MvPolynomial σ K)]
  exact totalDegree_C _

private theorem poly_eval_total_degree_bound {σ K : Type*} [CommRing K]
    (q : Polynomial (MvPolynomial σ K)) (x : MvPolynomial σ K) (A D B : ℕ)
    (hA : ∀ n, (q.coeff n).totalDegree ≤ A) (hD : q.natDegree ≤ D) (hx : x.totalDegree ≤ B) :
    (q.eval x).totalDegree ≤ A + D * B := by
  rw [Polynomial.eval_eq_sum_range]
  refine totalDegree_finsetSum_le fun i hi => ?_
  refine (totalDegree_mul _ _).trans (add_le_add (hA i) ((totalDegree_pow _ _).trans ?_))
  have : i ≤ D := by have := Finset.mem_range.1 hi; omega
  exact Nat.mul_le_mul this hx

private theorem coeff_of_univariate_from_mv_bound {σ K : Type*} [CommRing K] {d : ℕ}
    (f : Fin d → MvPolynomial σ K) (A : ℕ) (hf : ∀ k, (f k).totalDegree ≤ A) (n : ℕ) :
    ((∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff n).totalDegree ≤ A := by
  rw [Polynomial.finsetSum_coeff]
  refine totalDegree_finsetSum_le fun k _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · exact hf k
  · simp

private theorem univariate_poly_nat_degree_bound {R : Type*} [CommRing R] {d : ℕ} (f : Fin d → R) :
    (∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans k.2.le

private theorem monic_poly_coeff_total_degree_bound_gaussian_theta_transformations {σ K : Type*} [CommRing K] {d : ℕ}
    (f : Fin d → MvPolynomial σ K) (A : ℕ) (hf : ∀ k, (f k).totalDegree ≤ A) (n : ℕ) :
    ((Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff
      n).totalDegree ≤ A := by
  rw [Polynomial.coeff_add]
  refine (totalDegree_add _ _).trans (max_le ?_ (coeff_of_univariate_from_mv_bound f A hf n))
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> simp

private theorem monic_poly_nat_degree_le_d {R : Type*} [CommRing R] {d : ℕ} (f : Fin d → R) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le d)
    (univariate_poly_nat_degree_bound f))

private theorem derivative_coeff_total_degree_bound_gaussian_theta_transformations {σ K : Type*} [CommRing K]
    (q : Polynomial (MvPolynomial σ K)) (A : ℕ) (hq : ∀ n, (q.coeff n).totalDegree ≤ A) (n : ℕ) :
    ((Polynomial.derivative q).coeff n).totalDegree ≤ A := by
  rw [Polynomial.coeff_derivative]
  refine (totalDegree_mul _ _).trans ?_
  have h0 : ((n : MvPolynomial σ K) + 1).totalDegree = 0 := by
    rw [← Nat.cast_succ, ← map_natCast (C : K →+* MvPolynomial σ K)]
    exact totalDegree_C _
  rw [h0, add_zero]
  exact hq _

variable (K : Type) [CommRing K] [Nontrivial K]

private theorem term_total_degree_le_two (t : height_bound_roth_theorem 𝒞 d₀ d') :
    (phi_t K t : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K).totalDegree ≤ 2 := by
  refine (totalDegree_mul _ _).trans ?_
  simp [x_var, y_true, totalDegree_X]

private theorem conditional_term_total_degree_le_two (c : Bool) (t : height_bound_roth_theorem 𝒞 d₀ d') :
    (if matches_bool_inl c t then phi_t K t else (0 : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K)).totalDegree ≤ 2 := by
  split_ifs
  · exact term_total_degree_le_two K t
  · simp

private theorem map_poly_total_degree_bound (c : Bool) (q : base_ring_multivariate_polynomial 𝒞 d₀ d') :
    (ring_hom_eval K c q).totalDegree ≤ 2 * q.totalDegree := by
  refine eval2_hom_total_degree_bound_gaussian_theta_transformations _ (fun r => int_cast_total_degree_zero r) _ _ _ fun m hm => ?_
  calc (m.sum fun j k => k * (if matches_bool_inl c j then phi_t K j else 0).totalDegree)
      ≤ m.sum fun _ k => k * 2 :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (conditional_term_total_degree_le_two K c j)
    _ = 2 * m.sum fun _ k => k := by
        simp only [Finsupp.sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 2 * q.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hm)

private theorem eval_mapped_poly_total_degree_bound (c : Bool) (q : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d'))
    (x : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K) (D B : ℕ) (hq : ∀ n, (q.coeff n).totalDegree ≤ 1)
    (hD : q.natDegree ≤ D) (hx : x.totalDegree ≤ B) :
    ((q.map (ring_hom_eval K c)).eval x).totalDegree ≤ 2 + D * B := by
  refine poly_eval_total_degree_bound _ _ 2 D B (fun n => ?_) ((Polynomial.natDegree_map_le).trans hD) hx
  rw [Polynomial.coeff_map]
  exact (map_poly_total_degree_bound K c _).trans (by have := hq n; omega)

private theorem variable_poly_total_degree_le_one (t : height_bound_roth_theorem 𝒞 d₀ d') :
    (X t : base_ring_multivariate_polynomial 𝒞 d₀ d').totalDegree ≤ 1 := by
  rw [totalDegree_X]

private theorem constant_poly_total_degree_le_one : (y_false K : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K).totalDegree ≤ 1 := by
  simp [y_false, totalDegree_X]

private theorem substitution_poly_total_degree_bound (c : Bool) :
    (f_poly K c : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := eval_mapped_poly_total_degree_bound K c (poly_from_X_values (𝒞 := 𝒞) (d₀ := d₀) c) (y_false K) d' 1
    (coeff_of_univariate_from_mv_bound _ 1 fun k => variable_poly_total_degree_le_one _) (univariate_poly_nat_degree_bound _)
    (constant_poly_total_degree_le_one K)
  unfold f_poly
  omega

private theorem eval_at_substitution_total_degree_bound (c : Bool) (q : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d'))
    (hq : ∀ n, (q.coeff n).totalDegree ≤ 1) (hD : q.natDegree ≤ d₀) :
    ((q.map (ring_hom_eval K c)).eval (f_poly K c)).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  eval_mapped_poly_total_degree_bound K c q _ d₀ (d' + 2) hq hD (substitution_poly_total_degree_bound K c)

private theorem coeff_of_total_degree_le_one (c : Bool) (n : ℕ) :
    ((monic_polynomial_degree_d0 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).coeff n).totalDegree ≤ 1 :=
  monic_poly_coeff_total_degree_bound_gaussian_theta_transformations _ 1 (fun _ => variable_poly_total_degree_le_one _) n

private theorem natDegree_of_le_d0 (c : Bool) :
    (monic_polynomial_degree_d0 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree ≤ d₀ := monic_poly_nat_degree_le_d _

private theorem total_degree_bound_gaussian_theta_transformations_3 (c : Bool) :
    (f_prime_poly K c : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K).totalDegree ≤ 2 + d₀ * (d' + 2) := by
  have h1 := natDegree_of_le_d0 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have h2 := Polynomial.natDegree_derivative_le (monic_polynomial_degree_d0 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)
  exact eval_at_substitution_total_degree_bound K c _ (derivative_coeff_total_degree_bound_gaussian_theta_transformations _ 1 (coeff_of_total_degree_le_one c))
    (by omega)

private theorem total_degree_bound_gaussian_theta_transformations_4 (c : Bool) (a : 𝒞.θ) :
    (poly_eval_mapped K c a : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  eval_at_substitution_total_degree_bound K c _ (coeff_of_univariate_from_mv_bound _ 1 fun _ => variable_poly_total_degree_le_one _)
    (univariate_poly_nat_degree_bound _)

private theorem derivative_eval_mapped_total_degree_bound (c : Bool) (a : 𝒞.θ) :
    (((Polynomial.derivative (interp_poly_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
      (ring_hom_eval K c)).eval (f_poly K c)).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  eval_at_substitution_total_degree_bound K c _ (derivative_coeff_total_degree_bound_gaussian_theta_transformations _ 1
      (coeff_of_univariate_from_mv_bound _ 1 fun _ => variable_poly_total_degree_le_one _))
    (by
      have h1 : (interp_poly_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).natDegree ≤ d₀ :=
        univariate_poly_nat_degree_bound _
      have h2 := Polynomial.natDegree_derivative_le (interp_poly_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)
      omega)

private theorem eta_map_total_degree_bound (c : Bool) (j : 𝒞.η) :
    (eta_variable_eval K c j : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := eval_mapped_poly_total_degree_bound K c (poly_from_coefficients_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) fun k => X (inject_eta_fin_dprime c j k))
    (y_false K) d' 1 (coeff_of_univariate_from_mv_bound _ 1 fun k => variable_poly_total_degree_le_one _)
    (univariate_poly_nat_degree_bound _) (constant_poly_total_degree_le_one K)
  unfold eta_variable_eval
  omega

private theorem phi_map_total_degree_bound (c : Bool) (f : 𝒞.Φ) :
    (phi_polynomial_eval K c f : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := eval_mapped_poly_total_degree_bound K c (poly_from_phi (𝒞 := 𝒞) (d₀ := d₀) c f)
    (y_false K) d' 1 (coeff_of_univariate_from_mv_bound _ 1 fun k => variable_poly_total_degree_le_one _)
    (univariate_poly_nat_degree_bound _) (constant_poly_total_degree_le_one K)
  unfold phi_polynomial_eval
  omega

private theorem frob_poly_total_degree_bound (p : ℕ) (c : Bool) (t : height_bound_roth_theorem 𝒞 d₀ d') :
    (frob_poly K p c t : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K).totalDegree ≤ 4 * p + 1 := by
  unfold frob_poly
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_pow (y_true K : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K) p
    simp only [x_var, y_true, totalDegree_X] at h1 ⊢
    omega
  · refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_pow _ _) le_rfl))
      (totalDegree_pow _ _)).trans ?_
    simp only [x_var, y_true, totalDegree_X]
    omega

private theorem eval_hom_total_degree_bound_gaussian_theta_transformations (p : ℕ) [Fact p.Prime]
    (z : Fin (d₀ + 1) → poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K) (o : Fin (d₀ + 1) → poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K)
    (hz : ∀ k : Fin (d₀ + 1), (k : ℕ) < d₀ → (z k).totalDegree ≤ 2)
    (hz' : ∀ k : Fin (d₀ + 1), ¬ (k : ℕ) < d₀ → (z k).totalDegree = 0)
    (ho : ∀ k, (o k).totalDegree ≤ 4 * p + 1) (c : Bool) :
    (eval₂Hom (Int.castRingHom _) (Sum.elim (Sum.elim z o) fun _ => f_poly K c)
      (chosen_poly p d₀)).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  obtain ⟨hhom, house_one_le_one_house_function_and_theta_polynomials, -⟩ := Classical.choose_spec (witt_coefficient_formula_holds d₀ p)
  refine eval2_hom_total_degree_bound_gaussian_theta_transformations _ (fun r => int_cast_total_degree_zero r) _ _ _ fun m hm => ?_
  have hw := hhom (mem_support_iff.1 hm)
  have h1 := house_one_le_one_house_function_and_theta_polynomials m hm
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_eq_mul] at hw ⊢
  have morphism_evaluation_at_points := substitution_poly_total_degree_bound K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have e1 : ∀ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (z k).totalDegree ≤
      (d' + 2) * (m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ))) := by
    intro k
    by_cases hk : (k : ℕ) < d₀
    · have := hz k hk
      have h2 : 1 ≤ d₀ - (k : ℕ) := by omega
      calc m (Sum.inl (Sum.inl k)) * (z k).totalDegree ≤ m (Sum.inl (Sum.inl k)) * (d' + 2) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ m (Sum.inl (Sum.inl k)) * ((d' + 2) * (d₀ - (k : ℕ))) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h2)
        _ = _ := by ring
    · rw [hz' k hk]; simp
  have e2 : ∀ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) * (o k).totalDegree ≤
      (4 * p + 1) * m (Sum.inl (Sum.inr k)) := fun k => by
    rw [mul_comm]; exact Nat.mul_le_mul_right _ (ho k)
  have eval_rename_sum_inr_eq_aeval_map : m (Sum.inr ()) * (f_poly K c : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K).totalDegree ≤
      (d' + 2) * m (Sum.inr ()) := by rw [mul_comm]; exact Nat.mul_le_mul_right _ morphism_evaluation_at_points
  have s1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e1 k
  have s2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e2 k
  rw [← Finset.mul_sum] at s1 s2
  have hw' : ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ)) + m (Sum.inr ()) ≤
      p * d₀ := by
    have : ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ)) +
        ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) * (p * (d₀ - (k : ℕ))) + m (Sum.inr ()) * 1 =
          p * d₀ := by exact_mod_cast hw
    have := Nat.zero_le (∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) * (p * (d₀ - (k : ℕ))))
    omega
  have s2' : (4 * p + 1) * ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) ≤ 4 * p + 1 :=
    (Nat.mul_le_mul_left _ h1).trans (by simp)
  calc _ ≤ (d' + 2) * ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ)) +
        (4 * p + 1) * ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) + (d' + 2) * m (Sum.inr ()) :=
        add_le_add (add_le_add s1 s2) eval_rename_sum_inr_eq_aeval_map
    _ ≤ _ := by nlinarith

end section_start_12

section section_name_43

variable (K : Type) [CommRing K] [Nontrivial K]

private theorem specific_map_total_degree_bound (p : ℕ) [Fact p.Prime] (c : Bool) :
    (frobenius_twist_hom K p c : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  refine eval_hom_total_degree_bound_gaussian_theta_transformations K p _ _ (fun k hk => ?_) (fun k hk => ?_) (fun k => ?_) c
  · simp only [coeff_poly, dite_eq_left hk]; exact term_total_degree_le_two K _
  · simp only [coeff_poly, dite_eq_right hk, totalDegree_one]
  · unfold frob_coeff
    split_ifs
    · exact frob_poly_total_degree_bound K p c _
    · simp

private theorem theta_map_total_degree_bound (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    (frobenius_twist_hom_with_point K p c a : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  refine eval_hom_total_degree_bound_gaussian_theta_transformations K p _ _ (fun k hk => ?_) (fun k hk => ?_) (fun k => ?_) c
  · simp only [eval_coeff_gaussian_theta_transformations, dite_eq_left hk]; exact term_total_degree_le_two K _
  · simp only [eval_coeff_gaussian_theta_transformations, dite_eq_right hk, totalDegree_zero]
  · unfold coeff_indexed_element
    split_ifs
    · exact frob_poly_total_degree_bound K p c _
    · simp

private theorem theta_map_alternative_degree_bound (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    (derivative_frobenius_expression K p c a : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K).totalDegree ≤
      p * ((2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have h1 := derivative_eval_mapped_total_degree_bound K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a
  have h2 := total_degree_bound_gaussian_theta_transformations_3 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have h3 := specific_map_total_degree_bound K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') p c
  have h4 := theta_map_total_degree_bound K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') p c a
  unfold derivative_frobenius_expression
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_neg]
    have := (totalDegree_pow
      (((Polynomial.derivative (interp_poly_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
        (ring_hom_eval K c)).eval (f_poly K c)) p)
    have := Nat.mul_le_mul_left p h1
    nlinarith
  · refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_pow (f_prime_poly K c : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K) p
    have := Nat.mul_le_mul_left p h2
    nlinarith

omit [Nontrivial K] in
private theorem aeval_weighted_degree_bound {ι : Type} {dep : ι → ℕ} (g : ℕ) (P : computable_with_exp_bound K dep)
    (G : tree_node_tree_pullback_submodule dep ⊕ Unit → poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K) (Y M W : ℕ)
    (hG : ∀ v, (G (Sum.inl v)).totalDegree ≤ Y + v.1.2 * M)
    (hW : (G (Sum.inr ())).totalDegree ≤ W) :
    (aeval G (homogenize_polynomial_gaussian_theta_transformations_2 K g P)).totalDegree ≤
      Y * P.totalDegree + M * weightedTotalDegree (fun v : tree_node_tree_pullback_submodule dep => v.1.2) P + g * W := by
  unfold homogenize_polynomial_gaussian_theta_transformations_2
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show algebraMap K (poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K) (P.coeff m) = C (P.coeff m) from rfl, totalDegree_C,
    zero_add]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun j _ => totalDegree_pow _ _).trans ?_)
  change (Finsupp.sum (m.mapDomain Sum.inl + Finsupp.single (Sum.inr ()) (g - weighted_degree_sum_gaussian_theta_transformations m))
    fun j k => k * (G j).totalDegree) ≤ _
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _)]
  have hsum : (m.sum fun v k => k * (G (Sum.inl v)).totalDegree) ≤
      Y * (m.sum fun _ k => k) + M * (m.sum fun v k => k * v.1.2) := by
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := hG v
    nlinarith
  have total_coeff_degree : (m.sum fun _ k => k) ≤ P.totalDegree := le_totalDegree hm
  have hw : (m.sum fun v k => k * v.1.2) ≤ weightedTotalDegree (fun v : tree_node_tree_pullback_submodule dep => v.1.2) P := by
    have := le_weightedTotalDegree (fun v : tree_node_tree_pullback_submodule dep => v.1.2) hm
    rw [Finsupp.weight_apply] at this
    simpa [smul_eq_mul] using this
  have he : (g - weighted_degree_sum_gaussian_theta_transformations m) * (G (Sum.inr ())).totalDegree ≤ g * W :=
    Nat.mul_le_mul (Nat.sub_le _ _) hW
  have := Nat.mul_le_mul_left Y total_coeff_degree
  have := Nat.mul_le_mul_left M hw
  omega

end section_name_43

def degree_bound_formula_gaussian_theta_transformations_2 (d₀ d' g e a : ℕ) : ℕ :=
  a * ((d' + 2) + ((2 + d₀ * (d' + 2)) + (d' + 2)) * (e + 1) +
    ((2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5) * g + g * (2 + d₀ * (d' + 2))) +
    (2 + d₀ * (d' + 2))

theorem degree_bound_monotone_gaussian_theta_transformations {d₀ d' g e a D₀ D' G E A : ℕ} (h₀ : d₀ ≤ D₀) (h' : d' ≤ D')
    (hg : g ≤ G) (he : e ≤ E) (ha : a ≤ A) :
    degree_bound_formula_gaussian_theta_transformations_2 d₀ d' g e a ≤ degree_bound_formula_gaussian_theta_transformations_2 D₀ D' G E A := by
  unfold degree_bound_formula_gaussian_theta_transformations_2
  gcongr

theorem degree_upper_bound_in_cone (𝒞 : Cone) (d₀ d' g e b a : ℕ) (p : ℕ) [Fact p.Prime]
    (a₀ : 𝒞.θ) (c : Bool) (P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth)
    (hP : 𝒞.weighted_homogeneity_condition p g e b P) (u : Bool) :
    degreeOf (Sum.inr u)
      (main_composite_expression (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p g a b a₀ c P) ≤
      p * degree_bound_formula_gaussian_theta_transformations_2 d₀ d' g e a := by
  unfold degree_bound_formula_gaussian_theta_transformations_2
  refine (degreeOf_le_totalDegree _ _).trans ?_
  set K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p
  set Z := d' + 2
  set Y := 2 + d₀ * (d' + 2)
  set L := (2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5 with hL
  have hG : ∀ v, (variable_assignment_map_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c (Sum.inl v)).totalDegree ≤
      (Y + Z) + v.1.2 * (p * L) := by
    rintro ⟨⟨w, l⟩, hl⟩
    rcases w with a' | j
    · change (if l = 0 then poly_eval_mapped K c a' else derivative_frobenius_expression K p c a').totalDegree ≤ _
      split_ifs with h0
      · exact (total_degree_bound_gaussian_theta_transformations_4 K c a').trans (by omega)
      · have l_ne_one : l = 1 := by simp [Cone.depth] at hl; omega
        subst l_ne_one
        exact (theta_map_alternative_degree_bound              K p c a').trans (by simp [hL])
    · change (eta_variable_eval K c j).totalDegree ≤ _
      exact (eta_map_total_degree_bound K c j).trans (by omega)
  have hW : (variable_assignment_map_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c (Sum.inr ())).totalDegree ≤ p * Y := by
    simp only [variable_assignment_map_gaussian_theta_transformations, Sum.elim_inr]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (total_degree_bound_gaussian_theta_transformations_3 K c))
  have hf : ∀ f, (phi_polynomial_eval K c f ^ p * aeval (variable_assignment_map_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c)
      (homogenize_polynomial_gaussian_theta_transformations_2 K g (P f))).totalDegree ≤
      p * (Z + (Y + Z) * (e + 1) + L * g + g * Y) := by
    intro f
    obtain ⟨-, htd, h_wd_eq⟩ := hP.1 f
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (phi_polynomial_eval K c f ^ p : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K).totalDegree ≤ p * Z :=
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (phi_map_total_degree_bound K c f))
    have h2 := aeval_weighted_degree_bound K g (P f) _ (Y + Z) (p * L) (p * Y) hG hW
    have h3 := Nat.mul_le_mul_left (Y + Z) htd
    have h4 := Nat.mul_le_mul_left (p * L) h_wd_eq
    calc _ ≤ p * Z + ((Y + Z) * (p * (e + 1)) + p * L * g + g * (p * Y)) := by omega
      _ = p * (Z + (Y + Z) * (e + 1) + L * g + g * Y) := by ring
  unfold main_composite_expression
  refine (totalDegree_mul _ _).trans ?_
  have hs := totalDegree_finsetSum_le (s := Finset.univ) fun f _ => hf f
  have house_pow_le_pow_house := (totalDegree_pow (∑ f, phi_polynomial_eval K c f ^ p * aeval (variable_assignment_map_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀)
    (d' := d') K p c) (homogenize_polynomial_gaussian_theta_transformations_2 K g (P f))) a).trans (Nat.mul_le_mul_left a hs)
  have ideal_restriction_norm_bound : (poly_eval_mapped K c a₀ ^ (p - a * b) : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' K).totalDegree ≤ p * Y :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) (total_degree_bound_gaussian_theta_transformations_4 K c a₀))
  calc _ ≤ a * (p * (Z + (Y + Z) * (e + 1) + L * g + g * Y)) + p * Y := add_le_add house_pow_le_pow_house ideal_restriction_norm_bound
    _ = _ := by ring

end bounded_height_framework.gaussian_theta_transformations

