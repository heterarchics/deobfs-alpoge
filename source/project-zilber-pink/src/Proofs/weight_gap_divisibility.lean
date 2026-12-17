import Proofs.hensel_lifting_structure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.matrix_determinant_diophantine_approximation
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open almost_complex_lattice_automorphic.weight_decomposition_data (padic_data_structure lift_condition_for_members lift_ideal_map flat_mul_right lift_ring_homomorphism_compat span_t_le_R_one prime_span_self_condition derivative_transition_matrix frame_structure_pade_approximation_main eq_zero_of_mem_all_powers)
open frobenius_lift_framework (graded_structure)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ Λ' : algebraic_group_decomposition.lie_algebra_basis_structure l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : matrix_inverse_data n m R} {b : matrix_inverse_data n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : sq_matrix n A}
  {Z Z' : vec_2 n A}

variable (H μ) in
def p_adic_valuation_bound_spectral_decomposition_core (s : ℤ) (c : A) (g : sq_matrix n A) : Prop := ∀ i j, s ≤ H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ → c ∣ g i j
variable {s : ℤ} {c : A} {u : sq_matrix n A} {ν : Fin l → ℤ}
theorem p_adic_valuation_bound_spectral_decomposition_core.weight_div_mul_left (f : strict_weight_vanishing H (-μ) g) (h : p_adic_valuation_bound_spectral_decomposition_core H μ s c g') : p_adic_valuation_bound_spectral_decomposition_core H μ s c (g * g') := fun i j q => by
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun r _ => ?_
  by_cases e : g i r = 0
  · rw [e, zero_mul]; exact dvd_zero _
  · have := mt (f i r) e
    rw [dotProduct_neg, dotProduct_neg] at this
    exact (h r j (by omega)).mul_left _
theorem p_adic_valuation_bound_spectral_decomposition_core.over_morphism_component_properties (h : p_adic_valuation_bound_spectral_decomposition_core H μ s c g) (f : strict_weight_vanishing H (-μ) g') : p_adic_valuation_bound_spectral_decomposition_core H μ s c (g * g') := fun i j q => by
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun r _ => ?_
  by_cases e : g' r j = 0
  · rw [e, mul_zero]; exact dvd_zero _
  · have := mt (f r j) e
    rw [dotProduct_neg, dotProduct_neg] at this
    exact (h i r (by omega)).mul_right _
theorem p_adic_valuation_bound_spectral_decomposition_core.add (h : p_adic_valuation_bound_spectral_decomposition_core H μ s c g) (h' : p_adic_valuation_bound_spectral_decomposition_core H μ s c g') : p_adic_valuation_bound_spectral_decomposition_core H μ s c (g + g') := fun i j q => (h i j q).add (h' i j q)
theorem val_lt_one_iff_p_dvd (f : strict_weight_vanishing H (-μ) g) : p_adic_valuation_bound_spectral_decomposition_core H μ 1 c g := fun i j q => by
  rw [f i j (by simp only [dotProduct_neg]; omega)]; exact dvd_zero c
theorem p_adic_valuation_bound_spectral_decomposition_core.galois_equiv_iff (P : p_adic_complete_regular p A) (h : ∀ k, p_adic_valuation_bound_spectral_decomposition_core H μ 1 ((p : A) ^ k) g) : strict_weight_vanishing H (-μ) g := fun i j q => by
  have := P.2
  refine eq_zero_of_mem_all_powers (I := project_onto_lie_g p A) fun k => ?_
  rw [dotProduct_neg, dotProduct_neg] at q
  rw [Ideal.span_singleton_pow, mem_span_singleton]; exact h k i j (by omega)
theorem p_adic_valuation_bound_spectral_decomposition_core.weight_div_powers_implies_filtered_unit (P : p_adic_complete_regular p A) (h : ∀ k, p_adic_valuation_bound_spectral_decomposition_core H μ 1 ((p : A) ^ k) (g - 1)) : strict_weight_vanishing H (-μ) g :=
  sub_add_cancel g 1 ▸ p_adic_valuation_bound_spectral_decomposition_core.galois_equiv_iff P fun k => (h k).add (val_lt_one_iff_p_dvd (diagonal_satisfies_relation _))
theorem divisibility_preserved_by_d (d : jacobian_criterion_structure A) (h : (p : A) ^ k ∣ c) : (p : A) ^ k ∣ d c := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨d z, by rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]⟩
theorem divisibility_by_prime_coeffwise (f : A →+* B) (h : (p : A) ^ k ∣ c) : (p : B) ^ k ∣ f c := by simpa using map_dvd f h
theorem ex_filtered_and_weight_div (P : p_adic_complete_regular p A) (z : main_arithmetic_geometry_results H μ Λ Z) : strict_weight_vanishing H (-μ) (ex H Z) ∧ p_adic_valuation_bound_spectral_decomposition_core H μ 0 c (ex H Z - 1) := by
  have h : ∀ c, p_adic_valuation_bound_spectral_decomposition_core H μ 0 c (ad H.L A Z) := fun c i j q => by
    rw [show ad H.L A Z i j = 0 from by_contra fun e => by
      have : _ ⬝ᵥ μ = -1 := hypothesis_structure_nonzero_weights.lo z i j e
      rw [sub_dotProduct] at this; omega]
    exact dvd_zero c
  have h' : ∀ c, p_adic_valuation_bound_spectral_decomposition_core H μ 0 c (ex H Z - 1) := fun c => by
    rw [ex, add_assoc, add_sub_cancel_left, sq]
    exact (h c).add fun i j q => ((h c).over_morphism_component_properties (p_adic_valuation_bound_spectral_decomposition_core.galois_equiv_iff P fun _ i j q => h _ i j (by omega)) i j q).mul_left _
  exact ⟨p_adic_valuation_bound_spectral_decomposition_core.weight_div_powers_implies_filtered_unit P fun _ i j q => h' _ i j (by omega), h' c⟩
theorem derivation_image (ok : a.base_change_data p H μ Λ) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {u : sq_matrix n R} (hu : weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) u) (e : a.G = weight_condition_commute_frobenius p H μ R * u)
    (s0 : 0 ≤ s) (k : ℕ) (h : ∀ i, p_adic_valuation_bound_spectral_decomposition_core H μ s ((p : R) ^ k) (u.map (a.d i))) (i) : p_adic_valuation_bound_spectral_decomposition_core H μ s ((p : R) ^ k) (ad H.L R (a.A i)) := by
  induction k generalizing i with
  | zero => exact fun _ _ _ => (pow_zero (p : R)).symm ▸ one_dvd _
  | succ k ih =>
    have ih := ih fun i a b q => (pow_dvd_pow _ k.le_succ).trans (h i a b q)
    choose r hr using fun j => show (p : R) ∣ a.d i (a.φ (a.t j)) by
      obtain ⟨v, boolean_component_weight⟩ := mem_span_singleton.1 (ok.pad.2 (a.t j))
      rw [sub_eq_iff_eq_add.1 boolean_component_weight, map_add, Derivation.leibniz_pow, ← nsmul_eq_mul, map_nsmul, ← smul_add, nsmul_eq_mul]
      exact dvd_mul_right _ _
    have f := ok.flat i
    rw [e, almost_complex_lattice_automorphic.weight_decomposition_data.differential_matrix_data.derivation_matrix_product_levi, show (weight_condition_commute_frobenius p H μ R).map (a.d i) = 0 by ext; simp [weight_condition_commute_frobenius, diagonal_apply, apply_ite (a.d i)], zero_mul, zero_add,
      mul_assoc, ← mul_add, almost_complex_lattice_automorphic.weight_decomposition_data.ad_sum_linearity (x := a.φ), ← commutes_with_root_element hu, ← mul_assoc] at f
    simp only [hr, mul_smul, ← Finset.smul_sum, smul_mul_assoc (p : R) _ u] at f
    have hM := p_adic_valuation_bound_spectral_decomposition_core.over_morphism_component_properties (s := s) (g := ∑ j, r j • (ad H.L R (a.A j)).map a.φ) (fun b c q => by
      rw [Matrix.sum_apply]; exact Finset.dvd_sum fun j _ => (divisibility_by_prime_coeffwise a.φ (ih j b c q)).mul_left _) (tag_of.1 hu).2.2
    rw [← nonsing_inv_mul_cancel_left u (ad H.L R (a.A i)) (bounded_det_F hu)]
    refine .weight_div_mul_left (product_inverse_in_S (tag_of.1 hu).2.2 (bounded_det_F hu)) fun b c q => (dvd_add_right (h i b c q)).1 ?_
    have f := congrFun (congrFun f b) c
    have := abs_le.1 (w b)
    rw [weight_condition_commute_frobenius, diagonal_mul, mul_diagonal, show (1 - H.wt c ⬝ᵥ μ).toNat = (H.wt b ⬝ᵥ μ - H.wt c ⬝ᵥ μ).toNat + (1 - H.wt b ⬝ᵥ μ).toNat by
      omega, pow_add, ← mul_assoc, mul_comm] at f
    rw [← Matrix.add_apply, (ok.pad.1.1.pow _).2 f, pow_succ']
    exact (mul_dvd_mul_left _ (hM b c q)).mul_right _
theorem derivation_orbit_set (f : ∀ i, strict_weight_vanishing H (-μ) (ad H.L R (a.A i))) (h : ∀ i, p_adic_valuation_bound_spectral_decomposition_core H μ s ((p : R) ^ k) (ad H.L R (a.A i))) (w) :
    (strict_weight_vanishing H (-μ) (cons_vector H a w) ∧ ∀ d : jacobian_criterion_structure R, p_adic_valuation_bound_spectral_decomposition_core H μ s ((p : R) ^ k) ((cons_vector H a w).map d)) ∧
      (w ≠ [] → p_adic_valuation_bound_spectral_decomposition_core H μ s ((p : R) ^ k) (cons_vector H a w)) := by
  induction w with
  | nil => exact ⟨⟨diagonal_satisfies_relation _, fun d => by rw [cons_vector, map_one_is_zero]; exact fun _ _ _ => dvd_zero _⟩, fun c => (c rfl).elim⟩
  | cons i w ih =>
    have z := (ih.1.2 (a.d i)).add (.weight_div_mul_left ih.1.1 (h i))
    exact ⟨⟨fun b c q => by rw [cons_vector, Matrix.add_apply, Matrix.map_apply, ih.1.1 b c q, map_zero, relation_mul_limit_integral_valuation ih.1.1 (f i) b c q, add_zero],
      fun d b c q => divisibility_preserved_by_d d (z b c q)⟩, fun _ => z⟩
theorem divisibility_of_Y_minus_one (t : weight_decomposition_data H a (project_onto_lie_g p A) x x' Y) (h : ∀ w ≠ [], p_adic_valuation_bound_spectral_decomposition_core H μ s ((p : R) ^ k) (cons_vector H a w)) : p_adic_valuation_bound_spectral_decomposition_core H μ s ((p : A) ^ k) (Y - 1) := by
  intro i j e
  obtain ⟨q, q_bracket_bound, pm_identity⟩ := t.2
  obtain ⟨M, u, v⟩ := ((pm_identity k).and (Filter.eventually_gt_atTop 0)).exists
  have u := u i j
  rw [Ideal.span_singleton_pow, mem_span_singleton, ← Finset.add_sum_erase _ _ (a := 0) (by simp [v]), show q 0 = 1 by simpa using q_bracket_bound 0,
    show ((List.finRange m).flatMap fun i => List.replicate ((0 : Fin m → ℕ) i) i) = [] by simp, cons_vector,
    Matrix.map_one _ (map_zero x) (map_one x), one_smul, ← sub_sub, Matrix.sub_apply, Matrix.sum_apply] at u
  exact (dvd_sub_left (Finset.dvd_sum fun J left_kernel_of_one_minus_eps => (divisibility_by_prime_coeffwise x (h _ (fun c => Finset.ne_of_mem_erase left_kernel_of_one_minus_eps (funext fun r =>
    List.replicate_eq_nil_iff r |>.1 (List.flatMap_eq_nil_iff.1 c r (List.mem_finRange r)))) i j e)).mul_left _)).1 u
theorem block_diagonal_map_mul (h : has_relatively_compact_range p k g 1) (h' : has_relatively_compact_range p k g' 1) : has_relatively_compact_range p k (g * g') 1 := fun i j => by
  rw [← sub_add_sub_cancel _ (1 * g'), ← sub_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  exact add_mem (sum_mem fun r _ => Ideal.mul_mem_right _ _ (h i r)) (h' i j)
theorem map_preserves_congruence_witt_vector_factorization (h : has_relatively_compact_range p k g 1) (f : A →+* B) : has_relatively_compact_range p k (g.map f) 1 := fun i j => by
  rw [← Matrix.map_one f (map_zero f) (map_one f), ← Matrix.map_sub _ (map_sub f)]
  exact mem_span_singleton.2 (divisibility_by_prime_coeffwise f (mem_span_singleton.1 (h i j)))
theorem neg_preserves_membership (z : main_arithmetic_geometry_results H μ Λ Z) : main_arithmetic_geometry_results H μ Λ (-Z) := fun i e => z i (neg_ne_zero.1 e)
theorem smul_preserves_membership (z : main_arithmetic_geometry_results H μ Λ Z) (c : A) : main_arithmetic_geometry_results H μ Λ (c • Z) := fun i e => z i (right_ne_zero_of_mul e)
theorem hensel_lift_structure.factorization_existence_witt_vector_factorization (K : hensel_lift_structure p H μ) (ok : a.base_change_data p H μ ⊤) (P : p_adic_complete_regular p A) (s : weight_data_structure_analytic_structural_axioms p H μ k a.G) (f : is_eisenstein_conjugate p H a φ x G) :
    ∃ Z u, main_arithmetic_geometry_results H μ ⊤ Z ∧ weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) u ∧ has_relatively_compact_range p k u 1 ∧ G = weight_condition_commute_frobenius p H μ A * ex H Z * u := by
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := s
  obtain ⟨Y, t, rfl⟩ := f
  have E := K.h_mu_property P
  have c1 := fun k => derivation_image ok E.w u1 triple_product_of_t_minus_one_is_zero zero_le_one k fun i => val_lt_one_iff_p_dvd fun b c q =>
    (congrArg (a.d i) ((tag_of.1 u1).2.2 b c q)).trans (map_zero _)
  have f := fun i => p_adic_valuation_bound_spectral_decomposition_core.galois_equiv_iff ok.pad.1 (c1 · i)
  have y0_in_domain_X := divisibility_of_Y_minus_one t fun w => (derivation_orbit_set f (derivation_image ok E.w u1 triple_product_of_t_minus_one_is_zero le_rfl k fun i b c _ => by
    rw [← sub_zero (u.map _), ← map_one_is_zero (a.d i), ← Matrix.map_sub _ (map_sub _)]
    exact divisibility_preserved_by_d (a.d i) (mem_span_singleton.1 (double_submodule_via_product b c))) w).2
  obtain ⟨y2, h_zero_set_cover⟩ := K.implies_conditions ok P t
  obtain ⟨Z, ⟨z, integer_matrix_one⟩, -⟩ := E.unique_Z_mod_pi_exists P.1 (twisted_discriminant P) y2 (almost_complex_lattice_automorphic.weight_decomposition_data.low h_zero_set_cover)
  obtain ⟨e1, e0⟩ := ex_filtered_and_weight_div P (smul_preserves_membership z p)
  have hm := tag_of.2 ⟨bounded_mul_F y2 (E.ex_mul_vec_eq_id (smul_preserves_membership z p)), integer_matrix_one, relation_mul_limit_integral_valuation (p_adic_valuation_bound_spectral_decomposition_core.weight_div_powers_implies_filtered_unit P fun k => divisibility_of_Y_minus_one t fun w => (derivation_orbit_set f (c1 k) w).2) e1⟩
  have m1 := (y0_in_domain_X.over_morphism_component_properties e1).add e0
  have double_poly_map : Y * ex H ((p : A) • Z) * ex H ((p : A) • -Z) = Y := by
    rw [mul_assoc, ← E.exp_addition_formula (smul_preserves_membership z p) (smul_preserves_membership (neg_preserves_membership z) p), smul_neg, add_neg_cancel, hypothesis_structure_nonzero_weights.complex_exponential_at_zero_equals_one, mul_one]
  rw [sub_mul, one_mul, sub_add_sub_cancel] at m1
  generalize Y * ex H ((p : A) • Z) = v at integer_matrix_one hm m1 double_poly_map
  refine ⟨_, _, E.triple_mul_closure (tag_of.1 hm).1 (tag_of.1 hm).2.2 (neg_preserves_membership z), bounded_mul_F hm (map_weight_support_and_adic_conditions_3 u1 x), block_diagonal_map_mul (fun i j => ?_) (map_preserves_congruence_witt_vector_factorization double_submodule_via_product x), ?_⟩
  · obtain q | q := lt_or_ge (H.wt i ⬝ᵥ μ) (H.wt j ⬝ᵥ μ)
    · rw [Matrix.sub_apply, integer_matrix_one i j q, show (1 : sq_matrix n A) i j = 0 from diagonal_satisfies_relation _ i j q, sub_zero]; exact zero_mem _
    · exact mem_span_singleton.2 (m1 i j (by omega))
  · rw [triple_product_of_t_minus_one_is_zero, Matrix.map_mul, map_weight_support_and_adic_conditions_4, ← mul_assoc, ← mul_assoc, mul_assoc _ _ v, ← ad_eq_implies_ex_eq (hm.1.2 _), ← mul_assoc, ← commutes_with_root_element hm,
      mul_assoc v, E.mul_ex_right (neg_preserves_membership z), ← mul_assoc, double_poly_map]
theorem combined_weight_relation (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : p_adic_field_data p H ⊤ (2 * N) (diagonal_twist p H μ N ν A) := by
  have b : ∀ i, -(2 * N) ≤ H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ∧ _ := fun i => abs_le.1 (by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, two_mul]
    refine (abs_add_le _ _).trans (add_le_add (h i) ?_)
    rw [abs_mul, Nat.abs_cast]; exact mul_le_of_le_one_right (Int.natCast_nonneg N) (w i))
  refine ⟨fun x => ?_, ⟨diagonal fun i => (p : A) ^ (2 * N + H.wt i ⬝ᵥ (ν + (N : ℤ) • μ)).toNat, ?_⟩, fun _ _ _ => trivial⟩
  · rw [diagonal_twist, ← smul_mul_assoc, ← diagonal_smul]
    refine diag_weight_shift (μ := ν + (N : ℤ) • μ) _ _ _ (fun q i j e => ?_) x
    have := b q; have := b i; have := b j
    rw [Pi.smul_apply, smul_eq_mul, ← pow_add, ← pow_add]; congr 1; omega
  · rw [diagonal_twist, diagonal_mul_diagonal, smul_one_eq_diagonal]
    refine congrArg _ (funext fun i => ?_)
    have := b i
    rw [← pow_add]; congr 1; omega
theorem commutation_implies_trivial_admissibility (r : IsRegular (p : A)) (U : p_adic_field_data p H Λ N Γ) (h : weight_condition_and_lattice_diff H Λ' g) (e : g' * Γ = Γ * g) : weight_condition_and_lattice_diff H ⊤ g' := by
  obtain ⟨Γ', q⟩ := U.2.1
  refine property_z_monotone_in_R ⟨(isUnit_iff_isUnit_det _).2 (((regular_det_of_regular_p r U).2 (show g'.det * _ = g.det * _ by
    rw [← det_mul, e, det_mul, mul_comm])).symm ▸ bounded_det_F h), fun y => regular_scalar_cancellation (r.pow (2 * N)) (right_cancel_invertible_matrix (r.pow _) q ?_)⟩
  rw [← mul_smul_comm, ← smul_mul_assoc, ← L.ad_smul_linear_bilinear_symplectic_bounds, ← L.ad_smul_linear_bilinear_symplectic_bounds, ← mulVec_smul, ← one_mulVec y, ← smul_mulVec, ← q,
    ← mulVec_mulVec, mul_assoc, ← U.1, mul_assoc, e, mulVec_mulVec _ g', e, ← mulVec_mulVec, ← mul_assoc, ← U.1, mul_smul_comm,
    ← mul_assoc, e, mul_assoc, h.1.2, smul_mul_assoc, mul_assoc]
theorem hensel_lift_structure.lift_and_factorization (K : hensel_lift_structure p H μ) (ok : a.base_change_data p H μ ⊤) (P : p_adic_complete_regular p A) (s : weight_data_structure_analytic_structural_axioms p H μ k a.G) (f : is_eisenstein_conjugate p H a φ x G) (q : 4 * N < k)
    (P' : p_adic_complete_regular p W) {σ : W →+* W} {j : W →+* A} (e : φ.comp j = j.comp σ) {Γ} (h : Γ ∈ lattice_relation_data p H μ σ N) :
    p_adic_field_data p H ⊤ (2 * N) (Γ.map j) ∧ ∃ G', index_type_third_coproduct p H μ ⊤ G' ∧ commutes_with_all_tovs φ G G' (Γ.map j) := by
  obtain ⟨Z, u, z, u1, double_submodule_via_product, rfl⟩ := K.factorization_existence_witt_vector_factorization ok P s f
  obtain ⟨ν, g, ⟨v, v'⟩, h, rfl⟩ := h
  have E := K.h_mu_property P
  have good_dim : ∀ {B : Type} [CommRing B] (j : W →+* B), (diagonal_twist p H μ N ν W * g).map j = diagonal_twist p H μ N ν B * g.map j := fun j => by
    rw [Matrix.map_mul, diagonal_twist, diagonal_map (map_zero j)]; simp only [map_pow, map_natCast, diagonal_twist]
  have v := map_weight_support_and_adic_conditions_3 (K.to_onnf_abbrev P' v) j
  simp only [commutes_with_all_tovs]
  rw [show (Matrix.map _ j).map φ = (Matrix.map _ σ).map j from congrArg (fun f : W →+* A => Matrix.map _ f) e, good_dim σ, v', good_dim j]
  have U : p_adic_field_data p H ⊤ (2 * N) _ := additive_weight_support_and_adic_conditions (combined_weight_relation E.w h) (zero_case_weight_support_and_adic_conditions (tag_of.1 v).1)
  have c : weight_condition_commute_frobenius p H μ A * (diagonal_twist p H μ N ν A * g.map j) = diagonal_twist p H μ N ν A * g.map j * weight_condition_commute_frobenius p H μ A := by
    rw [mul_assoc, commutes_with_root_element v, ← mul_assoc, ← mul_assoc]; exact congrArg (· * _) (commute_diagonal _ _)
  choose Z' one_point_weighted_sum_probabilistic_independence_bounds using fun i => show (p : A) ^ (2 * N) ∣ ((diagonal_twist p H μ N ν A * g.map j) *ᵥ Z) i by
    rw [← mulVec_mulVec, diagonal_twist, mulVec_diagonal]
    by_cases o : (g.map j *ᵥ Z) i = 0
    · rw [o, mul_zero]; exact dvd_zero _
    have := abs_le.1 (h i)
    rw [dotProduct_add, dotProduct_smul, (E.triple_mul_closure (tag_of.1 v).1 (tag_of.1 v).2.2 z i o).1, smul_eq_mul]
    exact (pow_dvd_pow _ (by omega)).mul_right _
  generalize diagonal_twist p H μ N ν A * g.map j = Γ at U c one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨Γ', e⟩ := U.2.1
  choose M hM using fun i j => mem_span_singleton.1 (double_submodule_via_product i j)
  have e' : Γ' * Γ = _ := (isRegular_of_isLeftRegular_det (regular_det_of_regular_p P.1 U).1).1 (show Γ * _ = Γ * (p : A) ^ (2 * (2 * N)) • 1 by
    rw [← mul_assoc, e, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
  have e1 : ex H Z' * (1 + (p : A) ^ (k - 2 * (2 * N)) • (Γ * of M * Γ')) * Γ = Γ * (ex H Z * u) := by
    rw [← mul_assoc Γ (ex H Z), ad_eq_implies_ex_eq (Z' := Z') (regular_scalar_cancellation (P.1.pow (2 * N)) (by
      rw [U.1, show Γ *ᵥ Z = (p : A) ^ (2 * N) • Z' from funext one_point_weighted_sum_probabilistic_independence_bounds, L.ad_smul_linear_bilinear_symplectic_bounds, smul_mul_assoc])), mul_assoc, mul_assoc (ex H Z'),
      sub_eq_iff_eq_add'.1 (show u - 1 = (p : A) ^ k • of M from Matrix.ext hM), add_mul, mul_add Γ, smul_mul_assoc, mul_assoc _ Γ', e',
      mul_smul_comm, smul_smul, ← pow_add, Nat.sub_add_cancel (by omega), mul_smul_comm, one_mul, mul_one, mul_one]
  exact ⟨U, _, ⟨_, commutation_implies_trivial_admissibility P.1 U (bounded_mul_F (E.ex_mul_vec_eq_id z) (tag_of.1 u1).1) e1, rfl⟩, by
    rw [mul_assoc, e1, ← mul_assoc, c, mul_assoc, mul_assoc]⟩

theorem factorization_and_lifting_existence : existence_of_factorization_and_lifting := hensel_lift_induction_scheme fun _ _ _ _ _ _ _ K _ _ _ _ _ _ _ _ _ _ w p_lifts_to_ring _ I _ _ _ _ _ P h_conj_witness_2 f =>
  ⟨K.factorization_existence_witt_vector_factorization I.ok.1 P I.ok.2.2 f, fun _ q _ h => have := P.2
    (K.lift_and_factorization I.ok.1 P I.ok.2.2 f q w.2.1 (teichmuller_unique_hausdorff (mem_span_singleton_self _) (exists_pth_power_mod_p w) (lift_ring_homomorphism_compat h_conj_witness_2 p_lifts_to_ring)) h).2⟩

end almost_complex_lattice_automorphic.pade_approximation_main.matrix_determinant_diophantine_approximation
