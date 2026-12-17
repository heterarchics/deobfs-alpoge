import Proofs.integral_extension_automorphism_2
import Proofs.adic_fixed_point_matrix

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
open Matrix data_bundle_almost_complex_lattice_automorphic K filtration_structure_filtration_weight_decomposition IsLocalRing
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data Over has_good_index)
open frobenius_lift_framework (map_int_to_rat)

abbrev prime_property_type := ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime], p_adic_data_structure D C p → Prop
abbrev set_indicator_representation (P : prime_property_type) : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => P e
theorem set_indicator_representation.tower_le_prod {P Q : prime_property_type} (a : set_indicator_representation P) (b : set_indicator_representation Q) : set_indicator_representation fun e => P e ∧ Q e := fun D C g s =>
  let ⟨c, h, u⟩ := a D C g s; let ⟨c', _, v⟩ := b D C g s
  ⟨c + c', by omega, fun p _ e t l => ⟨u p e t (by omega), v p e t (by omega)⟩⟩
theorem set_indicator_representation.mono {P Q : prime_property_type} (a : set_indicator_representation P) (h : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] (e : p_adic_data_structure D C p), P e → Q e) : set_indicator_representation Q :=
  fun D C g s => let ⟨c, h0, u⟩ := a D C g s; ⟨c, h0, fun p _ e t l => h e (u p e t l)⟩
theorem primes_exceed_three : set_indicator_representation fun {_ _ p _} _ => 3 < p := fun _ _ _ _ => ⟨3, three_pos, fun _ _ _ _ l => l⟩
section
variable {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B] {I J : Ideal A} {x y z : R →+* A}
theorem reflexivity_of_relation : cell_lifting_data I x x := fun f => (sub_self (x f)).symm ▸ I.zero_mem
theorem congruent_symm (h : cell_lifting_data I x y) : cell_lifting_data I y x := fun f => neg_sub (y f) (x f) ▸ I.neg_mem (h f)
theorem congruent_trans (h : cell_lifting_data I x y) (k : cell_lifting_data I y z) : cell_lifting_data I x z := fun f => sub_add_sub_cancel (z f) (y f) (x f) ▸ I.add_mem (k f) (h f)
theorem relation_respects_composition (h : cell_lifting_data I x y) (η : R' →+* R) : cell_lifting_data I (x.comp η) (y.comp η) := fun f => h (η f)
theorem relation_respects_ideal_map (h : cell_lifting_data I x y) (β : A →+* B) {J : Ideal B} (l : I ≤ J.comap β) : cell_lifting_data J (β.comp x) (β.comp y) := fun f =>
  map_sub β (y f) (x f) ▸ l (h f)
theorem span_le_comap_of_mem {a : A} (β : A →+* B) {J : Ideal B} (h : β a ∈ J) : Ideal.span {a} ≤ J.comap β := (Ideal.span_singleton_le_iff_mem _).2 h
theorem span_natCast_le_comap {p : ℕ} (β : A →+* B) : Ideal.span {(p : A)} ≤ (Ideal.span {(p : B)}).comap β :=
  span_le_comap_of_mem β (map_natCast β p ▸ Ideal.mem_span_singleton_self _)
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ}
theorem max_bound_bounded_arithmetic_instances_3_2 (e : Loc p) (a : e.w.V) : a ∈ maximalIdeal e.w.V ↔ e.v.ν a.1 < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← not_le, not_iff_not]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, h⟩ := h.exists_right_inv
    have := congrArg (fun z : e.w.V => e.v.ν z.1) h
    simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
    exact this ▸ mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.valuation_power_set_bound _).1 u.2)
  · exact .of_mul_eq_one ⟨a.1⁻¹, (e.valuation_power_set_bound _).2 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)⟩
      (Subtype.ext (mul_inv_cancel₀ (e.v.ν.pos_iff.1 (one_pos.trans_le h))))
theorem wt_mu_dot_product_bound (s : approx_condition_A) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega
theorem is_unit_iff_eval_eq (s : approx_condition_A) {A : Type} [CommRing A] {g : sq_matrix s.s.N A} : matrix_degree_bounded.strict_weight_vanishing g ↔ strict_weight_vanishing s.H s.μ g := forall₂_congr fun i j =>
  imp_congr_left (by have := s.hH.2.2 i; have := s.hH.2.2 j; rw [Fin.lt_def]; omega)
theorem local_inclusion_map_is_injective_graded_algebra_evaluation_complex (e : Loc p) : Function.Injective e.ι := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun v : e.w.V => v.1) h))
theorem C_map_subtype_commutes (e : Loc p) (k : sq_matrix e.s.N e.W) : e.C (k.map e.W.subtype) = (k.map e.ι).map e.w.V.subtype := rfl
theorem degree_bound_smul (e : Loc p) (g h : sq_matrix e.s.N e.K) : e.C (g * h) = e.C g * e.C h := Matrix.map_mul
theorem map_subtype_map_commutes (e : Loc p) (k : sq_matrix e.s.N e.W) : (k.map e.sigma_on_W).map e.W.subtype = (k.map e.W.subtype).map e.σ := rfl
variable {L L' M d d' : ℕ} {α β : sq_matrix D.n ℚ} {y y' : vec_2 D.n ℝ} {γ : gl_int D.n}
theorem approximation_from_convergence {v : matrix_degree_bounded.transcendental_witness p} {j} (h : has_good_index v 𝒞 y) : matrix_degree_bounded.multiplicative_submultiplicative v 𝒞 M j y y := let ⟨i, c⟩ := h; ⟨i, c, c, fun _ _ _ => by simp⟩
theorem approximation_symm {v : matrix_degree_bounded.transcendental_witness p} {j} (h : matrix_degree_bounded.multiplicative_submultiplicative v 𝒞 M j y y') : matrix_degree_bounded.multiplicative_submultiplicative v 𝒞 M j y' y :=
  let ⟨i, a, b, c⟩ := h; ⟨i, b, a, fun f u w => (Valuation.map_sub_swap _ _ _).trans_lt (c f u w)⟩
theorem height_inv_le {s : matrix_degree_bounded.CoefficientData} {E} (h : matrix_degree_bounded.Frame s y E) : ∃ S : Matrix (Fin D.n) (Fin s.N) ℂ, E * S = 1 := by
  obtain ⟨g, k⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq (h.1.trans (by simp)))
  exact ⟨LinearMap.toMatrix' g, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', toLin'_one]; exact k)⟩
theorem unit_mul_inv_eq_one_sieve_and_relation_foundation (h : multiplier_structure D D d α) : le_pow_base_bound α * le_pow_base_bound α⁻¹ = 1 := by rw [← mul_integral_extension_automorphism_4, right_inv_2 h, one_integral_extension_automorphism]
theorem norm_of_unit_mul_inv_eq_one (h : multiplier_structure D D d α) : le_pow_base_bound α⁻¹ * le_pow_base_bound α = 1 := mul_eq_one_comm.1 (unit_mul_inv_eq_one_sieve_and_relation_foundation h)
theorem right_cancel_mul_unit {m : ℕ} {E E' : Matrix (Fin m) (Fin D.n) ℂ} (h : multiplier_structure D D d α) (k : E * le_pow_base_bound α = E' * le_pow_base_bound α) : E = E' := by
  simpa only [Matrix.mul_assoc, unit_mul_inv_eq_one_sieve_and_relation_foundation h, Matrix.mul_one] using congrArg (fun M : Matrix (Fin m) (Fin D.n) ℂ => M * le_pow_base_bound α⁻¹) k
theorem inv_apply_apply_eq_id (h : multiplier_structure D D d α) : transpose_2 α⁻¹ (transpose_2 α y) = y := by rw [← hom_composition_action, left_inv_2 h, hom_identity_action]
theorem relation_multiplicative_in_degree (h : multiplier_structure D D d α) (k : 0 < d') : multiplier_structure D D (d * d') α := mul_one α ▸ mul_integral_extension_automorphism_3 h (norm_one_is_unit k)
theorem hom_commutes_with_action_sieve_and_relation_foundation (h : D.Hom D α) : le_pow_base_bound α * D.embed_right_real y = D.embed_right_real (transpose_2 α y) * le_pow_base_bound α := by
  have k : ∀ v, le_pow_base_bound α * ad D.L ℂ v = ad D.L ℂ (le_pow_base_bound α *ᵥ v) * le_pow_base_bound α := fun v => by
    have a : ∀ x : vec_2 D.n ℚ, le_pow_base_bound (ad D.L ℚ x) = ad D.L ℂ fun i => x i := fun x => by ext; simp [ad, Matrix.sum_apply]
    conv_lhs => rw [pi_eq_sum_univ' v]
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp only [mulVec_sum, L.ad_finset_sum, mulVec_smul, L.ad_smul_linear_bilinear_symplectic_bounds, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg le_pow_base_bound (h.1 (Pi.single i 1))
    rw [mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, a, a] at this
    convert this using 3 <;> ext j <;> simp [Pi.single_apply, apply_ite]
  rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, k]
  congr 2; ext i; simp [unit_conjugate, transpose_2, mulVec, dotProduct]
theorem frame_scalar_transfer (s : approx_condition_A) {E E'} {Γ : sq_matrix s.s.N ℂ} {c : ℂ} (f : matrix_degree_bounded.Frame s.s y E) (f' : matrix_degree_bounded.Frame s.s (transpose_2 α y) E') (h : D.Hom D α)
    (k : c • (E' * le_pow_base_bound α) = Γ * E) : matrix_degree_bounded.strict_weight_vanishing Γ := by
  obtain ⟨S, hS⟩ := height_inv_le f
  obtain ⟨S', hS'⟩ := height_inv_le f'
  let Q : sq_matrix s.s.N ℂ → sq_matrix s.s.N ℂ := fun J => (2 : ℂ)⁻¹ • (Complex.I • J - J ^ 2)
  have iterated_power_tower_bounded_height_finiteness : ∀ {m : ℕ} (W : Matrix (Fin s.s.N) (Fin m) ℂ) (A : sq_matrix m ℂ) B, W * A = B * W →
      W * ((2 : ℂ)⁻¹ • (Complex.I • A - A ^ 2)) = Q B * W := fun W A B t => by
    simp only [Q, pow_two, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, t]
    rw [Matrix.mul_assoc B W, t, Matrix.mul_assoc]
  have row : ∀ {y E}, matrix_degree_bounded.Frame s.s y E → ∀ a b, (s.s.w a ≠ 2 → Q (-ad s.s.L ℂ (E *ᵥ unit_conjugate y)) a b = 0) ∧
      (s.s.w a = 0 → (1 - Q (ad s.s.L ℂ (E *ᵥ unit_conjugate y))) a b = 0) := fun {y E} f a b => by
    obtain ⟨S, hS⟩ := height_inv_le f
    have z : ∀ X : sq_matrix s.s.N ℂ, (X * E) a = 0 → X a b = 0 := fun X t => by
      rw [← mul_one X, ← hS, ← Matrix.mul_assoc, mul_apply, t]; simp
    refine ⟨fun t => z _ ?_, fun t => z _ ?_⟩
    · rw [← iterated_power_tower_bounded_height_finiteness E (-D.embed_right_real y) _ (by rw [Matrix.mul_neg, Matrix.neg_mul]; exact congrArg _ (f.2.1 _))]
      refine (congrArg (E a ᵥ* ·) ?_).trans ((f.2.2.2.2 a).1 t)
      simp only [filter_add_step, smul_neg, neg_sq, ← neg_add']
    · rw [Matrix.sub_mul, ← iterated_power_tower_bounded_height_finiteness E (D.embed_right_real y) _ (f.2.1 _), Matrix.one_mul]
      exact sub_eq_zero.2 ((f.2.2.2.2 a).2 t).symm
  set J := ad s.s.L ℂ (E *ᵥ unit_conjugate y)
  set J' := ad s.s.L ℂ (E' *ᵥ unit_conjugate (transpose_2 α y))
  have i : Γ * J = J' * Γ := by
    rw [← mul_one (Γ * J), ← mul_one (J' * Γ), ← hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Γ, ← f.2.1,
      Matrix.mul_assoc J', ← Matrix.mul_assoc Γ, ← k, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc E', ← Matrix.mul_assoc J',
      ← f'.2.1, Matrix.mul_assoc E']
    exact congrArg (fun X => (c • (E' * X)) * S) (hom_commutes_with_action_sieve_and_relation_foundation h)
  have u : IsUnit (transpose_relation s.s.L ℂ).det := by
    have t : ∀ (S : Type) [CommRing S], (transpose_relation s.s.L S).det = ((transpose_relation s.s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (transpose_relation s.s.L ℤ)).symm
    have := s.hH.1.transpose_relation
    rw [s.hH.2.1, t] at this
    exact t ℂ ▸ Ne.isUnit (by exact_mod_cast this)
  have g : ∀ a b, (s.s.w a : ℕ) + s.s.w b ≠ 2 → transpose_relation s.s.L ℂ a b = 0 := fun a b t => Int.cast_eq_zero.2
    (Finset.sum_eq_zero fun i _ => Matrix.mul_apply.trans <| Finset.sum_eq_zero fun j _ => by_contra fun z => by
      have := s.s.to_onnf_abbrev _ _ _ (left_ne_zero_of_mul z); have := s.s.to_onnf_abbrev _ _ _ (right_ne_zero_of_mul z); omega)
  have du : ∀ x, transpose_relation s.s.L ℂ * Q (ad s.s.L ℂ x) = (Q (-ad s.s.L ℂ x))ᵀ * transpose_relation s.s.L ℂ := fun x => by
    rw [iterated_power_tower_bounded_height_finiteness _ _ (-ad s.s.L ℂ x)ᵀ (by rw [transpose_neg, neg_mul, L.ad_transpose_anti_commute, neg_neg])]
    simp [Q, transpose_pow]
  have col : ∀ (X Y : sq_matrix s.s.N ℂ) b, transpose_relation s.s.L ℂ * X = Yᵀ * transpose_relation s.s.L ℂ → (∀ a u, (s.s.w a : ℕ) + s.s.w b = 2 → Y a u = 0) →
      ∀ a, (Γ * X) a b = 0 := fun X Y b t z a => by
    rw [← nonsing_inv_mul_cancel_left _ X u, t, ← Matrix.mul_assoc, mul_apply]
    exact Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (Matrix.mul_apply.trans <| Finset.sum_eq_zero fun a _ => (em _).elim
      (fun t => mul_eq_zero_of_left (z a u t) _) fun t => mul_eq_zero_of_right _ (g a b t))
  have rho_of_Dw : ∀ (X : sq_matrix s.s.N ℂ) a b, (∀ u, X a u = 0) → (X * Γ) a b = 0 := fun X a b t => by simp [mul_apply, t]
  intro a b t
  rw [Fin.lt_def] at t
  have := (s.s.w b).2
  by_cases z : s.s.w a = 0
  · have h1 := col _ _ b (du _) (fun a u t => (row f a u).1 fun z => by rw [z] at t; omega) a
    have h2 := rho_of_Dw _ a b fun u => (row f' a u).2 z
    rwa [sub_mul, one_mul, ← iterated_power_tower_bounded_height_finiteness Γ J J' i, Matrix.sub_apply, h1, sub_zero] at h2
  · have z' : (s.s.w a : ℕ) ≠ 0 := fun t => z (Fin.ext t)
    have h1 := col (1 - Q (-J)) (1 - Q J) b (by
      have := du (-(E *ᵥ unit_conjugate y)); rw [L.ad_negation_simultaneous_diagonalization_lie, neg_neg] at this
      rw [mul_sub, this, transpose_sub, sub_mul, mul_one, transpose_one, one_mul])
      (fun a u t => (row f a u).2 (Fin.ext (by show _ = 0; omega))) a
    have h2 := rho_of_Dw _ a b fun u => (row f' a u).1 fun z => by rw [z] at t; omega
    rwa [mul_sub, mul_one, iterated_power_tower_bounded_height_finiteness Γ (-J) (-J') (by rw [mul_neg, neg_mul, i]), Matrix.sub_apply, h2, sub_zero] at h1
variable [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {a : refined_local_solution_data e.w 𝒞 e.s L} {b : refined_local_solution_data e.w 𝒞 e.s L'} {x x' : a.R →+* e.w.V} {E E' : symplectic_change_of_basis e}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {P Q T : triplet_structure e}
theorem coprime_implies_positive_sieve_and_relation_foundation (h : M.Coprime p) : 0 < M := Nat.pos_of_ne_zero fun z => (hasDerivAt_product_scaled (p := p)).ne_one (by simpa [z] using h)
theorem p_power_coprime_condition {j : ℕ} (h : multiplier_structure D D (d * p ^ j) α) (c : d.Coprime p) (u : ∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 (semiconj_map p α)) (u' : ∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 (semiconj_map p α⁻¹)) :
    multiplier_structure D D (p ^ j) α := by
  have k : ∀ α : sq_matrix D.n ℚ, (∃ A, map_int_to_rat A = ((d * p ^ j : ℕ) : ℚ) • α) → (∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 (semiconj_map p α)) → ∃ A, map_int_to_rat A = ((p ^ j : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ i => den_one_iff_int_mul.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
    by_cases z : l = p
    · have e' : (p ^ j : ℕ) * α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast (coprime_implies_positive_sieve_and_relation_foundation c).ne'), mul_comm, ← mul_assoc]
        exact_mod_cast (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · refine norm_le_one_denominator_coprime (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
      rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]
      exact mul_le_one₀ (nat_le_pow_T _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := iff_integral_extension_automorphism.1 h
  exact iff_integral_extension_automorphism.2 ⟨pow_pos hasDerivAt_product_scaled.pos j, h1, h2, h3, k _ h4 u, k _ h5 u'⟩
theorem membership_divisibility_monotone {k} (h : k ∈ unit_approximation_set D p L) (l : M ∣ L) : k ∈ unit_approximation_set D p M :=
  ⟨h.1, equiv_iff_valuation.2 fun q => (equiv_iff_valuation.1 h.2.1 q).mono (norm_monotone_divisibility q l), h.2.2⟩
theorem gamma_map_in_sieve_and_relation_foundation (h : γ ∈ D.tag_of M) : semiconj_map p (int_vec_to_rat γ) ∈ unit_approximation_set D p M :=
  ⟨alpha_construction_in_target_set (unit_for h), embed_det_is_unit h hasDerivAt_product_scaled, integral_iff_unit_everywhere.2 fun _ => by rw [det_inv_eq_inv_det (unit_for h), is_unit_inverse]; exact base_element_satisfies_condition _⟩
theorem valuation_implies (h : a.is_pull_family x y E) : has_good_index e.w 𝒞 y := (a.fr _ _ _ h).1
theorem relation_implies_domain_membership (h : a.is_pull_family x y E) : y ∈ D.X := (valuation_implies h).elim fun _ c => c.1
theorem lift_factorization_existence (h : a.is_pull_family x y E) {A B : sq_matrix e.s.N ℂ} (k : A * E = B * E) : A = B := by
  obtain ⟨S, t⟩ := height_inv_le (a.fr _ _ _ h).2.1
  simpa only [Matrix.mul_assoc, t, Matrix.mul_one] using congrArg (fun M : symplectic_change_of_basis e => M * S) k
theorem equiv_under_restriction (h : a.is_pull_family x y E) : a.is_pull_family x y' E' ↔ ∃ γ ∈ D.tag_of L, y' = transpose_2 (int_vec_to_rat γ) y ∧ E' * le_pow_base_bound (int_vec_to_rat γ) = E := by
  simp only [hom_group_action_equiv, eq_int_cast_map]; exact (a.fr _ _ _ h).2.2 y' E'
theorem relation_gamma_twist (u : γ ∈ D.tag_of L) (h : a.is_pull_family x (transpose_2 (int_vec_to_rat γ) y) E) : a.is_pull_family x y (E * le_pow_base_bound (int_vec_to_rat γ)) := (equiv_under_restriction h).2 ⟨γ⁻¹, inv_mem u, by
  rw [← is_unit_inverse, inv_apply_apply_eq_id (unit_for u)], by rw [← is_unit_inverse, Matrix.mul_assoc, unit_mul_inv_eq_one_sieve_and_relation_foundation (unit_for u), Matrix.mul_one]⟩
theorem valuation_congruence_equivalence : (∀ f, e.w.V.valuation (x f - x' f : ℂ) < 1) ↔ cell_lifting_data (maximalIdeal _) x' x :=
  forall_congr' fun f => (e.w.V.valuation_lt_one_iff (x f - x' f)).symm
theorem p_adic_norm_bound (h : a.is_pull_family x y E) (s : matrix_degree_bounded.multiplicative_submultiplicative e.w 𝒞 L 0 y y') : ∃! x', (∃ E', a.is_pull_family x' y' E') ∧ cell_lifting_data (maximalIdeal _) x' x := by
  simpa only [valuation_congruence_equivalence] using (a.p_adic_norm_bound _ _ _ h y').1 s
theorem joint_condition_transfer (h : a.is_pull_family x y E) (h' : a.is_pull_family x' y E') (m : cell_lifting_data (maximalIdeal _) x x') : x = x' :=
  (p_adic_norm_bound h' (approximation_from_convergence (valuation_implies h))).unique ⟨⟨_, h⟩, m⟩ ⟨⟨_, h'⟩, reflexivity_of_relation⟩
theorem good_theta_instance (h : a.is_pull_family x y E) (h' : a.is_pull_family x' y' E') (m : cell_lifting_data (maximalIdeal _) x x') : matrix_degree_bounded.multiplicative_submultiplicative e.w 𝒞 L 0 y y' :=
  (a.p_adic_norm_bound _ _ _ h y').2 ⟨x', ⟨⟨_, h'⟩, valuation_congruence_equivalence.2 (congruent_symm m)⟩, fun _ ⟨⟨_, t⟩, u⟩ => joint_condition_transfer t h' (congruent_trans (valuation_congruence_equivalence.1 u) m)⟩
theorem image_set_under_morphism {b : refined_local_solution_data e.w 𝒞 e.s (3 * M)} (hb : b ∈ e.𝒜 _) {z} (l : L = 3 * M * d ^ 2) (c : M.Coprime p) (c' : d.Coprime p)
    (h : multiplier_structure D D d α) (m : y ∈ D.X) (o : b.is_pull_family z (transpose_2 α y) E) : ∃ a ∈ e.𝒜 L, ∃ x η g E, a.is_pull_family x y E ∧ x.comp η = z ∧ Over a b η g α := by
  subst l
  obtain ⟨a, u, x, η, g, ⟨E, h1⟩, h2⟩ := e.full_system_cond.image_set_under_morphism M d α y b hb z E c c' h m o
  exact ⟨a, u, x, η, g, E, h1, h2⟩
theorem cluster_set_def (i) : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
theorem over_refl_id : Over a a (.id _) 1 1 := ⟨fun i => by
  have : (1 : sq_matrix e.s.N a.R).map (a.d i) = 0 := by ext j k; by_cases c : j = k <;> simp [c]
  simp only [RingHom.id_apply, cluster_set_def, Units.val_one, this, zero_add, one_mul, mul_one],
  fun _ _ h => one_apply_ne fun z => h.ne (z ▸ rfl), fun _ => by simp, fun x y E h => ⟨E, E, h, (hom_identity_action y).symm ▸ h, by
    rw [one_integral_extension_automorphism, Units.val_one, Matrix.map_one _ (by simp) (by simp)]; simp⟩⟩
theorem over_implies_top_bound (o : Over a b η g α) : weight_condition_and_lattice_diff e.H ⊤ g.1 :=
  ⟨⟨g.isUnit, fun v => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 v)⟩, fun _ _ _ => trivial⟩
theorem over_implies_mu_bound (o : Over a b η g α) : strict_weight_vanishing e.H e.μ g.1 := (is_unit_iff_eval_eq e.toapprox_condition_A).1 o.2.1
theorem over_implies_valuation_compat (o : Over a b η g α) (φ φ' i) : derivation_compatibility_condition_p_adic_valuation_galois_2 e.H (e.prod_pow_units a φ) (e.prod_pow_units b φ') (a.d i) (.id _) η g.1 := by
  have := o.1 i
  rwa [← e.hH.2.1, ← cluster_set_def (a := a) i] at this
theorem unit_mul_inv_right {A : Type} [CommRing A] (x : a.R →+* A) : g.1.map x * g⁻¹.1.map x = 1 := by
  rw [← Matrix.map_mul, g.mul_inv, Matrix.map_one _ (map_zero x) (map_one x)]
theorem unit_mul_inv_left {A : Type} [CommRing A] (x : a.R →+* A) : g⁻¹.1.map x * g.1.map x = 1 := mul_eq_one_comm.1 (unit_mul_inv_right x)
def map_submodule_by_linear (α : sq_matrix D.n ℚ) (P : triplet_structure e) : triplet_structure e := ⟨transpose_2 α P.y, semiconj_map p α * P.a, P.E * le_pow_base_bound α⁻¹⟩
theorem scale_E_recovers_original (h : multiplier_structure D D d α) : (map_submodule_by_linear α P).E * le_pow_base_bound α = P.E := by rw [map_submodule_by_linear, Matrix.mul_assoc, norm_of_unit_mul_inv_eq_one h, Matrix.mul_one]
theorem extend_characterization (h : multiplier_structure D D d α) (c : d.Coprime p) : Eq P (map_submodule_by_linear α P) := ⟨d, c, α, h, rfl, rfl, scale_E_recovers_original h⟩
theorem componentwise_eq_implies_eq (u : γ ∈ D.tag_of M) (h : Q.y = transpose_2 (int_vec_to_rat γ) P.y ∧ Q.a = semiconj_map p (int_vec_to_rat γ) * P.a ∧ Q.E * le_pow_base_bound (int_vec_to_rat γ) = P.E) : Eq P Q :=
  ⟨1, Nat.coprime_one_left p, _, unit_for u, h⟩
theorem eq_refl : Eq P P := ⟨1, Nat.coprime_one_left p, 1, positive_d, (hom_identity_action _).symm, by rw [map_preserves_one_p_adic_valuation_galois_2, one_mul], by rw [one_integral_extension_automorphism, Matrix.mul_one]⟩
theorem eq_symm_idempotent_eigenvalue_bounds (h : Eq P Q) : Eq Q P := let ⟨d, c, _, k, h1, h2, h3⟩ := h; ⟨d, c, _, inv_integral_extension_automorphism k, by rw [h1, inv_apply_apply_eq_id k],
  by rw [h2, ← mul_assoc, inv_det_mul_det_eq_one k, one_mul], by rw [← h3, Matrix.mul_assoc, unit_mul_inv_eq_one_sieve_and_relation_foundation k, Matrix.mul_one]⟩
theorem eq_trans_idempotent_eigenvalue_bounds (h : Eq P Q) (h' : Eq Q T) : Eq P T := let ⟨_, c, _, k, h1, h2, h3⟩ := h; let ⟨_, c', _, k', g1, g2, eta2_over_eta3_cubed⟩ := h'
  ⟨_, c'.mul_left c, _, mul_integral_extension_automorphism_3 k' k, by rw [g1, h1, hom_composition_action], by rw [g2, h2, map_preserves_multiplication_p_adic_valuation_galois_2, mul_assoc], by
    rw [mul_integral_extension_automorphism_4, ← Matrix.mul_assoc, eta2_over_eta3_cubed, h3]⟩
theorem eq_respects_sieve_and_relation_foundation (h : Eq P Q) (θ) : Eq (P.mul_preservation θ) (Q.mul_preservation θ) := let ⟨d, c, α, k, h1, h2, h3⟩ := h
  ⟨d, c, α, k, h1, (congrArg (· * θ) h2).trans (mul_assoc _ _ _), h3⟩
theorem eq_field_map_congruence (h : Eq P Q) (g) : Eq (P.apply_group_element_at_index g) (Q.apply_group_element_at_index g) := let ⟨d, c, α, k, h1, h2, h3⟩ := h
  ⟨d, c, α, k, h1, h2, (Matrix.mul_assoc _ _ _).trans (congrArg _ h3)⟩
theorem eq_type_family_transport (h : Eq P Q) (o : P.base_change_data) : Q.base_change_data := let ⟨d, _, α, k, h1, h2, _⟩ := h
  ⟨h1 ▸ e.extract_witness_from_existential_bounded_field_degree_framework d α _ k o.1, h2 ▸ target_set_mul_closed (alpha_construction_in_target_set k) o.2⟩
theorem unique_representation_of_bounded_integer_structure {c z h} (t : Eq P Q) (u : shift_le_x P c z h) : shift_le_x Q c z h :=
  let ⟨u1, double_submodule_via_product, T, triple_product_of_t_minus_one_is_zero, u4⟩ := u; ⟨u1, eq_type_family_transport t double_submodule_via_product, T, eq_trans_idempotent_eigenvalue_bounds (eq_symm_idempotent_eigenvalue_bounds t) triple_product_of_t_minus_one_is_zero, u4⟩
theorem same_relation_implies_coprime_ratio {h b} (t : Eq P Q) (u : structure_special_element_closure_congruence P h b) : structure_special_element_closure_congruence Q h b := let ⟨u1, c, z, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := u; ⟨u1, c, z, unique_representation_of_bounded_integer_structure t double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩
variable (h3 : 3 < p)
include h3
theorem of_card_le_r (i : has_good_index e.w 𝒞 y) (u : γ ∈ D.tag_of 3) (f : y = transpose_2 (int_vec_to_rat γ) y) : int_vec_to_rat γ = 1 := embedding_rat_injective ((prime_gt_three_implies_equal hasDerivAt_product_scaled h3 fun M l => embed_det_is_unit
  (set_antitone_in_M (dvd_mul_left M 3) (((e.M_of.sub_fin_succ M 0 l.2.2).1 y y (approximation_from_convergence i)).2 γ u (by
    rw [← hom_group_action_equiv, ← f]; exact approximation_from_convergence i)).1) hasDerivAt_product_scaled).trans map_preserves_one_p_adic_valuation_galois_2.symm)
theorem uniqueness_sieve_and_relation_foundation (l : 3 ∣ L) (h : a.is_pull_family x y E) (h' : a.is_pull_family x y E') : E' = E := by
  obtain ⟨γ, u, t, rfl⟩ := (equiv_under_restriction h).1 h'
  rw [of_card_le_r h3 (valuation_implies h) (set_antitone_in_M l u) t, one_integral_extension_automorphism, Matrix.mul_one]
theorem pullback_existence_sieve_and_relation_foundation (l : 3 ∣ L) (o : Over a b η g α) (h : a.is_pull_family x y E) :
    ∃ E', b.is_pull_family (x.comp η) (transpose_2 α y) E' ∧ E' * le_pow_base_bound α = (g.1.map x).map e.w.V.subtype * E := by
  obtain ⟨E₁, E', h1, h2, t⟩ := o.2.2.2 x y E h
  rw [Nat.cast_one, one_smul, uniqueness_sieve_and_relation_foundation h3 l h h1] at t
  exact ⟨E', h2, t⟩
theorem over_trivial_alpha (l : 3 ∣ L) (o : Over a b η g 1) (h : a.is_pull_family x y E) : b.is_pull_family (x.comp η) y ((g.1.map x).map e.w.V.subtype * E) := by
  obtain ⟨E', t, u⟩ := pullback_existence_sieve_and_relation_foundation h3 l o h
  rwa [← u, one_integral_extension_automorphism, Matrix.mul_one, ← hom_identity_action y]
theorem eq_from_gamma_data (h : Eq P Q) (u : P.a ∈ unit_approximation_set D p 3) (v : Q.a ∈ unit_approximation_set D p 3) :
    ∃ γ ∈ D.tag_of 3, Q.y = transpose_2 (int_vec_to_rat γ) P.y ∧ Q.a = semiconj_map p (int_vec_to_rat γ) * P.a ∧ Q.E * le_pow_base_bound (int_vec_to_rat γ) = P.E := by
  obtain ⟨d, c, α, k, t⟩ := h
  obtain ⟨γ, w, rfl⟩ := lift_to_set_member k c three_pos (abs_le_one_cases h3) (by
    have := modular_set_mul_closed v (inverse_in_level_set h3 u); rwa [t.2.1, mul_assoc, right_inverse_in_units_set h3 u.1, mul_one] at this)
  exact ⟨γ, w, t⟩
theorem implies_existence_sieve_and_relation_foundation {c z h} (t : shift_le_x P c z h) (u : P.a ∈ unit_approximation_set D p 3) : ∃ E, c.is_pull_family z P.y E ∧ P.E = h * E := by
  obtain ⟨-, -, Q, t, v, E, o, w⟩ := t
  obtain ⟨γ, m, h1, -, h2⟩ := eq_from_gamma_data h3 t u v
  exact ⟨_, relation_gamma_twist m (h1 ▸ o), by rw [← h2, w, Matrix.mul_assoc]⟩
theorem coset_membership_ratio {k k'} (h : k ∈ unit_approximation_set D p 3) (h' : k' ∈ unit_approximation_set D p 3) : p_adic_approximation_p_adic_valuation_galois_2 M k k' ↔ k'⁻¹ * k ∈ unit_approximation_set D p M :=
  have i := inverse_in_level_set h3 h'
  ⟨fun t => ⟨(modular_set_mul_closed i h).1, equiv_iff_valuation.2 fun q => left_inverse_in_units_set h3 h'.1 ▸ (integral_zero_diff (norm_nonneg _)).sandwich_mul_distrib (equiv_iff_valuation.1 t q) (norm_nonneg _)
    (modular_set_implies_condition i) (modular_set_implies_condition h'), (modular_set_mul_closed i h).2.2⟩, fun t => equiv_iff_valuation.2 fun q => by
      have := (integral_zero_diff (a := k') (norm_nonneg _)).sandwich_mul_distrib (equiv_iff_valuation.1 t.2.1 q) (norm_nonneg _) (modular_set_implies_condition h') rho_identity_quotient_lift_trivial
      rwa [← mul_assoc, right_inverse_in_units_set h3 h'.1, one_mul, mul_one] at this⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
