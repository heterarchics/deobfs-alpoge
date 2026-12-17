import Proofs.prime_data_universal_property
import Proofs.approximation_lifting

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
open Matrix data_bundle_almost_complex_lattice_automorphic K filtration_structure_filtration_weight_decomposition MvPolynomial
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data Over)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L L' N d : ℕ} {a a' : refined_local_solution_data e.w 𝒞 e.s L}
  {b b' : refined_local_solution_data e.w 𝒞 e.s L'} {κ κ' : sq_matrix D.n (contraction_like_map p)} {A B : Type} [CommRing A] [CommRing B] {j : e.W →+* A} {x : a.R →+* A}
  {x' : a'.R →+* A} {Γ : sq_matrix e.s.N A} {η : b.R →+* a.R} {η' : b'.R →+* a'.R} {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
  {α α' : sq_matrix D.n ℚ}
theorem valuation_commutes_with_ring_hom (β : A →+* B) (f) : val e a a' (β.comp j) (β.comp x) (β.comp x') (Γ.map β) f = β (val e a a' j x x' Γ f) := by
  rw [val, val, eval₂_comp_left]
  congr 1; ext i; rcases i with i | i | i <;> rfl
theorem valuation_condition_preserved_under_ring_hom (β : A →+* B) (h : bounded_coefficient_condition_bounded_growth_radical e N a a' κ j x x' Γ) : bounded_coefficient_condition_bounded_growth_radical e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) :=
  fun f t => by rw [valuation_commutes_with_ring_hom, h f t, map_zero]
theorem valuation_condition_reflected_by_injective_ring_hom (β : A →+* B) (i : Function.Injective β) (h : bounded_coefficient_condition_bounded_growth_radical e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) :
    bounded_coefficient_condition_bounded_growth_radical e N a a' κ j x x' Γ := fun f t => i (by rw [← valuation_commutes_with_ring_hom, h f t, map_zero])
theorem strong_valuation_condition_preserved_under_ring_hom (β : A →+* B) (h : pairing_with_nu_definition e N a a' κ j x x' Γ) : pairing_with_nu_definition e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) :=
  fun i f t => by simpa only [valuation_commutes_with_ring_hom, map_pow, map_natCast] using map_dvd β (h i f t)
omit [Fact p.Prime] in
theorem dvd_lift_of_regular {β : A →+* B} (s : truncation_cone_approximation p β) (r : IsRegular (p : B)) (i : ℕ) : ∀ v, (p : B) ^ i ∣ β v → (p : A) ^ i ∣ v := by
  induction i with
  | zero => simp
  | succ i h =>
    rintro v ⟨w, t⟩
    obtain ⟨u, rfl⟩ := s v ⟨_, by rw [t, pow_succ', mul_assoc]⟩
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at t
    exact pow_succ' (p : A) i ▸ mul_dvd_mul_left _ (h u ⟨w, r.left t⟩)
omit [Fact p.Prime] in
theorem infinite_divisibility_implies_zero (P : p_adic_complete_regular p A) {v : A} (h : ∀ i, (p : A) ^ i ∣ v) : v = 0 := P.2.toIsHausdorff.haus v fun i => by
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact h i
theorem strong_implies_weak_valuation_condition (P : p_adic_complete_regular p A) (h : pairing_with_nu_definition e N a a' κ j x x' Γ) : bounded_coefficient_condition_bounded_growth_radical e N a a' κ j x x' Γ := fun f t =>
  infinite_divisibility_implies_zero P fun i => h i f fun _ _ _ _ _ _ u => t _ _ _ _ _ u ▸ dvd_zero _
theorem extract_gamma_property (h : bounded_coefficient_condition_bounded_growth_radical e N a a' κ j x x' Γ) : strict_weight_vanishing e.H e.μ Γ := (is_unit_iff_eval_eq e.toapprox_condition_A).1 fun i i' l =>
  (eval₂_X _ _ (Sum.inr (Sum.inr (i, i')))).symm.trans (h _ fun _ _ _ _ _ ⟨k, _, _, _, o, o', t⟩ => (eval₂_X _ _ _).trans
    (Subtype.ext (frame_scalar_transfer e.toapprox_condition_A (a.fr _ _ _ o).2.1 (a'.fr _ _ _ o').2.1 k.2.1 t i i' l)))
theorem replace_kappa (c : p_adic_approximation_p_adic_valuation_galois_2 L κ κ') (h : pairing_with_nu_definition e N a a' κ j x x' Γ) : pairing_with_nu_definition e N a a' κ' j x x' Γ := fun i f t =>
  h i f fun _ _ _ _ _ o u => t _ _ _ _ _ o ⟨u.1, equiv_iff_valuation.2 fun q => (equiv_iff_valuation.1 u.2.1 q).trans (equiv_iff_valuation.1 c q), u.2.2⟩
theorem seminorm_nonvanishing (n : ¬ (p : A) ∣ 1) (h : pairing_with_nu_definition e N a a' κ j x x' Γ) : ∃ α, multiplier_structure D D (p ^ (2 * N)) α ∧ p_adic_approximation_p_adic_valuation_galois_2 L (semiconj_map p α) κ :=
  by_contra fun z => n (by simpa [val] using h 1 1 fun α _ _ _ _ _ u => (z ⟨α, u.1, u.2.1⟩).elim)
theorem divisor_index_coprime_equiv (l : L' * d ^ 2 ∣ L) (h : multiplier_structure D D d α) (h' : multiplier_structure D D d α') {u v : sq_matrix D.n (contraction_like_map p)} (c : p_adic_approximation_p_adic_valuation_galois_2 L u v) :
    p_adic_approximation_p_adic_valuation_galois_2 L' (semiconj_map p α' * u * semiconj_map p α⁻¹) (semiconj_map p α' * v * semiconj_map p α⁻¹) := equiv_iff_valuation.2 fun q => by
  have := norm_self_positive q h.1
  rw [← sub_mul, ← mul_sub]
  refine (((det_is_unit_in_completion h').mul ((equiv_iff_valuation.1 c q).mono (norm_monotone_divisibility q l)) (by positivity) (by positivity)).mul (det_is_unit_in_completion (inv_integral_extension_automorphism h))
    (by positivity) (by positivity)).mono (le_of_eq ?_)
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; field_simp
variable (h3 : 3 < p) (m : κ ∈ unit_approximation_set D p 3) (m' : κ' ∈ unit_approximation_set D p 3) (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (m_divisible_by_three : 3 ∣ L') (h : multiplier_structure D D d α)
  (h' : multiplier_structure D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α') (t : κ' * semiconj_map p α = semiconj_map p α' * κ)
include h3 m m' c l m_divisible_by_three h h' o o' t
theorem transfer_over_coprime {β y ξ index_map_2 Γ} (u : principal_element_conditions e N a a' κ β y ξ index_map_2 Γ) :
    principal_element_conditions e N b b' κ' (α' * β * α⁻¹) (transpose_2 α y) (ξ.comp η) (index_map_2.comp η') (g'.1.map index_map_2 * Γ * g⁻¹.1.map ξ) := by
  obtain ⟨k, cg, E, E', w, w', u⟩ := u
  have m_divisible_by_three := m_divisible_by_three.trans ((dvd_mul_right _ _).trans l)
  obtain ⟨F, z, s⟩ := pullback_existence_sieve_and_relation_foundation h3 m_divisible_by_three o w
  obtain ⟨F', z', s'⟩ := pullback_existence_sieve_and_relation_foundation h3 m_divisible_by_three o' w'
  have t1 : semiconj_map p α' * κ * semiconj_map p α⁻¹ = κ' := by rw [← t, mul_assoc, det_mul_inv_eq_one h, mul_one]
  have c1 := divisor_index_coprime_equiv l h h' cg
  have c2 := divisor_index_coprime_equiv l h' h (equiv_iff_valuation.2 fun q => difference_of_units_is_unit (equiv_iff_valuation.1 cg q) (norm_nonneg _) (inv_det_mul_det_eq_one k) (right_inverse_in_units_set h3 m.1)
    ((det_is_unit_in_completion (inv_integral_extension_automorphism k)).mono (by rw [Nat.cast_pow, norm_pow, p_is_nonunit hasDerivAt_product_scaled, one_pow, inv_one])) (integral_iff_unit_everywhere.1 m.2.2 q))
  have t2 : semiconj_map p α * κ⁻¹ * semiconj_map p α'⁻¹ = κ'⁻¹ := by
    rw [← t1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, det_inv_eq_inv_det h', inv_eq_left_inv (det_mul_inv_eq_one h), mul_assoc]
  rw [t1, ← map_preserves_multiplication_p_adic_valuation_galois_2, ← map_preserves_multiplication_p_adic_valuation_galois_2] at c1
  rw [t2, ← map_preserves_multiplication_p_adic_valuation_galois_2, ← map_preserves_multiplication_p_adic_valuation_galois_2] at c2
  refine ⟨p_power_coprime_condition (mul_right_comm d _ d ▸ mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 h' k) (inv_integral_extension_automorphism h)) (c.mul_left c)
    (fun q => (equiv_iff_valuation.1 c1 q).integral_of_close_and_integral (nat_le_pow_T q _) (modular_set_implies_condition m')) fun q => ?_, c1, F, F', z, ?_, ?_⟩
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (right_inv_2 h), ← mul_assoc]
    exact (equiv_iff_valuation.1 c2 q).integral_of_close_and_integral (nat_le_pow_T q _) (integral_iff_unit_everywhere.1 m'.2.2 q)
  · rwa [hom_composition_action, inv_apply_apply_eq_id h, hom_composition_action]
  · refine right_cancel_mul_unit h ?_
    rw [Matrix.mul_assoc _ F, s, ← Matrix.mul_assoc _ _ E, ← Matrix.map_mul, mul_assoc (_ * Γ), unit_mul_inv_left, mul_one, Matrix.map_mul,
      Matrix.mul_assoc _ _ E, ← u, Matrix.mul_smul, ← Matrix.mul_assoc _ E', ← s', Matrix.smul_mul, Matrix.mul_assoc F',
      Matrix.mul_assoc F', ← mul_integral_extension_automorphism_4, ← mul_integral_extension_automorphism_4, mul_assoc _ α⁻¹, left_inv_2 h, mul_one]
theorem property_transfer_via_U_j (u : pairing_with_nu_definition e N a a' κ j x x' Γ) : pairing_with_nu_definition e N b b' κ' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x) := by
  intro i f z
  let G : b.R ⊕ b'.R ⊕ Fin e.s.N × Fin e.s.N → projection_pair_data e a a' := Sum.elim (fun r => X (.inl (η r))) (Sum.elim
    (fun r => X (.inr (.inl (η' r)))) fun i => (g'.1.map (fun r => X (.inr (.inl r))) * (of fun i i' => X (.inr (.inr (i, i')))) *
      g⁻¹.1.map (fun r => X (.inl r)) : sq_matrix e.s.N (projection_pair_data e a a')) i.1 i.2)
  have k : ∀ (A : Type) [CommRing A] (j : e.W →+* A) x x' Γ, val e a a' j x x' Γ (bind₁ G f) =
      val e b b' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x) f := fun A _ j x x' Γ => by
    refine (eval₂Hom_bind₁ j _ G f).trans (congrArg (eval₂ j · f) (funext fun i => ?_))
    rcases i with i | i | i <;> simp [G, mul_apply, -coe_units_inv]
  rw [← k]
  refine u i _ fun β y ξ index_map_2 Γ' ⟨d', γ, γ', τ, w, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table, etale_lifting_2, invariant_poly_extension, valuation_growth_bound, jacobian_wronskian_descent, h_aux_result_5⟩ v => (z _ _ _ _ _
    ⟨_, _, _, τ, w, c.mul_left r1, mul_integral_extension_automorphism_3 h r2, mul_integral_extension_automorphism_3 h' minimum_exponential_sum_implies_zero_derivative, by rw [fin24_to_fin4_integer_table, hom_composition_action], etale_lifting_2, invariant_poly_extension, valuation_growth_bound, jacobian_wronskian_descent, ?_⟩
    (transfer_over_coprime h3 m m' c l m_divisible_by_three h h' o o' t v)).trans (k _ e.ι ξ index_map_2 Γ').symm.dvd
  rw [mul_assoc, ← mul_assoc α⁻¹, left_inv_2 h, one_mul, mul_assoc, h_aux_result_5, mul_assoc]
omit h3 m m' c l m_divisible_by_three h h' o o' t
theorem prove_x : base_change_and_descent_property := primes_exceed_three.mono fun _ h3 _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ β => ⟨valuation_condition_preserved_under_ring_hom β, valuation_condition_reflected_by_injective_ring_hom β, fun s r h i f t =>
  dvd_lift_of_regular s r i _ (valuation_commutes_with_ring_hom β f ▸ h i f t)⟩, fun h => ⟨fun _ _ β => strong_valuation_condition_preserved_under_ring_hom β h, fun P => ⟨strong_implies_weak_valuation_condition P h, extract_gamma_property (strong_implies_weak_valuation_condition P h)⟩,
    fun _ c => replace_kappa c h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ m' c l m_divisible_by_three m k k' o o' t => property_transfer_via_U_j h3 m m' c l m_divisible_by_three k k' o o' t h⟩⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
