import Proofs.jacobian_witt_relations
import Auxiliary.witt_vector_truncation_pow
import Proofs.witt_vector_frobenius

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_closure

open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section Helpers

variable {p : ℕ} [Fact p.Prime]

private theorem witt_vector_map_commutes_number_field_height_closure {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {m : ℕ}
    (x₀ : A) (y : Fin m → A) :
    WittVector.map g (witt_vector_from_head_and_tail p x₀ y) = witt_vector_from_head_and_tail p (g x₀) (fun j => g (y j)) := by
  ext (_ | j)
  · simp [witt_vector_from_head_and_tail]
  · simp only [WittVector.map_coeff, witt_vector_from_head_and_tail, WittVector.coeff_mk]
    split_ifs <;> simp

private theorem truncate_determines_coeff {A : Type} [CommRing A] {m : ℕ} {a b : WittVector p A}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) {k : ℕ} (hk : k ≤ m) :
    a.coeff k = b.coeff k := by
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff (⟨k, by omega⟩ : Fin (m + 1))) h

private theorem truncate_of_witt_vector_construction {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A)
    (w : WittVector p A) (h0 : w.coeff 0 = x₀) (hy : ∀ j : Fin m, y j = w.coeff (j + 1)) :
    WittVector.truncate (m + 1) (witt_vector_from_head_and_tail p x₀ y) = WittVector.truncate (m + 1) w := by
  refine TruncatedWittVector.ext fun ⟨k, hk⟩ => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  rcases k with _ | k
  · simp [witt_vector_from_head_and_tail, h0]
  · simp [witt_vector_from_head_and_tail, show k < m by omega, hy]

variable (p)

private theorem exists_modular_inverse_number_field_height_closure (m : ℕ) {e : ℤ} (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' : ℕ, e' * (e % (p : ℤ) ^ m).toNat % p ^ m = 1 % p ^ m := by
  have pm_intertwining : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hcop : Nat.Coprime (e % (p : ℤ) ^ m).toNat (p ^ m) := by
    rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg (Int.emod_nonneg _ pm_intertwining.ne'),
      Int.isCoprime_iff_gcd_eq_one, Nat.cast_pow, Int.gcd_emod, ← Int.isCoprime_iff_gcd_eq_one]
    exact ((Nat.prime_iff_prime_int.mp Fact.out).coprime_iff_not_dvd.2 he).pow_left.symm
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ m))ˣ).val.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, ZMod.natCast_zmod_val,
    ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul, Nat.cast_one]

variable (L : Type) [CommRing L] {s m : ℕ}

private def witt_vector_ghost_component (i : Fin s) : WittVector p (MvPolynomial (index_type_number_field_height_closure s m) L) :=
  witt_vector_from_head_and_tail p 1 fun j : Fin m =>
    X (Sum.inr i) ^ p ^ (j + 1 : ℕ) * X (Sum.inl (some i, j.succ))

private def witt_vector_base_element : WittVector p (MvPolynomial (index_type_number_field_height_closure s m) L) :=
  witt_vector_from_head_and_tail p (X (Sum.inl (none, 0))) fun j : Fin m => X (Sum.inl (none, j.succ))

private def witt_coefficient_extraction_number_field_height_closure (i₀ : Fin s) (e' : ℕ) (cylinder_indicator : Fin s → ℕ) (v : Fin s × Fin m) :
    MvPolynomial (index_type_number_field_height_closure s m) L :=
  if v.1 = i₀ then (witt_vector_base_element p L * witt_vector_ghost_component p L i₀ ^ e').coeff (v.2 + 1)
  else
    (witt_vector_ghost_component p L v.1 * (witt_vector_ghost_component p L i₀ ^ e') ^ (p ^ m - cylinder_indicator v.1)).coeff (v.2 + 1)

end Helpers

section Weights


variable {σ R : Type} [CommRing R]

private def valuation_filter_construction (w : σ → ℕ) : step_function_structure_entropy_decomposition_determinant (MvPolynomial σ R) where
  F r := weighted_degree_subgroup w (2 * r)
  one := by
    rw [mul_zero]
    exact (valuation_from_weight (R := R) w).one
  mul {x y _ _} ha hb := by
    change _ ∈ weighted_degree_subgroup w (2 * (x + y))
    rw [mul_add]
    exact (valuation_from_weight (R := R) w).mul ha hb

private theorem valuation_filter_monotone_number_field_height_closure (w : σ → ℕ) :
    Monotone (valuation_filter_construction (R := R) w).F := fun _ _ h =>
  valuation_monotone_multivariate_polynomial_homogeneous (R := R) w (by omega)

private theorem valuation_ring_hom_preservation {L : Type} [CommRing L] (g : L →+* R) (w : σ → ℕ) {x : ℤ}
    {P : MvPolynomial σ L} (h : P ∈ weighted_degree_subgroup w x) : map g P ∈ weighted_degree_subgroup w x :=
  (weighted_degree_mem_iff w).2 fun b hb => (weighted_degree_mem_iff w).1 h b (support_map_subset g P hb)

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

omit [Fact p.Prime] in
private theorem witt_vector_valuation_bound (i : Fin s) :
    coeff_in_filter_shifted (valuation_filter_construction (R := L) (power_weight_function p (s := s) (m := m))) 0 m
      (witt_vector_ghost_component p L i) := by
  rintro (_ | j) hj
  · simp only [witt_vector_ghost_component, witt_vector_from_head_and_tail, WittVector.coeff_mk]
    exact (valuation_from_weight (R := L) _).one
  · simp only [witt_vector_ghost_component, witt_vector_from_head_and_tail, WittVector.coeff_mk, show j < m by omega,
      dite_true]
    refine valuation_monotone_multivariate_polynomial_homogeneous _ ?_ ((valuation_from_weight _).mul
      (multivariate_polynomial_homogeneous.valuation_power_mul_multivariate_polynomial_homogeneous (valuation_from_weight _) (variable_in_weight_bound _ (Sum.inr i)) _) (variable_in_weight_bound _ _))
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    simp only [power_weight_function, Sum.elim_inr, Sum.elim_inl, Fin.val_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℤ) ≤ j) hq]

omit [Fact p.Prime] in
private theorem base_witt_vector_valuation_bound :
    coeff_in_filter_scaled (valuation_from_weight (R := L) (power_weight_function p (s := s) (m := m))) 1 m (witt_vector_base_element p L) := by
  rintro (_ | j) hj <;>
  · simp only [witt_vector_base_element, witt_vector_from_head_and_tail, WittVector.coeff_mk]
    try simp only [show j < m by omega, dite_true]
    exact valuation_monotone_multivariate_polynomial_homogeneous _ (le_of_eq (by simp [power_weight_function])) (variable_in_weight_bound _ _)

private theorem witt_coefficient_valuation_bound [CharP (MvPolynomial (index_type_number_field_height_closure s m) L) p] (i₀ : Fin s) (e' : ℕ)
    (cylinder_indicator : Fin s → ℕ) (v : Fin s × Fin m) :
    witt_coefficient_extraction_number_field_height_closure p L i₀ e' cylinder_indicator v ∈
      weighted_degree_subgroup (power_weight_function p (s := s) (m := m)) (3 * secondary_exponent p v : ℕ) := by
  have hmono := valuation_filter_monotone_number_field_height_closure (R := L) (power_weight_function p (s := s) (m := m))
  have hε := coeff_in_filter_shifted.pow hmono (witt_vector_valuation_bound p L i₀) e'
  have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ ((v.2 : ℕ) + 1) := by positivity
  have boolean_component_weight : (0 : ℤ) ≤ ((v.2 : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold witt_coefficient_extraction_number_field_height_closure
  split_ifs
  · have coeff_in_filter : coeff_in_filter_scaled (valuation_from_weight (R := L) (power_weight_function p (s := s) (m := m))) (2 * ((v.2 : ℕ) + 1))
        ((v.2 : ℕ) + 1) (witt_vector_ghost_component p L i₀ ^ e') := fun j hj => by
      have h1 := coeff_in_filter_shifted.toI hmono (fun j' hj' => hε j' (hj'.trans hk) :
        coeff_in_filter_shifted (valuation_filter_construction (R := L) (power_weight_function p (s := s) (m := m))) 0 ((v.2 : ℕ) + 1)
          _) j hj
      exact valuation_monotone_multivariate_polynomial_homogeneous _ (le_of_eq (by push_cast; ring)) h1
    refine valuation_monotone_multivariate_polynomial_homogeneous _ ?_ (coeff_in_filter_scaled.mul
        (fun j hj => base_witt_vector_valuation_bound p L j (hj.trans hk)) coeff_in_filter
      ((v.2 : ℕ) + 1) le_rfl)
    simp only [secondary_exponent]
    push_cast
    nlinarith [mul_nonneg boolean_component_weight hq]
  · have h1 := coeff_in_filter_shifted.mul hmono (witt_vector_valuation_bound p L v.1)
      (coeff_in_filter_shifted.pow hmono hε (p ^ m - cylinder_indicator v.1)) ((v.2 : ℕ) + 1) hk
    refine valuation_monotone_multivariate_polynomial_homogeneous _ ?_ h1
    simp only [secondary_exponent]
    push_cast
    nlinarith [mul_nonneg boolean_component_weight hq]

end Weights

theorem main_witt_vector_theorem_number_field_height_closure : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    inductive_case_implication p K := by
  intro p _ K _ _ scalar_point_eq_zero h_homogeneous_in_ideal R _ _ s m W V q hqV hqW e i₀ N he h_rat_between
  have eventually_near_zero := substitution_coefficient_estimates.ghost_component_triple_property p K s m R e i₀ q
  have weight_bounded : mv_polynomial_weight_bounded (secondary_exponent p) W (frobenius_lift_algebra_endomorphism p R m e i₀ q) := eventually_near_zero.1 W hqW
  have h_coeff_in_v : ∀ b, (frobenius_lift_algebra_endomorphism p R m e i₀ q).coeff b ∈ V := eventually_near_zero.2.1 V hqV
  have h_weight_bounded_2 : mv_polynomial_weight_bounded (modified_weight p i₀) (min N W) (frobenius_lift_algebra_endomorphism p R m e i₀ q) := fun b hb => by
    refine le_min (h_rat_between b hb) (le_trans ?_ (weight_bounded b hb))
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
    unfold modified_weight secondary_exponent
    split_ifs
    exacts [Nat.le_mul_of_pos_left _ (Nat.succ_pos _), Nat.zero_le _]
  set cylinder_indicator : Fin s → ℕ := fun i => (e i % (p : ℤ) ^ m).toNat with het
  obtain ⟨e', coroot_commutes_with_other_e⟩ := exists_modular_inverse_number_field_height_closure p m he
  have : CharP (MvPolynomial (index_type_number_field_height_closure s m) K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  set G : Fin s × Fin m → MvPolynomial (index_type_number_field_height_closure s m) R :=
    fun v => map (algebraMap K R) (witt_coefficient_extraction_number_field_height_closure p K i₀ e' cylinder_indicator v) with hG
  refine ⟨∑ b ∈ (frobenius_lift_algebra_endomorphism p R m e i₀ q).support, C ((frobenius_lift_algebra_endomorphism p R m e i₀ q).coeff b) *
      X (Sum.inl (none, 0) : index_type_number_field_height_closure s m) ^ (min N W - Finsupp.weight (modified_weight p i₀) b) *
        ∏ v ∈ b.support, G v ^ b v, fun a => ?_, ?_, ?_⟩
  ·
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have log_height_bound : C ((frobenius_lift_algebra_endomorphism p R m e i₀ q).coeff b) *
        X (Sum.inl (none, 0) : index_type_number_field_height_closure s m) ^ (min N W - Finsupp.weight (modified_weight p i₀) b) *
          ∏ v ∈ b.support, G v ^ b v =
        C ((frobenius_lift_algebra_endomorphism p R m e i₀ q).coeff b) * map (algebraMap K R)
          (X (Sum.inl (none, 0)) ^ (min N W - Finsupp.weight (modified_weight p i₀) b) *
            ∏ v ∈ b.support, witt_coefficient_extraction_number_field_height_closure p K i₀ e' cylinder_indicator v ^ b v) := by
      simp only [hG, map_mul, map_pow, map_X, map_prod, mul_assoc]
    rw [log_height_bound, coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
    exact V.smul_mem _ (h_coeff_in_v b)
  ·
    rw [← nat_weight_membership_equiv]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have H_product_rule := product_in_weight_bound (fun v => 3 * secondary_exponent p v) (power_weight_function p) G
      (fun v => valuation_ring_hom_preservation _ _ (witt_coefficient_valuation_bound p K i₀ e' cylinder_indicator v)) b
    have hX := multivariate_polynomial_homogeneous.valuation_power_mul_multivariate_polynomial_homogeneous (valuation_from_weight (R := R) (power_weight_function p))
      (variable_in_weight_bound (R := R) (power_weight_function p (s := s) (m := m)) (Sum.inl (none, 0)))
      (min N W - Finsupp.weight (modified_weight p i₀) b)
    refine valuation_monotone_multivariate_polynomial_homogeneous _ ?_ ((valuation_from_weight _).mul ((valuation_from_weight _).mul
      (constant_in_weight_zero_multivariate_polynomial_homogeneous _ ((frobenius_lift_algebra_endomorphism p R m e i₀ q).coeff b)) hX) H_product_rule)
    have h2 := weight_bounded b hb
    have h3 : min N W - Finsupp.weight (modified_weight p i₀) b ≤ W :=
      (Nat.sub_le _ _).trans (min_le_right _ _)
    have hw : Finsupp.weight (fun v => 3 * secondary_exponent p v) b =
        3 * Finsupp.weight (secondary_exponent p) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hw, show power_weight_function p (Sum.inl (none, 0) : index_type_number_field_height_closure s m) = 1 by simp [power_weight_function]]
    push_cast
    omega
  ·
    intro A _ _ f x u' u x' t hx hu ht hxu
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have height_eq_one_when_in_ring : ∀ i, t i * (u' i).coeff 0 = 1 := fun i => by simpa using ht i
    have pm_intertwining : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
    have hlt : ∀ i, cylinder_indicator i < p ^ m := fun i => by
      have h1 := Int.emod_lt_of_pos (e i) pm_intertwining
      have h2 := Int.emod_nonneg (e i) pm_intertwining.ne'
      zify [h2]
      simpa [het, Int.toNat_of_nonneg h2] using h1
    set φ : MvPolynomial (index_type_number_field_height_closure s m) K →+* A :=
      eval₂Hom (f.toRingHom.comp (algebraMap K R)) (eval_sum_elim_witt_vectors p u u' t) with hφ
    set n : Fin s → WittVector p A := fun i => WittVector.teichmuller p (t i) * u' i with hn
    have quadratic_form_real_part_nonnegativity : ∀ i, (n i).coeff 0 = 1 := fun i => by
      rw [hn, teichmuller_times_witt_coeff, pow_zero, pow_one, height_eq_one_when_in_ring]
    have hε0 : (n i₀ ^ e').coeff 0 = 1 := by rw [witt_vector_truncation_pow.witt_vector_coeff_zero_pow_witt_vector_truncation_pow, quadratic_form_real_part_nonnegativity, one_pow]
    have h_bound_24 : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
      rw [teichmuller_times_witt_coeff, pow_zero, pow_one, mul_comm, ha]
    have norm_nonneg_z : eval_sum_elim_witt_vectors p (m := m) u u' t (Sum.inl (none, 0)) = u.coeff 0 := by simp [eval_sum_elim_witt_vectors]
    have h_mem_filter : WittVector.truncate (m + 1) (WittVector.map φ (witt_vector_base_element p K)) =
        WittVector.truncate (m + 1) u := by
      simp only [witt_vector_base_element, witt_vector_map_commutes_number_field_height_closure]
      exact truncate_of_witt_vector_construction _ _ u (by simp [hφ, eval_sum_elim_witt_vectors]) fun j => by
        simp [hφ, eval_sum_elim_witt_vectors]
    have nilpotent_approx_bound : ∀ i, WittVector.truncate (m + 1)
        (WittVector.map φ (witt_vector_ghost_component p K i)) = WittVector.truncate (m + 1) (n i) :=
      fun i => by
      simp only [witt_vector_ghost_component, witt_vector_map_commutes_number_field_height_closure]
      refine truncate_of_witt_vector_construction _ _ (n i) (by rw [quadratic_form_real_part_nonnegativity, map_one]) fun j => ?_
      rw [hn, teichmuller_times_witt_coeff]
      simp [hφ, eval_sum_elim_witt_vectors]
    have h_witt_coefficient : ∀ v : Fin s × Fin m, φ (witt_coefficient_extraction_number_field_height_closure p K i₀ e' cylinder_indicator v) =
        if v.1 = i₀ then (u * n i₀ ^ e').coeff (v.2 + 1)
        else (n v.1 * (n i₀ ^ e') ^ (p ^ m - cylinder_indicator v.1)).coeff (v.2 + 1) := fun v => by
      unfold witt_coefficient_extraction_number_field_height_closure
      split_ifs <;>
      · rw [← WittVector.map_coeff]
        refine truncate_determines_coeff ?_ v.2.isLt
        simp only [map_mul, map_pow, h_mem_filter, nilpotent_approx_bound]
    set y : Fin s × Fin m → A := fun v =>
      if v.1 = i₀ then a ^ p ^ (v.2 + 1 : ℕ) * φ (witt_coefficient_extraction_number_field_height_closure p K i₀ e' cylinder_indicator v)
      else φ (witt_coefficient_extraction_number_field_height_closure p K i₀ e' cylinder_indicator v) with hy
    have h_g_exists_2 : ∀ v, eval_sum_elim_witt_vectors p (m := m) u u' t (Sum.inl (none, 0)) ^ modified_weight p i₀ v * y v =
        eval₂ f.toRingHom (eval_sum_elim_witt_vectors p u u' t) (G v) := fun v => by
      simp only [hG, hy, norm_nonneg_z, eval₂_map]
      by_cases h : v.1 = i₀
      · simp only [h, ↓reduceIte, modified_weight, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
        rfl
      · simp only [h, ↓reduceIte, modified_weight, pow_zero, one_mul]
        rfl
    have hH := h_homogeneous_in_ideal R A (Fin s × Fin m) (index_type_number_field_height_closure s m) f.toRingHom (modified_weight p i₀) (min N W)
      (frobenius_lift_algebra_endomorphism p R m e i₀ q) y G (eval_sum_elim_witt_vectors p u u' t) (Sum.inl (none, 0)) h_weight_bounded_2 h_g_exists_2
    rw [norm_nonneg_z] at hH
    have h_eval_main_filtration : eval₂ f.toRingHom y (frobenius_lift_algebra_endomorphism p R m e i₀ q) = _ :=
      eventually_near_zero.2.2 A f.toRingHom y
    rw [← hH, h_eval_main_filtration]
    congr 2
    funext ⟨i, j⟩
    have hk : (j : ℕ) + 1 ≤ m := j.isLt
    have hV0 : WittVector.truncate (m + 1) (witt_vector_from_head_and_tail p 1 fun j' => y (i₀, j')) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p a * u * n i₀ ^ e') := by
      refine truncate_of_witt_vector_construction _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, h_bound_24, hε0, one_mul]
      · simp only [hy, h_witt_coefficient, ↓reduceIte, mul_assoc, teichmuller_times_witt_coeff]
    have v_continuous_on : ∀ i' ≠ i₀,
        WittVector.truncate (m + 1) (witt_vector_from_head_and_tail p 1 fun j' => y (i', j')) =
          WittVector.truncate (m + 1) (n i' * (n i₀ ^ e') ^ (p ^ m - cylinder_indicator i')) := fun i' hi' => by
      refine truncate_of_witt_vector_construction _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, quadratic_form_real_part_nonnegativity, witt_vector_truncation_pow.witt_vector_coeff_zero_pow_witt_vector_truncation_pow, hε0, one_pow, one_mul]
      · simp only [hy, h_witt_coefficient, hi', ↓reduceIte]
    have hT : WittVector.truncate (m + 1) ((witt_vector_from_head_and_tail p 1 fun j' => y (i₀, j')) ^ cylinder_indicator i *
          (if i = i₀ then 1 else witt_vector_from_head_and_tail p 1 fun j' => y (i, j'))) =
        WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ cylinder_indicator i * n i) := by
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte, mul_one]
        rw [map_pow, hV0, ← map_pow, mul_pow, ← pow_mul, map_mul,
          map_mul, witt_vector_truncation_pow.truncate_pow_mod_pow (quadratic_form_real_part_nonnegativity i) (e' * cylinder_indicator i), coroot_commutes_with_other_e,
          ← witt_vector_truncation_pow.truncate_pow_mod_pow (quadratic_form_real_part_nonnegativity i) 1, pow_one]
      · simp only [hi, ↓reduceIte]
        rw [map_mul, map_pow, hV0, v_continuous_on i hi, ← map_pow, ← map_mul]
        calc WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u * n i₀ ^ e') ^ cylinder_indicator i *
              (n i * (n i₀ ^ e') ^ (p ^ m - cylinder_indicator i)))
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ cylinder_indicator i * n i *
                (n i₀ ^ e') ^ p ^ m) := by
              conv_rhs => rw [← Nat.add_sub_cancel' (hlt i).le, pow_add]
              ring
          _ = _ := by rw [map_mul _ (_ * n i), unit_witt_vector_frobenius_truncation hε0, mul_one]
    have hN := scalar_point_eq_zero A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hxu i)
    have hct : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i := by
      have h0 := hN 0 (Nat.zero_le _)
      rw [teichmuller_times_witt_coeff, WittVector.mul_coeff_zero, teichmuller_times_witt_coeff, witt_vector_truncation_pow.witt_vector_coeff_zero_pow_witt_vector_truncation_pow, h_bound_24]
        at h0
      simp only [pow_zero, pow_one, one_pow, one_mul] at h0
      have hc : (x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat) * (u' i).coeff 0 = 1 := by
        rw [← h0, mul_comm, hx i]
      linear_combination (-(x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat)) * height_eq_one_when_in_ring i + t i * hc
    calc (x i).coeff ((j : ℕ) + 1) * x' i ^ p ^ ((j : ℕ) + 1)
        = (WittVector.teichmuller p (x' i) * x i).coeff ((j : ℕ) + 1) := by
          rw [teichmuller_times_witt_coeff, mul_comm]
      _ = ((WittVector.teichmuller p a * u) ^ cylinder_indicator i * n i).coeff ((j : ℕ) + 1) := by
          rw [hN _ hk, hct]
      _ = _ := (truncate_determines_coeff hT hk).symm

end multivariate_polynomial_homogeneous.number_field_height_closure
