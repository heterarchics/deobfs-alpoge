module
public import Proofs.witt_vector_coefficients_2
public import Proofs.weighted_degree_filtration
public import Auxiliary.witt_vector_truncation_pow

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.subalgebra_extension_existence.witt_filtration_ideal_membership
open MvPolynomial valuation_weight_filtration bounded_height_framework.height_bound_implications.bounded_pole_structure bounded_height_framework.height_bound_implications.bounded_pole_structure.weighted_degree_filtration

section Universal

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

def witt_vector_i_e_prime (i : Fin s) : WittVector p (MvPolynomial (index_type_witt_coefficient_bounds s m) L) :=
  one_point_coords p 1 fun j : Fin m => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

def witt_vector_none : WittVector p (MvPolynomial (index_type_witt_coefficient_bounds s m) L) :=
  one_point_coords p (X (Sum.inl (none, 0))) fun j : Fin m => X (Sum.inl (none, j.succ))

def witt_coefficient_formula_witt_filtration_ideal_membership (i₀ : Fin s) (e' : ℕ) (cylinder_indicator : Fin s → ℕ) (v : Fin s × Fin m) : MvPolynomial (index_type_witt_coefficient_bounds s m) L :=
  if v.1 = i₀ then (witt_vector_none p L * witt_vector_i_e_prime p L i₀ ^ e').coeff ((v.2 : ℕ) + 1)
  else (witt_vector_i_e_prime p L v.1 * (witt_vector_i_e_prime p L i₀ ^ e') ^ (p ^ m - cylinder_indicator v.1)).coeff ((v.2 : ℕ) + 1)

end Universal

section Weights

variable {σ R : Type} [CommRing R]

def even_valuation_filter (w : σ → ℕ) : step_function_structure_entropy_decomposition_determinant (MvPolynomial σ R) where
  F r := weighted_degree_le_add_subgroup w (2 * r)
  one := by
    show (1 : MvPolynomial σ R) ∈ weighted_degree_le_add_subgroup w (2 * 0)
    rw [mul_zero]
    exact (weighted_degree_le_grading (R := R) w).one
  mul := by
    intro x y a b ha hb
    show a * b ∈ weighted_degree_le_add_subgroup w (2 * (x + y))
    rw [mul_add]
    exact (weighted_degree_le_grading (R := R) w).mul ha hb

theorem even_valuation_iff (w : σ → ℕ) {r : ℤ} {P : MvPolynomial σ R} :
    P ∈ (even_valuation_filter (R := R) w).F r ↔ P ∈ weighted_degree_le_add_subgroup w (2 * r) := Iff.rfl

theorem monotone_of_weight_function (w : σ → ℕ) : Monotone (even_valuation_filter (R := R) w).F := fun _ _ h =>
  monotone_weight_function (R := R) w (by omega)

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

theorem index_in_filtration (i : Fin s) :
    coeff_in_filter_shifted (even_valuation_filter (R := L) (index_to_nat_witt_coefficient_bounds p (s := s) (m := m))) 0 m (witt_vector_i_e_prime p L i) := by
  intro j hj
  rw [even_valuation_iff]
  rcases j with _ | j
  · simp only [witt_vector_i_e_prime, one_point_coords, WittVector.coeff_mk, Nat.cast_zero, zero_add, pow_zero, mul_one, mul_zero]
    exact (weighted_degree_le_grading (R := L) _).one
  · simp only [witt_vector_i_e_prime, one_point_coords, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine monotone_weight_function _ ?_ ((weighted_degree_le_grading _).mul
      (pow_preserves_graded_component (weighted_degree_le_grading _) (variable_in_weight_of_var _ (Sum.inr i)) _) (variable_in_weight_of_var _ _))
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    simp only [index_to_nat_witt_coefficient_bounds, Sum.elim_inr, Sum.elim_inl, Fin.val_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℤ) ≤ j) hq]

theorem element_in_filtration_level_one : coeff_in_filter_scaled (weighted_degree_le_grading (R := L) (index_to_nat_witt_coefficient_bounds p (s := s) (m := m))) 1 m (witt_vector_none p L) := by
  intro j hj
  rcases j with _ | j
  · simp only [witt_vector_none, one_point_coords, WittVector.coeff_mk]
    refine monotone_weight_function _ (le_of_eq ?_) (variable_in_weight_of_var _ _)
    simp [index_to_nat_witt_coefficient_bounds]
  · simp only [witt_vector_none, one_point_coords, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine monotone_weight_function _ (le_of_eq ?_) (variable_in_weight_of_var _ _)
    simp [index_to_nat_witt_coefficient_bounds]

theorem scaled_element_in_ideal [CharP (MvPolynomial (index_type_witt_coefficient_bounds s m) L) p] (i₀ : Fin s) (e' : ℕ) (cylinder_indicator : Fin s → ℕ)
    (v : Fin s × Fin m) :
    witt_coefficient_formula_witt_filtration_ideal_membership p L i₀ e' cylinder_indicator v ∈ weighted_degree_le_add_subgroup (index_to_nat_witt_coefficient_bounds p (s := s) (m := m)) ((3 * degree_weight_witt_verschiebung_filtration p v : ℕ) : ℤ) := by
  have exponential_inverse_for_level_two := monotone_of_weight_function (R := L) (index_to_nat_witt_coefficient_bounds p (s := s) (m := m))
  have hε : coeff_in_filter_shifted (even_valuation_filter (R := L) (index_to_nat_witt_coefficient_bounds p (s := s) (m := m))) 0 m (witt_vector_i_e_prime p L i₀ ^ e') :=
    coeff_in_filter_shifted.pow exponential_inverse_for_level_two (index_in_filtration p L i₀) e'
  have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ ((v.2 : ℕ) + 1) := by positivity
  have boolean_component_weight : (0 : ℤ) ≤ ((v.2 : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold witt_coefficient_formula_witt_filtration_ideal_membership
  split_ifs with h
  · have coeff_in_filter : coeff_in_filter_scaled (weighted_degree_le_grading (R := L) (index_to_nat_witt_coefficient_bounds p (s := s) (m := m))) ((2 * ((v.2 : ℕ) + 1) : ℕ) : ℤ)
        ((v.2 : ℕ) + 1) (witt_vector_i_e_prime p L i₀ ^ e') := by
      intro j hj
      have h1 := coeff_in_filter_shifted.toI exponential_inverse_for_level_two (fun j' hj' => hε j' (hj'.trans hk) :
        coeff_in_filter_shifted (even_valuation_filter (R := L) (index_to_nat_witt_coefficient_bounds p (s := s) (m := m))) 0 ((v.2 : ℕ) + 1) _) j hj
      rw [even_valuation_iff] at h1
      refine monotone_weight_function _ (le_of_eq ?_) h1
      push_cast
      ring
    have hu : coeff_in_filter_scaled (weighted_degree_le_grading (R := L) (index_to_nat_witt_coefficient_bounds p (s := s) (m := m))) 1 ((v.2 : ℕ) + 1) (witt_vector_none p L) :=
      fun j hj => element_in_filtration_level_one p L j (hj.trans hk)
    refine monotone_weight_function _ ?_ (coeff_in_filter_scaled.mul hu coeff_in_filter ((v.2 : ℕ) + 1) le_rfl)
    simp only [degree_weight_witt_verschiebung_filtration]
    push_cast
    nlinarith [mul_nonneg boolean_component_weight hq]
  · have h1 := coeff_in_filter_shifted.mul exponential_inverse_for_level_two (index_in_filtration p L v.1) (coeff_in_filter_shifted.pow exponential_inverse_for_level_two hε (p ^ m - cylinder_indicator v.1)) ((v.2 : ℕ) + 1) hk
    rw [even_valuation_iff] at h1
    refine monotone_weight_function _ ?_ h1
    simp only [degree_weight_witt_verschiebung_filtration]
    push_cast
    nlinarith [mul_nonneg boolean_component_weight hq]

end Weights

section Lemmas

variable (p : ℕ) [Fact p.Prime]

theorem exists_modular_inverse_witt_filtration_ideal_membership (m : ℕ) (e : ℤ) (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' : ℕ, e' * (e % (p : ℤ) ^ m).toNat % p ^ m = 1 % p ^ m := by
  have hp := (Fact.out : p.Prime)
  have pm_intertwining : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast hp.pos) m
  have het : (((e % (p : ℤ) ^ m).toNat : ℕ) : ℤ) = e % (p : ℤ) ^ m :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ pm_intertwining.ne')
  have hcop : Nat.Coprime (e % (p : ℤ) ^ m).toNat (p ^ m) := by
    rcases m with _ | m
    · simp
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro h
      apply he
      have h1 : (p : ℤ) ∣ e % (p : ℤ) ^ (m + 1) := by rw [← het]; exact_mod_cast h
      have h2 : (p : ℤ) ∣ (p : ℤ) ^ (m + 1) := dvd_pow_self _ (Nat.succ_ne_zero m)
      have h3 : e = e % (p : ℤ) ^ (m + 1) + (p : ℤ) ^ (m + 1) * (e / (p : ℤ) ^ (m + 1)) := by
        rw [Int.emod_def]; ring
      rw [h3]
      exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ m))ˣ).val.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul]

theorem weight_inequality_witt_filtration_ideal_membership {s m : ℕ} (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (weight_exponent p i₀) b ≤ Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  unfold weight_exponent degree_weight_witt_verschiebung_filtration
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

theorem weight_triple_scaling {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (fun v => 3 * degree_weight_witt_verschiebung_filtration p v) b = 3 * Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem ring_map_preserves_ideal_membership {σ L R : Type} [CommRing L] [CommRing R] (g : L →+* R) (w : σ → ℕ) {x : ℤ}
    {P : MvPolynomial σ L} (h : P ∈ weighted_degree_le_add_subgroup w x) : map g P ∈ weighted_degree_le_add_subgroup w x :=
  (mem_weighted_degree_le_iff w).2 fun b hb => (mem_weighted_degree_le_iff w).1 h b (support_map_subset g P hb)

theorem truncate_coeff_agreement {A : Type} [CommRing A] {m : ℕ} {a b : WittVector p A}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) {k : ℕ} (hk : k ≤ m) :
    a.coeff k = b.coeff k := by
  have := congrArg (fun c => TruncatedWittVector.coeff (⟨k, by omega⟩ : Fin (m + 1)) c) h
  simpa [WittVector.coeff_truncate] using this

theorem truncate_reconstruction {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) (w : WittVector p A)
    (h0 : w.coeff 0 = x₀) (hy : ∀ j : Fin m, y j = w.coeff ((j : ℕ) + 1)) :
    WittVector.truncate (m + 1) (one_point_coords p x₀ y) = WittVector.truncate (m + 1) w := by
  refine TruncatedWittVector.ext fun k => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  rcases k with ⟨_ | k, hk⟩
  · simp [one_point_coords, h0]
  · simp only [one_point_coords, WittVector.coeff_mk]
    rw [dif_pos (show k < m by omega), hy]

end Lemmas

end bounded_height_framework.height_bound_implications.subalgebra_extension_existence.witt_filtration_ideal_membership

open MvPolynomial valuation_weight_filtration bounded_height_framework.height_bound_implications.bounded_pole_structure bounded_height_framework.height_bound_implications.bounded_pole_structure.weighted_degree_filtration bounded_height_framework.height_bound_implications.subalgebra_extension_existence.witt_filtration_ideal_membership in
theorem bounded_height_framework.height_bound_implications.subalgebra_extension_existence.main_result_char_p : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    bounded_height_framework.height_bound_implications.subalgebra_extension_existence.inductive_step_from_witt_and_eval_witt_coefficient_bounds p K := by
  intro p _ K _ _
  unfold bounded_height_framework.height_bound_implications.subalgebra_extension_existence.inductive_step_from_witt_and_eval_witt_coefficient_bounds bounded_height_framework.height_bound_implications.subalgebra_extension_existence.witt_filtration_ideal_membership bounded_height_framework.height_bound_implications.subalgebra_extension_existence.wit_vector_eval_condition
  intro scalar_point_eq_zero h_homogeneous_in_ideal R _ _ s m W V q hqV hqW e i₀ N he h_rat_between
  obtain ⟨hc1, norm_inv_two_complex_le_one, hc3⟩ := bounded_height_framework.height_bound_implications.bounded_pole_structure.main_filtration_result p K s m R e i₀ q
  have weight_bounded : mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) W (frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e i₀ q) := hc1 W hqW
  have h_weight_bounded_2 : mv_polynomial_weight_bounded (weight_exponent p i₀) (min N W) (frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e i₀ q) := fun b hb =>
    le_min (h_rat_between b hb) ((weight_inequality_witt_filtration_ideal_membership p i₀ b).trans (weight_bounded b hb))
  obtain ⟨cylinder_indicator, het⟩ : ∃ cylinder_indicator : Fin s → ℕ, ∀ i, cylinder_indicator i = (e i % (p : ℤ) ^ m).toNat := ⟨_, fun _ => rfl⟩
  obtain ⟨e', coroot_commutes_with_other_e⟩ := exists_modular_inverse_witt_filtration_ideal_membership p m (e i₀) he
  rw [← het] at coroot_commutes_with_other_e
  haveI : CharP (MvPolynomial (index_type_witt_coefficient_bounds s m) K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  obtain ⟨G, hG⟩ : ∃ G : Fin s × Fin m → MvPolynomial (index_type_witt_coefficient_bounds s m) R,
      ∀ v, G v = map (algebraMap K R) (witt_coefficient_formula_witt_filtration_ideal_membership p K i₀ e' cylinder_indicator v) := ⟨_, fun _ => rfl⟩
  refine ⟨∑ b ∈ (frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e i₀ q).support, C ((frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e i₀ q).coeff b) *
      X (Sum.inl (none, 0) : index_type_witt_coefficient_bounds s m) ^ (min N W - Finsupp.weight (weight_exponent p i₀) b) *
        ∏ v ∈ b.support, G v ^ b v, ?_, ?_, ?_⟩
  · intro a
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have log_height_bound_2 : C ((frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e i₀ q).coeff b) *
        X (Sum.inl (none, 0) : index_type_witt_coefficient_bounds s m) ^ (min N W - Finsupp.weight (weight_exponent p i₀) b) *
          ∏ v ∈ b.support, G v ^ b v =
        C ((frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e i₀ q).coeff b) * map (algebraMap K R)
          (X (Sum.inl (none, 0) : index_type_witt_coefficient_bounds s m) ^ (min N W - Finsupp.weight (weight_exponent p i₀) b) *
            ∏ v ∈ b.support, witt_coefficient_formula_witt_filtration_ideal_membership p K i₀ e' cylinder_indicator v ^ b v) := by
      simp only [hG, map_mul, map_pow, map_X, map_prod, mul_assoc]
    rw [log_height_bound_2, coeff_C_mul, coeff_map, mul_comm ((frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e i₀ q).coeff b), ← Algebra.smul_def]
    exact V.smul_mem _ (norm_inv_two_complex_le_one V hqV b)
  · rw [← mem_filtration_iff]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have measurable_g : ∀ v, G v ∈ weighted_degree_le_add_subgroup (index_to_nat_witt_coefficient_bounds p (s := s) (m := m)) ((3 * degree_weight_witt_verschiebung_filtration p v : ℕ) : ℤ) := fun v => by
      rw [hG]
      exact ring_map_preserves_ideal_membership (algebraMap K R) _ (scaled_element_in_ideal p K i₀ e' cylinder_indicator v)
    have H_product_rule := prod_in_filtration (fun v => 3 * degree_weight_witt_verschiebung_filtration p v) (index_to_nat_witt_coefficient_bounds p (s := s) (m := m)) G measurable_g b
    have hX := pow_preserves_graded_component (weighted_degree_le_grading (R := R) (index_to_nat_witt_coefficient_bounds p (s := s) (m := m)))
      (variable_in_weight_of_var (R := R) (index_to_nat_witt_coefficient_bounds p (s := s) (m := m)) (Sum.inl (none, 0)))
      (min N W - Finsupp.weight (weight_exponent p i₀) b)
    have h := (weighted_degree_le_grading (R := R) _).mul ((weighted_degree_le_grading (R := R) _).mul
      (constant_in_weight_zero_weighted_degree_filtration_2 (index_to_nat_witt_coefficient_bounds p (s := s) (m := m)) ((frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e i₀ q).coeff b)) hX) H_product_rule
    refine monotone_weight_function _ ?_ h
    have h2 := weight_bounded b hb
    have h3 : min N W - Finsupp.weight (weight_exponent p i₀) b ≤ W := (Nat.sub_le _ _).trans (min_le_right _ _)
    have h4 : index_to_nat_witt_coefficient_bounds p (s := s) (m := m) (Sum.inl (none, 0)) = 1 := by simp [index_to_nat_witt_coefficient_bounds]
    rw [weight_triple_scaling p b, h4]
    push_cast
    omega
  · intro A _ _ f x u' u x' t hx hu ht hxu
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have height_eq_one_when_in_ring : ∀ i, t i * (u' i).coeff 0 = 1 := fun i => by simpa using ht i
    have pm_intertwining : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
    have hlt : ∀ i, cylinder_indicator i < p ^ m := fun i => by
      have h1 := Int.emod_lt_of_pos (e i) pm_intertwining
      have h2 := Int.emod_nonneg (e i) pm_intertwining.ne'
      have h3 : ((cylinder_indicator i : ℕ) : ℤ) < ((p ^ m : ℕ) : ℤ) := by
        rw [het i, Int.toNat_of_nonneg h2]
        push_cast
        exact h1
      exact_mod_cast h3
    obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (index_type_witt_coefficient_bounds s m) K →+* A,
        φ = eval₂Hom (f.toRingHom.comp (algebraMap K R)) (witt_coeff_extraction_witt_coefficient_bounds p u u' t) := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : Fin s → WittVector p A,
        ∀ i, n i = WittVector.teichmuller p (t i) * u' i := ⟨_, fun _ => rfl⟩
    have quadratic_form_real_part_nonnegativity : ∀ i, (n i).coeff 0 = 1 := fun i => by
      rw [hn, teichmuller_times_witt_coeff, pow_zero, pow_one, height_eq_one_when_in_ring]
    have hε0 : (n i₀ ^ e').coeff 0 = 1 := by rw [witt_vector_truncation_pow.witt_vector_coeff_zero_pow_witt_vector_truncation_pow, quadratic_form_real_part_nonnegativity, one_pow]
    have h_bound_29 : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
      rw [teichmuller_times_witt_coeff, pow_zero, pow_one, mul_comm, ha]
    have norm_nonneg_z : witt_coeff_extraction_witt_coefficient_bounds p (m := m) u u' t (Sum.inl (none, 0)) = u.coeff 0 := by simp [witt_coeff_extraction_witt_coefficient_bounds]
    have h_mem_filter : WittVector.truncate (m + 1) (WittVector.map φ (witt_vector_none p K (s := s) (m := m))) =
        WittVector.truncate (m + 1) u := by
      simp only [witt_vector_none, witt_vector_map_commutes_weighted_degree_filtration_2_2]
      refine truncate_reconstruction p _ _ u ?_ fun j => ?_
      · rw [hφ]; simp [witt_coeff_extraction_witt_coefficient_bounds]
      · rw [hφ]; simp [witt_coeff_extraction_witt_coefficient_bounds]
    have nilpotent_approx_bound : ∀ i, WittVector.truncate (m + 1) (WittVector.map φ (witt_vector_i_e_prime p K (m := m) i)) =
        WittVector.truncate (m + 1) (n i) := fun i => by
      simp only [witt_vector_i_e_prime, witt_vector_map_commutes_weighted_degree_filtration_2_2]
      refine truncate_reconstruction p _ _ (n i) ?_ fun j => ?_
      · rw [quadratic_form_real_part_nonnegativity, map_one]
      · rw [hn, teichmuller_times_witt_coeff, hφ]; simp [witt_coeff_extraction_witt_coefficient_bounds]
    have h_witt_coefficient : ∀ v : Fin s × Fin m, φ (witt_coefficient_formula_witt_filtration_ideal_membership p K i₀ e' cylinder_indicator v) =
        if v.1 = i₀ then (u * n i₀ ^ e').coeff ((v.2 : ℕ) + 1)
        else (n v.1 * (n i₀ ^ e') ^ (p ^ m - cylinder_indicator v.1)).coeff ((v.2 : ℕ) + 1) := fun v => by
      have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
      unfold witt_coefficient_formula_witt_filtration_ideal_membership
      split_ifs with h
      · rw [← WittVector.map_coeff]
        refine truncate_coeff_agreement p ?_ hk
        simp only [map_mul, map_pow, h_mem_filter, nilpotent_approx_bound]
      · rw [← WittVector.map_coeff]
        refine truncate_coeff_agreement p ?_ hk
        simp only [map_mul, map_pow, nilpotent_approx_bound]
    obtain ⟨y, hy⟩ : ∃ y : Fin s × Fin m → A, ∀ v, y v =
        if v.1 = i₀ then a ^ p ^ ((v.2 : ℕ) + 1) * φ (witt_coefficient_formula_witt_filtration_ideal_membership p K i₀ e' cylinder_indicator v)
        else φ (witt_coefficient_formula_witt_filtration_ideal_membership p K i₀ e' cylinder_indicator v) := ⟨_, fun _ => rfl⟩
    have h_group : ∀ v, eval₂ f.toRingHom (witt_coeff_extraction_witt_coefficient_bounds p u u' t) (G v) = φ (witt_coefficient_formula_witt_filtration_ideal_membership p K i₀ e' cylinder_indicator v) := fun v => by
      rw [hG, hφ, eval₂_map, coe_eval₂Hom]
    have h_g_exists : ∀ v, witt_coeff_extraction_witt_coefficient_bounds p (m := m) u u' t (Sum.inl (none, 0)) ^ weight_exponent p i₀ v * y v =
        eval₂ f.toRingHom (witt_coeff_extraction_witt_coefficient_bounds p u u' t) (G v) := fun v => by
      rw [h_group, norm_nonneg_z, hy]
      by_cases h : v.1 = i₀
      · rw [if_pos h, weight_exponent, if_pos h, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
      · rw [if_neg h, weight_exponent, if_neg h, pow_zero, one_mul]
    have hH := h_homogeneous_in_ideal R A (Fin s × Fin m) (index_type_witt_coefficient_bounds s m) f.toRingHom (weight_exponent p i₀) (min N W)
      (frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e i₀ q) y G (witt_coeff_extraction_witt_coefficient_bounds p u u' t) (Sum.inl (none, 0)) h_weight_bounded_2 h_g_exists
    rw [norm_nonneg_z] at hH
    rw [← hH, hc3 A f.toRingHom y]
    refine congrArg (fun c => u.coeff 0 ^ min N W * c) (congrArg (fun g => eval₂ f.toRingHom g q) (funext fun v => ?_))
    obtain ⟨i, j⟩ := v
    have hk : (j : ℕ) + 1 ≤ m := j.isLt
    have hV0 : WittVector.truncate (m + 1) (one_point_coords p 1 fun j' => y (i₀, j')) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p a * u * n i₀ ^ e') := by
      refine truncate_reconstruction p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, h_bound_29, hε0, one_mul]
      · show y (i₀, j') = _
        rw [hy, if_pos rfl, h_witt_coefficient, if_pos rfl, mul_assoc, teichmuller_times_witt_coeff]
    have v_continuous_on : ∀ i', i' ≠ i₀ → WittVector.truncate (m + 1) (one_point_coords p 1 fun j' => y (i', j')) =
        WittVector.truncate (m + 1) (n i' * (n i₀ ^ e') ^ (p ^ m - cylinder_indicator i')) := fun i' hi' => by
      refine truncate_reconstruction p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, quadratic_form_real_part_nonnegativity, witt_vector_truncation_pow.witt_vector_coeff_zero_pow_witt_vector_truncation_pow, hε0, one_pow, one_mul]
      · show y (i', j') = _
        rw [hy, if_neg hi', h_witt_coefficient, if_neg hi']
    rw [← het i]
    have hT : WittVector.truncate (m + 1) ((one_point_coords p 1 fun j' => y (i₀, j')) ^ cylinder_indicator i *
          (if i = i₀ then 1 else one_point_coords p 1 fun j' => y (i, j'))) =
        WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ cylinder_indicator i * n i) := by
      by_cases hi : i = i₀
      · rw [if_pos hi, hi, mul_one]
        calc WittVector.truncate (m + 1) ((one_point_coords p 1 fun j' => y (i₀, j')) ^ cylinder_indicator i₀)
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ cylinder_indicator i₀) *
                WittVector.truncate (m + 1) (n i₀ ^ (e' * cylinder_indicator i₀)) := by
              rw [map_pow, hV0, ← map_pow, mul_pow (WittVector.teichmuller p a * u), ← pow_mul, map_mul]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ cylinder_indicator i₀) *
                WittVector.truncate (m + 1) (n i₀) := by
              rw [witt_vector_truncation_pow.truncate_pow_mod_pow (quadratic_form_real_part_nonnegativity i₀) (e' * cylinder_indicator i₀), coroot_commutes_with_other_e, ← witt_vector_truncation_pow.truncate_pow_mod_pow (quadratic_form_real_part_nonnegativity i₀) 1,
                pow_one]
          _ = _ := (map_mul _ _ _).symm
      · rw [if_neg hi]
        have hP : p ^ m = cylinder_indicator i + (p ^ m - cylinder_indicator i) := (Nat.add_sub_cancel' (hlt i).le).symm
        calc WittVector.truncate (m + 1) ((one_point_coords p 1 fun j' => y (i₀, j')) ^ cylinder_indicator i * one_point_coords p 1 fun j' => y (i, j'))
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u * n i₀ ^ e') ^ cylinder_indicator i *
                (n i * (n i₀ ^ e') ^ (p ^ m - cylinder_indicator i))) := by
              simp only [map_mul, map_pow, hV0, v_continuous_on i hi]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ cylinder_indicator i * n i *
                (n i₀ ^ e') ^ (cylinder_indicator i + (p ^ m - cylinder_indicator i))) := by
              congr 1
              ring
          _ = _ := by
              rw [← hP, map_mul (WittVector.truncate (m + 1)) ((WittVector.teichmuller p a * u) ^ cylinder_indicator i * n i),
                unit_witt_vector_frobenius_truncation hε0, mul_one]
    have hN := scalar_point_eq_zero A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hxu i)
    rw [← het i] at hN
    have hc : (x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat) * (u' i).coeff 0 = 1 := by
      have h0 := hN 0 (Nat.zero_le _)
      rw [teichmuller_times_witt_coeff, WittVector.mul_coeff_zero, teichmuller_times_witt_coeff, witt_vector_truncation_pow.witt_vector_coeff_zero_pow_witt_vector_truncation_pow, h_bound_29] at h0
      simp only [pow_zero, pow_one, one_pow, one_mul] at h0
      rw [← h0, mul_comm, hx i]
    have hct : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i := by
      linear_combination (-(x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat)) * height_eq_one_when_in_ring i + t i * hc
    calc (x i).coeff ((j : ℕ) + 1) * x' i ^ p ^ ((j : ℕ) + 1)
        = (WittVector.teichmuller p (x' i) * x i).coeff ((j : ℕ) + 1) := by rw [teichmuller_times_witt_coeff, mul_comm]
      _ = ((WittVector.teichmuller p a * u) ^ cylinder_indicator i * n i).coeff ((j : ℕ) + 1) := by
          rw [hN ((j : ℕ) + 1) hk, hct, ← hn]
      _ = _ := (truncate_coeff_agreement p hT hk).symm
