import Mathlib
import Proofs.ten_var_poly_valuation
import Proofs.coeff_nat_abs_sum_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X.adic_absolute_value_bounds

open MvPolynomial elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E

lemma power_77_le_two_pow_delta (δ : ℕ) (hδ : 1024 ≤ δ) : δ ^ 77 ≤ 2 ^ δ := by
  have hL : 10 ≤ Nat.log 2 δ := Nat.le_log_of_pow_le (by norm_num) (by simpa using hδ)
  have hlt : δ < 2 ^ (Nat.log 2 δ).succ := Nat.lt_pow_succ_log_self (by norm_num) δ
  have hle : 2 ^ Nat.log 2 δ ≤ δ := Nat.pow_log_le_self 2 (by omega)
  have key : ∀ L : ℕ, 10 ≤ L → 77 * (L + 1) ≤ 2 ^ L := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  calc δ ^ 77 ≤ (2 ^ (Nat.log 2 δ).succ) ^ 77 := Nat.pow_le_pow_left hlt.le 77
    _ = 2 ^ (77 * (Nat.log 2 δ + 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (2 ^ Nat.log 2 δ) := Nat.pow_le_pow_right (by norm_num) (key _ hL)
    _ ≤ 2 ^ δ := Nat.pow_le_pow_right (by norm_num) hle

lemma product_bound_le_two_pow_delta (δ : ℕ) (hδ : 1024 ≤ δ) : 2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2)) ≤ 2 ^ δ := by
  have h1 : δ ^ 14 + 2 ≤ 2 * δ ^ 14 := by
    have : 2 ≤ δ ^ 14 := le_trans (by omega) (Nat.le_self_pow (by norm_num) δ); omega
  have h2 : δ ^ 62 + 2 ≤ 2 * δ ^ 62 := by
    have : 2 ≤ δ ^ 62 := le_trans (by omega) (Nat.le_self_pow (by norm_num) δ); omega
  calc 2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2)) ≤ 2 * ((2 * δ ^ 14) * (2 * δ ^ 62)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = 8 * δ ^ 76 := by ring
    _ ≤ δ * δ ^ 76 := Nat.mul_le_mul_right _ (by omega)
    _ = δ ^ 77 := by ring
    _ ≤ 2 ^ δ := power_77_le_two_pow_delta δ hδ

lemma raised_product_bound (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ ≤ 2 ^ (δ ^ 2) := by
  calc 2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ = (2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2))) ^ δ := by
        rw [mul_pow, mul_pow, mul_assoc]
    _ ≤ (2 ^ δ) ^ δ := Nat.pow_le_pow_left (product_bound_le_two_pow_delta δ hδ) δ
    _ = 2 ^ (δ ^ 2) := by rw [← pow_mul, sq]

lemma single_product_bound (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 14 + 2) * (δ ^ 62 + 2) ≤ 2 ^ (δ ^ 2) := by
  refine le_trans ?_ (raised_product_bound δ hδ)
  rw [mul_assoc, mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← mul_pow]
  exact Nat.le_self_pow (by omega) _

def main_hypothesis_bundle_derivation_property_equivalence {F : Type} [Field F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → sc_extended_class) : Prop :=
  z ≤ 10 ∧ (∀ i, (lam i).IsHomogeneous 1 ∧ (mu i).IsHomogeneous 1) ∧
    (∀ i, bind₁ lam (mu i) = X i) ∧ (∀ i, bind₁ mu (lam i) = X i) ∧
    (∀ i, aeval ξ (lam i) = x i) ∧
    ∀ j : Fin 10, z ≤ j.val → lead_condition j (m j) ∧ (m j).totalDegree ≤ δ ∧ aeval ξ (m j) = 0 ∧
      aeval ξ (pderiv j (m j)) ≠ 0

def motivic_polynomial_invariant (z A poly_bounded_at : ℕ) (lam mu m : Fin 10 → sc_extended_class) : Prop :=
  (∀ i, mv_polynomial_l1_norm_height_bounds_and_derivations (lam i) ≤ A ∧ mv_polynomial_l1_norm_height_bounds_and_derivations (mu i) ≤ A) ∧ ∀ j : Fin 10, z ≤ j.val → mv_polynomial_l1_norm_height_bounds_and_derivations (m j) ≤ poly_bounded_at

lemma strong_implies_auxiliary {F : Type} [Field F] {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → sc_extended_class} (h : full_solution_conditions x z δ ξ lam mu m) : main_hypothesis_bundle_derivation_property_equivalence x z δ ξ lam mu m := by
  obtain ⟨hz, ⟨hl, hm, hi1, norm_inv_two_i_complex_le_one⟩, hx, hT, boolean_component_weight⟩ := h
  exact ⟨hz, fun i => ⟨(hl i).1, (hm i).1⟩, hi1, norm_inv_two_i_complex_le_one, hx, fun j hj =>
    ⟨(hT j hj).1, (hT j hj).2.1, (boolean_component_weight j hj).1, (boolean_component_weight j hj).2⟩⟩

lemma auxiliary_plus_complexity_implies_strong {F : Type} [Field F] {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → sc_extended_class} (h : main_hypothesis_bundle_derivation_property_equivalence x z δ ξ lam mu m) (hn : motivic_polynomial_invariant z (2 ^ (δ ^ 2)) (2 ^ (δ ^ 2)) lam mu m) :
    full_solution_conditions x z δ ξ lam mu m := by
  obtain ⟨hz, hh, hi1, norm_inv_two_i_complex_le_one, hx, hj⟩ := h
  exact ⟨hz, ⟨fun i => ⟨(hh i).1, (hn.1 i).1⟩, fun i => ⟨(hh i).2, (hn.1 i).2⟩, hi1, norm_inv_two_i_complex_le_one⟩, hx,
    fun j eval2_eq_upper_half => ⟨(hj j eval2_eq_upper_half).1, (hj j eval2_eq_upper_half).2.1, hn.2 j eval2_eq_upper_half⟩,
    fun j eval2_eq_upper_half => ⟨(hj j eval2_eq_upper_half).2.2.1, (hj j eval2_eq_upper_half).2.2.2⟩⟩

lemma bind1_reconstruction_identity (h1b : substitution_degree_bounds) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b)
    (i : Fin 10) : bind₁ (minus_endomorphism j c) (apply_equiv_x j c i) = X i := by
  have := (h1b 10 j c b hb (X i)).2.2.2.2.2.1
  rwa [bind₁_X_right] at this

lemma bind1_substitution_at_variable (h1b : substitution_degree_bounds) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b)
    (i : Fin 10) : bind₁ (apply_equiv_x j c) (minus_endomorphism j c i) = X i := by
  have := (h1b 10 j c b hb (X i)).2.2.2.2.1
  rwa [bind₁_X_right] at this

lemma aeval_bind1_substitution_adic_absolute_value_bounds {F : Type} [Field F] (h1b : substitution_degree_bounds) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ)
    (hb : ∀ i, c i ≤ b) (ξ : Fin 10 → F) (P : sc_extended_class) :
    aeval (evaluate_substitution_poly j c ξ) (bind₁ (apply_equiv_x j c) P) = aeval ξ P := by
  rw [aeval_bind₁]
  have e : (fun i => aeval (evaluate_substitution_poly j c ξ) (apply_equiv_x j c i)) = ξ := by
    funext i
    have e1 : aeval (evaluate_substitution_poly j c ξ) (apply_equiv_x j c i) = aeval ξ (bind₁ (minus_endomorphism j c) (apply_equiv_x j c i)) := by
      rw [aeval_bind₁]; rfl
    rw [e1, bind1_reconstruction_identity h1b j c b hb i, aeval_X]
  rw [e]

lemma bind1_preserves_homogeneity_adic_absolute_value_bounds (f : Fin 10 → sc_extended_class) (hf : ∀ i, (f i).IsHomogeneous 1) (P : sc_extended_class) (hP : P.IsHomogeneous 1) :
    (bind₁ f P).IsHomogeneous 1 := by
  have := hP.aeval (g := f) hf
  simpa using this

lemma substitution_poly_is_homogeneous (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (apply_equiv_x j c i).IsHomogeneous 1 := by
  unfold apply_equiv_x
  split_ifs
  · exact (isHomogeneous_X ℤ i).add (by
      simpa using (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j))
  · exact isHomogeneous_X ℤ i

lemma variable_poly_is_homogeneous (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (minus_endomorphism j c i).IsHomogeneous 1 := by
  unfold minus_endomorphism
  split_ifs
  · exact (isHomogeneous_X ℤ i).sub (by
      simpa using (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j))
  · exact isHomogeneous_X ℤ i

lemma preserved_under_substitution_adic_absolute_value_bounds_2 {F : Type} [Field F] (h1b : substitution_degree_bounds) {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → sc_extended_class} (h : main_hypothesis_bundle_derivation_property_equivalence x z δ ξ lam mu m) (ring_int_embedding : Fin 10) (hj0 : ring_int_embedding.val < z)
    (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b) :
    main_hypothesis_bundle_derivation_property_equivalence x z δ (evaluate_substitution_poly ring_int_embedding c ξ) (bind_family_polynomials ring_int_embedding c lam) (bind_moment_polynomials ring_int_embedding c mu) (bind_family_polynomials ring_int_embedding c m) := by
  obtain ⟨hz, hh, hi1, norm_inv_two_i_complex_le_one, hx, hj⟩ := h
  refine ⟨hz, fun i => ⟨bind1_preserves_homogeneity_adic_absolute_value_bounds _ (substitution_poly_is_homogeneous ring_int_embedding c) _ (hh i).1,
    bind1_preserves_homogeneity_adic_absolute_value_bounds _ (fun k => (hh k).2) _ (variable_poly_is_homogeneous ring_int_embedding c i)⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [bind_moment_polynomials]
    rw [bind₁_bind₁]
    have e : (fun k => bind₁ (bind_family_polynomials ring_int_embedding c lam) (mu k)) = apply_equiv_x ring_int_embedding c := by
      funext k
      show bind₁ (fun i' => bind₁ (apply_equiv_x ring_int_embedding c) (lam i')) (mu k) = _
      rw [← bind₁_bind₁, hi1 k, bind₁_X_right]
    rw [e, bind1_substitution_at_variable h1b ring_int_embedding c b hb i]
  · intro i
    simp only [bind_family_polynomials]
    rw [bind₁_bind₁]
    have e : (fun k => bind₁ (bind_moment_polynomials ring_int_embedding c mu) (apply_equiv_x ring_int_embedding c k)) = mu := by
      funext k
      show bind₁ (fun i' => bind₁ mu (minus_endomorphism ring_int_embedding c i')) (apply_equiv_x ring_int_embedding c k) = mu k
      rw [← bind₁_bind₁, bind1_reconstruction_identity h1b ring_int_embedding c b hb k, bind₁_X_right]
    rw [e, norm_inv_two_i_complex_le_one i]
  · intro i
    simp only [bind_family_polynomials]
    rw [aeval_bind1_substitution_adic_absolute_value_bounds h1b ring_int_embedding c b hb, hx i]
  · intro j eval2_eq_upper_half
    obtain ⟨hL, hd, h0, hp⟩ := hj j eval2_eq_upper_half
    have hlt : ring_int_embedding < j := by rw [Fin.lt_def]; omega
    have E := h1b 10 ring_int_embedding c b hb (m j)
    refine ⟨⟨(E.2.2.2.2.2.2 j hlt).1 hL.1, ?_⟩, ?_, ?_, ?_⟩
    · simp only [bind_family_polynomials]; rw [E.1]; exact hL.2
    · simp only [bind_family_polynomials]; rw [E.1]; exact hd
    · simp only [bind_family_polynomials]; rw [aeval_bind1_substitution_adic_absolute_value_bounds h1b ring_int_embedding c b hb, h0]
    · simp only [bind_family_polynomials]; rw [(E.2.2.2.2.2.2 j hlt).2, aeval_bind1_substitution_adic_absolute_value_bounds h1b ring_int_embedding c b hb]; exact hp

lemma coefficient_of_X_is_one (i : Fin 10) : mv_polynomial_l1_norm_height_bounds_and_derivations (X i : sc_extended_class) = 1 := by
  have := elliptic_torsion_conjecture.G.elliptic_curve_lattice_period.nat_abs_sum_monomial_polynomial_coefficient_nat_abs_sum (σ := Fin 10) (Finsupp.single i 1) 1
  simpa [X] using this

lemma preserved_under_substitution_adic_absolute_value_bounds_3 {F : Type} [Field F] (h1b : substitution_degree_bounds) {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → sc_extended_class} (h : main_hypothesis_bundle_derivation_property_equivalence x z δ ξ lam mu m) (A poly_bounded_at : ℕ) (hA : 1 ≤ A)
    (hn : motivic_polynomial_invariant z A poly_bounded_at lam mu m) (ring_int_embedding : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b) :
    motivic_polynomial_invariant z (A * (b + 1)) (poly_bounded_at * (b + 1) ^ δ) (bind_family_polynomials ring_int_embedding c lam) (bind_moment_polynomials ring_int_embedding c mu) (bind_family_polynomials ring_int_embedding c m) := by
  obtain ⟨hz, hh, hi1, norm_inv_two_i_complex_le_one, hx, hj⟩ := h
  refine ⟨fun i => ⟨?_, ?_⟩, fun j eval2_eq_upper_half => ?_⟩
  · simp only [bind_family_polynomials]
    have E := (h1b 10 ring_int_embedding c b hb (lam i)).2.2.1
    refine E.trans ?_
    apply Nat.mul_le_mul (hn.1 i).1
    calc (b + 1) ^ (lam i).totalDegree ≤ (b + 1) ^ 1 :=
          Nat.pow_le_pow_right (by omega) (hh i).1.totalDegree_le
      _ = b + 1 := pow_one _
  · simp only [bind_moment_polynomials]
    have E := (elliptic_torsion_conjecture.G.bind1_bound_coeff_and_degree_height_bounds_and_derivations_3 (Fin 10) (Fin 10) (minus_endomorphism ring_int_embedding c i) mu).1 A hA
      (fun k => (hn.1 k).2)
    refine E.trans ?_
    have hs : mv_polynomial_l1_norm_height_bounds_and_derivations (minus_endomorphism ring_int_embedding c i) ≤ b + 1 := by
      have E2 := (h1b 10 ring_int_embedding c b hb (X i)).2.2.2.1
      rw [bind₁_X_right, coefficient_of_X_is_one, totalDegree_X, one_mul, pow_one] at E2
      exact E2
    have total_coeff_degree : A ^ (minus_endomorphism ring_int_embedding c i).totalDegree ≤ A := by
      calc A ^ (minus_endomorphism ring_int_embedding c i).totalDegree ≤ A ^ 1 :=
            Nat.pow_le_pow_right hA (variable_poly_is_homogeneous ring_int_embedding c i).totalDegree_le
        _ = A := pow_one _
    calc mv_polynomial_l1_norm_height_bounds_and_derivations (minus_endomorphism ring_int_embedding c i) * A ^ (minus_endomorphism ring_int_embedding c i).totalDegree ≤ (b + 1) * A :=
          Nat.mul_le_mul hs total_coeff_degree
      _ = A * (b + 1) := mul_comm _ _
  · simp only [bind_family_polynomials]
    have E := (h1b 10 ring_int_embedding c b hb (m j)).2.2.1
    refine E.trans ?_
    exact Nat.mul_le_mul (hn.2 j eval2_eq_upper_half) (Nat.pow_le_pow_right (by omega) (hj j eval2_eq_upper_half).2.1)

lemma norm_mono_le_two {z A poly_bounded_at A' weight_bound_3 : ℕ} {lam mu m : Fin 10 → sc_extended_class} (h : motivic_polynomial_invariant z A poly_bounded_at lam mu m)
    (hA : A ≤ A') (hB : poly_bounded_at ≤ weight_bound_3) : motivic_polynomial_invariant z A' weight_bound_3 lam mu m :=
  ⟨fun i => ⟨(h.1 i).1.trans hA, (h.1 i).2.trans hA⟩, fun j hj => (h.2 j hj).trans hB⟩

end elliptic_torsion_conjecture.X.adic_absolute_value_bounds

namespace elliptic_torsion_conjecture.X

open MvPolynomial elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E

theorem main_theorem_valuation_height_main_3 (h1b : substitution_degree_bounds) : almost_complex_lattice_automorphic := by
  intro F _ _ x z δ ξ lam mu m hδ hS hlm hm delta_x_expansion_sum delta_eq_difference c1 c2 hj1 hj2 hc1 norm_inv_two_complex_le_one
  have hpre := adic_absolute_value_bounds.strong_implies_auxiliary hS
  have quadratic_form_real_part_nonnegativity : adic_absolute_value_bounds.motivic_polynomial_invariant z (2 ^ δ) (2 ^ δ) lam mu m := ⟨hlm, hm⟩
  have hA : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
  have h_adic_bound := adic_absolute_value_bounds.preserved_under_substitution_adic_absolute_value_bounds_2 h1b hpre delta_x_expansion_sum hj1 c1 _ hc1
  have hn1 := adic_absolute_value_bounds.preserved_under_substitution_adic_absolute_value_bounds_3 h1b hpre _ _ hA quadratic_form_real_part_nonnegativity delta_x_expansion_sum c1 _ hc1
  have hA1 : 1 ≤ 2 ^ δ * (δ ^ 14 + 1 + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_subst_bound := adic_absolute_value_bounds.preserved_under_substitution_adic_absolute_value_bounds_2 h1b h_adic_bound delta_eq_difference hj2 c2 _ norm_inv_two_complex_le_one
  have hn2 := adic_absolute_value_bounds.preserved_under_substitution_adic_absolute_value_bounds_3 h1b h_adic_bound _ _ hA1 hn1 delta_eq_difference c2 _ norm_inv_two_complex_le_one
  have main_result_diagonalization_polynomial_relations := adic_absolute_value_bounds.raised_product_bound δ hδ
  have reindex_family_via_equiv_structure_transfer_via_reindexing := adic_absolute_value_bounds.single_product_bound δ hδ
  have hb1 : 1 ≤ (δ ^ 62 + 2) ^ δ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hb2 : 1 ≤ δ ^ 62 + 2 := by omega
  refine ⟨adic_absolute_value_bounds.auxiliary_plus_complexity_implies_strong h_adic_bound (adic_absolute_value_bounds.norm_mono_le_two hn1 ?_ ?_),
    adic_absolute_value_bounds.auxiliary_plus_complexity_implies_strong h_subst_bound (adic_absolute_value_bounds.norm_mono_le_two hn2 ?_ ?_)⟩
  · refine le_trans ?_ reindex_family_via_equiv_structure_transfer_via_reindexing
    calc 2 ^ δ * (δ ^ 14 + 1 + 1) = 2 ^ δ * (δ ^ 14 + 2) * 1 := by ring
      _ ≤ 2 ^ δ * (δ ^ 14 + 2) * (δ ^ 62 + 2) := Nat.mul_le_mul_left _ hb2
  · refine le_trans ?_ main_result_diagonalization_polynomial_relations
    calc 2 ^ δ * (δ ^ 14 + 1 + 1) ^ δ = 2 ^ δ * (δ ^ 14 + 2) ^ δ * 1 := by ring
      _ ≤ 2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ := Nat.mul_le_mul_left _ hb1
  · refine le_trans (le_of_eq ?_) reindex_family_via_equiv_structure_transfer_via_reindexing; ring
  · refine le_trans (le_of_eq ?_) main_result_diagonalization_polynomial_relations; ring

end elliptic_torsion_conjecture.X
