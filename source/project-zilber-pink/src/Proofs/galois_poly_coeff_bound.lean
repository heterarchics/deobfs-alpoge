import Proofs.coefficient_state_sequence
import Proofs.matrix_subring_valuation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.matrix_eigenspace_communication
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence.eigenvalue_polynomial_evaluation
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ}

theorem zero_implies_property (c : D.matrix_entrywise_bounded_analytic y) (σ : ℂ ≃+* ℂ) (a : ℂ) : Commute ((filter_mul_step D y a).map σ) (D.embed_right_real y) := by
  have k : Commute (σ.symm.mapMatrix (D.embed_right_real y)) (D.embed_right_real y) := by
    have := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) (unit_conjugate y) (σ.symm ∘ unit_conjugate y)
    rw [show ad D.L ℂ (unit_conjugate y) *ᵥ _ = 0 from diagonal_orthogonal_to_ring_homomorphism c _, ad_zero_simultaneous_diagonalization_lie] at this
    exact (congrArg (Commute · _) (map_ad_map σ.symm.toRingHom (unit_conjugate y))).mpr (sub_eq_zero.1 this.symm).symm
  exact (congrArg (Commute _) (σ.mapMatrix.apply_symm_apply _)).mp ((commute_scalar_matrix a k).map σ.mapMatrix).symm
theorem surjectivity_bound (property_N : matrix_quadratic_form_bounds.F.structural_axioms) (c : D.matrix_entrywise_bounded_analytic y) (K : vector_field_and_frame_conditions) [FiniteDimensional ℚ K] [IsGalois ℚ K] (scaling_factor_is_one_and_matrix_factorization : I ∈ K) (period_domain_implies_product_expansion : ∀ i, unit_conjugate y i ∈ K) :
    ∃ s : List (ℂ ≃+* ℂ), s.length ≤ Module.finrank ℚ K ∧ (∀ i j, D.filter_add_step y i j ∈ K ∧ D.pm y i j ∈ K) ∧
      (∀ τ : K ≃ₐ[ℚ] K, ∃! i : Fin s.length, ∀ a : K, s.get i a = τ a) ∧ ∀ a ∈ K, a ≠ 0 → ∃ g, D.matroid_isomorphism D g ∧ map_submodule_by_linear D g y = y ∧
        g.map Rat.cast = (s.map fun σ : ℂ ≃+* ℂ => (filter_mul_step D y a).map σ).prod := by
  classical
  let ι : sq_matrix D.n K →+* sq_matrix D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have submatrix_2 : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have height_zero_real : D.embed_right_real y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, period_domain_implies_product_expansion i⟩, map_ad_map _ _⟩
  have matrix_left_inverse : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.filter_add_step y ∈ ι.range := neg_mem (submatrix_2 _ matrix_left_inverse _ (add_mem (submatrix_2 _ scaling_factor_is_one_and_matrix_factorization _ height_zero_real) (pow_mem height_zero_real 2)))
  have r2 : D.pm y ∈ ι.range := submatrix_2 _ matrix_left_inverse _ (sub_mem (submatrix_2 _ scaling_factor_is_one_and_matrix_factorization _ height_zero_real) (pow_mem height_zero_real 2))
  have en : ∀ M ∈ ι.range, ∀ i j, M i j ∈ K := fun _ ⟨M, e⟩ i j => e ▸ (M i j).2
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (property_N K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  replace hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := hs
  have cm := fun σ a b => commute_scalar_matrix b (zero_implies_property c σ a)
  obtain ⟨l, l1, choice_q_H_pi_bound⟩ : ∃ l : List (K ≃ₐ[ℚ] K), l.Nodup ∧ ∀ τ, τ ∈ l :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, fun τ => Finset.mem_toList.2 (Finset.mem_univ τ)⟩
  refine ⟨l.map s, (List.length_map _).trans_le (l1.length_le_card.trans AlgEquiv.card_le),
    fun i j => ⟨en _ r1 i j, en _ r2 i j⟩, fun τ => ?_, fun a preserves_mem a0 => ?_⟩
  · obtain ⟨i, p, rfl⟩ := List.getElem_of_mem (choice_q_H_pi_bound τ)
    refine ⟨⟨i, by simpa using p⟩, fun a => by simp [hs], fun j k => Fin.ext ((l1.getElem_inj_iff (hi := by
      simpa using j.2) (hj := p)).1 (AlgEquiv.ext fun a => Subtype.ext (by simpa [hs] using k a)))⟩
  obtain ⟨m, hm⟩ : filter_mul_step D y a ∈ ι.range := add_mem (add_mem (submatrix_2 _ preserves_mem _ r1) (submatrix_2 _ (inv_mem preserves_mem) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (filter_mul_step D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ => by
    have := Commute.map (Commute.of_map inj (x := m.map (τ⁻¹ * ρ)) (y := m) (by
      rw [← e, hm]; exact cm _ a a)) (τ : K →+* K).mapMatrix
    rwa [mp, mul_inv_cancel_left] at this
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (choice_q_H_pi_bound τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, choice_q_H_pi_bound _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  have eg : (of g).map (Rat.cast : ℚ → ℂ) = ((l.map s).map fun σ : ℂ ≃+* ℂ => (filter_mul_step D y a).map σ).prod := by
    rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (filter_mul_step D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
      ← List.map_map, ← map_list_prod]
    exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
  obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ : parabolic_automorphism_structure D.L ((of g).map (Rat.cast : ℚ → ℂ)) ∧ IsUnit ((of g).map (Rat.cast : ℚ → ℂ)) ∧
      (of g).map (Rat.cast : ℚ → ℂ) *ᵥ unit_conjugate y = unit_conjugate y := by
    rw [eg]
    refine List.prod_induction (fun M => parabolic_automorphism_structure D.L M ∧ IsUnit M ∧ M *ᵥ unit_conjugate y = unit_conjugate y) (fun M M' p q => ⟨p.1.mul q.1,
      p.2.1.mul q.2.1, by rw [← mulVec_mulVec, q.2.2, p.2.2]⟩) ⟨fun x => by rw [one_mul, mul_one, one_mulVec], isUnit_one,
        one_mulVec _⟩ fun M k => ?_
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 k
    obtain ⟨h1, h2⟩ := involutory_ad_unitary c.1 a0
    have z : filter_mul_step D y a *ᵥ (σ.symm ∘ unit_conjugate y) = σ.symm ∘ unit_conjugate y := by
      rw [eigenvector_scaling_formula a (s := 0) (by rw [adjoin_matrix, smul_mulVec, show ad D.L ℂ (unit_conjugate y) *ᵥ _ = 0 from diagonal_orthogonal_to_ring_homomorphism c _, smul_zero, zero_smul])]
      simp [prod_pow_units]
    refine ⟨ad_intertwining_map σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr h1),
      (IsUnit.of_mul_eq_one _ h2).map σ.mapMatrix, funext fun i => ?_⟩
    have := σ.toRingHom.map_mulVec (filter_mul_step D y a) (σ.symm ∘ unit_conjugate y) i
    rw [z, show σ.toRingHom ∘ σ.symm ∘ unit_conjugate y = unit_conjugate y from funext fun j => σ.apply_symm_apply _] at this
    exact this.symm.trans (σ.apply_symm_apply _)
  have fx : map_to_real_x (of g) *ᵥ y = y := funext fun i => ofReal_injective (congrFun ((mat_vec_mul_commutes_real_embedding _ y).trans ((congrArg (· *ᵥ unit_conjugate y)
    (Matrix.ext fun i j => ofReal_ratCast _)).trans eta2_over_eta3_cubed)) i)
  exact ⟨of g, homomorphism_yields_map c.1 g1 g2 fx, fx, eg⟩

end almost_complex_lattice_automorphic.H.matrix_eigenspace_communication

namespace almost_complex_lattice_automorphic.transcendence_flatness_framework.matrix_subring_valuation_approximation
open Matrix Complex Polynomial almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.H.matrix_eigenspace_communication
open almost_complex_lattice_automorphic.N.bounded_integrality (bounded_integral_element_bounded_integrality integrality_sum_finite one_bounded_integral_bounded_integrality zero_bounded_integral)
open fast_growing_bounds_algebraic (A growth_param_conditions)
variable {n d e R j T Z : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} {K : vector_field_and_frame_conditions} {a : ℂ} {f : ℤ[X]}

theorem prime_in_base_ring {a b : ℕ} (z : 2 ≤ Z) (p : a ≤ Z ^ d) (q : b ≤ Z ^ e) : a + b ≤ Z ^ (d + e + 1) := by
  have := p.trans (Nat.pow_le_pow_right (by omega) (d.le_add_right e))
  have := q.trans (Nat.pow_le_pow_right (by omega) (e.le_add_left d))
  have := Nat.mul_le_mul_left (Z ^ (d + e)) z
  rw [pow_succ]
  omega
theorem p_is_unit {a b : ℕ} (p : a ≤ Z ^ d) (q : b ≤ Z ^ e) : a * b ≤ Z ^ (d + e) := (Nat.mul_le_mul p q).trans_eq (pow_add ..).symm
theorem conditional_select (z : 2 ≤ Z) (k : ℕ) : k ≤ Z ^ k := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left z k)
theorem int_poly_eval_abs_bound {x : ℤ} (d : f.natDegree ≤ T) (c : ∀ i, |f.coeff i| ≤ T) (z : 2 ≤ Z) (h : x.natAbs ≤ Z ^ e) :
    (f.eval x).natAbs ≤ Z ^ ((T + 1) * T + e * T) := by
  have h' : |x| ≤ (Z : ℤ) ^ e := by rw [← Int.natCast_natAbs]; exact_mod_cast h
  have : |f.eval x| ≤ ((T + 1) * T : ℕ) * ((Z : ℤ) ^ e) ^ T := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le d)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (T * ((Z : ℤ) ^ e) ^ T) fun i m => ?_).trans_eq
      (by simp [mul_assoc]))
    rw [abs_mul, abs_pow]
    exact mul_le_mul (c i) ((pow_le_pow_left₀ (abs_nonneg _) h' i).trans (pow_le_pow_right₀ (one_le_pow₀ (by omega))
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 m)))) (by positivity) (by positivity)
  refine le_trans ?_ (p_is_unit (conditional_select z _) (pow_mul Z e T).ge)
  rw [← Int.natCast_natAbs] at this
  exact_mod_cast this
theorem shift_indicator_def {x : ℤ} (d : f.natDegree ≤ T) (c : ∀ i, |f.coeff i| ≤ T) (z : 2 ≤ Z) (h : x.natAbs ≤ Z ^ e) (h0 : f.eval x ≠ 0) :
    ∃ a : ℤ, T ≤ a.natAbs ∧ a.natAbs ≤ Z ^ (e + ((T + 1) * T + e * T + (T + e + 1)) + 1) ∧ f.eval x ∣ f.eval a := by
  have u := Nat.le_mul_of_pos_left (T + x.natAbs) (Int.natAbs_pos.2 h0)
  have v := prime_in_base_ring z h (p_is_unit (int_poly_eval_abs_bound d c z h) (prime_in_base_ring z (conditional_select z T) h))
  have w : f.eval x ∣ ((f.eval x).natAbs * (T + x.natAbs) : ℕ) := Int.dvd_natCast.2 (dvd_mul_right _ _)
  generalize (f.eval x).natAbs * (T + x.natAbs) = p at u v w
  exact ⟨x + p, by omega, le_trans (by omega) v, by
    simpa using ((w.trans (dvd_of_eq (add_sub_cancel_left x p).symm)).trans (sub_dvd_eval_sub (x + p) x f)).add (dvd_refl _)⟩
theorem base_case_zero_index (f_preserves_bound : growth_param_conditions R) (m : f.Monic) (d : f.natDegree ≤ A 1 R) (r : ∀ z : ℂ, aeval z f = 0 → fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (A 1 R) z) (i : ℕ) :
    |f.coeff i| ≤ A 4 R := by
  have b := coeff_bdd_of_roots_le (B := A 1 R + 1) (Int.castRingHom ℂ) m (IsAlgClosed.splits _) d
    (fun z k => (fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ z (r z ((eval_map_algebraMap f z).symm.trans (isRoot_of_mem_roots k)))).1) i
  rw [coeff_map, eq_intCast, Complex.norm_intCast, max_eq_left (le_add_of_nonneg_left (Nat.cast_nonneg _))] at b
  have : (A 1 R + 1) ^ A 1 R * (A 1 R).choose (A 1 R / 2) ≤ A 4 R := fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound le_rfl
    (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide))) (fast_growing_bounds_algebraic.gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide))) ((Nat.choose_le_two_pow _ _).trans
      (fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)) (fast_growing_bounds_algebraic.gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide))))
  exact_mod_cast b.trans (show _ ≤ (A 4 R : ℝ) by exact_mod_cast this)
theorem integral_i (f_preserves_bound : growth_param_conditions R) : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry R I := ⟨X ^ 2 + C 1, (monic_X_pow_add_C 1 two_ne_zero).ne_zero,
  natDegree_X_pow_add_C.trans_le (le_trans (by decide) f_preserves_bound), fun i => by
    have : 65536 ≤ R := f_preserves_bound
    rw [coeff_add, coeff_X_pow, coeff_C, abs_le]
    split_ifs <;> omega, by simp⟩

theorem galois_equiv_extension_to_complex (K : vector_field_and_frame_conditions) [IsGalois ℚ K] (σ : ℂ ≃+* ℂ) : ∃ τ : K ≃ₐ[ℚ] K, ∀ a : K, σ a = τ a :=
  ⟨σ.toRingHom.toRatAlgHom.restrictNormal' K, fun a => (σ.toRingHom.toRatAlgHom.restrictNormal_commutes K a).symm⟩
theorem algebraic_int_closed_under_ring_equiv [IsGalois ℚ K] (σ : ℂ ≃+* ℂ) (h : bounded_integral_element_bounded_integrality K d a) : bounded_integral_element_bounded_integrality K d (σ a) :=
  ⟨(galois_equiv_extension_to_complex K σ).elim fun τ e => (congrArg (· ∈ K) (e ⟨a, h.1⟩)).mpr (τ _).2, (congrArg (IsIntegral ℤ) ((map_mul σ _ _).trans
    (by rw [map_natCast]))).mp (h.2.1.map σ.toRingHom.toIntAlgHom), fun τ => h.2.2 (σ.trans τ)⟩
theorem identity_matrix_entry_algebraic_integer (d0 : 0 < d) (i j : Fin n) : bounded_integral_element_bounded_integrality K d ((1 : sq_matrix n ℂ) i j) := by
  rw [one_apply]
  split
  exacts [one_bounded_integral_bounded_integrality d0, zero_bounded_integral]
theorem matrix_product_algebraic_integer_bound (L : List (sq_matrix n ℂ)) (h : ∀ M ∈ L, ∀ i j, bounded_integral_element_bounded_integrality K d (M i j)) (i j : Fin n) :
    bounded_integral_element_bounded_integrality K ((d * (n + 1)) ^ L.length) (L.prod i j) := by
  induction L generalizing i with
  | nil => exact identity_matrix_entry_algebraic_integer one_pos i j
  | cons M L ih =>
    rw [List.prod_cons, List.length_cons, pow_succ', mul_right_comm, mul_apply]
    exact integrality_sum_finite (fun k _ => (h M List.mem_cons_self i k).mul (ih (fun M m => h M (List.mem_cons_of_mem _ m)) k)) (by simp)
theorem entry_algebraic_integer_bound (b : bounded_integral_element_bounded_integrality K d a) (b' : bounded_integral_element_bounded_integrality K d a⁻¹) (p : ∀ i j, bounded_integral_element_bounded_integrality K e (D.filter_add_step y i j) ∧ bounded_integral_element_bounded_integrality K e (D.pm y i j)) (d0 : 0 < d) (e0 : 0 < e)
    (i j : Fin D.n) : bounded_integral_element_bounded_integrality K (d * 2 * e * 2 * 2) (filter_mul_step D y a i j) := by
  refine (congrArg _ ?_).mp ((((b.add (one_bounded_integral_bounded_integrality d0).neg_2 le_rfl).mul (p i j).1).add
    ((b'.add (one_bounded_integral_bounded_integrality d0).neg_2 le_rfl).mul (p i j).2) le_rfl).add (identity_matrix_entry_algebraic_integer (by positivity) i j) le_rfl)
  simp only [filter_mul_step, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring
theorem rational_algebraic_integer_denominator_divides {x : ℚ} (d0 : 0 < d) (h : bounded_integral_element_bounded_integrality K d x) : x.den ∣ d ∧ ∀ {R j}, growth_param_conditions R → d ≤ A j R → fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (A (j + 2) R) x := by
  obtain ⟨w, e : (w : ℚ) = _⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)
    (x := d * x)).1 (by simpa using h.2.1))
  have e' : x = w / (d : ℤ) := by rw [e, Int.cast_natCast, mul_div_cancel_left₀ _ (by positivity)]
  refine ⟨Int.natCast_dvd_natCast.1 (by rw [e', ← Rat.divInt_eq_div]; exact Rat.den_dvd _ _), fun f_preserves_bound l => ?_⟩
  have b : |x| ≤ d := by exact_mod_cast (norm_ratCast x).ge.trans (h.2.2 (.refl ℂ))
  have c : |w| ≤ (d * d : ℕ) := by
    have : |(w : ℚ)| ≤ d * d := by rw [e, abs_mul, Nat.abs_cast]; gcongr
    exact_mod_cast this
  refine fast_growing_bounds_algebraic.K.P.height_of_map_injective (Rat.castHom ℂ) ?_
  rw [e', map_div₀, map_intCast, map_intCast]
  exact fast_growing_bounds_algebraic.transcendence_flatness_framework.mem_A_j_div_mem_A_j f_preserves_bound (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.alpha_k_is_integer (c.trans (Int.ofNat_le.2 (fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound l l))) (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)))
    (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.alpha_k_is_integer ((Nat.abs_cast d).trans_le (Int.ofNat_le.2 (fast_growing_bounds_algebraic.gl_scaling_invariance.up l (Nat.le_succ _)))) (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)))

def theta_operator_algebra (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) (v : vec_2 D.n ℂ) : Prop := ∃ s : ℂ, (s = 0 ∨ s = 1 ∨ s = -1) ∧ adjoin_matrix D.L (unit_conjugate y) *ᵥ v = s • v
theorem special_values (a : ℂ) : prod_pow_units a 0 = 1 ∧ prod_pow_units a 1 = a⁻¹ ∧ prod_pow_units a (-1) = a := by norm_num [prod_pow_units]
theorem galois_orbit_eigenvector_product [IsGalois ℚ K] {v : vec_2 D.n ℂ} (d0 : 0 < d) (b : bounded_integral_element_bounded_integrality K d a) (b' : bounded_integral_element_bounded_integrality K d a⁻¹) (p : ∀ σ : ℂ ≃+* ℂ, theta_operator_algebra D y (σ ∘ v))
    (L : List (ℂ ≃+* ℂ)) : ∃ l, bounded_integral_element_bounded_integrality K (d ^ L.length) l ∧ (L.map fun σ : ℂ ≃+* ℂ => (filter_mul_step D y a).map σ).prod *ᵥ v = l • v := by
  induction L with
  | nil => exact ⟨1, one_bounded_integral_bounded_integrality one_pos, (one_mulVec v).trans (one_smul _ v).symm⟩
  | cons σ L ih =>
    obtain ⟨l, h, e⟩ := ih
    obtain ⟨s, m, k⟩ := p σ.symm
    refine ⟨l * σ (prod_pow_units a s), h.mul (algebraic_int_closed_under_ring_equiv σ ?_), ?_⟩
    · rcases m with rfl | rfl | rfl
      exacts [(congrArg _ (special_values a).1).mpr (one_bounded_integral_bounded_integrality d0), (congrArg _ (special_values a).2.1).mpr b', (congrArg _ (special_values a).2.2).mpr b]
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, e, mulVec_smul, mul_smul]
    refine congrArg _ (funext fun i => ?_)
    have := σ.toRingHom.map_mulVec (filter_mul_step D y a) (σ.symm ∘ v) i
    rw [eigenvector_scaling_formula a k, show σ.toRingHom ∘ σ.symm ∘ v = v from funext fun j => σ.apply_symm_apply _] at this
    exact this.symm.trans ((map_mul σ _ _).trans (congrArg _ (σ.apply_symm_apply _)))
theorem smul_linear_map {O : ValuationSubring ℂ} {H H' M : sq_matrix n ℂ} (h1 : H ∈ of_entries _ O.toSubring) (h2 : H' ∈ of_entries _ O.toSubring) (i : H * H' = 1)
    {v : vec_2 n ℂ} {κ μ : ℂ} (v0 : v ≠ 0) (kappa_witness : κ ≠ 0) (a : M *ᵥ v = κ • v) (b : (H * M) *ᵥ v = μ • v) :
    O.valuation μ = O.valuation κ := by
  have : Nonempty (Fin n) := (Function.ne_iff.1 v0).nonempty
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (v j)
  have ring_int_embedding : 0 < O.valuation (v j) := (Function.ne_iff.1 v0).elim fun i e => (O.valuation.pos_iff.2 e).trans_le (hj i)
  have k : ∀ M ∈ of_entries _ O.toSubring, O.valuation ((M *ᵥ v) j) ≤ O.valuation (v j) := fun M m => by
    rw [mulVec, dotProduct]
    exact O.valuation.map_sum_le fun i _ => (map_mul _ _ _).trans_le ((mul_le_of_le_one_left'
      ((O.valuation_le_one_iff _).2 (matrix_subring_entrywise_iff.1 m j i))).trans (hj i))
  have e1 : H *ᵥ v = (κ⁻¹ * μ) • v := by rw [mul_smul, ← b, ← mulVec_mulVec, a, mulVec_smul, inv_smul_smul₀ kappa_witness]
  have e2 : v = (κ⁻¹ * μ) • H' *ᵥ v := by rw [← mulVec_smul, ← e1, mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]
  have matrix_right_inverse := k H h1
  rw [e1, Pi.smul_apply, smul_eq_mul, map_mul, mul_le_iff_le_one_left ring_int_embedding] at matrix_right_inverse
  rw [← mul_inv_cancel_left₀ kappa_witness μ, map_mul, matrix_right_inverse.antisymm ((le_mul_iff_one_le_left ring_int_embedding).1
    (((congrArg O.valuation (congrFun e2 j)).trans (map_mul _ _ _)).trans_le (mul_le_mul_right (k H' h2) _))), mul_one]
theorem nondegenerate_implies_pure (h : y ∈ D.X) {O : ValuationSubring ℂ} {G H H' : sq_matrix D.n ℂ} (h1 : H ∈ of_entries _ O.toSubring) (h2 : H' ∈ of_entries _ O.toSubring)
    (i : H * H' = 1) (e : G = H * filter_mul_step D y a) (cm : Commute G (D.embed_right_real y)) (a0 : a ≠ 0) (p1 : O.valuation a < 1) {v : vec_2 D.n ℂ} {μ : ℂ}
    (b : G *ᵥ v = μ • v) : theta_operator_algebra D y v := by
  have c : _ * _ * _ = _ := real_vector_in_range (connectedComponentIn_subset _ _ h)
  have k : ∀ s κ w, prod_pow_units a s = κ → κ ≠ 0 → adjoin_matrix D.L (unit_conjugate y) *ᵥ w = s • w → G *ᵥ w = μ • w → w = 0 ∨ O.valuation μ = O.valuation κ :=
    fun s κ w u z p q => or_iff_not_imp_left.2 fun w_is_grade_zero => smul_linear_map h1 h2 i w_is_grade_zero z (u ▸ eigenvector_scaling_formula a p) (e ▸ q)
  have g : ∀ w, G *ᵥ w = μ • w → G *ᵥ adjoin_matrix D.L (unit_conjugate y) *ᵥ w = μ • adjoin_matrix D.L (unit_conjugate y) *ᵥ w := fun w q => by
    rw [mulVec_mulVec, (show Commute G (adjoin_matrix D.L (unit_conjugate y)) from cm.smul_right I).eq, ← mulVec_mulVec, q, mulVec_smul]
  unfold theta_operator_algebra
  generalize adjoin_matrix D.L (unit_conjugate y) = T at c k g ⊢
  have h' : T *ᵥ T *ᵥ T *ᵥ v = T *ᵥ v := by rw [mulVec_mulVec, mulVec_mulVec, c]
  have e0 := k 0 _ (v - T *ᵥ T *ᵥ v) (special_values a).1 one_ne_zero (by rw [mulVec_sub, h', sub_self, zero_smul])
    (by rw [mulVec_sub, b, g _ (g _ b), smul_sub])
  have e1 := k 1 _ (T *ᵥ T *ᵥ v + T *ᵥ v) (special_values a).2.1 (inv_ne_zero a0) (by rw [mulVec_add, h', one_smul, add_comm])
    (by rw [mulVec_add, g _ (g _ b), g _ b, smul_add])
  have e2 := k (-1) _ (T *ᵥ T *ᵥ v - T *ᵥ v) (special_values a).2.2 a0 (by rw [mulVec_sub, h', neg_one_smul, neg_sub])
    (by rw [mulVec_sub, g _ (g _ b), g _ b, smul_sub])
  rw [map_one] at e0
  rw [map_inv₀] at e1
  have lt := (one_lt_inv₀ (O.valuation.pos_iff.2 a0)).2 p1
  rcases e0 with e0 | e0
  · rcases e1 with e1 | e1
    · exact ⟨-1, .inr (.inr rfl), by linear_combination (norm := module) e1 + e0⟩
    · replace e2 := e2.resolve_right fun e2 => (p1.trans lt).ne (e2.symm.trans e1)
      exact ⟨1, .inr (.inl rfl), by linear_combination (norm := module) (-1 : ℂ) • e0 + (-1 : ℂ) • e2⟩
  · replace e1 := e1.resolve_right fun e1 => lt.ne (e0.symm.trans e1)
    replace e2 := e2.resolve_right fun e2 => p1.ne (e2.symm.trans e0)
    exact ⟨0, .inl rfl, by linear_combination (norm := module) (2⁻¹ : ℂ) • e1 + (-2⁻¹ : ℂ) • e2⟩

end almost_complex_lattice_automorphic.transcendence_flatness_framework.matrix_subring_valuation_approximation
