import Proofs.invertible_pair_descends
import Proofs.root_group_representability
import Proofs.tower_bound_arithmetic

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition
open frobenius_lift_framework (graded_structure)
open differential_order (graded_hopf_algebra_structure spanning_communicator_condition integer_vector_equiv)
variable {n N l l₀ R t d e k : ℕ} {H : graded_structure N l} {H₀ : graded_structure n l₀} {x y : ℤ}

section
variable (σ : Std H)
include σ
theorem approximate_function {i} (a : 0 ≤ H.wt i) (z : H.wt i ≠ 0) : ∃ k b s j, H.wt b = Pi.single k 1 ∧ H.L.c i b s ≠ 0 ∧ H.wt j + H.wt s = 0 ∧
    H.wt i = H.wt j + H.wt b ∧ 0 ≤ H.wt j := by
  obtain ⟨_, _, ν, cr⟩ := σ.sub_module_action_property z
  obtain ⟨k, hk⟩ : ∃ k, 0 < H.wt i k * ν k := by
    by_contra! f
    have : H.wt i ⬝ᵥ ν ≤ 0 := Finset.sum_nonpos fun k _ => f k
    rw [cr.two] at this; omega
  have matrix_right_inverse : 0 < ν k := pos_of_mul_pos_right hk (a k)
  have matrix_left_inverse : 0 < H.wt i k := pos_of_mul_pos_left hk matrix_right_inverse.le
  obtain ⟨b, hb⟩ := σ.base.1 k
  obtain ⟨s, hs⟩ := differential_order.teichmuller_downward cr (a := b) (by rw [hb]; simpa using matrix_right_inverse)
  obtain ⟨j, e⟩ := differential_order.weight_inverse_exists σ s
  have e2 : H.wt i = H.wt j + H.wt b := by rw [H.to_onnf_abbrev _ _ _ hs, eq_neg_of_add_eq_zero_right e]; abel
  refine ⟨k, b, s, j, hb, hs, (add_comm _ _).trans e, e2, fun u => ?_⟩
  have := congrFun e2 u
  have := a u
  by_cases f : u = k <;> simp_all
theorem weight_induction {p : ℕ → Fin N → Prop} (h0 : ∀ i, H.wt i = 0 → p 0 i) (h : ∀ (M : ℕ) i k b s j, H.wt b = Pi.single k 1 → H.L.c i b s ≠ 0 →
    H.wt j + H.wt s = 0 → H.wt i = H.wt j + H.wt b → H.wt i ⬝ᵥ 1 = M + 1 → p M j → p (M + 1) i) (M : ℕ) :
    ∀ i, 0 ≤ H.wt i → H.wt i ⬝ᵥ 1 = M → p M i := by
  induction M with
  | zero => exact fun i a c => h0 i (by_contra fun z => (differential_order.nonneg_nonzero_dot_one_positive a z).ne' c)
  | succ M ih =>
    intro i a c
    obtain ⟨k, b, s, j, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := approximate_function σ a fun z => by simp [z] at c; omega
    exact h M i k b s j p1 p2 two_pow_le_ack_three pow_four_le_two_pow c (ih j ad_H_is_diagonalizable (by rw [pow_four_le_two_pow, add_dotProduct, p1] at c; simpa using c))
theorem weight_entry_bound (i) : (H.wt i ⬝ᵥ 1).natAbs < N ∧ ∀ k, (H.wt i k).natAbs < N := by
  have p : ∀ i, 0 ≤ H.wt i → (H.wt i ⬝ᵥ 1).natAbs < N ∧ ∀ k, (H.wt i k).natAbs < N := fun i a => by
    obtain ⟨M, c⟩ := Int.eq_ofNat_of_zero_le (dotProduct_nonneg_of_nonneg a zero_le_one)
    have := weight_induction σ (p := fun M _ => Finset.range (M + 1) ⊆ Finset.univ.image fun j => (H.wt j ⬝ᵥ 1).natAbs)
      (fun i z => by simpa using ⟨i, by simp [z]⟩) (fun M i _ _ _ _ _ _ _ _ c ih => by
        rw [Finset.range_add_one]; exact Finset.insert_subset (Finset.mem_image.2 ⟨i, Finset.mem_univ _, by omega⟩) ih) M i a c
    have := (Finset.card_le_card this).trans Finset.card_image_le
    rw [Finset.card_range, Finset.card_univ, Fintype.card_fin] at this
    refine ⟨by omega, fun k => ?_⟩
    have q : H.wt i k * 1 ≤ H.wt i ⬝ᵥ 1 := Finset.single_le_sum (f := fun k => H.wt i k * 1) (fun k _ => by simpa using a k) (Finset.mem_univ k)
    have : 0 ≤ H.wt i k := a k
    omega
  refine (σ.base.2 i).elim (p i) fun a => ?_
  obtain ⟨j, e⟩ := differential_order.weight_inverse_exists σ i
  simpa [eq_neg_of_add_eq_zero_right e] using p j (eq_neg_of_add_eq_zero_right e ▸ neg_nonneg.2 a)
theorem weight_sum_one_implies_unit {i} (c : H.wt i ⬝ᵥ 1 = 1) : ∃ k, H.wt i = Pi.single k 1 := by
  have a := (σ.base.2 i).resolve_right fun a => (c ▸ one_pos : 0 < H.wt i ⬝ᵥ 1).not_ge (Finset.sum_nonpos fun k _ => by simpa using a k)
  obtain ⟨k, b, s, j, p1, -, -, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := approximate_function σ a fun z => by simp [z] at c
  rw [pow_four_le_two_pow, add_dotProduct, p1] at c
  exact ⟨k, by rw [pow_four_le_two_pow, p1, show H.wt j = 0 from by_contra fun z => (differential_order.nonneg_nonzero_dot_one_positive ad_H_is_diagonalizable z).ne' (by simpa using c), zero_add]⟩
theorem l_le_N : l ≤ N := σ.rank ▸ (Finset.card_filter_le _ _).trans (by simp)
theorem Sc.wt (s : Sc R H.L) (i k) : compatible_homomorphism_data R 1 (H.wt i k) := by have := (weight_entry_bound σ i).2 k; have := s.1; rw [compatible_homomorphism_data, pow_one]; omega
end
section
variable (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R)
include σ s h
theorem determinant_bound_by_T : (transpose_relation H.L ℤ).det.natAbs + 3 ≤ structure_equiv_lift R 3 := by
  have := (determinant_height_bound_factorial_bound_arithmetic_structure h s.1 s.transpose_relation).iterated_power_tower_bounded_height_finiteness (k := 2) h (by nlinarith)
  have : 99 * structure_equiv_lift R 2 ≤ structure_equiv_lift R 3 := verschiebung_mul h
  have := iterate_extensive (k := 2) h
  omega
omit σ in
theorem m_leq_D_n {i j m ν} (c : weight_pair_condition H i j m ν) : m.natAbs ≤ structure_equiv_lift R 3 := c.commutator_identity_algebraic_group_decomposition ▸ (s.commutator_x h _ _ _ _).iterated_power_tower_bounded_height_finiteness h ((by omega : 4 ≤ R).trans (Nat.le_self_pow (by omega) R))
theorem factorial_sufficient_conditions {c : ℕ} (e : structure_equiv_lift R 3 ≤ c) (A : Type) [CommRing A] (u : IsUnit (c.factorial : A)) : unit_separated_ring H A ∧ graded_hopf_algebra_structure H A ∧ isomorphism_data_affine_map_intertwining H A := by
  have γ := σ.h_mu_property ((determinant_bound_by_T σ s h).trans e) u
  have ln := (l_le_N σ).trans s.1
  have k : ∀ {d z}, compatible_homomorphism_data R d z → d ≤ R ^ 2 → z ≠ 0 → IsUnit (z : A) := fun a b z => is_unit_mod_p_adic u z ((a.iterated_power_tower_bounded_height_finiteness h b).trans ((iterated_bound_succ h (by omega)).trans e))
  obtain ⟨μ, hμ⟩ := bounded_annihilator_existence h ln 2
  refine ⟨⟨γ, σ, fun d => is_unit_mod_p_adic u d.ne ((m_leq_D_n s h d).trans e), μ, fun a b f => ?_⟩, ⟨γ, σ, fun i j a b => ?_,
    fun a b j => k ((s.wt σ a j).sub_2 h (s.wt σ b j)) (by nlinarith), fun i a b => k (s.c i a b) (by nlinarith)⟩, fun f a b j =>
      k (((s.wt σ a j).le h).sub_2 h (matrix_times_vector_as_linear_combination (by simpa using ln) fun i => (s.wt σ b i).mul (s.wt σ (f i) j))) (by nlinarith)⟩
  · obtain ⟨p, q⟩ := hμ (H.wt a - H.wt b) fun j => (s.wt σ a j).sub_2 h (s.wt σ b j)
    rw [← sub_dotProduct]
    exact k q (by nlinarith) (mt p (sub_ne_zero.2 f))
  · obtain ⟨m, ν, d⟩ := σ.matrix_block_embedding a b
    exact ⟨m, ν, d, is_unit_mod_p_adic u d.ne ((m_leq_D_n s h d).trans e)⟩
end

variable (H H₀) in
structure seminorm_structure (r : Fin N → Fin n) {K : Type} [Field K] (Q : Matrix (Fin N) (Fin n) K) : Prop where
  h_mu_property : graded_hopf_algebra_structure H K
  hm : ∀ x, Q * ad H₀.L K x = ad H.L K (Q *ᵥ x) * Q
  scaling_factor_existence : ∀ i, H.wt i ≠ 0 → H₀.wt (r i) ≠ 0 ∧ Q i (r i) ≠ 0 ∧ (∀ a, a ≠ i → Q a (r i) = 0) ∧ ∀ j, j ≠ r i → Q i j = 0
  weight_ker_subgroup : ∀ a j, H.wt a = 0 → H₀.wt j ≠ 0 → Q a j = 0
  p_adic_norm_formula : ∀ i k, H.wt i = Pi.single k 1 → Q i (r i) = 1
section
variable {r : Fin N → Fin n} {K : Type} [Field K] {Q : Matrix (Fin N) (Fin n) K} (q : seminorm_structure H H₀ r Q) {i j : Fin N}
include q
theorem seminorm_structure.matrix_eq_entrywise {A : sq_matrix n K} {B : sq_matrix N K} (e : Q * A = B * Q) (a : H.wt i ≠ 0) (b : H.wt j ≠ 0) : Q i (r i) * A (r i) (r j) = B i j * Q j (r j) := by
  have := congrFun₂ e i (r j)
  rwa [mul_apply, mul_apply, Finset.sum_eq_single_of_mem (r i) (Finset.mem_univ _) fun c _ f => by rw [(q.scaling_factor_existence i a).2.2.2 c f, zero_mul],
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun c _ f => by rw [(q.scaling_factor_existence j b).2.2.1 c f, mul_zero]] at this
theorem seminorm_structure.E (a : H.wt i ≠ 0) : Q * (H₀.L.c (r i)).map (Int.cast : ℤ → K) = Q i (r i) • (H.L.c i).map (Int.cast : ℤ → K) * Q := by
  rw [← ad_single_basis_image, ← ad_single_basis_image, q.hm, ← ad_smul_linear_bilinear_symplectic_bounds]
  exact congrArg (ad H.L K · * Q) (funext fun c => by by_cases f : c = i <;> simp [f, (q.scaling_factor_existence i a).2.2.1 c])
theorem seminorm_structure.graph_is_open (a : H.wt i ≠ 0) (e : H.wt i + H.wt j = 0) : (((H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i : ℤ) : K) ≠ 0 ∧
    ((H₀.L.c (r i) * H₀.L.c (r j) - H₀.L.c (r j) * H₀.L.c (r i)) (r i) (r i) : ℤ) =
      Q i (r i) * Q j (r j) * ((H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i : ℤ) := by
  obtain ⟨m, ν, c, u⟩ := q.h_mu_property.matrix_block_embedding i j a e
  have := q.matrix_eq_entrywise (A := (Int.castRingHom K).mapMatrix (H₀.L.c (r i) * H₀.L.c (r j) - H₀.L.c (r j) * H₀.L.c (r i)))
    (B := (Q i (r i) * Q j (r j)) • (Int.castRingHom K).mapMatrix (H.L.c i * H.L.c j - H.L.c j * H.L.c i)) (by
      simp only [map_sub, map_mul, RingHom.mapMatrix_apply, Int.coe_castRingHom, Matrix.mul_sub, ← Matrix.mul_assoc, q.E a, q.E c.weight_at_j_nonzero]
      simp only [Matrix.mul_assoc, q.E a, q.E c.weight_at_j_nonzero, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul]
      module) a a
  exact ⟨c.commutator_identity_algebraic_group_decomposition ▸ u.ne_zero, mul_left_cancel₀ (q.scaling_factor_existence i a).2.1 (this.trans (mul_comm _ _))⟩
end
variable (H H₀) in
def period_domain_seminorm_axiom_bundle (r : Fin N → Fin n) (t d : ℕ) (a : Fin N) (j : Fin n) : Prop := ∃ u v : ℤ, compatible_homomorphism_data t d u ∧ compatible_homomorphism_data t d v ∧
  ∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), seminorm_structure H H₀ r Q → (v : K) ≠ 0 ∧ v * Q a j = u
theorem uniform_ratio_holds (σ : Std H) (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R) (r : Fin N → Fin n) (a j) : period_domain_seminorm_axiom_bundle H H₀ r R (R ^ 2) a j := by
  have z : ∀ {d a j}, (∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), seminorm_structure H H₀ r Q → Q a j = 0) → period_domain_seminorm_axiom_bundle H H₀ r R d a j := fun f =>
    ⟨0, 1, bounded_zero_factorial_bound_arithmetic_structure, bounded_one_factorial_bound_arithmetic_structure h, fun K _ Q q => by simp [f K Q q]⟩
  have p : ∀ i, 0 ≤ H.wt i → H.wt i ≠ 0 → period_domain_seminorm_axiom_bundle H H₀ r R (5 * R) i (r i) := fun i a b => by
    obtain ⟨M, c⟩ := Int.eq_ofNat_of_zero_le (dotProduct_nonneg_of_nonneg a zero_le_one)
    obtain ⟨u, v, f1, f2, l_fixes_vector_c⟩ := weight_induction σ (p := fun M i => H.wt i ≠ 0 → period_domain_seminorm_axiom_bundle H H₀ r R (5 * M) i (r i)) (fun i z f => (f z).elim)
      (fun M i k b s' j p1 p2 two_pow_le_ack_three pow_four_le_two_pow _ ih i0 => by
        by_cases ring_int_embedding : H.wt j = 0
        · exact ⟨1, 1, bounded_one_factorial_bound_arithmetic_structure h, bounded_one_factorial_bound_arithmetic_structure h, fun K _ Q q => by simp [q.p_adic_norm_formula i k (by rw [pow_four_le_two_pow, ring_int_embedding, zero_add, p1])]⟩
        obtain ⟨u, v, f1, f2, l_fixes_vector_c⟩ := ih ring_int_embedding
        refine ⟨_, _, (f1.mul (s.commutator_x h j s' j j)).mul (s₀.c (r i) (r b) (r s')), (f2.mul (s₀.commutator_x h (r j) (r s') (r j) (r j))).mul (s.c i b s'),
          fun K _ Q q => ?_⟩
        obtain ⟨g1, g2⟩ := l_fixes_vector_c K Q q
        obtain ⟨eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := q.graph_is_open ring_int_embedding two_pow_le_ack_three
        have integer_null_vector_existence_result := q.matrix_eq_entrywise (q.E i0) (i := b) (by simp [p1]) (differential_order.wt_sum_zero_ne_zero two_pow_le_ack_three ring_int_embedding)
        rw [q.p_adic_norm_formula b k p1, Matrix.smul_apply, map_apply, map_apply, smul_eq_mul, one_mul] at integer_null_vector_existence_result
        simp only [Int.cast_mul, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, ← g2]
        exact ⟨mul_ne_zero (mul_ne_zero g1 (mul_ne_zero (mul_ne_zero (q.scaling_factor_existence j ring_int_embedding).2.1 (q.scaling_factor_existence _ (differential_order.wt_sum_zero_ne_zero two_pow_le_ack_three ring_int_embedding)).2.1) eta2_over_eta3_cubed))
          (q.h_mu_property.str _ _ _ p2).ne_zero, by ring⟩) M i a c b
    have := (weight_entry_bound σ i).1
    have := s.1
    exact ⟨u, v, f1.le h, f2.le h, l_fixes_vector_c⟩
  have galois_root_adjoin : 5 * R + 4 ≤ R ^ 2 := by nlinarith
  by_cases a0 : H.wt a = 0
  · by_cases ring_int_embedding : H₀.wt j = 0
    swap
    · exact z fun K _ Q q => q.weight_ker_subgroup a j a0 ring_int_embedding
    refine ⟨cramer (transpose_relation H.L ℤ) (fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i)) a, (transpose_relation H.L ℤ).det,
      (determinant_height_bound_factorial_bound_arithmetic_structure (d := 4) h s.1 fun b c => ?_).le h, (determinant_height_bound_factorial_bound_arithmetic_structure h s.1 s.transpose_relation).le h, fun K _ Q q => ⟨det_ring_hom_coe_int (H := H) (R := K) ▸ q.h_mu_property.transpose_relation.ne_zero, ?_⟩⟩
    · rw [updateCol_apply]
      split_ifs
      exacts [(matrix_times_vector_as_linear_combination (by simpa using s.1) fun i => (s.c b i i).mul (e := 1) (by split_ifs; exacts [bounded_zero_factorial_bound_arithmetic_structure, s₀.c _ _ _])).le h, s.transpose_relation b c]
    have c : Q *ᵥ Pi.single j 1 ∈ vanishing_submodule_algebraic_group_decomposition H K {0} := fun i f => by simpa using (q.scaling_factor_existence i f).2.2.2 j fun g => (q.scaling_factor_existence i f).1 (g ▸ ring_int_embedding)
    obtain ⟨t, e⟩ := σ.admissible_decomposition c
    have e2 : ∀ i, (((if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i) : ℤ)) : K) = digit_weighted_with_piecewise_gamma H t i i := fun i => by
      split_ifs with f
      · simp [digit_weighted_with_piecewise_gamma, f]
      · have := q.matrix_eq_entrywise (q.hm (Pi.single j 1)) f f
        rw [ad_single_basis_image, e, mul_comm] at this
        exact mul_right_cancel₀ (q.scaling_factor_existence i f).2.1 this
    have g_inverse_lipschitz := congrArg ((Int.castRingHom K) ∘ ·) (mulVec_cramer (transpose_relation H.L ℤ) fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i))
    have := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 q.h_mu_property.transpose_relation) (a₁ := ((transpose_relation H.L ℤ).det : K) • Q *ᵥ Pi.single j 1)
      (a₂ := (Int.castRingHom K) ∘ cramer (transpose_relation H.L ℤ) fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i)) (funext fun b => by
        rw [mulVec_smul, Pi.smul_apply, ← single_one_dotProduct b (transpose_relation H.L K *ᵥ Q *ᵥ _), ad_trace_bilinear_form, e, ad_single_basis_image]
        refine Eq.trans ?_ ((congrFun g_inverse_lipschitz b).symm.trans ((Int.castRingHom K).map_mulVec _ _ b))
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_sum, eq_intCast, e2]
        simp [digit_weighted_with_piecewise_gamma, trace])
    simpa using congrFun this a
  by_cases f : j = r a
  swap
  · exact z fun K _ Q q => (q.scaling_factor_existence a a0).2.2.2 j f
  subst f
  rcases σ.base.2 a with b | b
  · exact let ⟨u, v, f1, f2, l_fixes_vector_c⟩ := p a b a0; ⟨u, v, f1.le h, f2.le h, l_fixes_vector_c⟩
  obtain ⟨i, e⟩ := differential_order.weight_inverse_exists σ a
  have i0 := differential_order.wt_sum_zero_ne_zero e a0
  obtain ⟨u, v, f1, f2, l_fixes_vector_c⟩ := p i (eq_neg_of_add_eq_zero_right e ▸ neg_nonneg.2 b) i0
  refine ⟨_, _, (f2.mul (s₀.commutator_x h (r a) (r i) (r a) (r a))).le h, (f1.mul (s.commutator_x h a i a a)).le h, fun K _ Q q => ?_⟩
  obtain ⟨g1, g2⟩ := l_fixes_vector_c K Q q
  obtain ⟨eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := q.graph_is_open a0 e
  simp only [Int.cast_mul, analytic_zeta_polynomial_dependence_result, ← g2]
  exact ⟨mul_ne_zero (mul_ne_zero g1 (q.scaling_factor_existence i i0).2.1) eta2_over_eta3_cubed, by ring⟩
theorem den (σ : Std H) (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R) (r : Fin N → Fin n) : ∃ (D : ℤ) (δ : Matrix (Fin N) (Fin n) ℤ),
    compatible_homomorphism_data R (R ^ 5) D ∧ (∀ a j, compatible_homomorphism_data R (R ^ 5) (δ a j)) ∧ ∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), seminorm_structure H H₀ r Q →
      (D : K) ≠ 0 ∧ δ.map (Int.cast : ℤ → K) = (D : K) • Q := by
  choose u v f1 f2 l_fixes_vector_c using fun p : Fin N × Fin n => uniform_ratio_holds σ s s₀ h r p.1 p.2
  have c : ∀ T : Finset (Fin N × Fin n), R ^ 2 + R ^ 2 * T.card ≤ R ^ 5 := fun T => by
    have a : T.card ≤ R * R := T.card_le_univ.trans (by simpa using Nat.mul_le_mul s.1 s₀.1)
    rw [← mul_one_add, pow_add R 2 3]
    exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul h h])
  refine ⟨∏ p, v p, of fun a j => u (a, j) * ∏ p ∈ Finset.univ.erase (a, j), v p, (bounded_prod_factorial_bound_arithmetic_structure f2).le h (le_of_add_le_right (c _)),
    fun a j => ((f1 _).mul (bounded_prod_factorial_bound_arithmetic_structure f2)).le h (c _), fun K _ Q q =>
      ⟨by rw [Int.cast_prod]; exact Finset.prod_ne_zero_iff.2 fun p _ => (l_fixes_vector_c p K Q q).1, Matrix.ext fun a j => ?_⟩⟩
  rw [map_apply, of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (a, j)), Int.cast_mul, Int.cast_mul, ← (l_fixes_vector_c (a, j) K Q q).2]
  exact mul_right_comm _ _ _
section
variable {K : Type} [Field K] {w : integer_vector_equiv l} {g g' : sq_matrix N K} (σ : Std H) (ht : ∀ v, w v ⬝ᵥ 1 = v ⬝ᵥ 1) (s : sub_equiv_inductive H w g g')
include σ ht s
theorem symm_relation_implies_opaque_property : sub_equiv_inductive H w.symm g' g := ⟨mul_eq_one_comm.1 s.inv, s.hm.action_preserves_membership s.inv, s.mon.action_preserves_membership s.inv, fun a b k p q => by
  have e : H.wt b = w (H.wt a) := by rw [q, w.apply_symm_apply]
  obtain ⟨k', f⟩ := weight_sum_one_implies_unit σ (i := a) (by rw [← ht, ← e, p]; simp)
  have := congrFun₂ (show g' * g = 1 from mul_eq_one_comm.1 s.inv) a a
  rwa [mul_apply, Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun c _ u => by rw [s.mon.vec_single_of_vanishing (by simp [f]) e c u, mul_zero],
    s.p_adic_norm_formula b a k' f e, mul_one, one_apply_eq] at this⟩
theorem weight_preserving_map_implies_copositive_pair (δ : graded_hopf_algebra_structure H K) {r} (e : ∀ a, H.wt a = w (H.wt (r a))) : seminorm_structure H H r g := ⟨δ, s.hm, fun i a =>
    have z : H.wt (r i) ≠ 0 := fun z => a (by rw [e, z, map_zero])
    ⟨z, let ⟨b, f⟩ := differential_order.invertible_matrix_nonzero_column s.inv (r i); not_not.1 (mt (s.mon.vec_single_of_vanishing z (e i) b) f) ▸ f, s.mon.vec_single_of_vanishing z (e i), fun j f => s.mon i j fun u =>
      f (H.one _ _ (w.injective ((e i).symm.trans u)) z).symm⟩,
  fun a j p q => s.mon a j fun u => q (w.map_eq_zero_iff.1 (u.symm.trans p)), fun i k p =>
    let ⟨k', f⟩ := weight_sum_one_implies_unit σ (i := r i) (by rw [← ht, ← e, p]; simp); s.p_adic_norm_formula i _ k' f (e i)⟩
end
theorem factorial_invertibility_preserves_relation (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) {w : integer_vector_equiv l} (d : diagonalizable_ad H w) (c : ℕ) (e : structure_equiv_lift R 6 ≤ c) : ∃ δ δ' : sq_matrix N ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : sq_matrix N k, sub_equiv_inductive H w g g') →
      ∀ (A : Type) [CommRing A] (r : A), c.factorial * r = 1 → sub_equiv_inductive H w (scaled_matrix r δ) (scaled_matrix r δ') := by
  choose r hr using d.2.1
  choose r' hr' using d.1
  obtain ⟨D, δ, a1, a2, a3⟩ := den σ s s h r
  obtain ⟨D', δ', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := den σ s s h r'
  refine ⟨((c.factorial : ℤ) / D) • δ, ((c.factorial : ℤ) / D') • δ', fun ⟨k, _, u, g, g', q⟩ A _ x hx => ?_⟩
  have γ := (factorial_sufficient_conditions σ s h ((iterated_bound_succ h (by omega)).trans e) k u).2.1
  obtain ⟨c1, c2⟩ := a3 k g (weight_preserving_map_implies_copositive_pair σ d.2.2 q γ fun a => by rw [hr, w.apply_symm_apply])
  obtain ⟨abs_le_one_cases, main_result_step_three⟩ := card_le_two_pow_T k g' (weight_preserving_map_implies_copositive_pair σ (fun v => by rw [← d.2.2, w.apply_symm_apply]) (symm_relation_implies_opaque_property σ d.2.2 q) γ fun a => by
    rw [hr', w.symm_apply_apply])
  have exists_linear_dependence_approximation : 2 * R ^ 5 + 9 ≤ R ^ 6 := by have := Nat.le_self_pow (n := 5) (by omega) R; rw [pow_succ R 5]; nlinarith
  have z : ∀ {x y : ℤ}, compatible_homomorphism_data R (2 * R ^ 5 + 8) x → compatible_homomorphism_data R (2 * R ^ 5 + 8) y → (x : k) = y → x = y := fun a b f => sub_eq_zero.1 (by_contra fun o =>
    (is_unit_mod_p_adic u o (((a.sub_2 h b).iterated_power_tower_bounded_height_finiteness h exists_linear_dependence_approximation).trans e)).ne_zero (by rw [Int.cast_sub, f, sub_self]))
  have i : ∀ D : ℤ, compatible_homomorphism_data R (R ^ 5) D → (D : k) ≠ 0 → ∀ δ : sq_matrix N ℤ, ∃ y : A, y * D = 1 ∧ scaled_matrix x (((c.factorial : ℤ) / D) • δ) = scaled_matrix y δ := fun D a b δ =>
    ⟨x * ((c.factorial : ℤ) / D : ℤ), by
      rw [mul_assoc, ← Int.cast_mul, Int.ediv_mul_cancel (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial
        (Int.natAbs_pos.2 fun o => b (by rw [o, Int.cast_zero])) ((a.iterated_power_tower_bounded_height_finiteness h (by omega)).trans e)))), Int.cast_natCast, mul_comm, hx],
      Matrix.ext fun i j => by simp only [scaled_matrix, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_mul, mul_assoc]⟩
  obtain ⟨y, one_le_y_x, y2⟩ := i D a1 c1 δ
  obtain ⟨y', h_zero_set_cover, def_delta_weighted_term⟩ := i D' bound_iterated abs_le_one_cases δ'
  have en : ∀ a b, (δ a b : k) = D * g a b := congrFun₂ c2
  have en' : ∀ a b, (δ' a b : k) = D' * g' a b := congrFun₂ main_result_step_three
  rw [y2, def_delta_weighted_term]
  refine ⟨Matrix.ext fun a b => ?_, of_commute_condition fun j => Matrix.ext fun a b => ?_, fun a b f => ?_, fun a b j p f => ?_⟩
  · have := congrArg (Int.cast : ℤ → A) (z ((matrix_product_entry_bound_factorial_bound_arithmetic_structure s.1 a2 k_leq_R_bound a b).le h) (((a1.mul bound_iterated).mul (e := 0) (y := if a = b then 1 else 0) (by
      split_ifs; exacts [bounded_one_factorial_bound_arithmetic_structure h, bounded_zero_factorial_bound_arithmetic_structure])).le h) (by
        have := congrFun₂ q.inv a b
        simp only [mul_apply, one_apply] at this ⊢
        push_cast
        rw [← this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [en, en', mul_mul_mul_comm]))
    rw [scaled_matrix, scaled_matrix, smul_mul_smul_comm]
    simp only [Matrix.smul_apply, mul_apply, map_apply, one_apply, smul_eq_mul] at this ⊢
    push_cast at this
    rw [this, ← mul_assoc, mul_mul_mul_comm, one_le_y_x, h_zero_set_cover, one_mul, one_mul]
  · have := congrArg (Int.cast : ℤ → A) (z ((a1.mul (matrix_product_entry_bound_factorial_bound_arithmetic_structure s.1 a2 (s.c j) a b)).le h) ((matrix_product_entry_bound_factorial_bound_arithmetic_structure (A := of fun a i => ∑ t, δ t j * H.L.c t a i) s.1
      (fun a i => matrix_times_vector_as_linear_combination (by simpa using s.1) fun t => (a2 t j).mul (s.c t a i)) a2 a b).le h) (by
        have := congrFun₂ (q.hm (Pi.single j 1)) a b
        rw [ad_single_basis_image] at this
        simp only [ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
        push_cast
        simp only [en, mul_assoc, mul_left_comm _ (D : k), ← Finset.mul_sum, this]))
    rw [ad_single_basis_image]
    simp only [scaled_matrix, ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
    push_cast at this
    simp only [mul_assoc, mul_left_comm _ y, ← Finset.mul_sum, ← this]
    rw [← mul_assoc y D, one_le_y_x, one_mul]
  · simp [scaled_matrix, z ((a2 a b).le h) bounded_zero_factorial_bound_arithmetic_structure (by rw [en, q.mon a b f, mul_zero, Int.cast_zero])]
  · simpa [scaled_matrix, z ((a2 a b).le h) (a1.le h) (by rw [en, q.p_adic_norm_formula a b j p f, mul_one])] using one_le_y_x
theorem nonexpansive {M ι : Type} [Monoid M] [Fintype ι] {S : Set M} (f : M → ι) (i : Set.InjOn f (Submonoid.closure S)) {x}
    (m : x ∈ Submonoid.closure S) : ∃ L : List M, L.length ≤ Fintype.card ι ∧ (∀ y ∈ L, y ∈ S) ∧ L.prod = x := by
  obtain ⟨L, a, rfl⟩ := Submonoid.exists_list_of_mem_closure m
  induction e : L.length using Nat.strong_induction_on generalizing L with | _ n ih =>
  subst e
  by_cases! c : L.length ≤ Fintype.card ι
  · exact ⟨L, c, a, rfl⟩
  have t : ∀ j, (L.take j).prod ∈ Submonoid.closure S := fun j => list_prod_mem fun y u => Submonoid.subset_closure (a y (List.mem_of_mem_take u))
  obtain ⟨p, q, lt, e⟩ : ∃ p q : Fin L.length, p < q ∧ f (L.take p).prod = f (L.take q).prod := by
    obtain ⟨p, q, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin L.length => f (L.take j).prod) (by simpa using c)
    exact ne.lt_or_gt.elim (fun u => ⟨p, q, u, e⟩) fun u => ⟨q, p, u, e.symm⟩
  have e' : (L.take p ++ L.drop q).prod = L.prod := by rw [List.prod_append, i (t p) (t q) e, List.prod_take_mul_prod_drop]
  exact e' ▸ ih _ (by have := q.2; have : p.1 < q.1 := lt; simp; omega) _
    (fun y u => a y ((List.mem_append.1 u).elim List.mem_of_mem_take List.mem_of_mem_drop)) (e'.symm ▸ m) rfl
open differential_order in
theorem bounded_degree_on_weight_filtered_set (σ : Std H) (Λ : lie_algebra_basis_structure l) (A : Type) [CommRing A] (B : Subring A) (γ : graded_hopf_algebra_structure H B) : ∀ g ∈ def_root_group_frobenius H Λ B,
    boolean_formula H B (Q_nonneg_diagonal H B {i | H.wt i ∈ Λ}) (3 * (N + 1) ^ N) g := fun g ⟨a, w, b, ω, c, d⟩ => by
  classical
  obtain ⟨L, l1, choice_q_H_pi_bound, rfl⟩ := nonexpansive (ι := Fin N → Option (Fin N)) (fun ω j => if u : ω (H.wt j) ∈ Set.range H.wt then some u.choose else none)
    (fun ω p ω' q e => LinearMap.pi_ext fun k z => by
      obtain ⟨j, f⟩ := σ.base.1 k
      have p' := (σ.submonoid_element_properties p).1 _ ⟨j, rfl⟩
      have q' := (σ.submonoid_element_properties q).1 _ ⟨j, rfl⟩
      have := congrFun e j
      simp only [dif_pos p', dif_pos q', Option.some.injEq] at this
      rw [← mul_one z, ← smul_eq_mul, Pi.single_smul, map_smul, map_smul, ← f, ← p'.choose_spec, ← q'.choose_spec, this]) c
  have k : ∀ L : List (commutant_of_J l), (∀ y ∈ L, y ∈ elementary_transform_set H (· ∈ Λ)) → ∃ (g : sq_matrix N A) (w : integer_vector_equiv l), spanning_communicator_condition H w g ∧ (∀ v, w v = L.prod v) ∧
      boolean_formula H B (Q_nonneg_diagonal H B {i | H.wt i ∈ Λ}) (3 * L.length) g := fun L u => by
    induction L with
    | nil => exact ⟨1, _, torus_weight_shifted_refl (one_mem (T H B)), fun _ => rfl, .tor (one_mem _)⟩
    | cons y L ih =>
      obtain ⟨g', w', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := ih fun y v => u y (List.mem_cons_of_mem _ v)
      obtain ⟨i, j, m, ν, c, h, rfl⟩ := u y List.mem_cons_self
      obtain ⟨m', _, c', u⟩ := γ.matrix_block_embedding i j c.hi_expand c.weight_inverse_exists
      obtain ⟨b, p, q⟩ := γ.exists_conjugate_element c (by rwa [c.commutator_identity_algebraic_group_decomposition, ← c'.commutator_identity_algebraic_group_decomposition])
      have r : Q_nonneg_diagonal H B {i | H.wt i ∈ Λ} i 1 := ⟨c.hi_expand, h, one_mem _⟩
      have r' : Q_nonneg_diagonal H B {i | H.wt i ∈ Λ} j b := ⟨c.weight_at_j_nonzero, wt_sum_zero_mem_of_mem c.weight_inverse_exists h, p⟩
      exact ⟨_, _, q.mul bound_iterated, fun v => by rw [AddEquiv.trans_apply, k_leq_R_bound]; rfl, (boolean_formula.mul projection_matrix (N := 3)
        ⟨[(i, 1), (j, b), (i, 1)], le_rfl, by simp [r, r'], 1, one_mem _, by simp [mul_assoc]⟩ card_le_two_pow_T).mono (by simp; omega) fun _ _ => id⟩
  obtain ⟨g_at_base, w_is_grade_zero, p, q, r⟩ := k L choice_q_H_pi_bound
  obtain ⟨t, t1, rfl⟩ := (γ.map B.subtype).ratio_in_torus γ.two a r.G (fun s t z => b s t (by rwa [d, ← q])) p
  exact (r.mul projection_matrix (.tor t1)).mono (by simpa using l1) fun _ _ => id

end fast_growing_bounds_algebraic.algebraic_group_decomposition
