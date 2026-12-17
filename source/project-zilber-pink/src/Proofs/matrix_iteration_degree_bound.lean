import Proofs.rational_matrix_trace_id
import Proofs.bounded_resolution
import Proofs.bounded_complex_properties
import Proofs.bounded_predicate_tower
import Proofs.ackermann_growth_bounds
import Proofs.rational_approx_bounds
import Proofs.adjoin_centralizer_ext

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.W.main_hypotheses_bundle_automorphic_transfer_framework_2
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.descent_approximation_framework.bounded_valuation_data tower_exp_and_integral_bounds Submodule
open almost_complex_lattice_automorphic.W (commutant_of_lie_element irreducibility_and_nonzero theta_functoriality denominators_bounded_by)

variable {R N k l : ℕ} {a b c : Type} {M M' : Matrix a b ℚ} {q : ℚ}
theorem iterate_le_g_r (i k R : ℕ) : nat_poly_bound_growth_bound_predicates^[k + i] R = nat_poly_bound_growth_bound_predicates^[i] (nat_poly_bound_growth_bound_predicates^[k] R) := by rw [add_comm, Function.iterate_add_apply]
theorem rational_to_complex_coe (h : vanishing_ideal_cone_geometry N q) : vanishing_ideal_cone_geometry N (q : ℂ) := h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans (by rw [k.2.2.2, map_zero])⟩
def Q (R k : ℕ) (M : Matrix a b ℚ) : Prop := neighborhood_structure (nat_poly_bound_growth_bound_predicates^[k] R) M
theorem Q.mono (h : Q R k M) (e : k ≤ l := by omega) : Q R l M := fun i j => denominator_monotone (h i j) (subring_monotonicity e R)
theorem Q.transpose_2 (h : Q R k M) : Q R k Mᵀ := fun i j => h j i
section
variable (bounded_complex_number_property_holds_root_norm_and_integrality : K.bounded_complex_number)
include bounded_complex_number_property_holds_root_norm_and_integrality
theorem nat_ceil_bound_bounded_arithmetic_instances_3 (h : vanishing_ideal_cone_geometry N q) : ⌈q⌉₊ ≤ N := Nat.ceil_le.2 (by
  have : (q.num : ℚ) ≤ N := by exact_mod_cast (le_abs_self _).trans ((bounded_complex_number_property_holds_root_norm_and_integrality N _ (rational_to_complex_coe h)).2.2.2.2.2.2 q rfl).2
  rw [← q.num_div_den, div_le_iff₀ (Nat.cast_pos.2 q.den_pos)]
  exact this.trans (le_mul_of_one_le_right N.cast_nonneg (Nat.one_le_cast.2 q.den_pos)))
theorem den {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℚ} (h : neighborhood_structure N M) : denominators_bounded_by N.factorial M :=
  ⟨_, N.factorial_pos, le_rfl, fun i j => Nat.dvd_factorial (M i j).den_pos ((bounded_complex_number_property_holds_root_norm_and_integrality N _ (rational_to_complex_coe (h i j))).2.2.2.2.2.2 _ rfl).1⟩
end
variable (g : growth_param_conditions R)
include g
theorem iterate_R_ge_two (k : ℕ) : 2 ≤ nat_poly_bound_growth_bound_predicates^[k] R := le_trans (le_trans (by norm_num) g) (R_le_iterated_F k R)
theorem reindexed_product_function {z : ℤ} (h : |z| ≤ 1) : vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[k] R) (z : ℚ) := have := iterate_R_ge_two g k; alpha_k_is_integer (by omega) (by omega)
theorem Q.bound_witness (h : Q R k M) (e : k ≤ 16384 := by omega) : neighborhood_structure (A 1 R) M := fun i j => denominator_monotone (h i j) (iterated_map_bound_bounded_k g e)
theorem Q.add (h : Q R k M) (h' : Q R k M') : Q R (k + 4) (M + M') := fun i j => iterate_le_g_r 4 k R ▸ bounded_add_tower_exp_and_integral_bounds (h i j) (h' i j) (iterate_R_ge_two g k)
theorem Q.smul (p : vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[k] R) q) (h : Q R k M) : Q R (k + 4) (q • M) := fun i j => iterate_le_g_r 4 k R ▸ set_closed_under_mul_representation_galois_scaled_hom p (h i j) (iterate_R_ge_two g k)
theorem Q.one_2 [DecidableEq a] (z : ℤ) (h : |z| ≤ 1) : Q R k (z • 1 : Matrix a a ℚ) := fun i j => by
  rw [Matrix.smul_apply, one_apply]
  split_ifs
  exacts [by simpa using reindexed_product_function g h, by simpa using reindexed_product_function g (z := 0) (by simp)]
theorem submatrix_2 [Fintype b] (n : Fintype.card b ≤ R) {u v : b → ℚ} (p : ∀ i, vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[k] R) (u i)) (r : ∀ i, vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[k] R) (v i)) :
    vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[k + 8] R) (∑ i, u i * v i) :=
  iterate_le_g_r 4 (k + 4) R ▸ bounded_finsum (n.trans (R_le_iterated_F _ R)) fun i _ => iterate_le_g_r 4 k R ▸ set_closed_under_mul_representation_galois_scaled_hom (p i) (r i) (iterate_R_ge_two g k)
theorem Q.mul [Fintype b] (n : Fintype.card b ≤ R) {C : Matrix b c ℚ} (h : Q R k M) (h' : Q R k C) : Q R (k + 8) (M * C) :=
  fun i j => submatrix_2 g n (h i) (h' · j)
section
variable [Fintype a] [DecidableEq a] (n : Fintype.card a ≤ R) {M : Matrix a a ℚ} (h : Q R k M)
include n h
theorem Q.det : vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[k + 12] R) M.det := by
  rw [det_apply', iterate_le_g_r 4 (k + 8)]
  refine bounded_finsum ?_ fun σ _ => ?_
  · rw [Finset.card_univ, Fintype.card_perm]
    exact (Nat.factorial_le (n.trans (Nat.le_add_right R 2))).trans ((Nat.factorial_le_pow _).trans (subring_monotonicity (by omega : 1 ≤ k + 8) R))
  · rw [iterate_le_g_r 4 (k + 4)]
    exact set_closed_under_mul_representation_galois_scaled_hom (reindexed_product_function g (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; rfl)) (iterate_le_g_r 4 k R ▸ bounded_finprod (n.trans (R_le_iterated_F k R)) fun i _ => h _ i) (iterate_R_ge_two g _)
theorem Q.action_preserves_membership : Q R (k + 16) M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine Q.smul g (property_preserved_under_inverse (h.det g n)) fun x y => adjugate_apply M x y ▸ Q.det g n fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using reindexed_product_function g (z := 1) le_rfl, by simpa using reindexed_product_function g (z := 0) (by simp), h u v]
end
section
variable {n : ℕ} {L : structure_alt_jac n} (s : choice_admissibility L R)
include s
theorem l_entry_bounded (i j l) : vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[k] R) (L.c i j l : ℚ) :=
  alpha_k_is_integer ((s.2 i j l).trans (Nat.cast_le.2 (R_le_iterated_F k R))) (one_le_two.trans (iterate_R_ge_two g k))
theorem twisted_form_bracket_identity {v : vec_2 n ℚ} (h : ∀ i, vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[k] R) (v i)) : Q R (k + 8) (ad L ℚ v) := fun x y => by
  simpa [ad, Matrix.sum_apply] using submatrix_2 g ((Fintype.card_fin n).trans_le s.1) h fun i => l_entry_bounded g s i x y
theorem q_property_iterate_approximation : Q R 12 (transpose_relation L ℚ) := fun i j => by
  have c := (Fintype.card_fin n).trans_le s.1
  have := bounded_finsum (s := Finset.univ) (c.trans (R_le_iterated_F _ R)) fun x _ => submatrix_2 (k := 0) g c (l_entry_bounded g s i x) (l_entry_bounded g s j · x)
  rw [← iterate_le_g_r] at this
  simpa [transpose_relation, trace, mul_apply] using this
end
variable {D H : data_bundle_almost_complex_lattice_automorphic} {t : sq_matrix D.n ℚ} {φ ψ} {z : vec_2 D.n ℝ}
omit g in
theorem eigenspace_characterization_iterate_approximation (tt : t * t = 1) {x : vec_2 D.n ℚ} : int_to_rat_coe x ∈ polynomial_closure D t ↔ ∀ i : Option (Fin D.n),
    (i.elim (t + (-1 : ℤ) • 1) fun i => ad D.L ℚ (((1 : ℤ) • 1 + t)ᵀ i)) *ᵥ x = 0 := by
  have o : int_to_rat_coe (0 : vec_2 D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
  have e : ∀ u : vec_2 D.n ℝ, map_to_real_x (1 + t) *ᵥ u = ∑ i, u i • int_to_rat_coe ((1 + t)ᵀ i) := fun u => funext fun j => by
    simp [mulVec, dotProduct, map_to_real_x, int_to_rat_coe, mul_comm, -transpose_add]
  rw [Option.forall, one_smul, neg_one_zsmul]
  refine and_congr (by rw [coe_matrix_vecMul_commute, symmetric_rational_matrix_vanishes.eq_iff, Option.elim, add_mulVec, neg_mulVec, one_mulVec, add_neg_eq_zero])
    ⟨fun h i => symmetric_rational_matrix_vanishes ((ad_real_mulVec_coe _ _).symm.trans ((h _ ?_).trans o.symm)), fun h u p => ?_⟩
  · simpa [e, Pi.single_apply, -transpose_add] using equiv_fixed_point_identity tt (Pi.single i 1)
  · have : ad D.L ℝ (map_to_real_x (1 + t) *ᵥ u) *ᵥ int_to_rat_coe x = 0 := by
      rw [e, ad_finset_sum, sum_mulVec]
      exact Finset.sum_eq_zero fun i _ => by
        rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]; exact smul_eq_zero_of_right _ ((ad_real_mulVec_coe _ _).trans ((congrArg int_to_rat_coe (h i)).trans o))
    rwa [map_add_is_add, coe_matrix_one, add_mulVec, one_mulVec, p, ← two_smul ℝ u, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, smul_eq_zero_iff_right two_ne_zero] at this
theorem span_inclusion (bounded_complex_number_property_holds_root_norm_and_integrality : K.bounded_complex_number) (scalar_mul_preserves_valuation : K.bounded_rational_solution_existence_bounded_complex_field_properties) (tt : t * t = 1) (s : choice_admissibility D.L R) (h : neighborhood_structure R t) (W : ℕ) : span ℝ (definable_by_bounded_degree_polynomials D t W) ≤ span ℝ (definable_by_bounded_degree_polynomials D t (A 7 R)) := by
  have h0 : Q R 0 t := h
  obtain ⟨M, m1, double_poly_map⟩ : ∃ M : Option (Fin D.n) → sq_matrix D.n ℚ, (∀ i, neighborhood_structure (A 1 R) (M i)) ∧ ∀ x, int_to_rat_coe x ∈ polynomial_closure D t ↔ ∀ i, M i *ᵥ x = 0 :=
    ⟨_, Option.forall.2 ⟨(h0.add g (Q.one_2 g _ le_rfl)).bound_witness g, fun i => (twisted_form_bracket_identity g s (((Q.one_2 g _ le_rfl).add g h0).transpose_2 i)).bound_witness g⟩, fun _ => eigenspace_characterization_iterate_approximation tt⟩
  have u : ∀ x : vec_2 D.n ℚ, (∀ l ∈ Set.range fun (p : _ × _) j => (M p.1 p.2 j : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔ int_to_rat_coe x ∈ polynomial_closure D t := fun x => by
    simp only [double_poly_map, Set.forall_mem_range, Prod.forall, funext_iff, mulVec, dotProduct, Pi.zero_apply, ← Rat.cast_mul, ← Rat.cast_sum,
      Rat.cast_eq_zero]
  refine span_le.2 ?_
  rintro _ ⟨⟨v, rfl⟩, p, -⟩
  have := (scalar_mul_preserves_valuation _ (A 1 R) _ (gl_scaling_invariance.tower_one_lower_bound g) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ((Fintype.card_fin _).trans_le s.1)) (Set.forall_mem_range.2 fun p j => rational_to_complex_coe (m1 p.1 p.2 j.1))).1
    (cast_vec_int_to_rat v) ((u _).2 p) fun i => Rat.den_intCast _
  refine (AddSubgroup.closure_le ((span ℝ (definable_by_bounded_degree_polynomials D t (A 7 R))).toAddSubgroup.comap ((Rat.castHom ℝ).toAddMonoidHom.compLeft _))).2
    ?_ this
  rintro x ⟨x1, c0_prime_bound⟩
  refine subset_span ⟨⟨fun i => (x i).num, funext fun i => congrArg Rat.cast (Rat.coe_int_num_of_den_eq_one (c0_prime_bound i).1)⟩, (u x).1 x1, ?_⟩
  have a : ∀ i, |int_to_rat_coe x i| ≤ A 2 R := fun i => show |(x i : ℝ)| ≤ _ by exact_mod_cast (c0_prime_bound i).2
  have b : ∀ i j, |transpose_relation D.L ℝ i j| ≤ (A 1 R + 1 : ℕ) := fun i j => by
    have := (bounded_complex_number_property_holds_root_norm_and_integrality _ _ (rational_to_complex_coe ((q_property_iterate_approximation g s).bound_witness g (by omega) i j))).1
    rw [Complex.norm_ratCast, ← Nat.cast_succ] at this
    rwa [← cast_conj_matrix]
  refine (neg_le_abs _).trans ((B.bounded_pseudoinverse_matrix_approx.block_extract_lower_right s.1 a fun i => B.bounded_pseudoinverse_matrix_approx.block_extract_lower_right s.1 (b i) a).trans ?_)
  exact_mod_cast gl_scaling_invariance.up (gl_scaling_invariance.filter_mul_step g (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) (gl_scaling_invariance.filter_mul_step g (gl_scaling_invariance.up le_rfl) (gl_scaling_invariance.filter_mul_step g (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) (gl_scaling_invariance.filter_mul_step (j := 2) g
    (gl_scaling_invariance.ad g le_rfl (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements g (by decide))) le_rfl))))
theorem conditional_mid (bounded_complex_number_property_holds_root_norm_and_integrality : K.bounded_complex_number) (scalar_mul_preserves_valuation : K.bounded_rational_solution_existence_bounded_complex_field_properties) (Y : equiv_data_structure_approximation_exponent_transfer D H t φ ψ z q) (tt : t * t = 1) (s : choice_admissibility D.L R) (s' : choice_admissibility H.L R) (h : neighborhood_structure R t) (p : neighborhood_structure R φ) :
    (vanishing_ideal_cone_geometry (A 1 R) q ∧ q.num.natAbs ≤ A 1 R ∧ q.den ≤ A 1 R ∧ ⌈q⌉₊ ≤ A 1 R ∧ ⌈q⁻¹⌉₊ ≤ A 1 R) ∧ neighborhood_structure (A 1 R) ψ ∧
      (denominators_bounded_by (A 2 R) t ∧ denominators_bounded_by (A 2 R) φ ∧ denominators_bounded_by (A 2 R) (φ * ψ)) ∧ z ∈ span ℝ (definable_by_bounded_degree_polynomials D t (A 7 R)) := by
  have p0 : Q R 0 φ := p
  have c := (Fintype.card_fin _).trans_le s.1
  have c' := (Fintype.card_fin _).trans_le s'.1
  have d := M_nonsingular (R := ℚ) H.mem
  have matrix_right_inverse := p0.transpose_2.mono.mul g c (q_property_iterate_approximation g s)
  have matrix_left_inverse := Y.k ▸ matrix_right_inverse.mul g c p0.mono
  have e : ψ = (q • transpose_relation H.L ℚ)⁻¹ * (φᵀ * transpose_relation D.L ℚ) := by
    rw [← Y.p, nonsing_inv_mul_cancel_left _ _ (by rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ Y.q0.ne') d).isUnit)]
  have unit_shift_lemma := e ▸ (matrix_left_inverse.action_preserves_membership g c').mul g c' matrix_right_inverse.mono
  have pair_four_eq_neg_2 := ((matrix_left_inverse.mul g c' ((q_property_iterate_approximation g s').action_preserves_membership g c')).bound_witness g) ⟨0, descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.p_is_nonunit Y.S.hom.1⟩ ⟨0, descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.p_is_nonunit Y.S.hom.1⟩
  rw [smul_mul_assoc, mul_nonsing_inv _ d.isUnit, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at pair_four_eq_neg_2
  have K_difference_in_span := (bounded_complex_number_property_holds_root_norm_and_integrality _ _ (rational_to_complex_coe pair_four_eq_neg_2)).2.2.2.2.2.2 q rfl
  have f := fun {m n} {M : Matrix (Fin m) (Fin n) ℚ} (h : neighborhood_structure (A 1 R) M) => descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.denominator_bound_monotone (den bounded_complex_number_property_holds_root_norm_and_integrality h) (gl_scaling_invariance.A_factorial_bound g le_rfl)
  exact ⟨⟨pair_four_eq_neg_2, by have := K_difference_in_span.2; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, K_difference_in_span.1, nat_ceil_bound_bounded_arithmetic_instances_3 bounded_complex_number_property_holds_root_norm_and_integrality pair_four_eq_neg_2, nat_ceil_bound_bounded_arithmetic_instances_3 bounded_complex_number_property_holds_root_norm_and_integrality (property_preserved_under_inverse pair_four_eq_neg_2)⟩, unit_shift_lemma.bound_witness g,
    ⟨f (Q.bound_witness (k := 0) g h), f (p0.bound_witness g), f ((p0.mono.mul g c' unit_shift_lemma).bound_witness g)⟩, Y.span_inclusion.elim fun W => (span_inclusion g bounded_complex_number_property_holds_root_norm_and_integrality scalar_mul_preserves_valuation tt s h W ·)⟩
theorem bounded_coefficient_instance_k2 (s₀ : irreducibility_and_nonzero D) (s : choice_admissibility D.L R) (c : ∀ ω ∈ commutant_of_lie_element D, ω * t = t * ω) (d : denominators_bounded_by (A 2 R) t) : ∃ c ≤ A 12 R, ∀ D' ι N X, theta_functoriality D D' ι N X →
    ∃ t', t' * ι = ι * t ∧ (∀ ω ∈ commutant_of_lie_element D', ω * t' = t' * ω) ∧ denominators_bounded_by ((N + 2) ^ c) t' :=
  (W.ext s₀ c s.2 d).imp fun _ h => ⟨h.1.trans (by
    have := s.1
    have := le_refl R
    have := le_refl (A 2 R)
    unfold bound_n_H
    repeat' first | exact gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact gl_scaling_invariance.up ‹_› | exact gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements g (by decide) | with_reducible first | apply gl_scaling_invariance.ad g | apply gl_scaling_invariance.filter_mul_step g | apply gl_scaling_invariance.nat_poly_bound_growth_bound_predicates g | apply gl_scaling_invariance.A_factorial_bound g), h.2⟩

end fast_growing_bounds_algebraic.W.main_hypotheses_bundle_automorphic_transfer_framework_2
