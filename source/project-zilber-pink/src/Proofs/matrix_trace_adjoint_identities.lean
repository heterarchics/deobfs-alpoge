import Proofs.automorphic_approximation_transfer
import Proofs.big_o_asymptotic_bound
import Proofs.annihilator_pairing_span
import Proofs.pauli_lie_algebra_maps

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.matrix_trace_and_lie_bracket_identities
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.group_action_analytic_chart_data almost_complex_lattice_automorphic.group_action_analytic_chart_data.Ab almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_approximation_properties
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G (bound_mono_real mul_closed_in entrywise_bound_sub_group_action_estimates entrywise_bound_transpose_group_action_estimates exists_nat_ceil_dominates_power zero_from_trace_condition reindex_family_via_equiv_structure_transfer_via_reindexing)
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic}

theorem next_lead_determinant (κ : Type) [Fintype κ] : ∃ c : ℕ, ∀ (S : Set (κ → ℤ)) (X : ℝ), 2 ≤ X → (∀ s ∈ S, ∀ k, |(s k : ℝ)| ≤ X) →
    (∀ x : κ → ℚ, (∀ s ∈ S, (fun k => (s k : ℚ)) ⬝ᵥ x = 0) → x = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ X ^ c ∧ ∀ (l : ℤ) (w : κ → ℤ), (∀ s ∈ S, l ∣ s ⬝ᵥ w) → ∀ k, l ∣ m * w k := by
  classical
  obtain ⟨c, hc⟩ := exists_nat_ceil_dominates_power (Fintype.card κ).factorial (Fintype.card κ)
  refine ⟨c, fun S X hX b h => ?_⟩
  obtain ⟨f, f1, -, l_fixes_vector_c⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)
  have t : Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S) = ⊤ := by_contra fun q => by
    obtain ⟨φ, phi_is_nonzero, eval_alg_hom⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
    have e : ∀ y, y ⬝ᵥ (fun i => φ fun j => if i = j then 1 else 0) = φ y := fun y => (φ.pi_apply_eq_sum_univ y).symm
    exact phi_is_nonzero (LinearMap.ext fun y => by
      rw [← e, h _ fun s m => (e _).trans (eval_alg_hom (Submodule.subset_span ⟨s, m, rfl⟩)), dotProduct_zero]; rfl)
  let e := Fintype.equivFinOfCardEq (show Fintype.card κ = Module.finrank ℚ (Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)) by
    rw [t, finrank_top, Module.finrank_fintype_fun_eq_card])
  choose s m q using f1
  let A : Matrix κ κ ℤ := of fun i => s (e i)
  have d : A.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := A.map (Int.cast : ℤ → ℚ))).1 (by
    convert l_fixes_vector_c.comp e e.injective using 1
    exact funext fun i => q (e i)))).ne_zero ((Int.cast_det A).symm.trans (by rw [z, Int.cast_zero]))
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 d, ?_, fun l w k i => ?_⟩
  · have := det_le (A := A.map (Int.cast : ℤ → ℝ)) (abv := AbsoluteValue.abs) fun i j => b _ (m (e i)) j
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
    exact (this.trans_eq (nsmul_eq_mul _ _)).trans (hc X hX)
  · have : A.det * w i = (A.adjugate *ᵥ (A *ᵥ w)) i := by rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl
    exact (show l ∣ A.det * w i from this ▸ Finset.dvd_sum fun j _ => (k _ (m (e j))).mul_left _).trans
      (mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _)
theorem trace_of_product_as_dot_product {R : Type} [CommRing R] (x s : sq_matrix n R) :
    (x * s).trace = (fun k : Fin n × Fin n => s k.2 k.1) ⬝ᵥ fun k => x k.1 k.2 := by
  simp [trace, mul_apply, dotProduct, Fintype.sum_prod_type, mul_comm]
theorem trace_commutator_entry {R : Type} [CommRing R] (u x : sq_matrix n R) (a b : Fin n) :
    (u * (single a b 1 * x - x * single a b 1)).trace = (x * u - u * x) b a := by
  rw [mul_sub, trace_sub, ← mul_assoc, trace_mul_cycle, ← mul_assoc, ← trace_sub, ← sub_mul, trace_mul_single]
  simp
theorem mul_integral_extension_automorphism_2 (a b : sq_matrix n ℤ) : map_int_to_rat (a * b) = map_int_to_rat a * map_int_to_rat b := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem energy_vector (W K : sq_matrix n ℤ) : ∃ c : ℕ, ∀ (τ : Type) (x : τ → sq_matrix n ℤ) (B : ℝ), 2 ≤ B → (∀ i, shift_le_out B (x i)) →
    (∀ u : sq_matrix n ℚ, (∀ i, Commute (map_int_to_rat (x i)) u) → (∀ z, (∀ i, Commute (map_int_to_rat (x i)) z) → (u * (map_int_to_rat W * zᵀ * map_int_to_rat K)).trace = 0) → u = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ (l : ℕ) (w : sq_matrix n ℤ), (∀ z, (∀ i, Commute (map_int_to_rat (x i)) (map_int_to_rat z)) → (w * (W * zᵀ * K)).trace = 0) →
      (∀ i, p_adic_valuation_bound_spectral_decomposition_core l (x i * w - w * x i)) → ∀ a b, (l : ℤ) ∣ m * w a b := by
  obtain ⟨c, hc⟩ := next_lead_determinant (Fin n × Fin n)
  obtain ⟨c₁, H⟩ := bilinear_form_shift_operator.Z.integer_matrix_one (Fin n)
  obtain ⟨a, ha⟩ := exists_nat_ceil_dominates_power (2 * Fintype.card (Fin n)) 1
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : Fin n × Fin n => max ‖W p.1 p.2‖ ‖K p.1 p.2‖
  obtain ⟨k, hk⟩ := exists_nat_ceil_dominates_power (Fintype.card (Fin n) * Fintype.card (Fin n) * C * C) ((a + 2) * c₁)
  refine ⟨(k + a + 1) * c, fun τ x B hB hx nd => ?_⟩
  have bound_iterated := one_le_two.trans hB
  let S : Set (sq_matrix n ℤ) := {s | ∃ i a b, s = single a b 1 * x i - x i * single a b 1}
  have s1 : ∀ s ∈ S, shift_le_out (B ^ a) s := by
    rintro _ ⟨i, a, b, rfl⟩
    have : shift_le_out 1 (single a b (1 : ℤ)) := fun i j => by rw [single_apply]; split_ifs <;> simp
    exact bound_mono_real (entrywise_bound_sub_group_action_estimates (mul_closed_in this (hx i)) (mul_closed_in (hx i) this)) (le_trans (le_of_eq (by ring)) (ha B hB))
  have s2 : ∀ u : sq_matrix n ℚ, (∀ s ∈ S, (u * map_int_to_rat s).trace = 0) ↔ ∀ i, Commute (map_int_to_rat (x i)) u := fun u => by
    have e : ∀ i a b, (u * map_int_to_rat (single a b 1 * x i - x i * single a b 1)).trace = (map_int_to_rat (x i) * u - u * map_int_to_rat (x i)) b a := fun i a b => by
      rw [← trace_commutator_entry, map_int_to_rat, Matrix.map_sub _ Int.cast_sub, ← map_int_to_rat, ← map_int_to_rat, mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, show map_int_to_rat (single a b 1) = single a b 1 from
        Matrix.ext fun i j => by simp [single_apply]]
    exact ⟨fun h i => sub_eq_zero.1 (Matrix.ext fun b a => (e i a b).symm.trans (h _ ⟨i, a, b, rfl⟩)), by
      rintro h _ ⟨i, a, b, rfl⟩
      rw [e, (h i).eq, sub_self, Matrix.zero_apply]⟩
  have submatrix_2 := (H (Submodule.span ℚ (map_int_to_rat '' S)) (B ^ a) (by positivity) (Submodule.span_mono (Set.forall_mem_image.2 fun z hz =>
    ⟨Submodule.subset_span ⟨z, hz, rfl⟩, z, rfl, s1 z hz⟩))).1
  obtain ⟨m, m0, m1, double_poly_map⟩ := hc ((fun s k => s k.2 k.1) '' (S ∪ {s | ∃ z, (∀ i, Commute (map_int_to_rat (x i)) (map_int_to_rat z)) ∧ shift_le_out ((B ^ a + 2) ^ c₁) z ∧
      s = W * zᵀ * K})) (B ^ (k + a + 1)) (hB.trans (le_self_pow₀ bound_iterated (by omega))) (by
    rintro _ ⟨s, h | ⟨z, -, h, rfl⟩, rfl⟩ p
    · exact (s1 s h _ _).trans (pow_le_pow_right₀ bound_iterated (by omega))
    · exact (mul_closed_in (mul_closed_in (fun i j => (le_max_left _ _).trans (hC (i, j))) (entrywise_bound_transpose_group_action_estimates (bound_mono_real h (bilinear_form_shift_operator.Z.up hB (by positivity) le_rfl _))))
        (fun i j => (le_max_right _ _).trans (hC (i, j))) _ _).trans ((le_trans (le_of_eq (by ring)) (hk B hB)).trans
          (pow_le_pow_right₀ bound_iterated (by omega)))) fun u h => by
    have h : ∀ s ∈ _, (of (Function.curry u) * map_int_to_rat s).trace = 0 := fun s m => (trace_of_product_as_dot_product _ _).trans (h _ ⟨s, m, rfl⟩)
    refine funext fun p => congrFun₂ (nd _ ((s2 _).1 fun s m => h s (.inl m)) fun z hz => ?_) p.1 p.2
    have e : ∀ z : sq_matrix n ℚ, (of (Function.curry u) * (map_int_to_rat W * zᵀ * map_int_to_rat K)).trace = ((map_int_to_rat K * of (Function.curry u) * map_int_to_rat W)ᵀ * z).trace :=
      fun z => by rw [← trace_transpose (_ * z), transpose_mul, transpose_transpose, trace_mul_comm zᵀ, ← mul_assoc, trace_mul_cycle, mul_assoc,
        mul_assoc, mul_assoc]
    refine (e z).trans (bilinear_form_shift_operator.Z.trace_zero_on_span ?_ (submatrix_2 fun y hy => bilinear_form_shift_operator.Z.trace_zero_on_span (Set.forall_mem_image.2 ((s2 z).2 hz)) hy))
    rintro _ ⟨v, z, rfl, b⟩
    refine (e _).symm.trans (Eq.trans ?_ (h _ (.inr ⟨z, (s2 _).1 fun s m => v _ (Submodule.subset_span ⟨s, m, rfl⟩), b, rfl⟩)))
    rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2]; rfl
  refine ⟨m, m0, m1.trans_eq (pow_mul _ _ _).symm, fun l w o d a b => double_poly_map l (fun k => w k.1 k.2) ?_ (a, b)⟩
  rintro _ ⟨s, ⟨i, a, b, rfl⟩ | ⟨z, h, -, rfl⟩, rfl⟩ <;> rw [← trace_of_product_as_dot_product]
  · exact trace_commutator_entry w (x i) a b ▸ d i b a
  · exact o z h ▸ dvd_zero _

section
variable {R : Type} [CommRing R]
variable (D) in
def double_ad_action_sum (S v : sq_matrix D.n R) : sq_matrix D.n R := ∑ i, ∑ j, S i j • ⁅ad D.L R (Pi.single i 1), ⁅ad D.L R (Pi.single j 1), v⁆⁆
theorem ad_sum_product_decomposition (P Q v : sq_matrix D.n R) : double_ad_action_sum D (P * Qᵀ) v = ∑ k, ⁅ad D.L R (Pᵀ k), ⁅ad D.L R (Qᵀ k), v⁆⁆ := by
  have e : ∀ a : vec_2 D.n R, ad D.L R a = ∑ i, a i • ad D.L R (Pi.single i 1) := fun a => by
    conv_lhs => rw [pi_eq_sum_univ' a, ad_finset_sum]
    simp only [ad_smul_linear_bilinear_symplectic_bounds]
  simp only [double_ad_action_sum, e (Pᵀ _), e (Qᵀ _), sum_lie, lie_sum, smul_lie, lie_smul, mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul,
    transpose_apply]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_comm.trans ?_
  simp only [mul_comm]
theorem ad_sum_scalar_linear (c : R) (S v : sq_matrix D.n R) : double_ad_action_sum D (c • S) v = c • double_ad_action_sum D S v := by
  simp only [double_ad_action_sum, Finset.smul_sum, Matrix.smul_apply, smul_eq_mul, mul_smul]
theorem ad_sum_commutes_with_ring_map {S : Type} [CommRing S] (f : R →+* S) (P v : sq_matrix D.n R) : (double_ad_action_sum D P v).map f = double_ad_action_sum D (P.map f) (v.map f) := by
  have e : ∀ (R : Type) [CommRing R] i, ad D.L R (Pi.single i 1) = (D.L.c i).map Int.cast := fun R _ i => by
    rw [ad_eq_linear_map, ad_linear_map_simultaneous_diagonalization_lie, Fintype.linearCombination_apply_single, one_smul]
  ext a b
  simp [double_ad_action_sum, Ring.lie_def, e, Matrix.sum_apply, mul_apply]
theorem scalar_mul_invariant (g P : sq_matrix n R) (k : Fin n) : (g * P)ᵀ k = g *ᵥ Pᵀ k := rfl
theorem conjugation_preserves_inner_product_matrix_trace_and_lie_bracket_identities {g g' K : sq_matrix D.n R} (h : parabolic_automorphism_structure D.L g) (e : g * g' = 1) (k : K * transpose_relation D.L R = 1) (P v : sq_matrix D.n R) :
    double_ad_action_sum D (g * P * g' * K) (g * v * g') = g * double_ad_action_sum D (P * K) v * g' := by
  have e' := mul_eq_one_comm.1 e
  have a : g' * K = K * gᵀ := by
    rw [← one_mul (g' * K), ← k, ← h.transpose_relation e, ← mul_one (K * gᵀ), ← mul_eq_one_comm.1 k]
    simp only [mul_assoc, ← mul_assoc g g', e, one_mul]
  have b : ∀ A B : sq_matrix D.n R, ⁅g * A * g', g * B * g'⁆ = g * ⁅A, B⁆ * g' := fun A B => by
    simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, ← mul_assoc g' g, e', one_mul]
  rw [mul_assoc _ g', a, ← mul_assoc, mul_assoc g P, ← mul_one g, ad_sum_product_decomposition, mul_one, ← mul_one (P * K), ← transpose_one, ad_sum_product_decomposition,
    transpose_one, mul_one, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [scalar_mul_invariant, h.ad_linear_expansion e, ← b, ← b, ← h.ad_linear_expansion e ((1 : sq_matrix D.n R) i), ← transpose_one, ← scalar_mul_invariant, mul_one]
end
theorem real_inner_product_compatibility : (transpose_relation D.L ℚ)⁻¹ * transpose_relation D.L ℚ = 1 := nonsing_inv_mul _ (M_nonsingular D.mem).isUnit

theorem opaque_trivial_theorem (m0 : galois_analytic_division_framework) (kappa_injective : K) (main_existence_result_algebraic_bounds_and_galois_orbit_estimates : relation_preservation_under_U) : commutation_preservation := by
  rintro D C s v w h ⟨V, N, p, q, t, hp, e⟩ σ u m
  obtain ⟨u', wf, -⟩ := (m0 D (transfer_from_class C) σ s s u m).1
  obtain ⟨p', hp', c⟩ := ((kappa_injective D u u' wf V V (main_existence_result_algebraic_bounds_and_galois_orbit_estimates D C σ s u V m t)).2.2.2.2 le_rfl).2 N p N hp ⟨hp.1, fun a => ⟨_, hp.2 a⟩⟩
  have : map_int_to_rat p' = map_int_to_rat p := mulVec_injective (funext fun x => sub_eq_zero.1 (infimum_is_bot hp ⟨sub_mem ((integral_element_characterization.1 hp').2 x).1
    ((integral_element_characterization.1 hp).2 x).1, by
      have := sub_mem ((integral_element_characterization.1 hp).2 x).2 ((integral_element_characterization.1 hp').2 x).2
      rwa [sub_mulVec, sub_mulVec, sub_sub_sub_cancel_left] at this⟩))
  have c := (equiv_int_iff_matrix_eq wf.c wf.c).1 c
  have k := conjugation_preserves_inner_product_matrix_trace_and_lie_bracket_identities wf.h wf.i (K := mod_p_map (transpose_relation D.L ℚ)⁻¹) (by rw [char_poly_int_to_rat, ← rat_matrix_det_mul, real_inner_product_compatibility, rat_matrix_det_one]) (mod_p_map (map_int_to_rat p)) (mod_p_map (map_int_to_rat v))
  rw [c, this, (equiv_int_iff_matrix_eq wf.c wf.c).1 (h σ u m), mul_assoc _ _ (ad_mul_vec_swap_right u'), mul_assoc _ _ (ad_mul_vec_swap_right u'), wf.i, mul_one, mul_one, ← rat_matrix_det_mul,
    ← show mod_p_map _ = double_ad_action_sum D (mod_p_map _) (mod_p_map _) from ad_sum_commutes_with_ring_map (algebraMap ℚ local_data_structure_p_adic_valuation_galois_2) _ _] at k
  rw [equiv_int_iff_matrix_eq wf.c wf.c, show map_int_to_rat w = q • double_ad_action_sum D _ _ from e, map_smul, mul_smul_comm, smul_mul_assoc]
  conv_rhs => rw [k, mul_assoc, wf.symm.i, mul_one]

theorem adjoint_lie_bracket_symmetry {K A A' : sq_matrix n ℝ} (k : IsUnit K.det) (h : Aᵀ * K = -(K * A')) (u v : sq_matrix n ℝ) :
    reindex_family_via_equiv_structure_transfer_via_reindexing K⁻¹ K ⁅A', u⁆ v = -reindex_family_via_equiv_structure_transfer_via_reindexing K⁻¹ K u ⁅A, v⁆ := by
  have h' : K⁻¹ * Aᵀ = -(A' * K⁻¹) := by
    rw [← mul_nonsing_inv_cancel_right K Aᵀ k, h, neg_mul, mul_neg, mul_assoc K, nonsing_inv_mul_cancel_left _ _ k]
  have := trace_mul_comm A' (u * K⁻¹ * vᵀ * K)
  rw [← sub_eq_zero, ← trace_sub] at this
  rw [eq_neg_iff_add_eq_zero, matrix_quadratic_form_bounds.number_theoretic_transfer.G.block_matrix_ring_equiv_apply, matrix_quadratic_form_bounds.number_theoretic_transfer.G.block_matrix_ring_equiv_apply, ← trace_add, ← this, Ring.lie_def, Ring.lie_def, transpose_sub,
    transpose_mul, transpose_mul]
  congr 1
  linear_combination (norm := noncomm_ring) u * K⁻¹ * vᵀ * h - u * h' * vᵀ * K
section
variable {V : nat_le_mul_class D.n} {y y' : vec_2 D.n ℝ} {N : ℕ} {p : sq_matrix D.n ℤ} (hp : D.projection_structure_step_filtration_projection V N p) {v z : sq_matrix D.n ℝ}
include hp
theorem multidim_character_sum (h : ∀ a ∈ real_span_lie V, diophantine_approx_class a a z = 0) : reindex_family_via_equiv_structure_transfer_via_reindexing (transpose_relation D.L ℝ)⁻¹ (transpose_relation D.L ℝ) (double_ad_action_sum D (int_to_real_matrix p * (transpose_relation D.L ℝ)⁻¹) v) z = 0 := by
  rw [← mul_one (int_to_real_matrix p * _), ← transpose_one, ad_sum_product_decomposition, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun k _ => by
    rw [adjoint_lie_bracket_symmetry metric_det_is_unit (ad_transpose_anti_commute _), scalar_mul_invariant, show ⁅_, z⁆ = 0 from h _ (poly_q_is hp _), map_zero, neg_zero]
theorem to_nat_primrec (o : D.compatible_tau_lie V y) (h : double_ad_action_sum D (int_to_real_matrix p * (transpose_relation D.L ℝ)⁻¹) v = 0) : ∀ a ∈ real_span_lie V, diophantine_approx_class a a v = 0 := by
  have M := bounded_lattice_approximation.posDef_bounded_lattice_approximation o.1
  have k := (bounded_lattice_approximation.mem_limit_set_implies_in_domain o.1).1
  have mu := M.det_pos.ne'.isUnit
  obtain ⟨B, eB⟩ : ∃ B : sq_matrix D.n ℝ, B * Bᵀ = (D.real_quadratic_operator y)⁻¹ := ⟨CFC.sqrt _, (congrArg _ (CFC.sqrt_nonneg _).posSemidef.1).trans
    (CFC.sqrt_mul_sqrt_self _ M.inv.posSemidef.nonneg)⟩
  have c0 : Commute (ad D.L ℝ y) (int_to_real_matrix p) := sub_eq_zero.1 ((bilinear_form_vanishes_iff_adjoint_stability hp o y).2 o.2.2)
  have c1 : left_mult_conjugation D.L y * int_to_real_matrix p = int_to_real_matrix p * left_mult_conjugation D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  have e : int_to_real_matrix p * B * (int_to_real_matrix p * B)ᵀ = (N : ℝ) • (int_to_real_matrix p * (D.real_quadratic_operator y)⁻¹) := by
    rw [transpose_mul, mul_assoc, ← mul_assoc B, eB, ← mul_nonsing_inv_cancel_right _ (int_to_real_matrix p)ᵀ mu, show (int_to_real_matrix p)ᵀ * _ = _ * int_to_real_matrix p from pow_four_le_two_pow hp o,
      mul_assoc (D.real_quadratic_operator y), nonsing_inv_mul_cancel_left _ _ mu, ← mul_assoc, show int_to_real_matrix p * int_to_real_matrix p = _ • int_to_real_matrix p from of_symm_c hp o, smul_mul_assoc]
  have s := ad_sum_product_decomposition (left_mult_conjugation D.L y * (int_to_real_matrix p * B)) (int_to_real_matrix p * B) v
  rw [mul_assoc, e, inverse_of_conjugation_element o.1, mul_smul_comm, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, c1, mul_assoc _ _ (left_mult_conjugation D.L y), left_mult_involution k, mul_one,
    smul_neg, ← neg_smul, ad_sum_scalar_linear, h, smul_zero] at s
  have s := congrArg (reindex_family_via_equiv_structure_transfer_via_reindexing (D.real_quadratic_operator y)⁻¹ (D.real_quadratic_operator y) · v) s
  have j : ∀ b, (ad D.L ℝ b)ᵀ * D.real_quadratic_operator y = -(D.real_quadratic_operator y * ad D.L ℝ (left_mult_conjugation D.L y *ᵥ b)) := fun b => by
    rw [(left_mult_matrix_is_invertible k).ad_linear_expansion (left_mult_involution k), show D.real_quadratic_operator y = -(transpose_relation D.L ℝ * left_mult_conjugation D.L y) from rfl, mul_neg, ← mul_assoc, ad_transpose_anti_commute]
    simp only [neg_mul, mul_assoc, ← mul_assoc (left_mult_conjugation D.L y) (left_mult_conjugation D.L y), left_mult_involution k, one_mul]
  simp only [map_zero, LinearMap.zero_apply, map_sum, LinearMap.sum_apply, scalar_mul_invariant (left_mult_conjugation D.L y), adjoint_lie_bracket_symmetry mu (j _), Finset.sum_neg_distrib,
    zero_eq_neg] at s
  have t : ∀ i, ⁅ad D.L ℝ ((int_to_real_matrix p * B)ᵀ i), v⁆ = 0 := fun i => by_contra fun q => (zero_from_trace_condition M.inv M q).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => (eq_or_ne ⁅ad D.L ℝ ((int_to_real_matrix p * B)ᵀ i), v⁆ 0).elim
      (fun z => by rw [z]; simp) fun z => (zero_from_trace_condition M.inv M z).le).1 s i (Finset.mem_univ i))
  intro a m
  have : ((N : ℝ) * N) • a = ∑ i, ((int_to_real_matrix p * B)ᵀ *ᵥ (D.real_quadratic_operator y *ᵥ a)) i • (int_to_real_matrix p * B)ᵀ i := by
    rw [mul_smul, ← two_pow_le_ack_three hp o m, ← smul_mulVec, show matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds p = int_to_real_matrix p from rfl, ← nonsing_inv_mul_cancel_right _ (int_to_real_matrix p) mu, ← smul_mul_assoc,
      ← e, nonsing_inv_mul_cancel_right _ _ mu, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_eq_sum]
    simp only [op_smul_eq_smul]
  have := congrArg (fun b => ⁅ad D.L ℝ b, v⁆) this
  simp only [ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, sum_lie, smul_lie, t, smul_zero, Finset.sum_const_zero] at this
  exact (smul_eq_zero.1 this).resolve_left (mul_self_ne_zero.2 (zeta_eval_pair hp).ne')
theorem inf_preserved_under_equivalence (le_H_plus_one_times_pi : F.gram_matrix_determinant) {A : nat_le_mul_class D.n} (o : D.compatible_tau_lie A y) (o' : D.compatible_tau_lie A y') (t : D.stewart_theorem_identity V y) (le : V ≤ A)
    (h : real_span_lie A ⊓ D.pp y ≤ real_span_lie V) : real_span_lie A ⊓ D.pp y' ≤ real_span_lie V := by
  have k := (bounded_lattice_approximation.mem_limit_set_implies_in_domain o.1).1
  have le' := real_span_mono.2 le
  have id : V ≤ V ⊓ commutator_set D A V := t.2 _ (fun u a w b => ⟨t.1.2.1 u a.1 w b.1, integral_lift_result.mem_annihilator_iff_mul_vec.2 fun x c => by
      rw [twisted_discriminant]
      exact add_mem (t.1.2.1 _ (integral_lift_result.mem_annihilator_iff_mul_vec.1 a.2 x c) w b.1) (t.1.2.1 u a.1 _ (integral_lift_result.mem_annihilator_iff_mul_vec.1 b.2 x c))⟩) (by
    rintro _ ⟨a, c, rfl⟩
    refine real_span_inf.ge ⟨a, toR_mem_span_toR.2 fun φ => integral_lift_result.mem_annihilator_iff_mul_vec.2 fun x m => ?_⟩
    have double_poly_map := bounded_lattice_approximation.ad_mulVec_mem_extension o (o.2.2 x m)
    have z : ad D.L ℝ y *ᵥ (int_to_rat_coe x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ int_to_rat_coe x) = 0 := by
      rw [mulVec_add, ad_y_squared_neg_one (x := ad D.L ℝ y *ᵥ int_to_rat_coe x) o.1 ⟨_, rfl⟩, add_neg_cancel]
    rw [← qlinear_map_matrix_vecMul_commute, ← ad_real_commutes_with_coe, ← add_sub_cancel_right (int_to_rat_coe x) (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ int_to_rat_coe x), ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec]
    refine toR_mem_span_toR.1 (sub_mem (h ⟨sub_implies_lie_sub o.2.1 _ (add_mem (coe_mem_real_span m) double_poly_map) _ (le' a), _, (twisted_discriminant _ (int_to_rat_coe x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ int_to_rat_coe x) c).trans ?_⟩)
      (sub_implies_lie_sub t.1.2.1 _ (h ⟨double_poly_map, _, rfl⟩) _ a)) φ
    rw [z, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, zero_add]; rfl)
  obtain ⟨a, a1, a2⟩ := (le_H_plus_one_times_pi D A y' o').2.2.1
  have approx_norm : ∀ b ∈ real_span_lie V, ad D.L ℝ y' *ᵥ b ∈ real_span_lie V := fun b m => by
    have := mem_span_iff_ad_zero.1 a2 b (le' m)
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, sub_eq_zero] at this
    exact this ▸ ad_real_span_pair_closure (fun x c w d => coe_mem_real_span (integral_lift_result.mem_annihilator_iff_mul_vec.1 (id d).2 x c)) a a1 b m
  rintro b ⟨m, q⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ad D.L ℝ y' *ᵥ ((N : ℝ) • ad D.L ℝ y' *ᵥ b - int_to_real_matrix p *ᵥ ad D.L ℝ y' *ᵥ b) := ⟨_, rfl⟩
  have w_of_EE_identity : w ∈ real_span_lie A := hw ▸ bounded_lattice_approximation.ad_mulVec_mem_extension o' (sub_mem (Submodule.smul_mem _ _ (bounded_lattice_approximation.ad_mulVec_mem_extension o' m)) (le' (poly_q_is hp _)))
  have w_of_WEx_identity : ad D.L ℝ y *ᵥ w = 0 := Q_to_B t.1 (h ⟨bounded_lattice_approximation.ad_mulVec_mem_extension o w_of_EE_identity, _, rfl⟩) fun z c => by
    rw [ad_skew_orthogonality, hw, ad_skew_orthogonality, sub_dotProduct, smul_dotProduct, show (int_to_real_matrix p *ᵥ _) ⬝ᵥ _ = _ from p_ne_two_jet_integral_uniqueness hp _ (approx_norm _ (bounded_lattice_approximation.ad_mulVec_mem_extension t.1 c)),
      smul_eq_mul, sub_self, neg_zero, neg_zero]
  have W_cubed_zero : w = 0 := by_contra fun z => by
    have u := (bounded_lattice_approximation.posDef_bounded_lattice_approximation o.1).dotProduct_mulVec_pos z
    have u' := (bounded_lattice_approximation.posDef_bounded_lattice_approximation o'.1).dotProduct_mulVec_pos z
    rw [star_trivial, bounded_lattice_approximation.bilinear_form_antisymmetry_bounded_lattice_approximation, left_mult_conjugation, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec] at u u'
    rw [w_of_WEx_identity, mulVec_zero, smul_zero, add_zero] at u
    rw [ad_y_squared_neg_one o'.1 ⟨_, hw.symm⟩, mulVec_add, mulVec_smul, mulVec_neg, dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul] at u'
    linarith
  rw [W_cubed_zero, mulVec_sub, mulVec_smul, ad_y_squared_neg_one o'.1 q, eq_comm, sub_eq_zero] at hw
  exact neg_mem_iff.1 (((real_span_lie V).smul_mem_iff (zeta_eval_pair hp).ne').1 (hw ▸ approx_norm _ (poly_q_is hp _)))
end

theorem map_matrix_mul_rational_left (φ : ℝ →ₗ[ℚ] ℚ) (A : sq_matrix n ℚ) (z : sq_matrix n ℝ) : (map_to_real_x A * z).map φ = A * z.map φ :=
  Matrix.ext fun i j => congrFun (qlinear_map_matrix_vecMul_commute φ A (zᵀ j)) i
theorem map_matrix_mul_rational_right (φ : ℝ →ₗ[ℚ] ℚ) (A : sq_matrix n ℚ) (z : sq_matrix n ℝ) : (z * map_to_real_x A).map φ = z.map φ * A := transpose_injective (by
  rw [← transpose_map, transpose_mul, transpose_mul]
  exact map_matrix_mul_rational_left φ Aᵀ zᵀ)
theorem algebra_map_int_to_real (A : sq_matrix n ℤ) : map_to_real_x (map_int_to_rat A) = int_to_real_matrix A := Matrix.ext fun _ _ => Rat.cast_intCast _
variable {τ : Type} {x : τ → sq_matrix D.n ℤ} {y a : vec_2 D.n ℝ} {z : sq_matrix D.n ℝ}
theorem membership_implies_existence_of_Q (h : ∀ i, Commute (int_to_real_matrix (x i)) z) (φ : ℝ →ₗ[ℚ] ℚ) (i : τ) : Commute (map_int_to_rat (x i)) (z.map φ) := by
  rw [Commute, SemiconjBy, ← map_matrix_mul_rational_left, ← map_matrix_mul_rational_right, algebra_map_int_to_real, (h i).eq]
theorem commute_lift_to_algebra_map {u : sq_matrix D.n ℚ} (h : ∀ i, Commute (map_int_to_rat (x i)) u) (i : τ) : Commute (int_to_real_matrix (x i)) (map_to_real_x u) := by
  rw [Commute, SemiconjBy, ← algebra_map_int_to_real, ← rat_det_mul, ← rat_det_mul, (h i).eq]
theorem commute_with_span_from_generators (h : ∀ i, Commute (int_to_real_matrix (x i)) z) : ∀ u ∈ span_of_integer_set (Set.range x), u * z = z * u := fun u m => sub_eq_zero.1
  (cast_image_submodule_extension (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z) ⊥ (by rintro _ ⟨i, rfl⟩; exact sub_eq_zero.2 (h i).eq) u m)
theorem conjugation_preserves_commutation {g g' : sq_matrix D.n ℝ} (e : g' * g = 1) (s : ∀ i, g * int_to_real_matrix (x i) * g' ∈ span_of_integer_set (Set.range x)) (h : ∀ i, Commute (int_to_real_matrix (x i)) z) (i : τ) :
    Commute (int_to_real_matrix (x i)) (g' * z * g) := by
  have := congrArg (g' * · * g) (commute_with_span_from_generators h _ (s i))
  simpa only [Commute, SemiconjBy, mul_assoc, ← mul_assoc g' g, e, one_mul, mul_one] using this
variable (x) in
def ratio_of_values_A1 : Submodule ℝ (vec_2 D.n ℝ) where
  carrier := {a | ∀ z, (∀ i, Commute (int_to_real_matrix (x i)) z) → ⁅ad D.L ℝ a, z⁆ = 0}
  zero_mem' z _ := by rw [ad_zero_simultaneous_diagonalization_lie, zero_lie]
  add_mem' u v z h := by rw [ad_additive_adjoint_structure_constants, add_lie, u z h, v z h, add_zero]
  smul_mem' c _ u z h := by rw [ad_smul_linear_bilinear_symplectic_bounds, smul_lie, u z h, smul_zero]
variable (x) in
def twisted_section : nat_le_mul_class D.n := ((ratio_of_values_A1 x).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _)
theorem mem_image_iff_mem_range : a ∈ real_span_lie (twisted_section x) ↔ a ∈ ratio_of_values_A1 x := ⟨fun h => real_span_le_iff.2 (fun _ h => h) h, fun h => toR_mem_span_toR.2 fun φ z c =>
  Matrix.ext fun i j => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ψ => by
    have e : ad D.L ℚ (φ ∘ a) = (ad D.L ℝ a).map φ := Matrix.ext fun i j => by
      simp [ad, Matrix.sum_apply, mul_comm (a _), ← zsmul_eq_mul, mul_comm (φ _)]
    have := congrArg (·.map φ) (sub_eq_zero.1 (h _ (commute_lift_to_algebra_map (membership_implies_existence_of_Q c ψ))))
    simp only [map_matrix_mul_rational_left, map_matrix_mul_rational_right, ← e] at this
    change (ad D.L ℝ (int_to_rat_coe (φ ∘ a)) * z - z * ad D.L ℝ (int_to_rat_coe (φ ∘ a))).map ψ i j = 0
    rw [Matrix.map_sub _ ψ.map_sub, ad_real_commutes_with_coe, map_matrix_mul_rational_left, map_matrix_mul_rational_right, this, sub_self, Matrix.zero_apply]⟩
theorem ad_mul_vsmul_mem (s : ∀ z, (∀ i, Commute (int_to_real_matrix (x i)) z) → ∀ i, Commute (int_to_real_matrix (x i)) ⁅ad D.L ℝ y, z⁆) (h : a ∈ ratio_of_values_A1 x) : ad D.L ℝ y *ᵥ a ∈ ratio_of_values_A1 x :=
  fun z c => by rw [ad_antisymmetry_lie_algebra_adjoint_properties, ← Ring.lie_def, lie_lie, h z c, h _ (s z c), lie_zero, sub_self]
theorem stab_implies_diagonal_condition (m : y ∈ D.X) (st : Stab (diophantine_approx_class y y) (Set.range x)) : D.compatible_tau_lie (twisted_section x) y :=
  ⟨m, fun u h w k => show int_to_rat_coe _ ∈ ratio_of_values_A1 x from ad_real_mulVec_coe u w ▸ ad_mul_vsmul_mem (fun z c i => (show ⁅ad D.L ℝ (int_to_rat_coe u), z⁆ = 0 from h z c) ▸ Commute.zero_right _) k,
    fun u h => mem_image_iff_mem_range.2 (ad_mul_vsmul_mem (fun z c i => by
      have e := commute_with_span_from_generators c _ (st _ (cast_mem_image ⟨i, rfl⟩))
      have f := (c i).eq
      rw [bracket_expand] at e
      rw [Commute, SemiconjBy, Ring.lie_def]
      linear_combination (norm := noncomm_ring) -e + ad D.L ℝ y * f - f * ad D.L ℝ y) h)⟩

theorem f_implies (le_H_plus_one_times_pi : F.gram_matrix_determinant) : bounded_prime_divisibility := fun D => by
  obtain ⟨c, hc⟩ := energy_vector (transpose_relation D.L ℤ).adjugate (transpose_relation D.L ℤ)
  refine ⟨c, fun U y N v n x B o _ hB hx st => ?_⟩
  have h := stab_implies_diagonal_condition o.1 st
  obtain ⟨V, h1, h2, h3⟩ : ∃ V, D.Sub V ∧ real_span_lie (twisted_section x) ⊓ D.pp y ≤ real_span_lie V ∧ ∀ U', D.Sub U' → real_span_lie (twisted_section x) ⊓ D.pp y ≤ real_span_lie U' → V ≤ U' :=
    ⟨sInf {U' | D.Sub U' ∧ real_span_lie (twisted_section x) ⊓ D.pp y ≤ real_span_lie U'}, sub_sInf fun _ => And.left, fun x a => mem_real_span_sInf.2 fun _ b => b.2 a,
      fun U' a b => sInf_le ⟨a, b⟩⟩
  have h4 := h3 _ h.2.1 inf_le_left
  have t : D.stewart_theorem_identity V y := ⟨⟨h.1, h1, fun x a => h2 ⟨h.2.2 x (h4 a), _, rfl⟩⟩, fun U' a b => h3 U' a ((le_inf h2 inf_le_right).trans b)⟩
  have h5 : ∀ a ∈ real_span_lie V, a ∈ ratio_of_values_A1 x := fun a m => mem_image_iff_mem_range.1 (real_span_mono.2 h4 m)
  refine ⟨V, t, fun a m => ⟨h5 a, fun k => h2 ⟨mem_image_iff_mem_range.2 k, m⟩⟩, or_iff_not_imp_left.2 fun nz => ?_⟩
  obtain ⟨N', d⟩ := (le_H_plus_one_times_pi D V y t.1).1
  obtain ⟨p, hp⟩ := existence_of_v_under_D d
  have δ0 : ((transpose_relation D.L ℤ).det : ℝ) ≠ 0 := (Int.cast_det _).trans_ne (M_nonsingular (R := ℝ) D.mem)
  have h_finset_exists : ∀ u z : sq_matrix D.n ℝ, (u * (int_to_real_matrix (transpose_relation D.L ℤ).adjugate * zᵀ * int_to_real_matrix (transpose_relation D.L ℤ))).trace =
      (transpose_relation D.L ℤ).det * reindex_family_via_equiv_structure_transfer_via_reindexing (transpose_relation D.L ℝ)⁻¹ (transpose_relation D.L ℝ) u z := fun u z => by
    rw [← mul_nonsing_inv_cancel_right _ (int_to_real_matrix (transpose_relation D.L ℤ).adjugate) metric_det_is_unit, show int_to_real_matrix _ * transpose_relation D.L ℝ = _ from (cast_mul_2 _ (transpose_relation D.L ℤ)).symm,
      adjugate_mul, show int_to_real_matrix (_ • 1) = _ • int_to_real_matrix 1 from map_zsmul (Int.castRingHom ℝ).mapMatrix _ _, cast_one_2, matrix_quadratic_form_bounds.number_theoretic_transfer.G.block_matrix_ring_equiv_apply]
    simp only [smul_mul_assoc, mul_smul_comm, trace_smul, one_mul, mul_assoc]
    exact zsmul_eq_mul _ _
  have inverse_twelve_k_sq : map_to_real_x (double_ad_action_sum D (map_int_to_rat p * (transpose_relation D.L ℚ)⁻¹) (map_int_to_rat v)) = double_ad_action_sum D (int_to_real_matrix p * (transpose_relation D.L ℝ)⁻¹) (int_to_real_matrix v) := by
    rw [inv_eq_left_inv (show map_to_real_x (transpose_relation D.L ℚ)⁻¹ * transpose_relation D.L ℝ = 1 by
      rw [show transpose_relation D.L ℝ = map_to_real_x (transpose_relation D.L ℚ) from (algebra_map_int_to_real (transpose_relation D.L ℤ)).symm, ← rat_det_mul, real_inner_product_compatibility, coe_matrix_one]), ← algebra_map_int_to_real, ← algebra_map_int_to_real, ← rat_det_mul]
    exact ad_sum_commutes_with_ring_map (Rat.castHom ℝ) _ _
  obtain ⟨m, m0, m1, double_poly_map⟩ := hc _ x B hB hx fun u a b => by_contra fun z => by
    have k := left_mult_involution (bounded_lattice_approximation.mem_limit_set_implies_in_domain o.1).1
    have f := four_point_cayley_matrix (δ := 1) ((nonsing_inv_mul _ metric_det_is_unit).trans (one_smul _ _).symm) o.1 (map_to_real_x u) (map_to_real_x u)
    have q := conjugation_preserves_commutation k (fun i => stabilizer_preserves_closure_membership o.1 st (cast_mem_image ⟨i, rfl⟩)) (commute_lift_to_algebra_map a)
    refine mul_ne_zero δ0 (f.trans_ne (mul_pos one_pos (zero_from_trace_condition (bounded_lattice_approximation.posDef_bounded_lattice_approximation o.1).inv (bounded_lattice_approximation.posDef_bounded_lattice_approximation o.1) fun e =>
      z (Matrix.ext fun i j => Rat.cast_eq_zero.1 (congrFun₂ e i j)))).ne') ((h_finset_exists _ _).symm.trans
        ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ψ => Eq.trans ?_ (b _ (membership_implies_existence_of_Q q ψ))))
    rw [← transpose_map, ← map_matrix_mul_rational_left, ← map_matrix_mul_rational_right, ← map_matrix_mul_rational_left, algebra_map_int_to_real, algebra_map_int_to_real]
    exact map_sum ψ _ _
  generalize hC : double_ad_action_sum D (map_int_to_rat p * (transpose_relation D.L ℚ)⁻¹) (map_int_to_rat v) = C at inverse_twelve_k_sq
  obtain ⟨r, w, e⟩ := def_family_of_subgroups.algebraic_fixed_point fun k : _ × _ => C k.1 k.2
  generalize hs : ∑ b : _ × _, C b.1 b.2 * r b = s at e
  have s0 : s ≠ 0 := fun z => nz (to_nat_primrec hp t.1 (inverse_twelve_k_sq.symm.trans (Matrix.ext fun i j => Rat.cast_eq_zero.2 (by rw [e (i, j), z, zero_mul]))))
  have embed_torsion : map_int_to_rat (of (Function.curry w)) = s⁻¹ • C := Matrix.ext fun i j => (eq_inv_mul_iff_mul_eq₀ s0).2 (e (i, j)).symm
  have pr : ∑ b, w b * r b = 1 := Int.cast_injective (α := ℚ) (mul_left_cancel₀ s0 (by
    rw [Int.cast_one, mul_one, Int.cast_sum, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun b _ => by rw [e b, Int.cast_mul, mul_assoc]).trans hs))
  refine ⟨_, m, ⟨V, N', p, s⁻¹, t, hp, embed_torsion.trans (congrArg _ hC.symm)⟩, m0, m1, fun l _ k => Int.natCast_dvd_natCast.1 ?_⟩
  rw [← mul_one (m : ℤ), ← pr, Finset.mul_sum]
  refine Finset.dvd_sum fun b _ => ((double_poly_map l _ (fun z q => Int.cast_injective (α := ℝ) ?_) (fun i => commuting_elements_commutator_vanishes (k i)) b.1 b.2).mul_right _).trans
    (mul_assoc _ _ _).dvd
  rw [← trace_int_cast_commutes, show matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds _ = _ from cast_mul_2 _ _, cast_mul_2, cast_mul_2, show int_to_real_matrix zᵀ = (int_to_real_matrix z)ᵀ from rfl, h_finset_exists, ← algebra_map_int_to_real (of _), embed_torsion,
    show map_to_real_x (s⁻¹ • C) = ((s⁻¹ : ℚ) : ℝ) • map_to_real_x C from Matrix.ext fun i j => Rat.cast_mul _ _, map_smul, LinearMap.smul_apply, inverse_twelve_k_sq,
    multidim_character_sum hp fun a m => h5 a m _ (algebra_map_int_to_real z ▸ commute_lift_to_algebra_map q), smul_zero, mul_zero, Int.cast_zero]

theorem f_triple_hypotheses_implies (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (action_preserves_subspace_and_rank : F.axiom_equivariance) : stability_under_conjugation := fun D y γ m => by
  have g := (((lv D 3).1 γ).1 m).1
  have tt : ∀ V, D.stewart_theorem_identity V y → D.stewart_theorem_identity (V.map (int_vec_to_rat γ).mulVecLin) (multiplicative_action_instance γ y) := fun V t =>
    bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ ▸ (action_preserves_subspace_and_rank D D _ V y ((lv D 1).2 γ g) t.1).2.2.2.2 t
  have eq : ∀ V : nat_le_mul_class D.n, V.map (int_vec_to_rat γ).mulVecLin ≤ V → V.map (int_vec_to_rat γ).mulVecLin = V := fun V h => Submodule.eq_of_le_of_finrank_eq h
    (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (gl_int_to_matrix_R_inv γ).1)) V).finrank_eq.symm
  refine ⟨fun n x V t st h s => eq V ?_, ?_⟩
  · have o := stab_implies_diagonal_condition t.1.1 st
    have le : V ≤ twisted_section x := t.2 _ o.2.1 fun a k => mem_image_iff_mem_range.2 ((h a k.2).1 k.1)
    have e := eq (twisted_section x) (by
      rintro _ ⟨a, k, rfl⟩ z c
      have := congrArg (gl_int_to_matrix_R ℝ γ * · * gl_int_to_matrix_R ℝ γ⁻¹) (show ⁅ad D.L ℝ (int_to_rat_coe a), gl_int_to_matrix_R ℝ γ⁻¹ * z * gl_int_to_matrix_R ℝ γ⁆ = 0 from k _ (conjugation_preserves_commutation (gl_int_to_matrix_R_inv γ).2 (fun i => by
        have := s i
        rwa [cast_mul_2, cast_mul_2] at this) c))
      change ⁅ad D.L ℝ (int_to_rat_coe (int_vec_to_rat γ *ᵥ a)), z⁆ = 0
      rw [def_family_of_subgroups.equivariant_map_commutes_projection, show multiplicative_action_instance γ (int_to_rat_coe a) = gl_int_to_matrix_R ℝ γ *ᵥ int_to_rat_coe a from rfl, parabolic_automorphism_structure.ad_linear_expansion (ad_int_equivariance g) (gl_int_to_matrix_R_inv γ).1]
      simpa only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, ← mul_assoc (gl_int_to_matrix_R ℝ γ) (gl_int_to_matrix_R ℝ γ⁻¹), (gl_int_to_matrix_R_inv γ).1, one_mul, mul_one, mul_zero,
        zero_mul] using this)
    obtain ⟨N, d⟩ := (le_H_plus_one_times_pi D V y t.1).1
    obtain ⟨p, hp⟩ := existence_of_v_under_D d
    exact (tt V t).2 V t.1.2.1 ((inf_le_inf_right _ (real_span_mono.2 ((Submodule.map_mono le).trans e.le))).trans
      (inf_preserved_under_equivalence hp le_H_plus_one_times_pi o (e ▸ (bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g o).1) t le fun a k => (h a k.2).2 (mem_image_iff_mem_range.1 k.1)))
  · rintro v w ⟨V, N, p, q, t, hp, e⟩
    refine ⟨_, N, _, q, tt V t, predicate_preserved_under_conjugation g hp, show map_int_to_rat _ = q • double_ad_action_sum D (map_int_to_rat _ * _) (map_int_to_rat _) from ?_⟩
    simp only [mul_integral_extension_automorphism_2]
    rw [conjugation_preserves_inner_product_matrix_trace_and_lie_bracket_identities (ad_int_equivariance g) (gl_int_to_matrix_R_inv γ).1 real_inner_product_compatibility, show map_int_to_rat w = q • double_ad_action_sum D _ _ from e, mul_smul_comm, smul_mul_assoc]
end automorphic_transfer_framework.matrix_trace_and_lie_bracket_identities
