import Proofs.valuation_embedding_lifting_4
import Proofs.factorial_invertibility_bound
import Proofs.bounded_predicate_tower
import Proofs.bounded_complex_property

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition almost_complex_lattice_automorphic.LT.A almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 tower_exp_and_integral_bounds
open frobenius_lift_framework (graded_structure)
variable {n N l l₀ R b p : ℕ} {H : graded_structure N l} {H₀ : graded_structure n l₀}

def good_rank_condition (R : ℕ) {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} (g : local_data_structure_weight_decomposition_proximity D C) : Prop := growth_param_conditions R ∧ Sc R g.s.L ∧ Sc R g.H₀.L ∧ ∀ i j, vanishing_ideal_cone_geometry R (g.P₀ i j)
def bounded_prime_existence (F : ℕ → ℕ) (X : Prop) {P : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime], p_adic_data_structure D C p → ℕ → Prop} (_ : X = uniformly_eventually_holds_p_adic_valuation_galois_2 P) : Prop :=
  ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (g : local_data_structure_weight_decomposition_proximity D C), Top.is_zero_or_monomial D → ∀ R, good_rank_condition R g → ∃ c ≤ F R, 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : p_adic_data_structure D C p), e.tolocal_data_structure_weight_decomposition_proximity = g → c < p → P e c
theorem good_rank_condition.weight_function_sieve_bilinear_intersection_axioms {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {g : local_data_structure_weight_decomposition_proximity D C} (h : good_rank_condition R g) : Sc R g.H.L := g.hH.2.1 ▸ h.2.1
def product_dimension_structure (R k : ℕ) : ℕ := nat_poly_bound_growth_bound_predicates^[k] R
theorem teichmuller_s_invariant (k) : nat_poly_bound_growth_bound_predicates (product_dimension_structure R k) = product_dimension_structure R (k + 1) := (Function.iterate_succ_apply' _ _ _).symm
theorem iterate_add_factorial_bound_arithmetic_structure (j k) : nat_poly_bound_growth_bound_predicates^[j] (product_dimension_structure R k) = product_dimension_structure R (j + k) := (Function.iterate_add_apply _ _ _ _).symm
theorem infl_bound_via (k) : nat_poly_bound_growth_bound_predicates R ≤ product_dimension_structure R (k + 1) := subring_monotonicity (k := 1) le_add_self R
theorem tower_k_le_tower_two (h : 99 ≤ R) {k} (a : k ≤ 99 := by omega) : structure_equiv_lift R k ≤ product_dimension_structure R 2 :=
  two_pow_q_leq_C (x := nat_poly_bound_growth_bound_predicates R) ((power_ge_self R).trans le_self_add) ((two_pow_q_leq_C le_self_add (by omega)).trans le_self_add)
theorem group_element_mul (h : 99 ≤ R) (k) : 99 * product_dimension_structure R k ≤ product_dimension_structure R (k + 1) := (matrix_mul_span_mem (h.trans (R_le_iterated_F k R)) le_rfl).trans (teichmuller_s_invariant k).le
theorem sum_bounded_by_tower {f : Fin n × Fin n → ℕ} (c : n ≤ R) {k} (a : ∀ s, f s ≤ product_dimension_structure R (k + 1)) : ∑ s, f s ≤ product_dimension_structure R (k + 2) :=
  (Finset.sum_le_card_nsmul _ _ _ fun s _ => a s).trans ((matrix_mul_span_mem (by simpa using (matrix_mul_span_mem c c).trans (infl_bound_via k)) le_rfl).trans (teichmuller_s_invariant _).le)
theorem tower_base_case_bounds (h : growth_param_conditions R) : 99 ≤ R ∧ R ≤ product_dimension_structure R 30 ∧ structure_equiv_lift R 3 ≤ product_dimension_structure R 30 ∧ structure_equiv_lift R 5 ≤ product_dimension_structure R 30 ∧ structure_equiv_lift R 6 ≤ product_dimension_structure R 30 ∧ 99 * product_dimension_structure R 30 ≤ product_dimension_structure R 31 ∧
    99 * product_dimension_structure R 31 ≤ product_dimension_structure R 32 ∧ 99 * product_dimension_structure R 32 ≤ product_dimension_structure R 33 :=
  have a := R_at_least_99 h
  have b : product_dimension_structure R 2 ≤ product_dimension_structure R 30 := subring_monotonicity (by omega) R
  ⟨a, R_le_iterated_F _ _, (tower_k_le_tower_two a).trans b, (tower_k_le_tower_two a).trans b, (tower_k_le_tower_two a).trans b, group_element_mul a _, group_element_mul a _, group_element_mul a _⟩

open Polynomial in
theorem algebraic_element_in_localization {a : ℂ} (h : vanishing_ideal_cone_geometry R a) (r : 2 ≤ R) {W : Type} [CommRing W] {V : ValuationSubring ℂ} {ι : W →+* V} (k : pade_approximation_main.congruence_adic_lifting.adic_lift_structure p ι)
    (c : product_dimension_structure R 13 < p) : ∃ w, (ι w : ℂ) = a := by
  have i := (K.dependence_transfer.bounded_complex_number_property_holds_root_norm_and_integrality R a h).2.2.2.2.1
  have r' : ∀ j, 2 ≤ product_dimension_structure R j := fun j => r.trans (R_le_iterated_F j R)
  have h1 : vanishing_ideal_cone_geometry (product_dimension_structure R 5) (R.factorial * a) := iterate_add_factorial_bound_arithmetic_structure 4 1 ▸ set_closed_under_mul_representation_galois_scaled_hom (by
    simpa using alpha_k_is_integer (K := ℂ) (c := R.factorial) (R := product_dimension_structure R 1) (by simpa using (factorial_le_tower_exp R).trans (infl_bound_via 0)) (one_le_two.trans (r' 1))) (denominator_monotone h (power_ge_self R)) (r' 1)
  obtain ⟨u, hu⟩ := (k.int (m := R.factorial) fun z => (((R_le_iterated_F 13 R).trans_lt c).trans_le
    (k.hp.dvd_factorial.1 (Int.natCast_dvd_natCast.1 z))).false).exists_left_inv
  suffices ∃ w, (ι w : ℂ) = R.factorial * a from let ⟨w, e⟩ := this; ⟨u * w, by
    have := congrArg (V.subtype.comp ι) hu
    rw [map_mul, map_intCast, map_one, Int.cast_natCast] at this
    exact (map_mul (V.subtype.comp ι) u w).trans ((congrArg _ e).trans (by rw [← mul_assoc, this, one_mul]))⟩
  generalize R.factorial * a = s at *
  have m := (minpoly.monic i).map (algebraMap ℤ ℂ)
  have index_three : aeval s (minpoly ℤ s).derivative ≠ 0 := by
    have := (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ s)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, derivative_map, aeval_map_algebraMap] at this
  have bi : (aeval s (minpoly ℤ s).derivative)⁻¹ ∈ V := by
    classical
    rw [← eval_map_algebraMap, ← derivative_map, (IsAlgClosed.splits _).eval_root_derivative m ((mem_roots m.ne_zero).2
      ((eval_map_algebraMap _ _).trans (minpoly.aeval ℤ s))), ← Multiset.prod_map_inv]
    refine multiset_prod_mem _ fun x u => ?_
    obtain ⟨t, v, rfl⟩ := Multiset.mem_map.1 u
    have h2 : vanishing_ideal_cone_geometry (product_dimension_structure R 5) t := h1.imp fun P q => ⟨q.1, q.2.1, q.2.2.1, aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.isIntegrallyClosed_dvd i q.2.2.2)
      ((eval_map_algebraMap _ _).symm.trans ((mem_roots m.ne_zero).1 (Multiset.mem_of_mem_erase v)))⟩
    have h3 := bounded_add_tower_exp_and_integral_bounds (denominator_monotone h1 (R_le_iterated_F 4 _)) (set_closed_under_mul_representation_galois_scaled_hom (alpha_k_is_integer (c := -1) (by simpa using one_le_two.trans (r' 5)) (one_le_two.trans (r' 5))) h2 (r' 5))
      ((r' 5).trans (R_le_iterated_F 4 _))
    rw [iterate_add_factorial_bound_arithmetic_structure, iterate_add_factorial_bound_arithmetic_structure, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h3
    exact (K.dependence_transfer.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (K.dependence_transfer.property_preserved_under_inverse h3)).2.2.2.2.2.1 p k.hp c V (by
      simpa using (V.valuation_lt_one_iff _).1 ((k.mem p).1 dvd_rfl))
  exact k.factorization_exponent_stability_result ((minpoly.monic i).map (Int.castRingHom W)) (by
    rw [eval₂_map, RingHom.ext_int (_root_.RingHom.comp _ _) (algebraMap ℤ ℂ)]; exact minpoly.aeval ℤ _) fun y z =>
      .of_mul_eq_one ⟨_, bi⟩ (Subtype.ext ((map_mul V.subtype _ _).trans (by
        rw [hom_eval₂, derivative_map, eval₂_map, RingHom.ext_int (_root_.RingHom.comp _ _) (algebraMap ℤ ℂ)]
        exact (congrArg (aeval · (minpoly ℤ s).derivative * _) z).trans (mul_inv_cancel₀ index_three))))
theorem det_algebraic_bound {P : sq_matrix n ℂ} (c : n ≤ R) (r : 2 ≤ R) (a : ∀ i j, vanishing_ideal_cone_geometry R (P i j)) : vanishing_ideal_cone_geometry (product_dimension_structure R 12) P.det := by
  have r' := r.trans (R_le_iterated_F 4 R)
  rw [det_apply', ← iterate_add_factorial_bound_arithmetic_structure 4 8]
  refine bounded_finsum (by simpa [Fintype.card_perm] using ((Nat.factorial_le c).trans (factorial_le_tower_exp R)).trans (infl_bound_via 7))
    fun σ _ => iterate_add_factorial_bound_arithmetic_structure 4 4 ▸ set_closed_under_mul_representation_galois_scaled_hom (alpha_k_is_integer ?_ (one_le_two.trans r')) (bounded_finprod (by simpa using c) fun i _ => a _ _) r'
  rw [Int.abs_eq_natAbs, Int.units_natAbs]
  exact_mod_cast one_le_two.trans r'
theorem inverse_matrix_localization_bound (w : loc_global_hypotheses) {P : sq_matrix n ℂ} (c : n ≤ R) (r : 2 ≤ R) (a : ∀ i j, vanishing_ideal_cone_geometry R (P i j)) :
    (∃ c : Fin n × Fin n → ℕ, ∑ s, c s ≤ product_dimension_structure R 30 ∧ ∀ s p (e : Loc p), c s < p → ∃ w, (e.ι w : ℂ) = P s.1 s.2) ∧
      ∃ c ≤ product_dimension_structure R 30, ∀ p (e : Loc p), c < p → ∃ w, (e.ι w : ℂ) = P.det⁻¹ :=
  ⟨⟨fun _ => product_dimension_structure R 13, sum_bounded_by_tower c fun _ => subring_monotonicity (by omega) R, fun _ _ e => algebraic_element_in_localization (a _ _) r (pade_approximation_main.congruence_adic_lifting.prime_power_vanishing w e)⟩, _,
    (iterate_add_factorial_bound_arithmetic_structure 13 12).le.trans (subring_monotonicity (by omega) R), fun _ e => algebraic_element_in_localization (K.dependence_transfer.property_preserved_under_inverse (det_algebraic_bound c r a)) (r.trans (R_le_iterated_F _ _)) (pade_approximation_main.congruence_adic_lifting.prime_power_vanishing w e)⟩

def is_clearable_by_scaling (b : ℕ) {σ τ : Type} (M : Matrix σ τ ℂ) : Prop := ∃ D : ℤ, D ≠ 0 ∧ D.natAbs ≤ b ∧ ∀ i j, D * M i j ∈ (Int.castRingHom ℂ).range
theorem reduce_mod_p_from_bounded_denominators (w : loc_global_hypotheses) {ι σ τ : Type} (T : ι → Matrix σ τ ℂ → Prop) (h : ∀ i M, T i M → is_clearable_by_scaling b M) :
    ∃ c ≤ b, ∀ p (e : Loc p), c < p → ∀ i M, T i M → ∃ M₀ : Matrix σ τ e.W, M₀.map (twist_map e) = M := ⟨b, le_rfl, fun p e l i M t => by
  obtain ⟨D, d0, d1, d2⟩ := h i M t
  choose z hz using d2
  obtain ⟨u, hu⟩ := ((pade_approximation_main.congruence_adic_lifting.prime_power_vanishing w e).int fun q => d0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs q (d1.trans_lt l))).exists_left_inv
  refine ⟨of fun i j => u * z i j, Matrix.ext fun i j => ?_⟩
  rw [map_apply, of_apply, map_mul, map_intCast, show (z i j : ℂ) = _ from hz i j, ← mul_assoc, ← map_intCast (twist_map e), ← map_mul, hu, map_one, one_mul]⟩
theorem lattice_real_eq_lattice_int_cast (L : structure_alt_jac n) : transpose_relation L ℂ = (Int.castRingHom ℂ).mapMatrix (transpose_relation L ℤ) := Matrix.ext fun _ _ => by simp [transpose_relation]
theorem solve {L : structure_alt_jac n} {x : vec_2 n ℂ} (h : ∀ i, (transpose_relation L ℂ *ᵥ x) i ∈ (Int.castRingHom ℂ).range) (i) :
    (transpose_relation L ℤ).det * x i ∈ (Int.castRingHom ℂ).range := by
  have := matrix_vector_product_entries_in_subring (M := (transpose_relation L ℂ).adjugate) (fun i j => by rw [lattice_real_eq_lattice_int_cast, ← RingHom.map_adjugate]; exact ⟨_, rfl⟩) h i
  rwa [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, lattice_real_eq_lattice_int_cast, ← RingHom.map_det] at this
theorem lattice_det_nonzero_factorial_bound_arithmetic_structure (σ : Std H) : (transpose_relation H.L ℤ).det ≠ 0 := fun z => determinant_nat_abs σ (by rw [det_ring_hom_coe_int, z, Int.cast_zero])
variable {Q : Matrix (Fin N) (Fin n) ℂ} (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R)
include s h
theorem projection_bounded_denominators (σ : Std H) {J : Finset (Fin N)} {π} (a : local_chart_structure_nonvanishing_interpolation H.L π) (e : ∀ i, H.wt i ≠ 0 → π *ᵥ prime_bound i = if i ∈ J then prime_bound i else 0) : is_clearable_by_scaling (structure_equiv_lift R 3) π := by
  refine ⟨_, lattice_det_nonzero_factorial_bound_arithmetic_structure σ, le_of_add_le_left (determinant_bound_by_T σ s h), fun i j => ?_⟩
  rw [show π i j = (π *ᵥ prime_bound j) i by simp]
  by_cases f : H.wt j = 0
  swap
  · refine mul_mem (intCast_mem _ _) ?_
    rw [e j f, ite_apply, prime_bound, Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, zero_mem _]
  have c : π *ᵥ prime_bound j ∈ kernel_zero_submodule H := orthogonal_complement_is_weight_set σ fun y m => by rw [← a.r, bilinear_form_vanishes_on_weight_set σ m (single_in_vanishing (S := {0}) f), mulVec_zero]
  refine solve (fun t => ?_) i
  rw [← single_one_dotProduct t (_ *ᵥ _), ad_trace_bilinear_form, ad_is_diagonal_on_kernel c, ad_single_basis_image]
  refine sum_mem fun i _ => ?_
  rw [diag_apply, mul_diagonal]
  refine mul_mem (intCast_mem _ _) ((em (H.wt i = 0)).elim (fun z => ?_) fun z => ?_)
  · rw [zero_weight_gives_zero_entry σ c z]; exact zero_mem _
  have := congrFun ((bilinear_on_weight_vector c i).symm.trans ((a.p_lifts_to_ring _ _).symm.trans (a.r _ _))) i
  rw [e i z, Pi.smul_apply, show prime_bound i i = 1 from Pi.single_eq_same _ _, smul_eq_mul, mul_one] at this
  rw [this]
  split_ifs
  exacts [by simp [b_eq_ad_mul_vec, ad_single_basis_image], by simp]
include s₀
theorem Q_bounded_denominators (q : intertwining_matrix_structure_valuation_embedding_lifting H H₀ Q) {b : Fin l → Fin N} {t : Fin l → Fin n} (hb : ∀ k, H.wt (b k) = Pi.single k 1) (e : ∀ k, Q (b k) (t k) = 1) : is_clearable_by_scaling (structure_equiv_lift R 5) Q := by
  choose r u using q.row
  obtain ⟨V, w⟩ := q.index_map_apply
  have k : ∀ i j, H.wt i ≠ 0 → Q i j ≠ 0 → r i = j := fun i j a c => H₀.one _ _ ((w _ _ (u i)).trans (w i j c).symm) (q.char_zero_cancellation (u i) a)
  obtain ⟨D, δ, a, -, c⟩ := den q.σ s s₀ h r
  obtain ⟨c, d⟩ := c ℂ Q ⟨(H_satisfies_conditions q.σ).2, q.hm, fun i f => ⟨q.char_zero_cancellation (u i) f, u i, fun a g => not_not.1 fun z => g (H.one _ _ (q.weight_preservation_under_Q (u i) z rfl) f).symm,
    fun j g => not_not.1 fun z => g (k i j f z).symm⟩, fun a j f g => not_not.1 fun z => q.nonzero_weight_reflects_from_H0 z g f, fun i j f => by
      obtain rfl := H.one i (b j) (f.trans (hb j).symm) (by simp [f])
      rw [k _ (t j) (by simp [f]) (e j ▸ one_ne_zero), e]⟩
  exact ⟨D, Int.cast_ne_zero.1 c, a, fun i j => ⟨_, congrFun₂ d i j⟩⟩
omit s in
theorem inverse_Q_bounded_denominators (q : intertwining_matrix_structure_valuation_embedding_lifting H H₀ Q) (d : is_clearable_by_scaling (structure_equiv_lift R 5) Q) {S : Matrix (Fin n) (Fin N) ℂ} (e : Q * S = 1) (c : local_chart_structure_nonvanishing_interpolation H₀.L (S * Q)) : is_clearable_by_scaling (structure_equiv_lift R 6) S := by
  obtain ⟨D, d0, d1, d2⟩ := d
  refine ⟨_, mul_ne_zero (lattice_det_nonzero_factorial_bound_arithmetic_structure q.σ₀) d0, (Int.natAbs_mul _ _).trans_le ((Nat.mul_le_mul ((le_of_add_le_left (determinant_bound_by_T q.σ₀ s₀ h)).trans
    (iterated_bound_succ h (by omega))) d1).trans ((sq _).symm.trans_le (height_function_power_bound (e := 1) h (by rw [pow_one]; omega)))), fun i j => ?_⟩
  have k : ad H₀.L ℂ (S *ᵥ prime_bound j) = S * ad H.L ℂ (prime_bound j) * Q := ext_iff_mulVec.2 fun v => by
    rw [← b_eq_ad_mul_vec, ← Matrix.mul_one S, ← e, ← Matrix.mul_assoc, ← mulVec_mulVec, ← c.p_lifts_to_ring, ← mulVec_mulVec, q.commutator_x, mulVec_mulVec (prime_bound j), e, one_mulVec,
      Matrix.mul_assoc S, e, Matrix.mul_one, ← mulVec_mulVec, ← mulVec_mulVec, b_eq_ad_mul_vec]
  have := solve (L := H₀.L) (x := (D : ℂ) • S *ᵥ prime_bound j) (fun t => by
    rw [mulVec_smul, Pi.smul_apply, ← single_one_dotProduct t (_ *ᵥ _), ad_trace_bilinear_form, k, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, q.hm,
      Matrix.mul_assoc, ← Matrix.mul_assoc Q, e, Matrix.one_mul, ← ad_trace_bilinear_form, ← smul_dotProduct, lattice_real_eq_lattice_int_cast]
    exact sum_mem fun a _ => mul_mem (by rw [mulVec_single_one]; exact d2 a t) ⟨transpose_relation H.L ℤ a j, by simp⟩) i
  rw [mulVec_single_one] at this
  rw [Int.cast_mul, mul_assoc]
  exact this
omit s₀
theorem prime_at_least_two {z : ℤ} (a : compatible_homomorphism_data R (3 + (3 + 1) * R + 1) z) : 2 ^ z.natAbs ≤ product_dimension_structure R 3 :=
  (two_pow_q_leq_C le_add_self (((a.iterated_power_tower_bounded_height_finiteness (k := 2) h (by nlinarith)).trans (tower_k_le_tower_two h)).trans le_self_add)).trans (teichmuller_s_invariant 2).le
theorem exists_separating_weight_vector (σ : Std H) : ∃ ν, ∑ t : Fin N × Fin N, 2 ^ (H.wt t.1 ⬝ᵥ ν - H.wt t.2 ⬝ᵥ ν).natAbs ≤ product_dimension_structure R 30 ∧
    ∀ t : {t : Fin N × Fin N // H.wt t.1 ≠ H.wt t.2}, (H.wt t.1.1 - H.wt t.1.2) ⬝ᵥ ν ≠ 0 := (bounded_annihilator_existence h ((l_le_N σ).trans s.1) 3).imp fun ν a =>
  have b := fun i j => a (H.wt i - H.wt j) fun k => ((s.wt σ i k).sub_2 h (s.wt σ j k)).le h
  ⟨sum_bounded_by_tower s.1 fun t => (prime_at_least_two s h (sub_dotProduct _ _ ν ▸ (b t.1 t.2).2)).trans (subring_monotonicity (by omega) R), fun t => mt (b _ _).1 (sub_ne_zero.2 t.2)⟩
theorem exists_nonvanishing_exponent_vector (σ : Std H) {op : Fin N → Fin N} {m : Fin N → ℤ} {ν : Fin N → Fin l → ℤ} (c : ∀ o, H.wt o ≠ 0 → weight_pair_condition H o (op o) (m o) (ν o)) : ∃ ν₁, ∃ c ≤ product_dimension_structure R 30, ∀ t, e2_matrix_product H ν t ≠ 0 →
    ∀ (F : Type) [Field F] (p : ℕ), p.Prime → c < p → (p : F) = 0 → (2 : F) ^ (e2_matrix_product H ν t ⬝ᵥ ν₁) ≠ 1 := by
  obtain ⟨μ, a⟩ := bounded_annihilator_existence h ((l_le_N σ).trans s.1) 3
  refine ⟨μ, product_dimension_structure R 3, subring_monotonicity (by omega) R, fun t f F _ p q d z e => ?_⟩
  obtain ⟨u, v⟩ := a (e2_matrix_product H ν t) fun k => by
    have w := fun i => ((weight_entry_bound σ i).2 k).le.trans s.1
    have : (∑ o ∈ t.2.2.1, (1 - t.2.2.2 o) * (H.wt t.1 - H.wt t.2.1) ⬝ᵥ ν o * H.wt o k).natAbs ≤ R * (2 * 4 * R) :=
      (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun o _ => (em (H.wt o = 0)).elim (fun z => by simp [z]) fun z => by
        have := (c o z).extract_witness_from_existential_bounded_field_degree_framework t.1
        have := (c o z).extract_witness_from_existential_bounded_field_degree_framework t.2.1
        have := Int.units_natAbs (t.2.2.2 o)
        rw [Int.natAbs_mul, Int.natAbs_mul, sub_dotProduct]
        exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (w o)).trans
          (Nat.mul_le_mul_right _ (t.2.2.1.card_le_univ.trans (by simpa using s.1))))
    have := w t.1
    have := w t.2.1
    have : 4 * R + R * (2 * 4 * R) ≤ R ^ 3 := by nlinarith [Nat.mul_le_mul h h]
    simp only [compatible_homomorphism_data, e2_matrix_product, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    omega
  have g := prime_at_least_two s h v
  generalize e2_matrix_product H ν t ⬝ᵥ μ = r at *
  have o := one_lt_pow₀ (one_lt_two (α := ℤ)) (Int.natAbs_ne_zero.2 (mt u f))
  refine char_p_nonzero_int_mod_p q z (sub_ne_zero.2 o.ne') (by zify at g d ⊢; rw [abs_lt]; omega) ?_
  rcases r.natAbs_eq with t | t <;> rw [t] at e <;> simpa [sub_eq_zero, -Nat.cast_natAbs] using e

end fast_growing_bounds_algebraic.algebraic_group_decomposition
