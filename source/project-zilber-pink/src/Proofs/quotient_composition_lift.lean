import Proofs.p_adic_valuation_charts
import Proofs.adic_fixed_point_matrix
import Proofs.adic_completeness_fixed_point

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.data_structure_height_bounds_and_theta_series_approximation
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition Ideal.Quotient
section
variable {n p : ℕ} {A B : Type} [CommRing A] [CommRing B] {τ : A →+* B} {x y x' y' : vec_2 n A}
theorem composition_respects_addition (h : τ ∘ x = τ ∘ y) (k : τ ∘ x' = τ ∘ y') : τ ∘ (x + x') = τ ∘ (y + y') := funext fun i =>
  (map_add τ _ _).trans ((congrArg₂ _ (congrFun h i) (congrFun k i)).trans (map_add τ _ _).symm)
theorem composition_respects_negation (h : τ ∘ x = τ ∘ y) : τ ∘ (-x) = τ ∘ (-y) := funext fun i =>
  (map_neg τ _).trans ((congrArg _ (congrFun h i)).trans (map_neg τ _).symm)
theorem commuting_matrices_apply_commutatively (M : sq_matrix n A) (h : τ ∘ x = τ ∘ y) : τ ∘ (M *ᵥ x) = τ ∘ (M *ᵥ y) := by rw [← phi_mul_vec_compat, ← phi_mul_vec_compat, h]
theorem quotient_map_eq_iff_componentwise {I : Ideal A} : mk I ∘ x = mk I ∘ y ↔ ∀ i, x i - y i ∈ I := funext_iff.trans (forall_congr' fun _ => Ideal.Quotient.eq)
open Polynomial in
theorem teichm_ller_lift {g M : sq_matrix n A} {N : ℕ} (h : (g - 1) ^ N = (p : A) • M) (i : ℕ) : ∃ M', g ^ p ^ (i + N * (i + 1)) = 1 + (p : A) ^ (i + 1) • M' := by
  have := SModEq.sub_mem.1 (SModEq.pow_pow_add_one (I := Ideal.span {(p : A[X])} ⊔ Ideal.span {X}) (x := X + 1) (y := 1)
    (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) (SModEq.sub_mem.2 (Ideal.mem_sup_right (by
      rw [add_sub_cancel_right]; exact Ideal.mem_span_singleton_self _))) (i + N * (i + 1)))
  rw [add_right_comm] at this
  obtain ⟨a, a1, b, bound_iterated, e⟩ := Submodule.mem_sup.1 (Ideal.sup_pow_add_le_pow_sup_pow this)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at a1 bound_iterated
  obtain ⟨a, rfl⟩ := a1
  obtain ⟨b, rfl⟩ := bound_iterated
  have := congrArg (aeval (g - 1)) e
  simp only [map_add, map_mul, map_pow, map_sub, map_one, aeval_X, map_natCast, sub_add_cancel, one_pow] at this
  exact ⟨aeval (g - 1) a + M ^ (i + 1) * aeval (g - 1) b, by
    rw [← sub_eq_iff_eq_add', ← this, pow_mul, h, _root_.smul_pow, smul_add, smul_mul_assoc, ← Nat.cast_pow, ← Nat.cast_pow,
      ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul A _ (aeval (g - 1) a)]⟩
theorem existence_of_commuting_projection {K v g g' : sq_matrix n A} (u : IsUnit K.det) (h : vᵀ * K = K * v) (k : gᵀ * K = K * g') (i : g' * g = 1) (s : v * v = v)
    (e : v * g * v = g * v) : g * v * g' = v := by
  have e' : v * g' * v = v * g' := by
    have := congrArg (fun X : sq_matrix n A => K⁻¹ * (Xᵀ * K)) e
    simp only [transpose_mul, mul_assoc, h, k] at this
    rwa [← mul_assoc gᵀ, k, mul_assoc K, ← mul_assoc vᵀ, ← mul_assoc vᵀ, h, mul_assoc K, mul_assoc K, nonsing_inv_mul_cancel_left _ _ u,
      nonsing_inv_mul_cancel_left _ _ u, ← mul_assoc] at this
  have := mul_eq_one_comm.1 (show (v * g' + (1 - v)) * (g * v + (1 - v)) = 1 by
    simp only [add_mul, mul_add, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, e, e', s, mul_assoc v g' g, i]; abel)
  simp only [add_mul, mul_add, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, mul_assoc g v v, s] at this
  linear_combination (norm := abel) this
end

variable {p : ℕ} {e : Loc p} (v : p_adic_complete_regular p e.w.V) {π : e.w.V} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l}
theorem count_in_set {ι : Type} [Finite ι] {f : ι → e.w.V} {r : ℝ} (height_zero_real : 0 ≤ r) (h : ∀ i, e.v.ν (f i) ≤ r) : ∃ t : e.w.V, e.v.ν t ≤ r ∧ ∀ i, t ∣ f i :=
  let ⟨t, a, _, b⟩ := max_bound_bounded_arithmetic_instances_3_2 0 f; ⟨t, a.elim (fun u => u ▸ (map_zero e.v.ν).trans_le height_zero_real) fun ⟨i, u⟩ => u ▸ h i, b⟩
variable (e) in
def pair_shift {A : Type} [CommRing A] (w : Fin e.s.m → A) : vec_2 e.s.N A := ∑ k, w k • Pi.single (e.s.low k).1 1
section
variable {A : Type} [CommRing A] {w : Fin e.s.m → A} {W : vec_2 e.s.N A}
theorem dot_product_neg_one_iff_zero {i} : e.H.wt i ⬝ᵥ e.μ = -1 ↔ e.s.w i = 0 := by
  have := e.hH.2.2 i
  rw [Fin.ext_iff]
  change _ ↔ _ = 0
  omega
theorem weighted_single_sum_eval (k) : pair_shift e w (e.s.low k).1 = w k := by simp [pair_shift, Pi.single_apply, Subtype.val_inj]
theorem weighted_single_sum_in_lattice (h : ∀ k, w k ≠ 0 → e.H.wt (e.s.low k).1 ∈ Λ) : main_arithmetic_geometry_results e.H e.μ Λ (pair_shift e w) := fun i u => by
  obtain ⟨k, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Finset.sum_apply _ _ _).symm.trans_ne u)
  obtain rfl : i = (e.s.low k).1 := by_contra fun n => z (by simp [n])
  exact ⟨dot_product_neg_one_iff_zero.2 (e.s.low k).2, h k (left_ne_zero_of_mul z)⟩
theorem index_case_analysis (P : Fin e.s.N → Prop) (h : ∀ k, P (e.s.low k).1) (h' : ∀ i, e.H.wt i ⬝ᵥ e.μ ≠ -1 → P i) (i) : P i :=
  (em _).elim (fun u => by have := h (e.s.low.symm ⟨i, dot_product_neg_one_iff_zero.1 u⟩); rwa [Equiv.apply_symm_apply] at this) (h' i)
theorem ring_hom_unique_if_close (h : main_arithmetic_geometry_results e.H e.μ Λ W) (u : ∀ k, w k = W (e.s.low k).1) : pair_shift e w = W := funext (index_case_analysis _ (fun k => (weighted_single_sum_eval k).trans (u k))
  fun i n => (by_contra fun z => n (weighted_single_sum_in_lattice (Λ := ⊤) (fun _ _ => trivial) i z).1 : pair_shift e w i = 0).trans
    (by_contra fun z => n (h i (Ne.symm z)).1))
theorem divisibility_preserved_by_reconstruction {t : A} {w' : Fin e.s.m → A} (h : ∀ k, t ∣ w k - w' k) (i) : t ∣ pair_shift e w i - pair_shift e w' i := by
  rw [pair_shift, pair_shift, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => (sub_mul (w k) _ _ ▸ (h k).mul_right _ :)
end

include v
theorem unique_solution_bound {n : ℕ} (d : (p : e.w.V) ∣ π) (T : vec_2 n e.w.V → vec_2 n e.w.V → vec_2 n e.w.V)
    (h : ∀ (I : Ideal e.w.V) u u' z z', mk I ∘ u = mk I ∘ u' → mk I ∘ z = mk I ∘ z' → mk I ∘ T u z = mk I ∘ T u' z') :
    ∃ s : vec_2 n e.w.V → vec_2 n e.w.V, (∀ z u, z + π • T u z = u ↔ u = s z) ∧
      ∀ t z z', (∀ i, t ∣ z i - z' i) → ∀ i, π * t ∣ (s z - z - (s z' - z')) i := by
  have := v.2
  have m := Ideal.mem_span_singleton.2 d
  choose s s1 s2 using fun z => span_implies (Ideal.span {(p : e.w.V)}) (fun u => z + π • T u z) fun k u u' c i => by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub, Pi.smul_apply, Pi.smul_apply, ← smul_sub]
    exact p_adic_quotient_completion.ideal_mul_power_increments m (quotient_map_eq_iff_componentwise.1 (h _ u u' z z (quotient_map_eq_iff_componentwise.2 c) rfl) i)
  refine ⟨s, fun z u => ⟨s2 z u, fun q => q ▸ s1 z⟩, fun t z z' c => ?_⟩
  obtain ⟨δ, d1, d2, d3⟩ := max_bound_bounded_arithmetic_instances_3_2 t (s z - s z')
  have q : ∀ i, π * δ ∣ (s z - z - (s z' - z')) i := fun i => by
    rw [sub_eq_iff_eq_add'.2 (s1 z).symm, sub_eq_iff_eq_add'.2 (s1 z').symm, ← smul_sub]
    exact mul_dvd_mul_left π (Ideal.mem_span_singleton.1 (quotient_map_eq_iff_componentwise.1 (h _ _ _ _ _ (quotient_map_eq_iff_componentwise.2 fun i => Ideal.mem_span_singleton.2 (d3 i))
      (quotient_map_eq_iff_componentwise.2 fun i => Ideal.mem_span_singleton.2 (d2.trans (c i)))) i))
  refine fun i => (mul_dvd_mul_left π (d1.elim (fun u => u.symm.dvd) fun ⟨i, u⟩ => ?_)).trans (q i)
  obtain ⟨b, hb⟩ := q i
  refine (unit_of_one_minus_in_ideal this (z := 1 - π * b) (by rw [sub_sub_cancel_left]; exact neg_mem (Ideal.mul_mem_right _ _ m))).dvd_mul_right.1 ?_
  convert c i using 1
  simp only [Pi.sub_apply] at hb u
  linear_combination hb + u
theorem section_agrees_on_neighborhood (γ : hypothesis_structure_nonzero_weights e.H e.μ e.w.V) (d : (p : e.w.V) ∣ π) {M : sq_matrix e.s.N e.w.V} (a : weight_condition_and_lattice_diff e.H ⊤ (1 + π • M)) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l) :
    ∃ ζ ω : vec_2 e.s.N e.w.V → vec_2 e.s.N e.w.V, ∀ z, main_arithmetic_geometry_results e.H e.μ Λ z → main_arithmetic_geometry_results e.H e.μ Λ (ζ z) ∧ main_arithmetic_geometry_results e.H e.μ ⊤ (ω z) ∧
      strict_weight_vanishing e.H e.μ (ex e.H (-ω z) * (1 + π • M) * ex e.H (ζ z)) ∧
      (∀ i, (e.H.wt i ∈ Λ → ω z i = z i) ∧ π ∣ (ω z - z) i ∧ π ∣ (ζ z - z) i) ∧ ∀ t z', main_arithmetic_geometry_results e.H e.μ Λ z' →
        ((∀ i, t ∣ z i - z' i) → ∀ i, π * t ∣ (ω z - z - (ω z' - z')) i) ∧
        ((∀ i, t ∣ z' i - ζ z i) → ∃ y, main_arithmetic_geometry_results e.H e.μ Λ y ∧ ζ y = z' ∧ ∀ i, t ∣ y i - z i) := by
  classical
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : _ → _ → _, ∀ Z W, Ψ Z W = matrix_mv_polynomial_entries e.H e.μ _ *ᵥ ex e.H (-W) *ᵥ M *ᵥ (γ.h + Z) := ⟨_, fun _ _ => rfl⟩
  have h_continuous_on_6 : ∀ (I : Ideal e.w.V) Z Z' W W', mk I ∘ Z = mk I ∘ Z' → mk I ∘ W = mk I ∘ W' → mk I ∘ Ψ Z W = mk I ∘ Ψ Z' W' :=
    fun I Z Z' W W' h k => by
      rw [hΨ, hΨ]
      refine commuting_matrices_apply_commutatively _ ?_
      rw [← phi_mul_vec_compat _ (ex _ _), ← phi_mul_vec_compat _ (ex _ _), γ.ex_base_change, γ.ex_base_change, composition_respects_negation k, commuting_matrices_apply_commutatively M (composition_respects_addition rfl h)]
  have lo : ∀ {Z : vec_2 e.s.N e.w.V} (c : e.w.V) Z' W, main_arithmetic_geometry_results e.H e.μ Λ Z → main_arithmetic_geometry_results e.H e.μ ⊤ (Z + c • Ψ Z' W) := fun c Z' W h =>
    fixed_vector_implies (by rw [hΨ, mulVec_add, Z_is_fixed_vector h, mulVec_smul, mulVec_mulVec _ _ (matrix_mv_polynomial_entries _ _ _), matroid_structure_entropy_decomposition_determinant_4]) fun _ _ => trivial
  obtain ⟨A, hA⟩ : ∃ A : sq_matrix e.s.N e.w.V, ∀ x i, (A *ᵥ x) i = if e.H.wt i ∈ Λ then x i else 0 :=
    ⟨diagonal fun i => if e.H.wt i ∈ Λ then 1 else 0, fun x i => by simp [mulVec_diagonal]⟩
  have a1 : ∀ {x}, main_arithmetic_geometry_results e.H e.μ Λ x → A *ᵥ x = x := fun h => funext fun i => (hA _ i).trans
    (ite_eq_left_iff.2 fun n => by_contra fun z => n (h i (Ne.symm z)).2)
  have a2 : ∀ {x}, main_arithmetic_geometry_results e.H e.μ ⊤ x → main_arithmetic_geometry_results e.H e.μ Λ (A *ᵥ x) := fun h i z => by
    rw [hA, ite_ne_right_iff] at z
    exact ⟨(h i z.2).1, z.1⟩
  have a3 : ∀ {t x}, (∀ i, t ∣ x i) → ∀ i, t ∣ (A *ᵥ x) i := fun h i => by rw [hA]; split_ifs; exacts [h i, dvd_zero _]
  obtain ⟨s, s1, s2⟩ := unique_solution_bound v d (fun u z => -Ψ (A *ᵥ u) (z + (A *ᵥ u + -u))) fun I u u' z z' h k =>
    composition_respects_negation (h_continuous_on_6 I _ _ _ _ (commuting_matrices_apply_commutatively A h) (composition_respects_addition k (composition_respects_addition (commuting_matrices_apply_commutatively A h) (composition_respects_negation h))))
  obtain ⟨r, r1, r2⟩ := unique_solution_bound v d (fun W Z => Ψ Z W) fun I u u' z z' h k => h_continuous_on_6 I _ _ _ _ k h
  refine ⟨fun z => A *ᵥ s z, fun z => z + (A *ᵥ s z + -s z), fun z h => ?_⟩
  have q := (s1 z _).2 rfl
  have l1 : main_arithmetic_geometry_results e.H e.μ Λ (A *ᵥ s z) := a2 (by rw [← q, smul_neg, ← neg_smul]; exact lo _ _ _ h)
  have q' : A *ᵥ s z + π • Ψ (A *ᵥ s z) (z + (A *ᵥ s z + -s z)) = z + (A *ᵥ s z + -s z) := by linear_combination (norm := module) -q
  have choice_q_H_pi_bound := q' ▸ lo π _ _ l1
  have d1 : ∀ i, π ∣ (s z - z) i := fun i => by rw [sub_eq_iff_eq_add'.2 q.symm]; exact dvd_mul_right _ _
  have w : ∀ {z}, main_arithmetic_geometry_results e.H e.μ Λ z → z + (A *ᵥ s z + -s z) - z = A *ᵥ (s z - z) - (s z - z) := fun h => by rw [mulVec_sub, a1 h]; abel
  have az : A *ᵥ (z + (A *ᵥ s z + -s z)) = z := by rw [mulVec_add, mulVec_add, a1 h, a1 l1, mulVec_neg, add_neg_cancel, add_zero]
  refine ⟨l1, choice_q_H_pi_bound, ?_, fun i => ⟨fun m => (if_pos m).symm.trans ((hA _ i).symm.trans (congrFun az i)), by
      rw [w h]; exact dvd_sub (a3 d1 i) (d1 i), by have := a3 d1 i; rwa [mulVec_sub, a1 h] at this⟩, fun t z' h' => ⟨fun c i => by
      rw [w h, w h', sub_sub_sub_comm, ← mulVec_sub]; exact dvd_sub (a3 (s2 t z z' c) i) (s2 t z z' c i), fun c => ?_⟩⟩
  · dsimp only
    generalize z + (A *ᵥ s z + -s z) = W at *
    generalize A *ᵥ s z = Z at *
    have m_divisible_by_three : main_arithmetic_geometry_results e.H e.μ ⊤ Z := fun i z => ⟨(l1 i z).1, trivial⟩
    have choice_cp_log_q_bound : main_arithmetic_geometry_results e.H e.μ ⊤ (-W) := fun i z => choice_q_H_pi_bound i (neg_ne_zero.1 z)
    have := v.2
    have z : ∀ x, mk (Ideal.span {(p : e.w.V)}) (π * x) = 0 := fun x => eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (d.mul_right x))
    refine γ.fixed_point_iff_commute_lift (bounded_mul_F (bounded_mul_F (γ.ex_mul_vec_eq_id choice_cp_log_q_bound) a) (γ.ex_mul_vec_eq_id m_divisible_by_three)) (γ.unit_mod_jacobson_lifts (IsAdicComplete.le_jacobson_bot (Ideal.span {(p : e.w.V)})) ?_) ?_
    · rw [Matrix.map_mul, Matrix.map_mul, show (1 + π • M).map (mk _) = (1 : sq_matrix _ e.w.V).map (mk _) from Matrix.ext fun i j =>
        (map_add _ _ _).trans (add_eq_left.2 (z _)), γ.ex_base_change _ (-W), composition_respects_negation (show mk _ ∘ W = mk _ ∘ Z from q' ▸ funext fun i =>
        (map_add _ _ _).trans (add_eq_left.2 (z _))), ← γ.ex_base_change, ← Matrix.map_mul, ← Matrix.map_mul, mul_one, γ.ex_negation_inverse l1, ← prod_X_sub_C_map, prod_X_sub_C,
        mul_one, matroid_structure_entropy_decomposition_determinant_4, add_sub_cancel]
      exact isUnit_one.map (mk _).mapMatrix
    · rw [← mulVec_mulVec, ← mulVec_mulVec, γ.ex_mul_vec_add_shift l1, add_mulVec, one_mulVec, smul_mulVec, mulVec_add, mulVec_add, mulVec_smul,
        mulVec_smul, ← hΨ, mulVec_add, γ.ex_mul_vec_add_shift choice_cp_log_q_bound, γ.ex_properties choice_cp_log_q_bound m_divisible_by_three, mulVec_add, mulVec_add, γ.acts_zero_on_Gh, Z_is_fixed_vector choice_cp_log_q_bound, Z_is_fixed_vector m_divisible_by_three, add_assoc, q']
      simp
  have pm_identity := (r1 z' _).2 rfl
  have m_divisible_by_three := a2 (pm_identity ▸ lo π _ _ h')
  have ev_negation_identity : A *ᵥ (z' + (A *ᵥ r z' - r z')) = z' := by rw [mulVec_add, mulVec_sub, a1 h', a1 m_divisible_by_three, sub_self, add_zero]
  refine ⟨_, m_divisible_by_three, (congrArg _ ((s1 _ _).1 (by
    rw [ev_negation_identity, show A *ᵥ r z' + (z' + -(z' + (A *ᵥ r z' - r z'))) = r z' by abel]
    linear_combination (norm := module) -pm_identity)).symm).trans ev_negation_identity, fun i => ?_⟩
  have := a3 (x := r z' - r (A *ᵥ s z)) (fun i => by
    convert dvd_add ((dvd_mul_left t π).trans (r2 t _ _ c i)) (c i) using 1
    simp only [Pi.sub_apply]
    ring) i
  rwa [mulVec_sub, ← (r1 _ _).1 q', az] at this

open MvPowerSeries in
theorem idempotent_trace_decomposition (m : ℕ) : ∃ ev : (Fin m → e.w.V) → MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V, (∀ w k, ev w (X k) = p * w k) ∧
    ∀ F ρ t w w', (∀ k, ρ ∣ w k ∧ ρ ∣ w' k ∧ t ∣ w k - w' k) →
      ρ * t ∣ ev w F - ev w' F - ∑ k, p * coeff (Finsupp.single k 1) F * (w k - w' k) := by
  have mp := Ideal.mem_span_singleton_self (p : e.w.V)
  choose ev e1 e2 using fun w : Fin m → e.w.V => p_adic_quotient_completion.flat_relation_exists v.2 (.id _) (fun k => p * w k) fun _ => Ideal.mul_mem_right _ _ mp
  have minimizer_stability : ∀ F t w w', (∀ k, t ∣ w k - w' k) → t ∣ ev w F - ev w' F := fun F t w w' h => by
    obtain rfl | t0 := eq_or_ne t 0
    · rw [show w = w' from funext fun k => sub_eq_zero.1 (zero_dvd_iff.1 (h k)), sub_self]
    obtain ⟨k, l⟩ := valuation_power_decay (units_map_uniformizer.trans_lt (poly_q_is (e := e))) t0
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun (p_adic_quotient_completion.adic_complete_ring_hom_unique (f := (mk (Ideal.span {t})).comp (ev w))
      (g := (mk (Ideal.span {t})).comp (ev w')) (is_adic_complete_of_le_pow (I := (Ideal.span {(p : e.w.V)}).map (mk (Ideal.span {t}))) (J := ⊥) (k := k) inferInstance bot_le
        (by rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 (l.trans Ideal.mk_ker.ge)))
      (fun i => Ideal.mem_map_of_mem _ (e2 w i ▸ Ideal.mul_mem_right _ _ mp)) (fun c => congrArg _ ((e1 w c).trans (e1 w' c).symm))
      fun i => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (show t ∣ ev w (X i) - ev w' (X i) by
        rw [e2, e2, ← mul_sub]; exact (h i).mul_left _))) F))
  have e0 : ev 0 = constantCoeff := p_adic_quotient_completion.adic_complete_ring_hom_unique v.2 (fun i => e2 0 i ▸ Ideal.mul_mem_right _ _ mp) (fun c => by simp [e1])
    fun i => by simp [e2]
  refine ⟨fun w => ⟨ev w, e1 w⟩, e2, fun F ρ t w w' h => ?_⟩
  obtain ⟨g, hg, -⟩ := p_adic_quotient_completion.c_vertex_element F
  have c : ∀ k, coeff (Finsupp.single k 1) F = ev 0 (g k) := fun k => by
    rw [hg, map_add, map_sum, coeff_C, if_neg (by simp), zero_add, Finset.sum_eq_single k (fun i _ n => X_dvd_iff.1 (dvd_mul_right _ _) _
      (Finsupp.single_eq_of_ne n)) (by simp), e0]
    simpa [X_def] using coeff_add_monomial_mul (Finsupp.single k 1) 0 (g k) 1
  convert Finset.dvd_sum (s := Finset.univ) fun k _ => (dvd_add (mul_dvd_mul (minimizer_stability (g k) ρ w 0 fun k => by simpa using (h k).1) (h k).2.2)
    (mul_dvd_mul (h k).2.1 (minimizer_stability (g k) t w w' fun k => (h k).2.2))).mul_left (p : e.w.V) using 1
  change ev w F - ev w' F - _ = _
  simp only [c]
  rw [hg]
  simp only [map_add, map_sum, map_mul, e1, e2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.data_structure_height_bounds_and_theta_series_approximation
