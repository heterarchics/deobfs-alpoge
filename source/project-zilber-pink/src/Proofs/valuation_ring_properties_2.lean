import Proofs.p_adic_transfer_properties
import Proofs.integral_power_series
import Proofs.approximation_homomorphism_valuation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integral_closure_convergence
open Polynomial almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.derivations_valuations_frobenius.P almost_complex_lattice_automorphic.valuation_frobenius_approximation
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext

section
variable {L : Type} [Field L] {O : ValuationSubring L}
theorem shifted_finsupp_construction (P Q : L[X]) (hP : ∀ i, P.coeff i ∈ O) (hQ : ∀ i, Q.coeff i ∈ O) (h : ∀ i, O.valuation ((P * Q).coeff i) < 1) :
    (∀ i, O.valuation (P.coeff i) < 1) ∨ ∀ i, O.valuation (Q.coeff i) < 1 := by
  obtain ⟨P, rfl⟩ := (mem_lifts (f := O.subtype) P).1 ((lifts_iff_coeff_lifts P).2 fun i => ⟨⟨_, hP i⟩, rfl⟩)
  obtain ⟨Q, rfl⟩ := (mem_lifts (f := O.subtype) Q).1 ((lifts_iff_coeff_lifts Q).2 fun i => ⟨⟨_, hQ i⟩, rfl⟩)
  have k : ∀ R : O[X], (∀ i, O.valuation ((R.map O.subtype).coeff i) < 1) ↔ R.map (IsLocalRing.residue O) = 0 := fun R => by
    simp only [Polynomial.ext_iff, coeff_map, coeff_zero, kernel_map_equality_iff]; rfl
  rw [← Polynomial.map_mul, k, Polynomial.map_mul] at h
  rw [k, k]; exact mul_eq_zero.1 h
theorem pair_well_formed {x : L} (h : x ∈ O) (n : ¬ O.valuation x < 1) : O.valuation x = 1 := (r_le_f_r h).eq_of_not_lt n
theorem valuation_one_implies_integral {x : L} (h : O.valuation x = 1) : x ∈ O := (O.valuation_le_one_iff x).1 h.le
theorem valuation_mul_lt_one_of_mem_valuation_integral_closure_convergence {x y : L} (h : x ∈ O) (h' : O.valuation y < 1) : O.valuation (x * y) < 1 := mul_comm y x ▸ small h' h
theorem additive_weight_support_and_adic_conditions {x y : L} (h : x ∈ O) (h' : y ∈ O) (e : O.valuation (x * y) = 1) : O.valuation x = 1 ∧ O.valuation y = 1 :=
  ⟨pair_well_formed h fun n => (small n h').ne e, pair_well_formed h' fun n => (valuation_mul_lt_one_of_mem_valuation_integral_closure_convergence h n).ne e⟩
theorem valuation_mul_unit_left {x y : L} (h : O.valuation x = 1) : O.valuation (x * y) = O.valuation y := by rw [map_mul, h, one_mul]
theorem mem_of_mul_unit_left {x y : L} (h : O.valuation x = 1) (k : x * y ∈ O) : y ∈ O := (O.valuation_le_one_iff y).1 (valuation_mul_unit_left h ▸ r_le_f_r k)
end

theorem coefficients_small_mod_p {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (D : Derivation R S S) (t : S) (h : D t = 1) (N : ℕ) (u : ∀ k < N, k ≠ 0 → IsUnit (k : S))
    (c : Fin N → S) (hc : ∀ a, D (c a) = 0) (e : ∑ a, c a * t ^ a.1 = 0) : ∀ a, c a = 0 := by
  induction N with
  | zero => exact fun a => a.elim0
  | succ N ih =>
    have := ih (fun k a => u k (by omega)) (fun a => (a.1 + 1 : ℕ) * c a.succ) (fun a => by simp [hc]) (by
      have := congrArg D e
      simp only [Fin.sum_univ_succ, map_add, map_sum, Derivation.leibniz, hc, Derivation.leibniz_pow, h, smul_zero, add_zero, map_zero,
        Fin.val_zero, zero_smul, zero_add, Fin.val_succ, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, mul_one, mul_zero] at this
      exact (Finset.sum_congr rfl fun a _ => by ring).trans this)
    have z : ∀ a : Fin N, c a.succ = 0 := fun a => (u _ (by omega) (by omega)).mul_right_eq_zero.1 (this a)
    exact Fin.cases (by simpa [Fin.sum_univ_succ, z] using e) z
theorem derivation_poly_independence_multi {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (p : ℕ) (u : ∀ k < p, k ≠ 0 → IsUnit (k : S)) (n : ℕ)
    (D : Fin n → Derivation R S S)
    (t : Fin n → S) (h : ∀ i j, D i (t j) = if i = j then 1 else 0) (c : (Fin n → Fin p) → S) (hc : ∀ i a, D i (c a) = 0)
    (e : ∑ a, c a * ∏ i, t i ^ (a i).1 = 0) : ∀ a, c a = 0 := by
  induction n with
  | zero => exact fun a => by rw [Fintype.sum_subsingleton _ a] at e; simpa using e
  | succ n ih =>
    have := coefficients_small_mod_p (D 0) (t 0) (by simp [h]) p u (fun b => ∑ a : Fin n → Fin p, c (Fin.cons b a) * ∏ i, t i.succ ^ (a i).1) (fun b => by
      rw [map_sum]; refine Finset.sum_eq_zero fun a _ => ?_
      rw [Derivation.leibniz, hc, smul_zero, add_zero, Finset.prod_induction _ (D 0 · = 0) (fun a b x y => by simp [x, y]) (by simp)
        fun i _ => by simp [h, (Fin.succ_ne_zero i).symm], smul_zero]) (by
      rw [← e, ← (Fin.consEquiv fun _ => Fin p).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by simp [Fin.consEquiv, Fin.prod_univ_succ]; ring)
    intro a
    rw [← Fin.cons_self_tail a]
    exact ih (fun i => D i.succ) (fun i => t i.succ) (fun i j => by simp [h]) _ (fun i b => hc _ _) (this (a 0)) _
open MvPowerSeries in
theorem lift_zeros_mod_nilpotent {σ : Type} [Finite σ] {V : ValuationSubring ℂ} {F : MvPowerSeries σ ℂ} (h0 : MvPowerSeries.constantCoeff F ∈ V)
    (h : ∀ G, lifting_data_pade_approximation_main V G → MvPowerSeries.constantCoeff G = MvPowerSeries.constantCoeff F →
      ∃ U, lifting_data_pade_approximation_main V ((G - F) * U) ∧ V.valuation (MvPowerSeries.constantCoeff U) = 1) : lifting_data_pade_approximation_main V F := by
  classical
  let G : MvPowerSeries σ ℂ := fun a => if F a ∈ V then F a else 0
  have g : lifting_data_pade_approximation_main V G := fun a => show (if F a ∈ V then F a else 0) ∈ V by split_ifs with k; exacts [k, zero_mem _]
  obtain ⟨U, a, b⟩ := h G g (if_pos h0)
  suffices ∀ i, MvPowerSeries.coeff i (G - F) = 0 from fun i => sub_eq_zero.1 ((map_sub _ G F).symm.trans (this i)) ▸ g i
  intro i
  induction i using WellFoundedLT.induction with | ind i ih =>
  have := a i
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (i, 0) (fun q k n => by
    have k : q.1 + q.2 = i := by simpa using k
    rw [ih q.1 ((k ▸ le_self_add : q.1 ≤ i).lt_of_ne fun z => n (Prod.ext z (by simpa [z] using k))), zero_mul]) (by simp), mul_comm] at this
  have k : MvPowerSeries.coeff i F ∈ V := by simpa using sub_mem (g i) (mem_of_mul_unit_left b this)
  exact (map_sub _ G F).trans (sub_eq_zero.2 (if_pos k))

variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p j : ℕ} {f : T.R} {w : ValuationSubring T.Ω} {A H : Subgroup T.G} {g γ : T.G}
  {s : ℂˣ} {Φ : fixed_weight_structure T}
abbrev co (f : T.R) (k : ℕ) : T.R := (T.indicator_nnreal_module_map_teichmuller f).coeff k
theorem eq_sum_co (f : T.R) : f = ∑ k ∈ Finset.range ((T.indicator_nnreal_module_map_teichmuller f).natDegree + 1), co f k := (graded_map_eval_one f).symm.trans (by simp [eval_eq_sum_range])
theorem valuation_map_lt_one_of_coeffs {L : Type} [Field L] (ψ : T.R →+* L) {O : ValuationSubring L} (h : ∀ k, O.valuation (ψ (co f k)) < 1) :
    O.valuation (ψ f) < 1 := by rw [eq_sum_co f, map_sum]; exact O.valuation.map_sum_lt one_ne_zero fun k _ => h k
theorem exists_coeff_valuation_eq_one {L : Type} [Field L] (ψ : T.R →+* L) {O : ValuationSubring L} (h : ∀ k, ψ (co f k) ∈ O) (u : O.valuation (ψ f) = 1) :
    ∃ k, O.valuation (ψ (co f k)) = 1 := by_contra fun n => (valuation_map_lt_one_of_coeffs ψ fun k => unit_p_adic_valuation_lt_one (h k) fun e => n ⟨k, e⟩).ne u
theorem co_mul_vanishing (d : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (a : T.R) (k : ℕ) : co (a * f) (k + j) = co a k * f := by
  simp only [co, map_mul, graded_map_of_graded_component d, coeff_mul_monomial]
theorem vanishing_sum {ι : Type} (t : Finset ι) {a : ι → T.R} (h : ∀ i ∈ t, T.cyclic_vector_property_cartan_subalgebra_spectral j (a i)) : T.cyclic_vector_property_cartan_subalgebra_spectral j (∑ i ∈ t, a i) := fun u x => by
  simp only [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i k => h i k u x
theorem vanishing_prod {ι : Type} (t : Finset ι) {a : ι → T.R} {d : ι → ℕ} (h : ∀ i ∈ t, T.cyclic_vector_property_cartan_subalgebra_spectral (d i) (a i)) : T.cyclic_vector_property_cartan_subalgebra_spectral (∑ i ∈ t, d i) (∏ i ∈ t, a i) :=
  fun u x => by
    simp only [map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i k => h i k u x
theorem mvpoly_sub_total_degree_bound {f' : T.R} (h : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (h' : T.cyclic_vector_property_cartan_subalgebra_spectral j f') : T.cyclic_vector_property_cartan_subalgebra_spectral j (f - f') := fun u x => by
  simp only [map_sub, mul_sub]; exact congrArg₂ _ (h u x) (h' u x)
theorem vanishing_algebraMap_mul (c : algebraic_closure_Q_in_C) (h : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : T.cyclic_vector_property_cartan_subalgebra_spectral j (algebraMap algebraic_closure_Q_in_C T.R c * f) := by simpa using mul_reverses_order (graded_component_zero_of_algebra_map c) h
theorem integral_closure_power_mem (i : m.κ) (k : ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral k (m.z i ^ k) := by simpa using trace_power_mul_index (m.integer_matrix_one i) k
theorem fixed_point_in_span (h : A ≤ H) (a : f ∈ T.span_implies H) : f ∈ T.span_implies A := fun g k => a g (h k)
theorem zero_mem_integral_closure : f ∈ T.span_implies ⊥ := fun g k => by rw [Subgroup.mem_bot.1 k, map_one]; rfl
theorem B_with_bot_is_bot : f ∈ m.B V ⊥ ↔ IsIntegral (m.A V ⊤) f := m.mem_B_iff_mem_Galois_and_integral.trans (and_iff_right zero_mem_integral_closure)
theorem e_base_sequence (h : f ∈ m.B V A) : f ∈ m.B V ⊥ := B_with_bot_is_bot.2 (m.mem_B_iff_mem_Galois_and_integral.1 h).2
theorem convergent_at_weight (a : γ ∈ m.Γ) (h : f ∈ m.B V A) : T.ρ γ f ∈ m.B V ⊥ := B_with_bot_is_bot.2 (m.galois_action_preserves_integrality a (m.mem_B_iff_mem_Galois_and_integral.1 h).2)
theorem inclusion_maps_integral_closure_into_val_ideal (u : m.height_bound_system V w) (h : f ∈ m.B V A) : T.ι f ∈ w := u.int (m.mem_B_iff_mem_Galois_and_integral.1 h).2
theorem grw (u : m.height_bound_system V w) (i : f ∈ m.B V A) (h : w.valuation (T.ι f) < 1) (k : ℕ) : w.valuation (T.ι (co f k)) < 1 := by
  let S := integralClosure (m.A V ⊤) T.R
  have c : ∀ (b : S) k, T.ι (co b.1 k) ∈ w := fun b k => inclusion_maps_integral_closure_into_val_ideal u (main_structure_graded_algebra_evaluation_complex.coeff_in_bounded_ideal (B_with_bot_is_bot.2 b.2) k)
  obtain ⟨q, -, e⟩ := cell_lifting_data.T.sequence_term (T.ι.comp (S.val : S →+* T.R)) w fun b => u.int b.2
  let q' : Ideal S :=
    { carrier := {b | ∀ k, w.valuation (T.ι (co b.1 k)) < 1}
      zero_mem' := fun k => by simp [co]
      add_mem' := fun a b k => by simpa [co] using w.valuation.map_add_lt (a k) (b k)
      smul_mem' := fun a b r k => by
        simp only [co, smul_eq_mul, MulMemClass.coe_mul, map_mul, coeff_mul, map_sum]
        exact w.valuation.map_sum_lt one_ne_zero fun t _ => valuation_mul_lt_one_of_mem_valuation_integral_closure_convergence (c a _) (r _) }
  haveI : q'.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun n => by simpa [co] using n 0, fun {a b} n => show (∀ k, w.valuation (T.ι (co a.1 k)) < 1) ∨ ∀ k, w.valuation (T.ι (co b.1 k)) < 1 by
    simpa only [coeff_map] using shifted_finsupp_construction ((T.indicator_nnreal_module_map_teichmuller a.1).map T.ι) ((T.indicator_nnreal_module_map_teichmuller b.1).map T.ι) (fun k => coeff_map T.ι k ▸ c a k)
      (fun k => coeff_map T.ι k ▸ c b k) fun k => by rw [← Polynomial.map_mul, ← map_mul, coeff_map]; exact n k⟩
  by_contra n
  refine (Ideal.under_lt_under_of_integral_mem_sdiff (R := m.A V ⊤) (I := q') (J := q) (x := ⟨f, (m.mem_B_iff_mem_Galois_and_integral.1 i).2⟩)
    (fun b r => (e b).2 (valuation_map_lt_one_of_coeffs T.ι r)) ⟨(e _).2 h, fun r => n (r k)⟩ (integralClosure.isIntegral _)).not_ge fun a r => ?_
  refine (Ideal.span_le.2 ?_ : m.closure_transfer_across_spans V ⊤ ≤ q'.comap _) ((u a).2.1 ((e _).1 r))
  rintro a ⟨b, l, r⟩ k
  show w.valuation (T.ι (co a.1 k)) < 1
  rw [r, co, graded_map_of_graded_component (graded_component_zero_of_algebra_map b), coeff_monomial]
  split_ifs; exacts [(u.valuation_lt_one_algebra_map_iff_valuation_integral_element_comap b).2 l, by simp]
theorem root_in_subring_closure_with_valuation (G : hypothesis_structure_nonzero_weights m V p) (le : A ≤ m.Γ) (u : m.height_bound_system V w) (a : f ∈ T.span_implies A) (h : T.ι f ∈ w) :
    ∃ e ∈ m.B V A, w.valuation (T.ι e) = 1 ∧ e * f ∈ m.B V A := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨e, b, r, c, d, k⟩ := G.unit_avoidance_subset le u a (symplectic_structure A).one_mem one_ne_zero (by simpa using h)
  exact ⟨e, b, d, k ▸ mul_mem c (one_mem _)⟩
theorem integral_closure_via_factorization (G : hypothesis_structure_nonzero_weights m V p) (le : A ≤ m.Γ) (u : m.height_bound_system V w) (a : f ∈ T.span_implies A) (h : T.ι f ∈ w) (d : T.cyclic_vector_property_cartan_subalgebra_spectral j f) :
    ∃ k, ∃ e ∈ m.B V A, T.cyclic_vector_property_cartan_subalgebra_spectral k e ∧ w.valuation (T.ι e) = 1 ∧ e * f ∈ m.B V A := by
  obtain ⟨e, b, c, r⟩ := root_in_subring_closure_with_valuation G le u a h
  obtain ⟨k, t⟩ := exists_coeff_valuation_eq_one T.ι (fun k => inclusion_maps_integral_closure_into_val_ideal u (main_structure_graded_algebra_evaluation_complex.coeff_in_bounded_ideal b k)) c
  exact ⟨k, _, main_structure_graded_algebra_evaluation_complex.coeff_in_bounded_ideal b k, graded_map_coeff_is_graded e k, t, co_mul_vanishing d e k ▸ main_structure_graded_algebra_evaluation_complex.coeff_in_bounded_ideal r _⟩
theorem valuation_lt_one_preserved_under_co_v2 (G : hypothesis_structure_nonzero_weights m V p) (u : m.height_bound_system V w) (c : ∀ k, T.ι (co f k) ∈ w) (h : w.valuation (T.ι f) < 1) (k : ℕ) :
    w.valuation (T.ι (co f k)) < 1 := by
  obtain ⟨e, b, d, r⟩ := root_in_subring_closure_with_valuation G bot_le u zero_mem_integral_closure (image_membership_equiv h)
  have := shifted_finsupp_construction ((T.indicator_nnreal_module_map_teichmuller e).map T.ι) ((T.indicator_nnreal_module_map_teichmuller f).map T.ι) (fun k => coeff_map T.ι k ▸ inclusion_maps_integral_closure_into_val_ideal u (main_structure_graded_algebra_evaluation_complex.coeff_in_bounded_ideal b k)) (fun k => coeff_map T.ι k ▸ c k)
    fun k => by rw [← Polynomial.map_mul, ← map_mul, coeff_map]; exact grw u r (by rw [map_mul, valuation_mul_unit_left d]; exact h) k
  simp only [coeff_map] at this
  exact this.resolve_left (fun n => (valuation_map_lt_one_of_coeffs T.ι n).ne d) k
def iterated_power_tower_bounded_height_finiteness {L : Type} [CommRing L] (ψ : T.R →+* L) (μ : L) : T.R →+* L := (eval₂RingHom ψ μ).comp (T.indicator_nnreal_module_map_teichmuller : T.R →+* T.R[X])
theorem eval_comp_inclusion_on_integral_element {L : Type} [CommRing L] (ψ : T.R →+* L) (μ : L) (d : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : iterated_power_tower_bounded_height_finiteness ψ μ f = ψ f * μ ^ j := by simp [iterated_power_tower_bounded_height_finiteness, graded_map_of_graded_component d]
theorem degree_preservation_under_phi (b : rho_structure s g Φ) : T.cyclic_vector_property_cartan_subalgebra_spectral j (Φ f) ↔ T.cyclic_vector_property_cartan_subalgebra_spectral j f := by
  refine ⟨fun h u x => ?_, fun h u x => ?_⟩
  · simpa only [b _ f, T.mapped_G_satisfies_condition, smul_inv_smul, smul_comm s u] using h u (g⁻¹ • s⁻¹ • x)
  · simp only [b _ f, T.mapped_G_satisfies_condition, smul_comm s u]; exact h u _
theorem rho_equivariance (b : rho_structure s g Φ) (γ : T.G) (f : T.R) : Φ (T.ρ (g * γ * g⁻¹) f) = T.ρ γ (Φ f) := ev_eq_implies_f_eq_f fun x => by
  simp only [b _ _, rho_ev_commute, T.mapped_G_satisfies_condition, mul_inv_rev, inv_inv, mul_smul, inv_smul_smul]
theorem fixes_f_under_conj (b : rho_structure s g Φ) (h : f ∈ T.span_implies A) : Φ f ∈ T.span_implies (H ⊓ matrix_conjugate g A) := fun γ k => by rw [← rho_equivariance b]; exact congrArg Φ (h _ k.2)
theorem co_commutes_with_phi (b : rho_structure s g Φ) (f : T.R) (k : ℕ) : co (Φ f) k = Φ (co f k) :=
  (congrArg (coeff · k) (graded_map_ring_hom_compat (Φ : T.R →+* T.R) (fun _ _ => (degree_preservation_under_phi b).2) f)).trans (coeff_map _ _)
theorem phi_trans_rho_inverse (b : rho_structure s g Φ) (β : T.G) : rho_structure s β (Φ.trans (T.ρ (β⁻¹ * g))) := fun x f => by
  simp only [AlgEquiv.trans_apply, rho_ev_commute, b _ _, mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
theorem refl_one (g : T.G) : rho_structure 1 g (T.ρ g⁻¹) := fun x f => by rw [rho_ev_commute, inv_inv, one_smul]
theorem conjugate_of_op_is_op (o : A ∈ T.Op) (g : T.G) : matrix_conjugate g A ∈ T.Op := (T.up _ ((T.up A o).2.2 g⁻¹)).1 _ (by
  rintro _ ⟨a, k, rfl⟩; simpa [Subgroup.mem_comap, mul_assoc] using k)
theorem meet_with_conjugate_is_open (g : T.G) : m.Γ ⊓ matrix_conjugate g m.Γ ∈ T.Op := (T.up _ m.op.1).2.1 _ (conjugate_of_op_is_op m.op.1 g)

abbrev norm_bounded_by_p_adic_valuation_galois_2 (H A : Subgroup T.G) := H ⧸ A.subgroupOf H
theorem quotient_subgroup_finite (le : H ≤ m.Γ) (o : A ∈ T.Op) : Finite (norm_bounded_by_p_adic_valuation_galois_2 H A) :=
  haveI : (A.subgroupOf H).FiniteIndex := ⟨fun e => m.op.2 A o (Subgroup.relIndex_eq_zero_of_le_right le e)⟩
  Subgroup.finite_quotient_of_finiteIndex
theorem rho_quotient_lift_action (a : f ∈ T.span_implies A) (γ : H) : T.ρ (γ : norm_bounded_by_p_adic_valuation_galois_2 H A).out f = T.ρ γ f := by
  obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf H) γ
  rw [e]; exact (rho_mul_graded_algebra_evaluation_complex _ _ _).trans (congrArg _ (a _ t.2))
theorem rho_identity_quotient_lift_trivial (a : f ∈ T.span_implies A) : T.ρ ((1 : H) : norm_bounded_by_p_adic_valuation_galois_2 H A).out f = f := (rho_quotient_lift_action a 1).trans (by simp)
theorem rho_quotient_smul_compat (a : f ∈ T.span_implies A) (γ : H) (q : norm_bounded_by_p_adic_valuation_galois_2 H A) : T.ρ γ (T.ρ q.out f) = T.ρ (γ • q).out f := by
  rw [← MulAction.Quotient.coe_smul_out, rho_quotient_lift_action a]; exact (rho_mul_graded_algebra_evaluation_complex _ _ f).symm
theorem fixed_point_eigenvalue_one [Fintype (norm_bounded_by_p_adic_valuation_galois_2 H A)] (a : f ∈ T.span_implies A) : ∑ q : norm_bounded_by_p_adic_valuation_galois_2 H A, T.ρ q.out f ∈ T.span_implies H := fun γ k => by
  rw [map_sum]; exact Fintype.sum_equiv (MulAction.toPerm (⟨γ, k⟩ : H)) _ _ (rho_quotient_smul_compat a ⟨γ, k⟩)
theorem fixed_by_ring_hom [Fintype (norm_bounded_by_p_adic_valuation_galois_2 H A)] (a : f ∈ T.span_implies A) (n : ℕ) : (∏ q : norm_bounded_by_p_adic_valuation_galois_2 H A, (X + C (T.ρ q.out f))).coeff n ∈ T.span_implies H := fun γ k => by
  refine (coeff_map (T.ρ γ : T.R →+* T.R) n).symm.trans (congrArg (coeff · n) ?_)
  rw [Polynomial.map_prod]
  exact Fintype.prod_equiv (MulAction.toPerm (⟨γ, k⟩ : H)) _ _ fun q => by simp [← rho_quotient_smul_compat a ⟨γ, k⟩ q]
theorem teichmuller_downward (le : H ≤ m.Γ) (b : f ∈ m.B V ⊥) {L : Type} [Field L] (ψ : T.R →+* L) {O : ValuationSubring L}
    (i : ∀ a ∈ m.B V ⊥, ψ a ∈ O) (u : O.valuation (ψ f) = 1) : ∃ h ∈ m.B V H, O.valuation (ψ h) = 1 ∧ (∀ j, T.cyclic_vector_property_cartan_subalgebra_spectral j f → ∃ k, T.cyclic_vector_property_cartan_subalgebra_spectral k h) ∧
      ∀ J : AddSubmonoid T.R, (∀ γ ∈ H, ∀ a ∈ m.B V ⊥, T.ρ γ f * a ∈ J) → h ∈ J := by
  classical
  obtain ⟨A, o, a⟩ := T.cocycle_ray_open f
  haveI := quotient_subgroup_finite le o
  haveI := Fintype.ofFinite (norm_bounded_by_p_adic_valuation_galois_2 H A)
  let r : norm_bounded_by_p_adic_valuation_galois_2 H A → T.R := fun q => T.ρ q.out f
  have bool_flag_fin4 : ∀ q, r q ∈ m.B V ⊥ := fun q => convergent_at_weight (le q.out.2) b
  let P := ∏ q, (X + C (r q))
  have monomial_to_poly : P.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _
  have weight_condition_commute_frobenius : P.natDegree = Finset.univ.card (α := norm_bounded_by_p_adic_valuation_galois_2 H A) := by
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]; simp
  have c : ∀ k < P.natDegree, P.coeff k = _ := fun k l => Finset.prod_X_add_C_coeff Finset.univ r (weight_condition_commute_frobenius ▸ l.le)
  have tuple_x : ∀ k < P.natDegree, P.coeff k ∈ m.B V ⊥ := fun k l => c k l ▸ sum_mem fun t _ => prod_mem fun q _ => bool_flag_fin4 q
  have e : P.eval (-f) = 0 := by
    rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ((1 : H) : norm_bounded_by_p_adic_valuation_galois_2 H A)) (by simp [r, rho_identity_quotient_lift_trivial a])
  rw [eval_eq_sum_range, Finset.sum_range_succ, monomial_to_poly.coeff_natDegree, one_mul] at e
  obtain ⟨k, l, v⟩ : ∃ k < P.natDegree, O.valuation (ψ (P.coeff k)) = 1 := by_contra fun n => by
    have := O.valuation.map_sum_lt (s := Finset.range P.natDegree) (f := fun k => ψ (P.coeff k * (-f) ^ k)) one_ne_zero fun k l => by
      have l := Finset.mem_range.1 l
      rw [map_mul]; exact small (unit_p_adic_valuation_lt_one (i _ (tuple_x k l)) fun z => n ⟨k, l, z⟩) (i _ (pow_mem (neg_mem b) k))
    rw [← map_sum, eq_neg_of_add_eq_zero_left e] at this
    simp [u] at this
  refine ⟨_, m.mem_B_iff_mem_Galois_and_integral.2 ⟨fixed_by_ring_hom a k, B_with_bot_is_bot.1 (tuple_x k l)⟩, v, fun j d => ⟨(Finset.univ.card (α := norm_bounded_by_p_adic_valuation_galois_2 H A) - k) * j, c k l ▸ vanishing_sum _ fun t z => ?_⟩,
    fun J h => c k l ▸ sum_mem fun t z => ?_⟩
  · simpa [(Finset.mem_powersetCard.1 z).2] using vanishing_prod t (d := fun _ => j) (a := r) fun _ _ => rho_invariant d
  · obtain ⟨q, y⟩ := Finset.card_pos.1 ((Finset.mem_powersetCard.1 z).2 ▸ Nat.sub_pos_of_lt (weight_condition_commute_frobenius ▸ l) : 0 < t.card)
    rw [← Finset.mul_prod_erase t r y]
    exact h _ q.out.2 _ (prod_mem fun q _ => bool_flag_fin4 q)
def valuation_lt_one_add_submonoid {L : Type} [Field L] (ψ : T.R →+* L) (O : ValuationSubring L) : AddSubmonoid T.R where
  carrier := {a | O.valuation (ψ a) < 1}
  zero_mem' := by simp
  add_mem' a b := by simpa using O.valuation.map_add_lt a b
theorem multiplicative_map_preserves_nilpotent (G : hypothesis_structure_nonzero_weights m V p) (u : m.height_bound_system V w) (b : f ∈ m.B V ⊥) (h : ∀ γ ∈ m.Γ, w.valuation (T.ι (T.ρ γ f)) < 1) {x : T.X}
    (k : m.triplet_structure V x) : V.valuation (T.ev x f) < 1 := by_contra fun n => by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨a, c, d, -, e⟩ := teichmuller_downward le_rfl b (T.ev x : T.R →+* ℂ) (fun _ => main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation k.1) (pair_well_formed (main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation k.1 b) n)
  exact (main_structure_graded_algebra_evaluation_complex.mv_to_univariate_eval_pointwise k.1 ((u ⟨a, G.action_preserves_membership (m.mem_B_iff_mem_Galois_and_integral.1 c).1 (m.mem_B_iff_mem_Galois_and_integral.1 c).2⟩).2.1
    (e (valuation_lt_one_add_submonoid T.ι w) fun γ l y z => show w.valuation _ < 1 by rw [map_mul]; exact small (h γ l) (inclusion_maps_integral_closure_into_val_ideal u z)))).ne d
theorem rel (G : hypothesis_structure_nonzero_weights m V p) (o : A ∈ T.Op) {ι : Type} [Fintype ι] (y : ι → T.R) (a : ∀ i, y i ∈ T.span_implies A ∧ T.cyclic_vector_property_cartan_subalgebra_spectral j (y i))
    (n : A.relIndex m.Γ < Fintype.card ι) : ∃ (k : ℕ) (c : ι → m.A V ⊤), (∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral k (c i).1) ∧ (∃ i, c i ∉ m.closure_transfer_across_spans V ⊤) ∧
      ∑ i, (c i).1 * y i = 0 := by
  classical
  obtain ⟨-, _, _, _, -, G⟩ := G
  haveI := quotient_subgroup_finite (m := m) le_rfl o
  haveI := Fintype.ofFinite (norm_bounded_by_p_adic_valuation_galois_2 m.Γ A)
  obtain ⟨c, e, i, c0⟩ := Fintype.not_linearIndependent_iff.1 fun l : LinearIndependent T.R fun i (q : norm_bounded_by_p_adic_valuation_galois_2 m.Γ A) => T.ρ q.out (y i) =>
    n.not_ge (l.fintype_card_le_finrank.trans_eq ((Module.finrank_fintype_fun_eq_card _).trans Nat.card_eq_fintype_card.symm))
  obtain ⟨κ, _, t, ⟨l, t1⟩, t2⟩ := m.norm (C (c i))
  simp only [map_C, ← map_prod, C_inj] at t1 t2
  replace t2 := t2 0
  rw [coeff_C_zero, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l), t1] at t2
  set ν := ∏ x ∈ Finset.univ.erase l, (T.ρ (t x) : T.R →+* T.R) (c i)
  have weight_bound_mul : ν ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => (map_ne_zero_iff _ (T.ρ (t x)).injective).2 c0
  obtain ⟨N, lv, b⟩ := m.congruence_subset fun i => c i * ν
  haveI := quotient_subgroup_finite (m := m) le_rfl lv.op
  haveI := Fintype.ofFinite (norm_bounded_by_p_adic_valuation_galois_2 m.Γ N)
  let d := fun i => ∑ q : norm_bounded_by_p_adic_valuation_galois_2 m.Γ N, T.ρ q.out (c i * ν)
  have d0 : d i ≠ 0 := by
    rw [show d i = _ from Finset.sum_congr rfl fun q _ => t2 _ q.out.2]; simp [c0, weight_bound_mul]
  have e : ∑ i, d i * y i = 0 := by
    simp only [d, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ => ?_
    have := congrArg (fun u => T.ρ q.out (ν * u)) (congrFun e (q.out⁻¹ : m.Γ))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rho_quotient_lift_action (a _).1, Finset.mul_sum, map_sum, map_mul, Pi.zero_apply, map_zero,
      mul_zero, Subgroup.coe_inv, rho_inv] at this ⊢
    exact (Finset.sum_congr rfl fun _ _ => by ring).trans this
  obtain ⟨k, kappa_injective⟩ : ∃ k, co (d i) k ≠ 0 := by_contra fun z => d0 ((eq_sum_co _).trans (Finset.sum_eq_zero fun k _ => by_contra fun u => z ⟨k, u⟩))
  choose x v v1 v2 using fun i => G.matrix_content (graded_map_coeff_in_subring (fixed_point_eigenvalue_one (b i)) k)
  obtain ⟨l, p_adic_prime_nonzero, l1⟩ := scaling V (fun i => (x i : ℂ)) ⟨i, fun z => kappa_injective ((v2 i).trans (by rw [show x i = 0 from Subtype.ext z, zero_smul]))⟩
  have x0 : x l ≠ 0 := fun z => p_adic_prime_nonzero (by simp [z])
  have v3 : ∀ i, algebraMap algebraic_closure_Q_in_C T.R (x i / x l) * (v i).1 = algebraMap algebraic_closure_Q_in_C T.R (x l)⁻¹ * co (d i) k := fun i => by
    rw [show co (d i) k = _ from v2 i, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_eq_div]
  refine ⟨k, fun i => ⟨_, m.coeq_mem_span (c := x i / x l) (by simpa using l1 i)⟩ * v i, fun i => (v3 i).symm ▸ vanishing_algebraMap_mul _ (graded_map_coeff_is_graded _ k),
    ⟨l, fun z => v1 l ?_⟩, ?_⟩
  · convert z; exact Subtype.ext (by simp [x0])
  have := congrArg (co · (k + j)) e
  simp only [co, map_sum, finsetSum_coeff, map_zero, coeff_zero] at this
  simp only [MulMemClass.coe_mul, v3, mul_assoc, ← Finset.mul_sum, ← co_mul_vanishing (a _).2, co, this, mul_zero]

end almost_complex_lattice_automorphic.valuation_integral_closure_convergence
